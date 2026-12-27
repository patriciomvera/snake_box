import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s36626 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277107) (lf 1098953083654209544) (lf 57349)) (node (lf 1318945) (lf 864770297587499024) (lf 1098997067743658026) (lf 1318945)) (node (lf 11953868501719538221060) (lf 8855446047466539712540) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906726059) (lf 882810539452432392) (lf 15906726059) (lf 15906726059))) (node (node (lf 900799099506311300) (lf 3539287) (lf 882782498953134092) (lf 900799099506311300)) (node (lf 15839084684) (lf 7896071233846752313360) (lf 115454895603772) (lf 15839084684)) (node (lf 15839346828) (lf 9298023803242437673012) (lf 15839346828) (lf 15839346828)) (node (lf 7852679251) (lf 115461539381284) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035172900632860393480) (lf 3506559) (lf 945837291782946836) (lf 10035172900632860393480)) (node (lf 64325255864357) (lf 819754091852234776) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426781003799) (lf 1008908577555513402) (lf 65426781003799) (lf 65426781003799)) (node (lf 16846119099) (lf 14497079356) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428896601853558792) (lf 864790095440904244) (lf 129756868476964) (lf 10330428896601853558792)) (node (lf 12416630964) (lf 6715398554930970476572) (lf 12416630964) (lf 12416630964)) (node (lf 12987084341976450596896) (lf 1135017065582624840) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3162371) (lf 5460866824533992112136) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3350935) (lf 945830694713180168) (lf 1335435)) (node (lf 1008911880453062800) (lf 7600761199080276983824) (lf 118759201931314) (lf 1008911880453062800)) (node (lf 113812943986823) (lf 837765193840148526) (lf 113812943986823) (lf 113812943986823)) (node (lf 139104396091627) (lf 860285394758287372) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476885643) (lf 3490145) (lf 118757188206612) (lf 11476885643)) (node (lf 1581231) (lf 8265069165716397735952) (lf 118760409890884) (lf 1581231)) (node (lf 8781650092016033906830) (lf 1080962874132299828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867093) (lf 882810541465698342) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10403094675) (lf 981863889644052496) (lf 1062940778772611108) (lf 10403094675)) (node (lf 1098979476296319124) (lf 1080963973643681816) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123159866687688) (lf 927847081992372288) (lf 123159866687688) (lf 123159866687688)) (node (lf 1153060609606975724) (lf 107758515617860) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698111115) (lf 102265520816186) (lf 801731999311478822) (lf 14698111115)) (node (lf 138001260044443) (lf 8855247889082935050268) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925351) (lf 9298167932724164952142) (lf 1925351) (lf 1925351)) (node (lf 3408145) (lf 9002677715489687502856) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221568645) (lf 3227975) (lf 801717702841630732) (lf 13221568645)) (node (lf 127005875364007) (lf 8855220860888101011472) (lf 7748524324844804292664) (lf 127005875364007)) (node (lf 119310502125765) (lf 1135002771931168814) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449960495) (lf 747678908379611156) (lf 7449960495) (lf 7449960495))) (node (node (lf 1155211) (lf 3375473) (lf 972875385979420692) (lf 1155211)) (node (lf 92487031301390908245950482) (lf 981863891657768976) (lf 118761349333072) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 1135006070466347060) (lf 1728595) (lf 1728595)) (node (lf 138554908639412) (lf 882798991828877354) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 83417800140907063963435012) (lf 113260637044760) (lf 909828284765110308) (lf 83417800140907063963435012)) (node (lf 100617327796375) (lf 105561169854488) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126021967331868874) (lf 963875881427320896) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105595) (lf 118760812568650) (lf 2105595) (lf 2105595))) (node (node (lf 88521223348365) (lf 1135012670153392192) (lf 1098969576328626214) (lf 88521223348365)) (node (lf 11658900736126696767540) (lf 7379562406379015110684) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 2007269) (lf 1135039055815114836) (lf 2007269) (lf 2007269)) (node (lf 3375389) (lf 9002758780282980319240) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3244369) (lf 9002758782482003574796) (lf 13356032135)) (node (lf 32438747488267) (lf 819734302656217104) (lf 9003074058645175894072) (lf 32438747488267)) (node (lf 99740291233317385788735498) (lf 819754096281436212) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577380161132323242064) (lf 1062930883168428052) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5301723147) (lf 3473785) (lf 118757188403220) (lf 5301723147)) (node (lf 8929061901273685835922) (lf 963856087935844376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995625029) (lf 100063611879478) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259515448) (lf 1098983324385181746) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3691192343) (lf 89620667629596) (lf 945863679390810148) (lf 3691192343)) (node (lf 8120639543) (lf 131948912214040) (lf 8120639543) (lf 8120639543)) (node (lf 12839366271999406669852) (lf 9298086864632337252424) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8658067569) (lf 1098993770618060882) (lf 8658067569) (lf 8658067569))) (node (node (lf 778263) (lf 1008923977362178134) (lf 9002812842170206535722) (lf 778263)) (node (lf 11806492703664705601568) (lf 8265069172313467502620) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15503777959) (lf 1135030259722158176) (lf 15503777959) (lf 15503777959)) (node (lf 3375401) (lf 7231952413996934955016) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 548869) (lf 3424565) (lf 882780299929878536) (lf 548869)) (node (lf 6509830173) (lf 963849490866044944) (lf 882803388063383602) (lf 6509830173)) (node (lf 15369576645) (lf 9298239962830412316700) (lf 15369576645) (lf 15369576645)) (node (lf 16846250155) (lf 945860934235734024) (lf 16846250155) (lf 16846250155))) (node (node (lf 109960827576452) (lf 3473755) (lf 972892977628856332) (lf 109960827576452)) (node (lf 61026049810447) (lf 864770301345923088) (lf 972886384317087812) (lf 61026049810447)) (node (lf 44535523139655) (lf 8855337974269622157364) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846332147) (lf 12818546724) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035389081661512712200) (lf 123156241842243) (lf 1098997066267262996) (lf 10035389081661512712200)) (node (lf 64325524299797) (lf 98961684070424) (lf 64325524299797) (lf 64325524299797)) (node (lf 119311441748167) (lf 8265123232001670463546) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926889558125) (lf 129755190755388) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3959660571) (lf 1008905283517022260) (lf 6567806593440074252326) (lf 3959660571)) (node (lf 33539064487979) (lf 7895990175650529263644) (lf 33539064487979) (lf 33539064487979)) (node (lf 1153045214564909216) (lf 1080977167783460942) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227907) (lf 7231754255613330292744) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3473729) (lf 1098997065461956616) (lf 872488965)) (node (lf 352291) (lf 8855139796094808195088) (lf 909828284765143096) (lf 352291)) (node (lf 118211393151111) (lf 864786794020339758) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980517101) (lf 882782499154460684) (lf 16980517101) (lf 16980517101))) (node (node (lf 1155085) (lf 3228003) (lf 747678906030800916) (lf 1155085)) (node (lf 1581201) (lf 963849490866536464) (lf 9003074065242245660740) (lf 1581201)) (node (lf 62128917192783) (lf 8265105214304626065460) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727329169461) (lf 105014501179430) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161207443) (lf 89619862323216) (lf 93463857414180) (lf 14161207443)) (node (lf 31339772796967) (lf 102260219002904) (lf 31339772796967) (lf 31339772796967)) (node (lf 15034163400) (lf 8855365002464456196160) (lf 15034163400) (lf 15034163400)) (node (lf 139105000128748) (lf 1098986069003108415) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 15944730714125) (lf 102265521111098) (lf 7231952430489609371686) (lf 15944730714125)) (node (lf 1126004372998013082) (lf 7084369465202851627036) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990891) (lf 981902372551442516) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 74770817515528) (lf 3522833) (lf 3522833)))) (node (node (node (lf 882786900221427845) (lf 3162443) (lf 76971182948364) (lf 882786900221427845)) (node (lf 1035927981531652258) (lf 6862999522521609830416) (lf 972888582535069752) (lf 1035927981531652258)) (node (lf 119310502125705) (lf 981880384332185646) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175194343) (lf 105013293056020) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537279629) (lf 3506545) (lf 7305739396888977145876) (lf 10537279629)) (node (lf 100617462112403) (lf 9298167898639304491024) (lf 129749620588624) (lf 100617462112403)) (node (lf 102158438002440724053245970) (lf 7600923349557583544374) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147479) (lf 105014769713194) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980840616371656237060) (lf 131948912074776) (lf 1062950674377408548) (lf 83418980840616371656237060)) (node (lf 9076653869361651925142) (lf 1080973869248479256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 981890279936835648) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 14496292944) (lf 2105535) (lf 2105535))) (node (node (lf 87971467575436) (lf 1135017068199903304) (lf 882796792604295206) (lf 87971467575436)) (node (lf 532543) (lf 8855301932278463594524) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 8855446079352376918102) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 765686708812726280) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1140924423) (lf 3227987) (lf 828739301277106188) (lf 1140924423)) (node (lf 10994736874783047434250) (lf 8855256889685120040976) (lf 118760409694268) (lf 10994736874783047434250)) (node (lf 15772377291) (lf 8264979113515059462196) (lf 15772377291) (lf 15772377291)) (node (lf 1657395039200723024) (lf 105014769303588) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 9731956871) (lf 3219847) (lf 882786896194338836) (lf 9731956871)) (node (lf 31339638579221) (lf 1134992876326060056) (lf 31339638579221) (lf 31339638579221)) (node (lf 46734814781461) (lf 1080963974181027894) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056315) (lf 891817741928415288) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 837765199141748782) (lf 1098986069003108388) (lf 5838921751)) (node (lf 66524816023605) (lf 1008923970718318616) (lf 66524816023605) (lf 66524816023605)) (node (lf 778331) (lf 109959216529480) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 14967046236) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319063) (lf 1135026963804553306) (lf 972878685990748202) (lf 1319063)) (node (lf 1153027620231119008) (lf 981870486714220572) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16108011748) (lf 107764958093380) (lf 16108011748) (lf 16108011748)) (node (lf 3522857) (lf 7748461248061741924360) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 9002902895471056437256) (lf 1106053)) (node (lf 4362346513) (lf 79172890460176) (lf 882803388868755506) (lf 4362346513)) (node (lf 47834058006599) (lf 8264952088618760306734) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930667) (lf 122604674056200) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5033287691) (lf 3244381) (lf 1098997065730392076) (lf 5033287691)) (node (lf 11142328850567594819598) (lf 8043681215233716191248) (lf 945863679390908484) (lf 11142328850567594819598)) (node (lf 131405532717255) (lf 7896134304032744914996) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 129749620613156) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805715081) (lf 810727101253836816) (lf 801731996492808228) (lf 10805715081)) (node (lf 93091568025198314593222676) (lf 1080962874132037656) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116164807) (lf 1080966173204283450) (lf 135804116164807) (lf 135804116164807)) (node (lf 68726792364093) (lf 891820484734795844) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85232590957988797898440714) (lf 837769597188259894) (lf 7453250308979743342630) (lf 85232590957988797898440714)) (node (lf 32439015923739) (lf 6862999529118679597084) (lf 32439015923739) (lf 32439015923739)) (node (lf 876647) (lf 8265105228598277226574) (lf 876647) (lf 876647)) (node (lf 3326217) (lf 6789068426640514777096) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 6789068428839538032652) (lf 1409392645)) (node (lf 1466531) (lf 6715398548333900709904) (lf 1062950674377441336) (lf 1466531)) (node (lf 8486466154191170060422) (lf 8265069182209072152622) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484325) (lf 118756651819020) (lf 16980484325) (lf 16980484325))) (node (node (lf 1206973497100812292) (lf 3539303) (lf 9002758786880050085908) (lf 1206973497100812292)) (node (lf 131954281660560) (lf 79172890951696) (lf 118760544108614) (lf 131954281660560)) (node (lf 53331750363153) (lf 8265123228703135580212) (lf 53331750363153) (lf 53331750363153)) (node (lf 112434676557187076642734132) (lf 105014501277734) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1220629) (lf 95668450738200) (lf 882803388063301668) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 1135009369000722456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961290) (lf 981890277923520576) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056863) (lf 945864779774967878) (lf 1056863) (lf 1056863))) (node (node (lf 51131384569877) (lf 963875879145439267) (lf 8707691956389057855526) (lf 51131384569877)) (node (lf 68723839311931) (lf 9297978754052024352796) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 1008926169741606996) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 118756382900232) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4765048839) (lf 3342667) (lf 1098955282677268492) (lf 4765048839)) (node (lf 3825524773) (lf 810727103401459728) (lf 972892980581646392) (lf 3825524773)) (node (lf 13490495625) (lf 9298239972726016966702) (lf 13490495625) (lf 13490495625)) (node (lf 16040943791) (lf 891794096455729172) (lf 16040943791) (lf 16040943791))) (node (node (lf 1155205) (lf 3277173) (lf 972878684514353172) (lf 1155205)) (node (lf 133602810945683) (lf 783712100156669976) (lf 1062968273408983122) (lf 133602810945683)) (node (lf 120410953375891) (lf 9298023804341949300790) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 860288695843356722) (lf 16577880279) (lf 16577880279))) (node (node (lf 85771907383428) (lf 819744752848519196) (lf 111055640952868) (lf 85771907383428)) (node (lf 35737953558581) (lf 963883575726948376) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605909) (lf 1080969471739166784) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056383) (lf 134148203995216) (lf 2056383) (lf 2056383))) (node (node (lf 270359) (lf 1008919579315667022) (lf 1062940778772955174) (lf 270359)) (node (lf 1581247) (lf 900805693018800156) (lf 1581247) (lf 1581247)) (node (lf 13208400242012120989734) (lf 9298239994716249522262) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3473695) (lf 7231925392399170682888) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1677860873) (lf 3391829) (lf 8707691942095406694412) (lf 1677860873)) (node (lf 15772016811) (lf 837748701165731856) (lf 108857020432444) (lf 15772016811)) (node (lf 8634058124478159274122) (lf 7379562419573154644020) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974511) (lf 107764957872164) (lf 1974511) (lf 1974511))) (node (node (lf 11745222791) (lf 3441021) (lf 9002893894868871446548) (lf 11745222791)) (node (lf 64325524299827) (lf 927837185984806936) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045589) (lf 864793388674187322) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599027) (lf 118760075100216) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642887) (lf 95668451049518) (lf 14496170020) (lf 14429642887)) (node (lf 4362543129) (lf 1080983764853276696) (lf 4362543129) (lf 4362543129)) (node (lf 1827035) (lf 8265123239698251857992) (lf 1827035) (lf 1827035)) (node (lf 8657838145) (lf 134154915668084) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269911) (lf 131952335061104) (lf 972885283060613162) (lf 1269911)) (node (lf 680003) (lf 1134992876326518812) (lf 680003) (lf 680003)) (node (lf 16107995336) (lf 860268901815189512) (lf 16107995336) (lf 16107995336)) (node (lf 3309867) (lf 9002839845076273135624) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 74772965359624) (lf 1138823)) (node (lf 12953329821) (lf 6715317483540607893520) (lf 118759201833010) (lf 12953329821)) (node (lf 98531217821732469624815622) (lf 819750795330633774) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1639371844329750628) (lf 860268902083624972) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 10403029131) (lf 3375457) (lf 81367887282196) (lf 10403029131)) (node (lf 11745419407) (lf 9298059812248247402512) (lf 1098986069003206724) (lf 11745419407)) (node (lf 1071978770998051014) (lf 9298086853637220974644) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9224480056519836713138) (lf 860285396503117862) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570207763) (lf 837759150552727568) (lf 909818389160312868) (lf 5570207763)) (node (lf 134702591025301) (lf 864791188308672536) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 8043681241621995257920) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672121417788) (lf 945863680263340100) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698127515) (lf 1080963977066709046) (lf 801731997163995174) (lf 14698127515)) (node (lf 94905178124558541550600218) (lf 810733700471226396) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 981897976518230094) (lf 1925349) (lf 1925349)) (node (lf 3260685) (lf 666607517010395144) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 7748299120674179547148) (lf 4630683653)) (node (lf 3691372583) (lf 783705505637187600) (lf 972885284000137272) (lf 3691372583)) (node (lf 40136939708425) (lf 981880382318870574) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211051) (lf 1098955282677751820) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731940491) (lf 3260781) (lf 9002776801278559600660) (lf 9731940491)) (node (lf 32439284424723) (lf 8855401004873196158992) (lf 1098989367538090058) (lf 32439284424723)) (node (lf 12396644407632502259728) (lf 1008905280631341108) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1135041812513980596) (lf 1098969576328912934) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46731190542357) (lf 102265520603160) (lf 1098976173398310948) (lf 46731190542357)) (node (lf 135802102669491) (lf 963875879145439256) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825607806998102042) (lf 1135012667535818816) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 974959) (lf 1062958370959122502) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280084) (lf 1080969474624847936) (lf 91264834306086) (lf 85837127663781805736280084)) (node (lf 35738221977629) (lf 8264979100320919928860) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852564549) (lf 1080987063388209236) (lf 7852564549) (lf 7852564549)) (node (lf 3473689) (lf 7231871349203642138632) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13355786375) (lf 3490127) (lf 747674507984289804) (lf 13355786375)) (node (lf 162731479318564) (lf 8855247882485865283600) (lf 1062968271664152632) (lf 162731479318564)) (node (lf 12175328519692063694914) (lf 7379517383576880857140) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8855513644349823500462) (lf 118757188689940) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140973575) (lf 3375481) (lf 882786895388966932) (lf 1140973575)) (node (lf 6863008549520194945170) (lf 864776894657298456) (lf 134154915053660) (lf 6863008549520194945170)) (node (lf 981902380672499858) (lf 927841586850152502) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577650871) (lf 118760075051058) (lf 16577650871) (lf 16577650871))) (node (node (lf 98966516703364) (lf 89620667334684) (lf 6174507044) (lf 98966516703364)) (node (lf 4362543159) (lf 113257751363608) (lf 4362543159) (lf 4362543159)) (node (lf 53332555767837) (lf 8043708267617806041160) (lf 53332555767837) (lf 53332555767837)) (node (lf 1958079) (lf 115455097012306) (lf 1958079) (lf 1958079))) (node (node (lf 221199) (lf 123156241842260) (lf 118758396624934) (lf 221199)) (node (lf 1581121) (lf 9298059818845317169180) (lf 1581121) (lf 1581121)) (node (lf 1892519) (lf 1080983765390327898) (lf 1892519) (lf 1892519)) (node (lf 3227941) (lf 801715506637062152) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760533807327459983364) (lf 3359063) (lf 76971988451340) (lf 79791760533807327459983364)) (node (lf 1400973) (lf 9297996761853464100880) (lf 6174670908) (lf 1400973)) (node (lf 15906414733) (lf 8043645206227906461748) (lf 15906414733) (lf 15906414733)) (node (lf 2105585) (lf 111063492804644) (lf 2105585) (lf 2105585))) (node (node (lf 1187857) (lf 3383707) (lf 81370035126292) (lf 1187857)) (node (lf 33538930286629) (lf 1008901980485435416) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544308438262509879316) (lf 9298023806540972556346) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16846315739) (lf 107764957872188) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759285257) (lf 1080959579020197934) (lf 118761349333028) (lf 31337759285257)) (node (lf 106115288719541) (lf 131949449314328) (lf 106115288719541) (lf 106115288719541)) (node (lf 12987084341976450695248) (lf 1008916275747618888) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17248952545) (lf 134153237332060) (lf 17248952545) (lf 17248952545))) (node (node (lf 1237135) (lf 783705503086870544) (lf 1062942977796210730) (lf 1237135)) (node (lf 1728707) (lf 8265123215508996046876) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 860278797419986952) (lf 7181262891) (lf 7181262891)) (node (lf 3506479) (lf 74772159889416) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 90117) (lf 3309875) (lf 882780299124572168) (lf 90117)) (node (lf 2214830105) (lf 900799095143333904) (lf 828760191998033970) (lf 2214830105)) (node (lf 11953940559313576148996) (lf 1008892086491807772) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943819) (lf 882780300131205128) (lf 16040943819) (lf 16040943819))) (node (node (lf 900799099506311300) (lf 3359067) (lf 9002893890470824935436) (lf 900799099506311300)) (node (lf 1433647) (lf 8043645186436697161744) (lf 14496268348) (lf 1433647)) (node (lf 129755929673868) (lf 7600959377255090946100) (lf 129755929673868) (lf 129755929673868)) (node (lf 7852679219) (lf 115455096930340) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389073414974177288) (lf 89619861889040) (lf 9002956945263654748180) (lf 10035389073414974177288)) (node (lf 64325255864341) (lf 864790088797028376) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104422856248672326) (lf 1080966172667183162) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9298289549712696230074) (lf 12818546748) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330428900450345598984) (lf 98961684070435) (lf 134154915053604) (lf 10330428900450345598984)) (node (lf 12886417590) (lf 6862972507520915324956) (lf 12886417590) (lf 12886417590)) (node (lf 140752589668568) (lf 963883575726997582) (lf 140752589668568) (lf 140752589668568)) (node (lf 3187075) (lf 630578717038575624) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3375425) (lf 9002956938666584981512) (lf 1335443)) (node (lf 1335331) (lf 702640712344371216) (lf 1098997068280528946) (lf 1335331)) (node (lf 127008023060679) (lf 837765196256067630) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980484331) (lf 860288693293219852) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624369291) (lf 3514795) (lf 81370034765844) (lf 13624369291)) (node (lf 1433745) (lf 8855364976076177129488) (lf 1062968272469459012) (lf 1433745)) (node (lf 53331750412361) (lf 98964100251700) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727597867061) (lf 882796792805621798) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013707411) (lf 981863889644314640) (lf 1098969576328445988) (lf 12013707411)) (node (lf 134152566751380) (lf 100063611633688) (lf 134152566751380) (lf 134152566751380)) (node (lf 15034163414) (lf 7896134310629814681664) (lf 15034163414) (lf 15034163414)) (node (lf 1153060609606975724) (lf 122608700588100) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698373275) (lf 981886984287633466) (lf 8707664934791293583398) (lf 14698373275)) (node (lf 855786745484361882) (lf 810733702887145500) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990887) (lf 1080977168320561230) (lf 1990887) (lf 1990887)) (node (lf 3440913) (lf 765686706262540296) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10000375941) (lf 3260743) (lf 828739301008506892) (lf 10000375941)) (node (lf 127005338427527) (lf 783705508053106704) (lf 972886383511781432) (lf 127005338427527)) (node (lf 13490512069) (lf 8855401021365870575662) (lf 13490512069) (lf 13490512069)) (node (lf 7449927727) (lf 860280997248581652) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731940485) (lf 3441009) (lf 9002812830075578630164) (lf 9731940485)) (node (lf 92487031319405306755432466) (lf 9298140877041540218896) (lf 14496268368) (lf 92487031319405306755432466)) (node (lf 50033618231379) (lf 7084387493895012302902) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 93464864358442) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840616371656237074) (lf 123156241842200) (lf 101160438923300) (lf 83418980840616371656237074)) (node (lf 135801968418983) (lf 1135012667535654936) (lf 135801968418983) (lf 135801968418983)) (node (lf 999919527894007962) (lf 9298122889031309770816) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105591) (lf 122609103241290) (lf 2105591) (lf 2105591))) (node (node (lf 720662262378037388) (lf 981894680869027912) (lf 882796791798988838) (lf 720662262378037388)) (node (lf 11658900734477227950108) (lf 7600923335263932383260) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1876165) (lf 8265123247394833252438) (lf 1876165) (lf 1876165)) (node (lf 3391773) (lf 6789167505832317108232) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7305658333200028598407) (lf 3342673) (lf 7231889365801174908940) (lf 7305658333200028598407)) (node (lf 58827831894059) (lf 7896026197850478526480) (lf 891820483057057852) (lf 58827831894059)) (node (lf 14698537163) (lf 9297978767246163886132) (lf 14698537163) (lf 14698537163)) (node (lf 1657395039200723052) (lf 1098983322371915796) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3154239495) (lf 3506553) (lf 81370034962452) (lf 3154239495)) (node (lf 1482805) (lf 1008892084880637976) (lf 1482805) (lf 1482805)) (node (lf 64327672045651) (lf 8043744286519220420662) (lf 64327672045651) (lf 64327672045651)) (node (lf 1693419988264583224) (lf 105015708975160) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 5838675991) (lf 1134996726765027356) (lf 118760409694244) (lf 5838675991)) (node (lf 66524279136281) (lf 8053751832) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492374438441861148) (lf 981894675970031688) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658067553) (lf 1098993765584724050) (lf 8658067553) (lf 8658067553))) (node (node (lf 778255) (lf 1135024764781297750) (lf 828755793951522858) (lf 778255)) (node (lf 11806492703664705568800) (lf 8855364982673246896156) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175128777) (lf 1135039055815180400) (lf 16175128777) (lf 16175128777)) (node (lf 3424553) (lf 7305739390291907379208) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 90119) (lf 3359031) (lf 8707745983091911983112) (lf 90119)) (node (lf 2214797329) (lf 981863889643962384) (lf 97861904072754) (lf 2214797329)) (node (lf 13490495621) (lf 1134992876326813724) (lf 13490495621) (lf 13490495621)) (node (lf 15772246187) (lf 945830694914506760) (lf 15772246187) (lf 15772246187))) (node (node (lf 1138699) (lf 3490139) (lf 9002956940865608237068) (lf 1138699)) (node (lf 11142112669538808283150) (lf 9298023783451228373008) (lf 8707755023276515573828) (lf 11142112669538808283150)) (node (lf 100949364644900102929465358) (lf 900818889574252596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 6376095780) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956873) (lf 89619861536784) (lf 1098959680724238356) (lf 9731956873)) (node (lf 64324987297813) (lf 963869282075574296) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415315) (lf 981886981401952314) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329366109) (lf 129749620613180) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107144219) (lf 98966986227764) (lf 6789167522324991524902) (lf 6107144219)) (node (lf 67624059232307) (lf 8264925057125391384604) (lf 67624059232307) (lf 67624059232307)) (node (lf 876645) (lf 113257751412814) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 972854494452875272) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 1098953083654471688) (lf 1409359877)) (node (lf 417827) (lf 702640714760290320) (lf 101160438956088) (lf 417827)) (node (lf 8486466157489772093634) (lf 900815588623450158) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16980517101) (lf 76972189941772) (lf 16980517101) (lf 16980517101))) (node (node (lf 15944059559947) (lf 3260771) (lf 7231871355800711905300) (lf 15944059559947)) (node (lf 1974465) (lf 981863889644453904) (lf 118760544010310) (lf 1974465)) (node (lf 53331750412305) (lf 8855401024664405458996) (lf 53331750412305) (lf 53331750412305)) (node (lf 112434676557187077582258228) (lf 91265841102886) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 12013756563) (lf 1134996725959720976) (lf 118758664650788) (lf 12013756563)) (node (lf 65424633258023) (lf 1008908577555300376) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 927847084408291392) (lf 1794139) (lf 1794139)) (node (lf 140754468897004) (lf 1098986074036666436) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 33537319477269) (lf 1135009371618508858) (lf 828753596270444582) (lf 33537319477269)) (node (lf 9224227823600260169882) (lf 819740899725983772) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 1008923970718318676) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 882780298319003656) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3195211) (lf 945832893064970252) (lf 1105927)) (node (lf 1035923583015338118) (lf 7084360451406527102992) (lf 118759604486200) (lf 1035923583015338118)) (node (lf 13490512009) (lf 8855446057362144362542) (lf 13490512009) (lf 13490512009)) (node (lf 16175194319) (lf 81370236289044) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187981) (lf 3539313) (lf 7453313349478921994260) (lf 1187981)) (node (lf 133602945179827) (lf 1080943083460100112) (lf 134148203970640) (lf 133602945179827)) (node (lf 102158438020455122562727954) (lf 864791189650931766) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 122606955757610) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339626131) (lf 138549404860440) (lf 1098979471933243428) (lf 99516339626131)) (node (lf 9076653869361651826838) (lf 109959216431128) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817045) (lf 8855446067257749012544) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056439) (lf 6376095824) (lf 2056439) (lf 2056439))) (node (node (lf 86321998758028) (lf 1135017065582231619) (lf 8707745999584586399782) (lf 86321998758028)) (node (lf 516155) (lf 864776898415689756) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 1008923972329013334) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 972870987127537672) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13745036271621) (lf 3277139) (lf 7231952416195958210572) (lf 13745036271621)) (node (lf 10994736881380117200906) (lf 819734305072136208) (lf 107758314094652) (lf 10994736881380117200906)) (node (lf 14698504331) (lf 8855274923874838855732) (lf 14698504331) (lf 14698504331)) (node (lf 1657395039200706640) (lf 105015306240036) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 13892722831) (lf 3375485) (lf 7748515297854340235284) (lf 13892722831)) (node (lf 64325255864371) (lf 810743593928343576) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135158293) (lf 1135007169977974838) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615707) (lf 909832140437930040) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159251) (lf 864786796906020910) (lf 118760543928356) (lf 12282159251)) (node (lf 3825639449) (lf 1080981565829988376) (lf 3825639449) (lf 3825639449)) (node (lf 778327) (lf 1135017065582329928) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 129756869156972) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319055) (lf 1080987066810892384) (lf 882798990016872490) (lf 1319055)) (node (lf 565315) (lf 1008892084881096732) (lf 565315) (lf 565315)) (node (lf 131956832239816) (lf 14497079391) (lf 131956832239816) (lf 131956832239816)) (node (lf 3162411) (lf 972878683709046792) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 972888579313844232) (lf 1138821)) (node (lf 6509830161) (lf 1134986279256260624) (lf 9002893911361545863218) (lf 6509830161)) (node (lf 98531217821735768226848834) (lf 810743598491795502) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68727060930661) (lf 1062924286098661384) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2885902347) (lf 3277149) (lf 747678904554389524) (lf 2885902347)) (node (lf 11745452199) (lf 8265042144118633463824) (lf 118760409792580) (lf 11745452199)) (node (lf 113813078204559) (lf 8265069185507607035956) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 134153237332004) (lf 16846315731) (lf 16846315731))) (node (node (lf 720655664502898824) (lf 810727102260609040) (lf 828753594659684388) (lf 720655664502898824)) (node (lf 101716973740181) (lf 98964099989528) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 1135009369001230394) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658419804) (lf 909834883244310596) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361555) (lf 864791194952532022) (lf 765703201487142950) (lf 10537361555)) (node (lf 67623924949035) (lf 7084360458003596869660) (lf 67623924949035) (lf 67623924949035)) (node (lf 942187) (lf 963883578008715342) (lf 942187) (lf 942187)) (node (lf 3178765) (lf 666607515668217864) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 666609714691473420) (lf 2483134469)) (node (lf 6778429477) (lf 7084333429808762830864) (lf 1098979471933276216) (lf 6778429477)) (node (lf 8486466157489704943750) (lf 927837188803641390) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941733) (lf 105012756447244) (lf 1941733) (lf 1941733))) (node (node (lf 1206980094371930122) (lf 3178861) (lf 6789167512429386874900) (lf 1206980094371930122)) (node (lf 1466419) (lf 1134986279256752144) (lf 1062968272603676742) (lf 1466419)) (node (lf 62127843385361) (lf 981883682867068980) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104664576181) (lf 122606687322150) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 46730922074131) (lf 95662008287256) (lf 97861903990820) (lf 46730922074131)) (node (lf 93696104730989123407757334) (lf 900825483422728216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104575551798932480008470554) (lf 1008911876090396736) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1007735) (lf 118760544133190) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569869) (lf 963875884313002048) (lf 9002839861568947552294) (lf 51131384569869)) (node (lf 33539064504349) (lf 7084387479601361141788) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852630117) (lf 1080983764853276756) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 1062924286098178056) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 6272640659568023879692) (lf 9597689991)) (node (lf 2617548809) (lf 7896017190651223769104) (lf 945857082992246840) (lf 2617548809)) (node (lf 14564270217) (lf 1135002771931463726) (lf 14564270217) (lf 14564270217)) (node (lf 16040911055) (lf 81370236452884) (lf 16040911055) (lf 16040911055))) (node (node (lf 1286285) (lf 3309941) (lf 828743701471100948) (lf 1286285)) (node (lf 102816619585683) (lf 810733698323546136) (lf 1098997070428012626) (lf 102816619585683)) (node (lf 133605092909203) (lf 900819989085880374) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880247) (lf 105015306321970) (lf 16577880247) (lf 16577880247))) (node (node (lf 98966516703378) (lf 837759151358033948) (lf 5369200676) (lf 98966516703378)) (node (lf 3825655861) (lf 981897974504865816) (lf 3825655861) (lf 3825655861)) (node (lf 51133398294557) (lf 9298239982621621616704) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023663) (lf 118761350226002) (lf 2023663) (lf 2023663))) (node (node (lf 270351) (lf 113260637388878) (lf 1098969576328790054) (lf 270351)) (node (lf 1564859) (lf 8043681221830785957916) (lf 1564859) (lf 1564859)) (node (lf 1958119) (lf 8855446081551400173658) (lf 1958119) (lf 1958119)) (node (lf 3490079) (lf 801715505831755784) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40133852274697) (lf 3424597) (lf 9002839847275296391180) (lf 40133852274697)) (node (lf 12550758539) (lf 7896044212248988041232) (lf 118760812396604) (lf 12550758539)) (node (lf 15906463941) (lf 7600923348458071916596) (lf 15906463941) (lf 15906463941)) (node (lf 17248952557) (lf 107758515421220) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892706439) (lf 3506557) (lf 891794095449096212) (lf 13892706439)) (node (lf 29140480991253) (lf 95663149137944) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 8265006138411358617658) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599019) (lf 122610043519032) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429905047) (lf 95663149309998) (lf 6174670884) (lf 14429905047)) (node (lf 8120705081) (lf 1080987063388209176) (lf 8120705081) (lf 8120705081)) (node (lf 1827031) (lf 981894677983346760) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 134154915053663) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269903) (lf 1135039058432458864) (lf 972888581595545642) (lf 1269903)) (node (lf 1614019) (lf 8043744272225569259548) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 666607518017028104) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 882780298319200264) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3244349) (lf 1062924286098538504) (lf 1204359)) (node (lf 15100813469) (lf 6862891436130552741904) (lf 1062947375842721842) (lf 15100813469)) (node (lf 98531217821735768159698950) (lf 8264961095818015064110) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639378441600868458) (lf 105012755988492) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 11476770955) (lf 3408225) (lf 882786895388770324) (lf 11476770955)) (node (lf 16040452263) (lf 927820693713305616) (lf 972892981386952772) (lf 16040452263)) (node (lf 999912930287337614) (lf 963869282075836468) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2007157) (lf 801731999512805414) (lf 2007157) (lf 2007157))) (node (node (lf 5570256915) (lf 864770297587589136) (lf 91264834125860) (lf 5570256915)) (node (lf 101167217918100) (lf 927841584031383576) (lf 101167217918100) (lf 101167217918100)) (node (lf 9076798002144061472918) (lf 8265042170506912530496) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792886373586534460) (lf 118760410701892) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550627475) (lf 1135007172595253302) (lf 7231925408891845099558) (lf 12550627475)) (node (lf 102816351084699) (lf 7896017197248293535772) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 9298140911126400680014) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 7748299118475156291592) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3342661) (lf 972858892767887372) (lf 4630814725)) (node (lf 3154436103) (lf 7895990169053459496976) (lf 882806688208945208) (lf 3154436103)) (node (lf 44535120453641) (lf 1008901980485746734) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584211047) (lf 105013292859412) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731940491) (lf 3309933) (lf 6789203541226405904404) (lf 9731940491)) (node (lf 63225878470707) (lf 9298122862643030704144) (lf 118760812544074) (lf 63225878470707)) (node (lf 12396716465226540187664) (lf 9298167918430513791028) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 138554908754100) (lf 860288695306485802) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 46730922074117) (lf 105557411520536) (lf 101159096746020) (lf 46730922074117)) (node (lf 101717107859607) (lf 981890277923356696) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855819) (lf 8043744292016778559552) (lf 138003407855819) (lf 138003407855819)) (node (lf 974943) (lf 1098987168514957382) (lf 974943) (lf 974943))) (node (node (lf 85837127663781805736280076) (lf 105561169854499) (lf 118758396362790) (lf 85837127663781805736280076)) (node (lf 68723839311925) (lf 8855274910680699322396) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852564517) (lf 123153356161108) (lf 7852564517) (lf 7852564517)) (node (lf 3490073) (lf 747672310303211528) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3539279) (lf 7453232280287582666764) (lf 11208351879)) (node (lf 162731479318536) (lf 810727105817378832) (lf 1098997068683182136) (lf 162731479318536)) (node (lf 12175256455500754599946) (lf 819754093865517108) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1974385) (lf 81370236551188) (lf 1974385) (lf 1974385))) (node (node (lf 3154255887) (lf 3408249) (lf 891794094777925652) (lf 3154255887)) (node (lf 8929061901273753084066) (lf 900805692213133336) (lf 1099008065946943596) (lf 8929061901273753084066)) (node (lf 1089988771729391762) (lf 963870381587464246) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1112522164304265398) (lf 118759201955890) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1237015) (lf 981874339434151964) (lf 129749620326436) (lf 1237015)) (node (lf 35737953558553) (lf 1135020364117164056) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057693) (lf 8265069196502723313736) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445859000902036996286) (lf 122609640112210) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 516123) (lf 123158389325908) (lf 1062968270456193062) (lf 516123)) (node (lf 11806208975238779568160) (lf 927827290783072284) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911047) (lf 9298239996915272777818) (lf 16040911047) (lf 16040911047)) (node (lf 3260709) (lf 8707664918298619166728) (lf 3260709) (lf 3260709)))) (node (node (node (lf 110510650499207) (lf 3408215) (lf 882782498147827724) (lf 110510650499207)) (node (lf 1941675) (lf 7379562399781945344016) (lf 129749620490300) (lf 1941675)) (node (lf 15839346884) (lf 8265006135112823734324) (lf 15839346884) (lf 15839346884)) (node (lf 1990771) (lf 111057050353700) (lf 1990771) (lf 1990771))) (node (node (lf 44531361898509) (lf 3408255) (lf 1062930883168305172) (lf 44531361898509)) (node (lf 33538930286613) (lf 1080959575597105176) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974726246480931749908) (lf 9298059835337991585850) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16846315707) (lf 107758515421244) (lf 16846315707) (lf 16846315707))) (node (node (lf 84626873552489231146975240) (lf 95668451344430) (lf 115454895603748) (lf 84626873552489231146975240)) (node (lf 105565532897460) (lf 1135039055815114776) (lf 105565532897460) (lf 105565532897460)) (node (lf 12986944728738600452128) (lf 9298167929425630068808) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17248952513) (lf 134148203995228) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564823) (lf 810727101253746704) (lf 1098971775352045610) (lf 1564823)) (node (lf 1613893) (lf 8855419025868775440412) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 801715506838388744) (lf 16040960235) (lf 16040960235)) (node (lf 3522863) (lf 118756383096840) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 155653) (lf 3326259) (lf 7748515291257270468616) (lf 155653)) (node (lf 2214830097) (lf 927820693310210064) (lf 972878686527619122) (lf 2214830097)) (node (lf 97926681115941660810297348) (lf 9298167905236374257692) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943787) (lf 891787499385962504) (lf 16040943787) (lf 16040943787))) (node (node (lf 109960357789828) (lf 3391835) (lf 118756651696140) (lf 109960357789828)) (node (lf 25841409253391) (lf 8265006115321614434320) (lf 129756868476988) (lf 25841409253391)) (node (lf 15839297676) (lf 900818887158333492) (lf 15839297676) (lf 15839297676)) (node (lf 7718199347) (lf 14497079332) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035389081661512728588) (lf 89620667195420) (lf 118757188665364) (lf 10035389081661512728588)) (node (lf 33538661720085) (lf 900818886352863256) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104422856248672278) (lf 1135009369000935482) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072701) (lf 6376095804) (lf 2072701) (lf 2072701))) (node (node (lf 10330428900450345582600) (lf 98966985932852) (lf 134148203970596) (lf 10330428900450345582600)) (node (lf 12886417588) (lf 7600842270470639566876) (lf 12886417588) (lf 12886417588)) (node (lf 123709958062240) (lf 981897974504915022) (lf 123709958062240) (lf 123709958062240)) (node (lf 3195139) (lf 6789032397843495747592) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 118756383358984) (lf 7158066364012550996100)) (node (lf 303139) (lf 8043483056850111528976) (lf 9003074055346641010738) (lf 303139)) (node (lf 118210990497927) (lf 9297996778346138517550) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980484331) (lf 105012756185100) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624500363) (lf 3539297) (lf 1098959680723779604) (lf 13624500363)) (node (lf 1974447) (lf 927820696129224720) (lf 1098997069488488516) (lf 1974447)) (node (lf 62127843434569) (lf 1135006070466052148) (lf 62127843434569) (lf 62127843434569)) (node (lf 66528306045013) (lf 891817740720455718) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14161191059) (lf 1008895936393117712) (lf 828755793682972708) (lf 14161191059)) (node (lf 134152768102548) (lf 1135007169977434136) (lf 134152768102548) (lf 134152768102548)) (node (lf 14564376776) (lf 8043708263219759530048) (lf 14564376776) (lf 14564376776)) (node (lf 140754468946164) (lf 1062957277017636932) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 8043618171440365453450) (lf 1008908582051905594) (lf 9002812839971183280166) (lf 8043618171440365453450)) (node (lf 1126004372998078634) (lf 9297969746852769595420) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892547) (lf 9298239990318203011150) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 801715503818375176) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 76969840771084) (lf 13221601413)) (node (lf 127005875298439) (lf 9297942718657935556624) (lf 8707755016679445807160) (lf 127005875298439)) (node (lf 110514274869385) (lf 9298122879135705120814) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449731119) (lf 860285395295158292) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731940485) (lf 3457393) (lf 828743699323617300) (lf 9731940485)) (node (lf 92487031319406406267060242) (lf 8855446040869469945872) (lf 129756868477008) (lf 92487031319406406267060242)) (node (lf 102158438020456222141603906) (lf 9297996782744185028662) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147507) (lf 118760074985514) (lf 8121147507) (lf 8121147507))) (node (node (lf 83418980840614172431630340) (lf 131948911812632) (lf 118759604289572) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 109956800512024) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021967331868826) (lf 8265123235300205346880) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105583) (lf 1098989372571549770) (lf 2105583) (lf 2105583))) (node (node (lf 720662262378037388) (lf 1008916278633300040) (lf 7748515307749944885286) (lf 720662262378037388)) (node (lf 11658900736126696718364) (lf 864776895999770652) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16443613413) (lf 981902374564741206) (lf 16443613413) (lf 16443613413)) (node (lf 3473693) (lf 765686707470549000) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122313) (lf 3162451) (lf 7231925394598193938444) (lf 1122313)) (node (lf 10994520702000933650442) (lf 8043600150440423374864) (lf 107757508788284) (lf 10994520702000933650442)) (node (lf 15772278987) (lf 7084387492795500675124) (lf 15772278987) (lf 15772278987)) (node (lf 1657386792662171728) (lf 1098959680724262932) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5301985295) (lf 3539321) (lf 1062930883168141332) (lf 5301985295)) (node (lf 33538930286643) (lf 1080949679992307736) (lf 33538930286643) (lf 33538930286643)) (node (lf 51132995624981) (lf 8265123229802647207990) (lf 51132995624981) (lf 51132995624981)) (node (lf 1693423836756623416) (lf 882810542673657912) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 5838659603) (lf 810743601377476654) (lf 107758314094628) (lf 5838659603)) (node (lf 4362543157) (lf 138546787287064) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 1008916274136907848) (lf 1826911) (lf 1826911)) (node (lf 8658067521) (lf 14497079388) (lf 8658067521) (lf 8658067521))) (node (node (lf 86441664369572614215221262) (lf 1008926174237950042) (lf 7231952432688632627242) (lf 86441664369572614215221262)) (node (lf 12953526433) (lf 927827293198991388) (lf 12953526433) (lf 12953526433)) (node (lf 16175112393) (lf 105012488036360) (lf 16175112393) (lf 16175112393)) (node (lf 3457321) (lf 7453313342881852227592) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 155659) (lf 3424567) (lf 9002893888271801679880) (lf 155659)) (node (lf 4362346521) (lf 1008885487810838544) (lf 118759201669170) (lf 4362346521)) (node (lf 1026930679425286276) (lf 6862999539014284247086) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023324234301610) (lf 118756383383560) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885787659) (lf 3539291) (lf 118756651794444) (lf 2885787659)) (node (lf 11142328850567594852390) (lf 7600959357463881646096) (lf 9002902928456405270596) (lf 11142328850567594852390)) (node (lf 100949364644900102929432590) (lf 9298059832039456702516) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 14966030372) (lf 16443662515) (lf 16443662515))) (node (node (lf 88520417976457) (lf 734172510832263184) (lf 9003074038853966594068) (lf 88520417976457)) (node (lf 93089501971846011145191444) (lf 981883680853491736) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441748119) (lf 1008908579166224442) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329366077) (lf 134153237332028) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959644179) (lf 107214464286772) (lf 765703200144965670) (lf 3959644179)) (node (lf 33539064422427) (lf 783712105122873372) (lf 33539064422427) (lf 33539064422427)) (node (lf 942181) (lf 1135020364117213262) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 630578720796672008) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 666609713080860684) (lf 2483101701)) (node (lf 1368227) (lf 9297861653864642740240) (lf 118759604322360) (lf 1368227)) (node (lf 7896134315035445444742) (lf 9298059828740921819182) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1974509) (lf 945860934504169484) (lf 1974509) (lf 1974509))) (node (node (lf 15944059559941) (lf 3309923) (lf 7748380189865518874644) (lf 15944059559941)) (node (lf 1974417) (lf 1008885487811330064) (lf 1062958370958999622) (lf 1974417)) (node (lf 62127843434513) (lf 963869284357554228) (lf 62127843434513) (lf 62127843434513)) (node (lf 112434528969722038816768052) (lf 945860936248999974) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161240211) (lf 89620666875928) (lf 828760191729549348) (lf 14161240211)) (node (lf 65424633258007) (lf 1080966172666970136) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398278219) (lf 9298086860234290741312) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 1098986069003329604) (lf 1056887) (lf 1056887))) (node (node (lf 33537050976269) (lf 927847087293972544) (lf 972878685722312742) (lf 33537050976269)) (node (lf 35738222026805) (lf 8264961085922410414108) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990819) (lf 1080981565829988436) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 74772159692808) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 118756651335692) (lf 2617319431)) (node (lf 1035927981061849222) (lf 7379508356586416799760) (lf 1062950674377605176) (lf 1035927981061849222)) (node (lf 14564270277) (lf 1008901982096457774) (lf 14564270277) (lf 14564270277)) (node (lf 16175194287) (lf 882810540257738772) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537246853) (lf 3178869) (lf 828743700665794580) (lf 10537246853)) (node (lf 102816485367955) (lf 9298239956233342550032) (lf 1099008059235991632) (lf 102816485367955)) (node (lf 102158438020456222074355730) (lf 8265006136212335362102) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986798647) (lf 1062954526829281322) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516339626117) (lf 783715955829489692) (lf 107756703416356) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 1135017065582231576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 1008911877701107776) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056431) (lf 14966030416) (lf 2056431) (lf 2056431))) (node (node (lf 87971467526284) (lf 113260637093966) (lf 9002893904764476096550) (lf 87971467526284)) (node (lf 516151) (lf 9298023790048298139676) (lf 516151) (lf 516151)) (node (lf 7986798663) (lf 9298167937122211463254) (lf 7986798663) (lf 7986798663)) (node (lf 3408159) (lf 6789203534629336137736) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1140924421) (lf 3293523) (lf 972878683977482252) (lf 1140924421)) (node (lf 12550791339) (lf 9297978747454954586128) (lf 1062957271447273532) (lf 12550791339)) (node (lf 15772246155) (lf 837768494790950964) (lf 15772246155) (lf 15772246155)) (node (lf 16175194349) (lf 105015708942372) (lf 16175194349) (lf 16175194349))) (node (node (lf 11745222795) (lf 3391869) (lf 972885281584218132) (lf 11745222795)) (node (lf 33538661834789) (lf 819750793317302296) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327672045637) (lf 7379562422871689527354) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615675) (lf 105015709139000) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642899) (lf 927837191689322542) (lf 118760812396580) (lf 14429642899)) (node (lf 8120639541) (lf 1135024762163740696) (lf 8120639541) (lf 8120639541)) (node (lf 778319) (lf 8265105225299742343240) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 129756868477023) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564833) (lf 123156242038880) (lf 1062942977796046890) (lf 1564833)) (node (lf 581699) (lf 1080949679992766492) (lf 581699) (lf 581699)) (node (lf 15436906696) (lf 14966030399) (lf 15436906696) (lf 15436906696)) (node (lf 3244331) (lf 828737104401334280) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 945830694042075144) (lf 1204357)) (node (lf 6510092321) (lf 6420169578360718196752) (lf 9002902918560800620594) (lf 6510092321)) (node (lf 98530627489893313900199942) (lf 9297969756748374245422) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788193594314408036) (lf 1098983321566609416) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033517067) (lf 3293533) (lf 801722100888141844) (lf 5033517067)) (node (lf 11745452175) (lf 8855337954478412857360) (lf 107758314192964) (lf 11745452175)) (node (lf 131405532717199) (lf 8855364995867386429492) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315699) (lf 134148203995172) (lf 16846315699) (lf 16846315699))) (node (node (lf 1204243) (lf 819744752043212816) (lf 91263491948580) (lf 1204243)) (node (lf 134702591025331) (lf 1135006070465789976) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061571270) (lf 7600959383852160712768) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658419772) (lf 107758515519556) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361547) (lf 981884785264377910) (lf 765703202292449318) (lf 10537361547)) (node (lf 67623924883483) (lf 7379508363183486566428) (lf 67623924883483) (lf 67623924883483)) (node (lf 106994141370981130044981282) (lf 9298122896727891165262) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195149) (lf 7231790284410349322248) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 7231790286609372577804) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 7379481334988652527632) (lf 882806687403638840) (lf 10773348927598900822020)) (node (lf 1646665) (lf 9298086850338686091310) (lf 1646665) (lf 1646665)) (node (lf 2072813) (lf 122604942491660) (lf 2072813) (lf 2072813))) (node (node (lf 1206980094170578948) (lf 3195245) (lf 765693304540315668) (lf 1206980094170578948)) (node (lf 32439284441139) (lf 8043744265628499492880) (lf 118760812445770) (lf 32439284441139)) (node (lf 62128917192721) (lf 9298140896832749518900) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104664461493) (lf 1062954526560845862) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15944596496389) (lf 98959536447512) (lf 118759201587236) (lf 15944596496389)) (node (lf 101717107957927) (lf 927847081589604376) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 1080969471202066496) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007711) (lf 108858027245638) (lf 1007711) (lf 1007711))) (node (node (lf 85835946946058649289785356) (lf 981890282822516800) (lf 882796790993616934) (lf 85835946946058649289785356)) (node (lf 68723570860085) (lf 7379535384781250838556) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315693637) (lf 119854821228628) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 1098953083654012936) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134560903) (lf 3408207) (lf 6567788564747913576460) (lf 10134560903)) (node (lf 3825524745) (lf 8043591143241168617488) (lf 9002956965054864048184) (lf 3825524745)) (node (lf 972888033719779464) (lf 6863008549512073887796) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911023) (lf 945837291984273428) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 3342709) (lf 8707691946493453205524) (lf 1171471)) (node (lf 133603213631667) (lf 819740897712504856) (lf 1098993765584699474) (lf 133603213631667)) (node (lf 133605361344659) (lf 927841584434233398) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781975) (lf 882810542271004722) (lf 16577781975) (lf 16577781975))) (node (node (lf 98966046916740) (lf 864780749122306076) (lf 115454224334884) (lf 98966046916740)) (node (lf 31339772813337) (lf 1008919572671741976) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718605853) (lf 1135012667536113728) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023615) (lf 118761349439570) (lf 2023615) (lf 2023615))) (node (node (lf 778273) (lf 1135020366734786638) (lf 972892979373686822) (lf 778273)) (node (lf 1564855) (lf 8265042150715703230492) (lf 1564855) (lf 1564855)) (node (lf 2023655) (lf 1008926171352268890) (lf 2023655) (lf 2023655)) (node (lf 3522847) (lf 7748434226463977652232) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4899086345) (lf 3490133) (lf 76971183144972) (lf 4899086345)) (node (lf 15772115115) (lf 8043618164838932889616) (lf 111056849027132) (lf 15772115115)) (node (lf 13624713357) (lf 864790090139303988) (lf 13624713357) (lf 13624713357)) (node (lf 1974509) (lf 108864469516324) (lf 1974509) (lf 1974509))) (node (node (lf 13892968591) (lf 3539325) (lf 9002902902068126203924) (lf 13892968591)) (node (lf 64324987412517) (lf 963865983540641816) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262509879364) (lf 8855301948771138011194) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980599003) (lf 1062954527768805432) (lf 16980599003) (lf 16980599003))) (node (node (lf 963870385950048390) (lf 981880387217866798) (lf 129749620490276) (lf 963870385950048390)) (node (lf 66524816023577) (lf 123153356161048) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827023) (lf 9298140907827865796680) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 129749620613212) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564827) (lf 138549404860536) (lf 9002920928561263624234) (lf 1564827)) (node (lf 1630403) (lf 8265105201110486532124) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 105012487553032) (lf 7315742795) (lf 7315742795)) (node (lf 3440943) (lf 891787497708158984) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335431) (lf 3277117) (lf 1098953083654373384) (lf 1335431)) (node (lf 15100813457) (lf 7084252365015470014480) (lf 1098976173398556722) (lf 15100813457)) (node (lf 118211393167559) (lf 8855256906177794457646) (lf 118211393167559) (lf 118211393167559)) (node (lf 1639378441399517284) (lf 76972189581324) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13624254603) (lf 3440993) (lf 81369229459476) (lf 13624254603)) (node (lf 96218744414351) (lf 7896134284241535614992) (lf 945863680062013508) (lf 96218744414351)) (node (lf 1071978770998050958) (lf 981883680853753908) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867123) (lf 860288695038050342) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5570453523) (lf 864780748316999696) (lf 118758396182564) (lf 5570453523)) (node (lf 134152768102578) (lf 100061195714584) (lf 134152768102578) (lf 134152768102578)) (node (lf 9076798001593970114710) (lf 900825486644019264) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245805) (lf 118760409915460) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698111123) (lf 864793393975787578) (lf 7453286337776762372134) (lf 14698111123)) (node (lf 138001260109995) (lf 8043591149838238384156) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 8855446074954330406990) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 972858892499451912) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 9002677717688710758412) (lf 9463472261)) (node (lf 56628540203047) (lf 8043564121643404345360) (lf 8707746009480191049784) (lf 56628540203047)) (node (lf 44535120437257) (lf 1080959575597416494) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584211023) (lf 81370236092436) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537246859) (lf 3342701) (lf 801722101559345172) (lf 10537246859)) (node (lf 92484965266054652776169490) (lf 8265123208911926280208) (lf 1062968272872112202) (lf 92484965266054652776169490)) (node (lf 12396716473473078771728) (lf 1080962874669400116) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 134706416615604) (lf 105014769451050) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46732801155093) (lf 105564055535640) (lf 882806686598234148) (lf 46732801155093)) (node (lf 135802102669479) (lf 1008911876090232856) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 8265105220901695832128) (lf 120410684874907) (lf 120410684874907)) (node (lf 909407) (lf 111057050402890) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736230924) (lf 105564055994432) (lf 91265639612454) (lf 85837127663781805736230924)) (node (lf 68723839311901) (lf 837755300651417628) (lf 68723839311901) (lf 68723839311901)) (node (lf 6778560549) (lf 1135030259721961556) (lf 6778560549) (lf 6778560549)) (node (lf 3522841) (lf 972868788104249352) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355835527) (lf 3178833) (lf 972868788372684812) (lf 13355835527)) (node (lf 162731479302152) (lf 9297969740255699828752) (lf 1062950674377703480) (lf 162731479302152)) (node (lf 12175328513094792527882) (lf 8264961099116549947444) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856946257) (lf 122605479362580) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5301739535) (lf 3424633) (lf 909808493555843092) (lf 5301739535)) (node (lf 8929043885775664726162) (lf 927827290380009496) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1089990970752647314) (lf 1008906378532257846) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1693423836756623476) (lf 105015306584114) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1677910035) (lf 1008895937198424092) (lf 134148203708452) (lf 1677910035)) (node (lf 66524816023607) (lf 119852807913496) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556701) (lf 8855365006862502707272) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105473) (lf 1062964973599031378) (lf 2105473) (lf 2105473))) (node (node (lf 778267) (lf 138549404860500) (lf 1062940778773053478) (lf 778267)) (node (lf 11806492703664705601592) (lf 7896134290838605381660) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911015) (lf 1080987063925211232) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 9002812823478508863496) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110510650499205) (lf 3424599) (lf 7748515293456293724172) (lf 110510650499205)) (node (lf 15906201741) (lf 7600923328666862616592) (lf 134148203872316) (lf 15906201741)) (node (lf 13557596300) (lf 8855301945472603127860) (lf 13557596300) (lf 13557596300)) (node (lf 7986913395) (lf 12818448420) (lf 7986913395) (lf 7986913395))) (node (node (lf 44531361898505) (lf 3441023) (lf 1098959680724140052) (lf 44531361898505)) (node (lf 64325524332597) (lf 95665565057048) (lf 64325524332597) (lf 64325524332597)) (node (lf 12544308438262509764628) (lf 927843783457488954) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16846250203) (lf 6375997500) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330320810210796666888) (lf 1135002774548742190) (lf 1098993765584617508) (lf 10330320810210796666888)) (node (lf 105565532897460) (lf 138546787581976) (lf 105565532897460) (lf 105565532897460)) (node (lf 12987084341976450695200) (lf 1080973869785677896) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248821441) (lf 134155384815708) (lf 17248821441) (lf 17248821441))) (node (node (lf 1564815) (lf 819734300642705424) (lf 118758665060394) (lf 1564815)) (node (lf 46734143692805) (lf 981870488727535644) (lf 46734143692805) (lf 46734143692805)) (node (lf 16846266603) (lf 860288693024784392) (lf 16846266603) (lf 16846266603)) (node (lf 3162419) (lf 74772965195784) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 286725) (lf 3391797) (lf 972885280778911752) (lf 286725)) (node (lf 4362346525) (lf 79170474541072) (lf 9002839868166017318962) (lf 4362346525)) (node (lf 11953940565910645915652) (lf 1080949680529866780) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250187) (lf 74773166686216) (lf 16846250187) (lf 16846250187))) (node (node (lf 109960827576454) (lf 3440987) (lf 76971988615180) (lf 109960827576454)) (node (lf 61026049810471) (lf 8855301925681393827856) (lf 134154915053628) (lf 61026049810471)) (node (lf 1695823) (lf 8265042163909842763828) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 14496292900) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035389081661512728584) (lf 105564055560256) (lf 1062968269248233492) (lf 10035389081661512728584)) (node (lf 64325524299813) (lf 927840484519739416) (lf 64325524299813) (lf 64325524299813)) (node (lf 12618104422856248573974) (lf 8265105217603160948794) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727732084845) (lf 14966030396) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269787) (lf 98961684193332) (lf 1099008059235991588) (lf 1269787)) (node (lf 1531963) (lf 783712102706954268) (lf 1531963) (lf 1531963)) (node (lf 140752589668512) (lf 1008919572671791182) (lf 140752589668512) (lf 140752589668512)) (node (lf 3219847) (lf 630578718649188360) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3440961) (lf 1062968268442927112) (lf 1089541)) (node (lf 319523) (lf 8264843985735028801552) (lf 882806686598266936) (lf 319523)) (node (lf 127008023109831) (lf 864786791604420654) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941739) (lf 882810539720867852) (lf 1941739) (lf 1941739))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 6789149498030877360148) (lf 7453250302387237781643)) (node (lf 16174817455) (lf 9298086833846011674640) (lf 1098986069003305028) (lf 16174817455)) (node (lf 44535523123217) (lf 8043744285419708792884) (lf 44535523123217) (lf 44535523123217)) (node (lf 66528305913909) (lf 909832139229970470) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013723795) (lf 1080953530431176720) (lf 93462515236900) (lf 12013723795)) (node (lf 1499191) (lf 864793387331960856) (lf 1499191) (lf 1499191)) (node (lf 123159866687688) (lf 8265069192104676802624) (lf 123159866687688) (lf 123159866687688)) (node (lf 140754468946156) (lf 1062957271447494724) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 1286173) (lf 1080966176089964602) (lf 828753594928267302) (lf 1286173)) (node (lf 1126004372998078618) (lf 6863008536317934354460) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892515) (lf 1135020364117508174) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 828737101985251336) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221666949) (lf 3457353) (lf 882782497342259212) (lf 13221666949)) (node (lf 819750800901554310) (lf 6715425569931664982032) (lf 9002902921859335503928) (lf 819750800901554310)) (node (lf 14564270279) (lf 8265123225404600696878) (lf 14564270279) (lf 14564270279)) (node (lf 16175194347) (lf 860288693830090772) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537279629) (lf 3482023) (lf 7231952420594004721684) (lf 10537279629)) (node (lf 102816619602099) (lf 1008885489422041104) (lf 134154915053648) (lf 102816619602099)) (node (lf 102157552558725185994768402) (lf 7379562420672666271798) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147495) (lf 118758665084970) (lf 8121147495) (lf 8121147495))) (node (node (lf 83418980840616371454885892) (lf 131952334995480) (lf 101161244229668) (lf 83418980840616371454885892)) (node (lf 9076653869361651925158) (lf 1008916274136809496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967331803290) (lf 8855419045659984740416) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105567) (lf 115455096930384) (lf 2105567) (lf 2105567))) (node (node (lf 87971467575444) (lf 1135017065582231587) (lf 972885282792177702) (lf 87971467575444)) (node (lf 1564735) (lf 8265006121918684200988) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 9298140915524447191126) (lf 15906676933) (lf 15906676933)) (node (lf 3490077) (lf 7231889363602151653384) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13745036271623) (lf 3195219) (lf 9002812825677532119052) (lf 13745036271623)) (node (lf 10994736881380318601250) (lf 8264961079325340647440) (lf 945863679390810172) (lf 10994736881380318601250)) (node (lf 13893197963) (lf 837768492375031860) (lf 13893197963) (lf 13893197963)) (node (lf 13577380161132323242064) (lf 105014500835364) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9731956875) (lf 3187075) (lf 1098959680723976212) (lf 9731956875)) (node (lf 31339638579237) (lf 85769960259608) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158341) (lf 1008906380142968886) (lf 64327135158341) (lf 64327135158341)) (node (lf 1693423836756607032) (lf 882806688410271800) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 5838659591) (lf 819750800632234030) (lf 1062957271447273508) (lf 5838659591)) (node (lf 35737953542169) (lf 981902372551442456) (lf 35737953542169) (lf 35737953542169)) (node (lf 794719) (lf 1080973869248577608) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 14496292956) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 1008926176385433690) (lf 828755795293700138) (lf 1319067)) (node (lf 17248559289) (lf 963856087936303132) (lf 17248559289) (lf 17248559289)) (node (lf 131956832239816) (lf 105012756471820) (lf 131956832239816) (lf 131956832239816)) (node (lf 3506473) (lf 828737103596027912) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 972886380290555912) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 1080943082922508304) (lf 1098976173398392882) (lf 6509830169)) (node (lf 1630279) (lf 810743596075876398) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 74773166784520) (lf 1941613) (lf 1941613))) (node (node (lf 5033271307) (lf 3178845) (lf 1062968268711362572) (lf 5033271307)) (node (lf 11142328850567594852366) (lf 900799095949033488) (lf 972888583340376132) (lf 11142328850567594852366)) (node (lf 100949364644899552838074382) (lf 927840484922605620) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880275) (lf 129755190755364) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940489) (lf 783715955024183312) (lf 765703198936973348) (lf 9731940489)) (node (lf 93091568007182266614972436) (lf 1008905279020367896) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 135804250415303) (lf 9298167921729048674362) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329235005) (lf 134148203995196) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107389979) (lf 1135006073083625524) (lf 7231889380094826070054) (lf 6107389979)) (node (lf 67624059232299) (lf 6715425576528734748700) (lf 67624059232299) (lf 67624059232299)) (node (lf 827459) (lf 8043744299713359953998) (lf 827459) (lf 827459)) (node (lf 3318163) (lf 666607514057605128) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 6124985642184786214924) (lf 4630585349)) (node (lf 1400995) (lf 6641611572038928285712) (lf 101161244262456) (lf 1400995)) (node (lf 8486430125394151096454) (lf 927837186387722286) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980484325) (lf 118760074739724) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887580933094851559428) (lf 3342691) (lf 972868788909555732) (lf 9887580933094851559428)) (node (lf 16174817425) (lf 1080943082922999824) (lf 1098987168514834502) (lf 16174817425)) (node (lf 62128917192777) (lf 9298122882434240004148) (lf 62128917192777) (lf 62128917192777)) (node (lf 112434676543674628493180980) (lf 118760074952742) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14161436819) (lf 95660598911000) (lf 97860561813540) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 102262634922008) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 67626072694811) (lf 963875879145603136) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056879) (lf 108858027147334) (lf 1056879) (lf 1056879))) (node (node (lf 51129237020685) (lf 105564055699520) (lf 828753597075750950) (lf 51129237020685)) (node (lf 35738222026781) (lf 8855256896282189807644) (lf 35738222026781) (lf 35738222026781)) (node (lf 8929278100447367282850) (lf 1135024762163740756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293461) (lf 945830694041714696) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764803079) (lf 3293515) (lf 1062926485121433612) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 7600869285471334072336) (lf 1098979471933440056) (lf 8486322024707295297670)) (node (lf 119310502109321) (lf 1080959576134516782) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943823) (lf 882786897200971796) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537246853) (lf 3228021) (lf 7748461254658811691028) (lf 10537246853)) (node (lf 133603213615283) (lf 1134986279257047056) (lf 118761349414994) (lf 133603213615283)) (node (lf 133605361377491) (lf 864791192066850870) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 1098983323848310826) (lf 7986667575) (lf 7986667575))) (node (node (lf 810733704834072708) (lf 810737553593761820) (lf 108856349261860) (lf 810733704834072708)) (node (lf 1515577) (lf 113255335444504) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 9298167925027583557696) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056415) (lf 129749620613200) (lf 2056415) (lf 2056415))) (node (node (lf 270363) (lf 1008919577168183374) (lf 118758396526630) (lf 270363)) (node (lf 516143) (lf 7600959364060951412764) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 1080981566367072342) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 801715504489578504) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1677795333) (lf 3375445) (lf 828739303424589836) (lf 1677795333)) (node (lf 11745452171) (lf 7084387473004291375120) (lf 1098986069003108412) (lf 11745452171)) (node (lf 129207314800843) (lf 9297996781644673400884) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194349) (lf 12818284580) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892706443) (lf 3416479) (lf 882786896999645204) (lf 13892706443)) (node (lf 33538661834773) (lf 900815587817930776) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995510293) (lf 7600923351756606799930) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255135803) (lf 945860937456959544) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 95663149137955) (lf 115454224498724) (lf 12282159239)) (node (lf 66524279119897) (lf 1008926169741606936) (lf 66524279119897) (lf 66524279119897)) (node (lf 1843423) (lf 9298122893429356281928) (lf 1843423) (lf 1843423)) (node (lf 8657969217) (lf 134154915053631) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826977) (lf 1135030262339436640) (lf 882798990822244394) (lf 1826977)) (node (lf 614467) (lf 85769960718364) (lf 614467) (lf 614467)) (node (lf 16108011720) (lf 12818571356) (lf 16108011720) (lf 16108011720)) (node (lf 3260715) (lf 8707691939896383438856) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 118756383260680) (lf 1335429)) (node (lf 10805813393) (lf 6641530507245635469328) (lf 9002920932959310135346) (lf 10805813393)) (node (lf 98531217785703672605851654) (lf 6863008546213539004462) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788193594314408036) (lf 1098953083654496264) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9597722763) (lf 3318163) (lf 828743699055018004) (lf 9597722763)) (node (lf 16040452267) (lf 900799098364952592) (lf 1062957271447371844) (lf 16040452267)) (node (lf 131405532684431) (lf 927840487338524724) (lf 131405532684431) (lf 131405532684431)) (node (lf 16309182643) (lf 860280998456541222) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422724115) (lf 819734301515366416) (lf 882796790993436708) (lf 3422724115)) (node (lf 134702322573461) (lf 837769590141796376) (lf 134702322573461) (lf 134702322573461)) (node (lf 8191327264458147414166) (lf 900825484228100160) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658288700) (lf 945863686705791044) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550643867) (lf 1008906383028650038) (lf 8707628905994274553894) (lf 12550643867)) (node (lf 94905178124558541550665754) (lf 7600869292068403839004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 8265123242996786741326) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 7305577260705321746440) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3260741) (lf 666609716033650700) (lf 2483200005)) (node (lf 1368103) (lf 7600842263873569800208) (lf 7748515317645549535288) (lf 1368103)) (node (lf 44535120453701) (lf 963865983540953134) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 1098983321835044876) (lf 1957999) (lf 1957999))) (node (node (lf 1206980094371930116) (lf 3244397) (lf 972870987932844052) (lf 1206980094371930116)) (node (lf 32439150206995) (lf 8265105194513416765456) (lf 1062960569982255178) (lf 32439150206995)) (node (lf 12396716473473078771784) (lf 8855446060660679245876) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 138554908754148) (lf 1098983323579875366) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 29139004497941) (lf 98960543219736) (lf 97862709297188) (lf 29139004497941)) (node (lf 101717107957911) (lf 105558753935384) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 105561170018368) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007679) (lf 122608834805830) (lf 1007679) (lf 1007679))) (node (node (lf 85837127537679366701088780) (lf 1008911880586788928) (lf 909818389160493094) (lf 85837127537679366701088780)) (node (lf 68723570860061) (lf 837755298235498524) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693605) (lf 1135026961187029076) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 747672308961034248) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208302727) (lf 3457359) (lf 6789149493632830849036) (lf 11208302727)) (node (lf 3825508361) (lf 8264952072126085890064) (lf 118759604584504) (lf 3825508361)) (node (lf 1663051) (lf 7084369478396991160372) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 118760074805268) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973579) (lf 3252619) (lf 9002839851673342902292) (lf 1140973579)) (node (lf 133603213598867) (lf 837755296490422296) (lf 129756868477020) (lf 133603213598867)) (node (lf 1089990970954113218) (lf 8265069186607118663734) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781943) (lf 882803389875388466) (lf 16577781943) (lf 16577781943))) (node (node (lf 810733704834072708) (lf 927831143905607708) (lf 14496006180) (lf 810733704834072708)) (node (lf 66524279136309) (lf 1080977167783411736) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057749) (lf 927851480038883400) (lf 68725987057749) (lf 68725987057749)) (node (lf 1958111) (lf 115461539463250) (lf 1958111) (lf 1958111))) (node (node (lf 221207) (lf 119857706909780) (lf 9002956955159259398182) (lf 221207)) (node (lf 1564847) (lf 900805695434719260) (lf 1564847) (lf 1564847)) (node (lf 1892551) (lf 9298167939321234718810) (lf 1892551) (lf 1892551)) (node (lf 3178789) (lf 972875385174114312) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4899151881) (lf 3539285) (lf 118756651532300) (lf 4899151881)) (node (lf 8633913991695749628042) (lf 8264979093723850162192) (lf 14496170044) (lf 8633913991695749628042)) (node (lf 15906463885) (lf 7896071253637961613364) (lf 15906463885) (lf 15906463885)) (node (lf 17248952557) (lf 108858027065380) (lf 17248952557) (lf 17248952557))) (node (node (lf 7600842263877932630150) (lf 3359103) (lf 118757188567060) (lf 7600842263877932630150)) (node (lf 64324987412501) (lf 981880382318559256) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544200348022960848916) (lf 864793391090106426) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16980598971) (lf 1098983324787834936) (lf 16980598971) (lf 16980598971))) (node (node (lf 13745439023113) (lf 1008901984982138926) (lf 134148203872292) (lf 13745439023113)) (node (lf 8120639513) (lf 1135030259721961496) (lf 8120639513) (lf 8120639513)) (node (lf 1843297) (lf 8855446071655795523656) (lf 1843297) (lf 1843297)) (node (lf 17249050817) (lf 129757338239068) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826971) (lf 702640708586242064) (lf 118758664962090) (lf 1826971)) (node (lf 1663171) (lf 8855401011470265925660) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 74773166325768) (lf 7315742763) (lf 7315742763)) (node (lf 3457327) (lf 909801896486076424) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204363) (lf 3326269) (lf 972892977360420872) (lf 1204363)) (node (lf 15101075617) (lf 7379400270195359711248) (lf 945853784457363506) (lf 15101075617)) (node (lf 127007486189767) (lf 7084387489496965791790) (lf 127007486189767) (lf 127007486189767)) (node (lf 1639378441600868452) (lf 860278797688422412) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 11476787339) (lf 3473761) (lf 945837291111481364) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 8043708236831480463376) (lf 9002956971651933814852) (lf 8781505959233624260750)) (node (lf 1071978770998018190) (lf 1008905279020630068) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528306159701) (lf 105014501015590) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10134659219) (lf 864770297789153296) (lf 91265639432228) (lf 10134659219)) (node (lf 1098979476296319124) (lf 1008906378532012056) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709622509769) (lf 9298059838636526469184) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304224719085) (lf 107764958068804) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550627467) (lf 927843788759089210) (lf 801731998506172454) (lf 12550627467)) (node (lf 138001260109979) (lf 8264952078723155656732) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876131) (lf 1008919574282502222) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 666607517815701512) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 747674506507878412) (lf 10000343173)) (node (lf 100617059360903) (lf 8264925050528321617936) (lf 9002893914660080746552) (lf 100617059360903)) (node (lf 1477224663142154248) (lf 95665565368366) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 7584210991) (lf 860278798225293332) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537246859) (lf 3285391) (lf 7231925398996240449556) (lf 10537246859)) (node (lf 92487031319406406334308386) (lf 8855419019271705673744) (lf 1098997069891141706) (lf 92487031319406406334308386)) (node (lf 12396716473473078722576) (lf 9298239976024551850036) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1135041812513980596) (lf 882810541734133802) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46732801187861) (lf 105557613084696) (lf 891813885987192868) (lf 46732801187861)) (node (lf 135802102669463) (lf 1080969471201902616) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407855771) (lf 8855401031261475225664) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138689183988937637950) (lf 118760813355082) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86322065875085) (lf 105561169879104) (lf 1062940778772791334) (lf 86322065875085)) (node (lf 68723570810909) (lf 9297996768450533867548) (lf 68723570810909) (lf 68723570810909)) (node (lf 1941733) (lf 131949449314388) (lf 1941733) (lf 1941733)) (node (lf 3244315) (lf 8707610875103090622472) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11208417415) (lf 3211601) (lf 747674510131773452) (lf 11208417415)) (node (lf 1400875) (lf 7084369458605781860368) (lf 1098979471933538360) (lf 1400875)) (node (lf 12175328519691862294538) (lf 8855256909476329340980) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 70926084186193) (lf 1062954525352886292) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 3154239499) (lf 3449251) (lf 81369229656084) (lf 3154239499)) (node (lf 8929061900174174208146) (lf 85767544340504) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8929206034056095482002) (lf 1080963973643927606) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515448) (lf 122607492628530) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1677910023) (lf 1080953531236483100) (lf 107757508788260) (lf 1677910023)) (node (lf 3825655833) (lf 123151745450008) (lf 3825655833) (lf 3825655833)) (node (lf 12839492374438441861204) (lf 927851482454802504) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658067577) (lf 1062964968028889170) (lf 8658067577) (lf 8658067577))) (node (node (lf 188431) (lf 1008923975214694486) (lf 801734197529428010) (lf 188431)) (node (lf 96718788228421268288241696) (lf 8043708243428550230044) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 9298240000213807661152) (lf 16577781927) (lf 16577781927)) (node (lf 3326245) (lf 828737102253850632) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79174032212100) (lf 3490135) (lf 972885281047347212) (lf 79174032212100)) (node (lf 1941645) (lf 864770298930003984) (lf 118761349333052) (lf 1941645)) (node (lf 129755929673868) (lf 864790092555223092) (lf 129755929673868) (lf 129755929673868)) (node (lf 8255348851) (lf 6375997476) (lf 8255348851) (lf 8255348851))) (node (node (lf 44531361882121) (lf 3473791) (lf 972892978165727252) (lf 44531361882121)) (node (lf 31339638464533) (lf 1135002771930857496) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 8265069188806141919290) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 115461539381308) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428900450345598996) (lf 837768497676632116) (lf 14496268324) (lf 10330428900450345598996)) (node (lf 105565532897460) (lf 6641611578635998052380) (lf 105565532897460) (lf 105565532897460)) (node (lf 106390194929471084095471648) (lf 9298239987019668127816) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1157563658807279808) (lf 1099008064269221996) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 8191210140627507527822) (lf 837748699420622864) (lf 1062968270724628522) (lf 8191210140627507527822)) (node (lf 11953940565910847266882) (lf 9298140883638609985564) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15906726091) (lf 74771019038728) (lf 15906726091) (lf 15906726091)) (node (lf 3227955) (lf 1062924286098374664) (lf 3227955) (lf 3227955)))))))
set_option maxRecDepth 524288 in
private def p36626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15aca0c84c31106221447c88ef113221ec2be81d10a0950762df85eca8371da42ac940f041222940dc87c9905e1f229fec21527f950660c786ef098614d2a0bc6f7074916062b38580881b010420654158bb217b2323c6490c8e16baa09c1930049504644e88dd91be2372a07c567041215642be540b86ee0d841b98b189f1b031c0e54f81a8163e340d881b31f013e367cf81ad1f1950362ec85e8a8173e4c7c381af1ff94fd602b92d5807e01fa953d10b254e13a496a44db8d2e136a667cccf27e950263b994078c561c8aa02c5730daa108c28d51d7a162475c27491cc89b704bc26d540396c601c455854018aa615646ea53ff875e2cba9fec5670ee215f49b783e0a7f7062c2618532a7f30fdc30585aea7ef2dd40388ac6874f0f4c1d34ccf86e20d7c66753f596460d645a053f3824a13729f8c03f02a24fbe00d807ea7db15c42b984d6a7d7177c2ee875a858308ac16053e989d2401a9f3c3f9024a136a9f2c6f7074d4f8e9f1909f09c2428a9f1c4ef09d245ea9b1c77326c50fa63bb83e8a7c30fe426d4085807e02129efc22d0bb209229eec0db079a18fc3b684b526e64c3633487f3a61a1fca9edc0db05210ea61e983a8a7b30f4c37b83a8a7af065c0e453d58ebe1a8c38b53d3a5ce4f3a9e8c6550ca216ba200c3eb08014f3e114808d04d516263bc8588a79b17dc114808d275209ac973c7eb0f25318697393cd279e315c1ba8c60a79f0d6c1b18c7ea79b4b9c5898b0106ba2c0a9e5c7610e2d4c0e1f785f926064f129e4c03527854f1e1e986890d1a0e929e2c229012a09aa9e1c5b5080d20e644b8838a657046401b830b09d64ccc99581448f5f225c3d753c18cf219c43ad47b190421ec29dfc21b0e9e1d042c353bda04240ac2739008a77716842d18702a5db178497642438ea21d34121829ea7730f443be821f07d14ede3be8586a76b1ddc39353b38c7e0f3c06d828ea7631d941ef53af8ace1db425a857ea75b0fac2da8402a75716cc016934ca75302349ac53a78b661c3430e53a58b6e17dc114808d26a209a49d1c7eb0fad4e7e3be939ea743025413447fd91ce1ff29cfc56f043e16229cec0eb02254e6e9cd825704aa445a9cdd1a904a644f29ccd3990b7616dc9545399a2ce16cc8b45397a72e4a5c2dc92cca72f16cc2da929889bf04bc26f4331879a0cc29b5c3c926d54e560178402a3bf08a411591dea7270cd4976539190464e3e47c87f2a71b07b40fe8112a717159c2bf81b72713226c9c3c8ef0f854e163659368a70719a49868852a7031bcc37885ae849708b412552ed845a4bb29bfc25322e94df61e883e8a6f717042f453798dea1c9a9bbc18b0a6d4dd631f8668a6e718fc11c8290893b15d407a849ca6e3159c10a936b0afe4dbe41588a1914622829b6c3cd06b24dae10a83e2a6d30f3411c863f0522077c19953678dde063c1cb536587a61bfc9b1c6470eb54d862b883d30e021d6a9adc697025e0b720e6c6870d79072e0e581e703994d562ca93550c3910662e7805108311e3e05085a70b4a168413b819b004908d62d885c3228a48e4112803b0f1e4d8411a478f8fba1e3c41c85c324720fac8a2803b0b82496c2d8935b080d4d862e0933da28a4cf492d535f8dee1d6a9aec8b70fb14d6e2769256a6b300a407f80b0a6af16549aac8b311ce229a9a9c70b09e21aba9a8c225006608d29a7c5f50c314d36112934b860e08d29a4c5f70c314d1e386861aa68b100c30e9343906a22de46b88b6a6830c1c99fc70d0d5d1e2e3c588d10d5d4cf6183922ca6771b640b98348a673089411a48499092239c41853378b7200e42798406a66b13ac08c8146a66716ec1858234a6631b640b98518a65f08240f2857d0f9623e444c532d828e4cae3ed87ad917e1eb2994c84911ce1e4a993c1630d924c960c193238dca4c863dd88a311c54c7e2298086a63b0f340b086cb06660566372880b11f223620a9c6f50a8902260ac801502a5021e0448011010d4c6e2b785888c3f176419d805f0499186e30f858b0c354c6698a814ea62f17d430e531387e611342064007800e001498953158242047c0ff449d8cae1272395c5750cae1282394c7290e821caa972c231062e4b92989c68305814c462ba849c908b225c422530f8cb617aa986c8f9118120f647388488f071e0c41e530b8246055241fc007000a0bc441f47eb91ce1faa984c78710954c162fb930490d71e2c435483f87121a0c16148018f1620023c3c787107d4c1e1f9840ca60b22cc30e530388ba4c0642787f0a5ff187497ec84911ce22ca97dc12302ad213e3c7884e8fff1ffc3f6c8d70fd94be608492f7913e1e9646387a4a5eb05b40b88024a5e705bc0b58024a5e31bd40cc8544a5df036c08352ed80c20932975c57108c612721f0c3c907c14ba604f829504ed1b06189812305b91aee360859b0d754b9e97392e906de0d5c58c52e9a5ce333c1aa8b40a5cf0da41a8836716454b96091868d05b94b8e0f481f10391480e0f581f3039144b627684e124a90bae896920305d64574173920ea25b44b417e82e505f244e2970c7490e82065c1d342eb85d60c048975203a40644b697082f1060e44b2970d14b05da481a901d13b24060bd491952df8086055a816d2df25c200a4016902ca5c34b7c7c780331f014b7e0158031006e3e0a96ec21507bd) (ReplayFast.packedGroup 6 0x522e9ae861ca70b4e14a39548988c61272a43c065081e1152a42c4632907068c3808546a903107424d547f827206e2335c17d0f7a2232332c66b0e5e1992a3ec20728f71dbc1f0547980e22c4a0e6c1cd0eb551de3d3882aa8eb1dc41f054738ee20f849b7857ea8e30374245546f8f4a041aa36d45d0cd151ae2e085eca8d3231433454678ab2328aa32c63501961212a31c82d1195518610e85868f6b4e1c3da545f86e20f6aa2ed44f0b01516e10d8586a8b31eec4155457855a296aa2ac18b0dd6514e2618534a8a318f4334544f91422322a26c8530f3d512e1548086a893157465154478c8a0a42a22c5d70bd9510e08393a10cd150b64358836a83f1bac29a5419917e226aa05d3af27f74bdc08353db833232ca9e1c05300aa07fa9dbc5bf0bd14be625a92f9275d4ec60f288aca7431ea446553958c96127a9c5c5bf28194e162ab8ca2a6ef107428d53718dd6231a9b6c0dd020d4d8e3b193538ab651029a6c12f0d2e0b7a0abc0110036055a9a2c7170b661c62997c567265d4d061f59344a6671b24a0f532b84124e2a98ec36127094c0e2b493fa8afb1da42be52ef8b664d4a96ec5bb2681333e1e4937092030d8c98e48ff87a650b247ec569283123ee379936291f3025498148f7879e4f6a477d40b199d23b62b793b691d30f249d848e7844a4caa46fc3eb2785235e1f5939491a317e49d048c78ad24dda451c0372665225e2dd934c857b1dc49b6422b84560af21f1c3c907c50a3e1e7828e84cf08a4133426b845209aa134c22904d111861f7846091170844977457f8ace15fa209c3ed08250cce1e6833285230f3c148428b879e0a2a22ec3ef08b90cbe1e6832e851b0f3c146426584520992162c22b05890b0e11582c2857f08ac15f482f87924b721efc3c907bd0f761e483dc87b70f241ed440387d6100a1ffc3eb07fd101e1f5840689930fc4264441587da105220bc3ed082d106e1f6841a898b0fc426244cd87e21332263c3f1098d14ce2b485328a6f15a429b448b8ada122a298c5690a611f2e41787ca905b20bc4164819905e2062408c82f10211fee41787fa8fd320bc3f447bd905e1ef23d4c82f0f51079645181e490eb228c43a47c791461f1a42cc8a310b12086451888a8f4f228c3d347bb91461eea40fc821103d1f7e41087de8f3b20843ce479190421e42402c8211009003e44b800e912b225c44a479b912e1e6a436c89710d9231646388c490af231c42b4847918e211a3fbc8c70fed1f9646387e490e7237c439480991be202243ec8df10f922fe47788ec910b23bc442487191de21c240ac8ef1029201e4778806915323e4454478d91f21e32441c8f9110521e647c887890a723e4429481391f2204a405c8f9101522c645f88d0912722fc449481d917e20720c8c8d70321224646b889090c3235c430484d91ae213240dc8d710351e5e46b879690bf23a442f47d591ce1f523c0c8e70f01219647388648e7f23fc39f48af91f61cfa456c9010e7d22ae47e873e915323dc39f45d1916217422cac8ab0b29229e45485948fab229c2ca47d3915e16523e8c8ad0b2907963e981e48f9f1f440f247cb8faa07923dfc7cf03c91e363e581e483231efc0c8400f8f1a003a3c4c789001d1e163c2800e8f031e0400747c38412159c2bf889b11de1f0c0c481b911da1bb438b889911f2204c17b8396a69708942d9934a872f0f2c1cb439987960e6229cc5690a7114d62b485348a0715ac28145058ad61412283c56b0a0d123e2b6848e891b15b4246445b87de116a22fc3ef08bd11661f7845889970fc426554418ace15f22bcc5670af115ee2b3857aa8530854a14541787a6505a206c3f30819054e2b881528b1315bc2c443e987a20fa29fcc22f27f14f961e993e4a7e70fe49f953938bc24e4a9d7c213275d50fe3b8936aa78b17e49e2424381e2090a26fc69709bd4cde1f59336a87b16dc9a8536787964d9a20cc3ed083150ee2e19312853f0f5c14f44a18aea12822a0c5710a8111c61fb84708d8308c4360449b8aea126a24cc5750931127e2ba849e868f0f541a3434b87aa0d2a1a6c3d50699135e1fc84d687570f4c1d543a587a60e921d1c3d307450936116824c849308b4124424f845a093a974c22f25d10b6611882d885bb08c416e44d987f21362123c22d048d10c61fa84308a3b15cc28e451b8ae6146a28cc5730a310d161ea834486930f541a442e184620b8216dc23105b50b7e11882de84ef08bc13b443387ea10ca217c3f5085d10ae1fa842a885b0fd421644dd87f2137228ac5730a29145e2b98516a873192c97545498ae215222a2c5710a89150e2b885428a8f15c42a345858ade16122c1c56f0b05161e2b78586a8570fd4a1553ed87f24fb2998c57326614d6e118935aa6770f5499d461f845a187a0a7c03f27de053aa1bc139194550d60bf9433913a1ede46f87b68f9b1f340f246b98b8217a42d186b88fc7237c3f154318aa2328a43fc8a310fd203646f880ca85f1c04659542d84da0e8a8ebc197038542b685691d6a85701842f0843281db03c40768024880b0fac20254298ace1dc42be5425875e5092a13d42709d6139c8765427a1fe13cc94d44db87f2136a857d1c709e642ba856d427215a13cc8e2542789d6139c85554258ab24ff2a11c207075e50860c481b8a53b13ac94e541f8ed2)) (q (ReplayFast.packedGroup 6 0x32e4a3080c90ade1d240e59203262a044c01f8154a50306f4445898d096a12cc2568cb91916325c10d952b277e161c2c28cc10eba1df428f8c7f195a328c10883e110562084a6b8cb30dd6130c2a892810a6a23f426f8187074e31b2a1bd4c507c51bfe37f827507514f0e01f93c3004950be94390e109e649a29c2c03f26d74f0c03f4ba3a83251020ded385037a2e8c65c821d0b0e1dd4a4a8cc0a1c73ff48de825322b12e8e5d19467270a31fc3b890e2a4eb1edc41383e2a1c72e8c9c28c7f040e5104452882d2a4a4daa0ded385037a296c63f90e3197a1dcc3149478a1c72e8c445898d096a12cc2568cb91916325c3ba85870b06079c28f8b13194602246568139182632cc2a984c321c644041d784df27ca31b2609c6f5291d06f66608a5b2a7a32e45d1938518fe081ca52882b0f8e0ef46098cbd0ef2160c589944924ea02a4a1b81bca4eb296c445907901fe3ff43168087089e1212609cba3270a31fc10394a510561f1c410888b095a325c60980a928920ef410394b3037653d40c594dd285e31b2609cba32892222c2568c9717464e1463f8207294a208c9c7882b10421d941de94b3093a49d42408c130c1e4ecca7086ed11f154f65d1938518fe081ca52882b1142156ca1455378842126aa98cfff2a5346fc129915aaa33082409c9519281d4e16154938514b50736445898d131612c42558c8b192e15d432586290bc617949c081cd0e454e169c282ab19794e1644584b52a61222e4459529042e26344c580c72a6e4e147c681c9007e064c0ca863528ca009439485c900f64c1a9c2d385198154ee01f9431a62a05529c2d3851972222c1548c7f2a52031ca18538591160aa463f9529018e085c9ed9384aa6f222ca949533818e085c9018112aa53222c1548ca318fe2e8c589838501120dc409c90ccaa1b16642d486bca9d321f444e54e7a5e60e02a3cc7270e521bc49e3c5c10d7923b609c81b691174f1c0698a5b278e23b444553858ee254f2476d52b197218d439484850902172422b8ca30d7a1bc4346868b0e4e1d1c3b992e125e232f46368cb30dde063c2a58537275e221444d488b94b623b463f821119821d949c28cbd054a304ca3c888b0f4a20a4a9283e2a977086ca73538591da31fc9e3865b270a32e4a18c21b03924f5c0cc8c6d19660ec4a189278a70b23b463f876514b608449e3950d270a0ec4636819704da0ea43808cb30a9a54f2476d3c701a60a849e3821911da33043bb951091db0aac15093c7043254344768cb8a957082ca48c071020d4f1e52d8ba3040a52ac63f94e919825244054827f278e32f43b982a5182653cc3d28829040a1c9c37b8c6d16260ebca2f547387c206ec9ecc7c710554f1ea5594e9292209e4a9b827f198231fc5d180d101824f1c65c87750e4e1bdc6368b13070a0ebc1b8922aa78f1dbc054898d13161ca4a3983af18da1bdc9ec9417278e1c9c0f9819b05ba1d14a94829ea8e7296c10294bb28e603742a79533192d54d606e8104a92353a466094ab18fe296c5d182050c6a54d465c9491075e31b4a9d826d050154f6a928cceaa7753a466094ab18fe2e8c52d82050c6a54d465c9491075e31b437b9537197a54e63b98726aa6f196c15855358eea1ca424287270b921bc435e54e9a95631fca748ba2aa67522465954e9877a512493c54ab97460aac1508cbd182654cc660877729d252ac65c54e994b61db4a7593af0c6a53a2a99ca5b0542304c1558cbd174608143b094eb29da54c665c952f8efa52aaa96d4c9080954ae3ba945aaa5308fc1698024873306241cc5527832606540124399876e0e62a6ec18703165372a92c3711625548e0b08182aa4306640e4551f8d164f9aa8ec88510a9546e03a9442aa3350cc0c255178e861d2c39355158c3a544e3ce88bcaa23034c31a93d703921c9c0ca950f8de609dc140550d997a296c60982b10eda08649ed950ba9d64ebaa84c6d10eb5541e322848a8d231a443ad55058c8a0a3aa81c21927ad540641594ff91421602427c84f0fa153f601a80b4a9f7016404054f98c1209da9edc54d27b60722a7bc7d7267153d60c483af037552961de94a4a89b513408254bd876e52f2a79c0db020953c611f834b29df1d4c14f54ed8ab61d8c2bf54eb913e23149ba54e98a9e1c9c37a8cb287331bb41cc54e78ef2161aa72c5c9260d538e3b294e187c21c64a6fc8bf1049211e423889ea9bb151c65954db80e6041a3e9c79d0fa5536637a94d78332523aa6ac21528e5534ea2e8666a9a3084c03994cf8b0250cc0c154cd88ae122aa65c77528c153263ef883aa98f4bdc2c054c5a8b2060aa61d2f306955306072848ca97f1c042a440c3827205fa05cc0c301720092a5ec6ed03120f2c2ad87630412159c44c889b10264e1c45f8399072e06e40dd87190e2e4d1404685f70d06045c30c88b30fd61ff43ea826905821b3432188a8a8e318f4a3854bb87c251dc08254b98f9223d2a5bc18f0dde0e62a5ac18f0a6d52ce22b846326e232caa58c5d9295f015c12554ad88c6150aa55c21f0b0d52a62ec824aa94f058c0c154a58eca0f82a51c5d7093152860cc8546a93f18f4245549d80ea041aa4dc1f3022552660c58555292f1bac29b5495974631fc58983850112328c1b881390aba434aa49c82111e55246a339472a91f118c2a3548da87a) (q (ReplayFast.packedGroup 6 0x4d7498b4e9f9d3e3ac2ae0ce971cce16dc758837b05c650f43ec88b70c3a3a7e3888e9e9d6f101cac6883a9d5f1f5c3ee87d9107a1e6c45b845d016212b430c4e9d9d523a6471f8e6706f60b8c2de803b26721f7441c8403086a10dc21e8ea528f237e274cce991d3a3adc2788eb09d3b3a6475884ef1d423abc2e495831d3956fe02c8430ab7b02542fc845eab7311442064e999d323ac2adbc3af077a341274cce67044a56e475b88a31cce3a6401b837b05c656daadcd5b91d3956de3ee87af2b6e051a74ecdf91cce0f541e8825707063a72addc44d0bdd56e6733803706f60b8cadc8ea10b7a56ec3ee9338ab77399c2de80371072101aadcc5c92b063abaadbc1b11d3d56d634586b69d33046408b8ead2b623a62ad9c3d507a20e0aad8c3d307aa5686097869705c150ee023943a9d2f17dcad08e96ab5f22dc30b55ad8006001413587ff058556ae3ee879b016156a6a1e87d9116e16dc30c55a78d1a0b6aad2c3af18dd568e04680b4ab430f4c1eb85f30bea09dc0528ea6ab3f1c1435f559d8712566e2fb93ceab331e5c3ec4b9197262e441d88ba4ab2f14249f355958a12111c2eb8430ab2700fcac3c12502a956162e49583889e10321bdc3d307aa0f441bd8e672b0e3a6416d935b1982560c3468ead1c7e315c75b88e706e25612ac3ce6707aa0f44ac3837b1d3e0f541e88c5707a631543a8874907120ec474b8c6304f61c9aac4c4512b210dee1ea83d106f65622ac6c7df26715626ac483d12b1a3a72ac8c5c30819563e34593f2ab1b0d641af8b02ab170f541e8837aab13560c74c83d507a2399cac3c2e72b0b0dec74e558387a60f5416d8cc10d1a38fc75b830b1ccd4efe1dd88e89aef0f2c37688a89abb07ac0f993be952b2a546ae8d5b095a2a4a6aec4b509522a3254aca951aba12ac6bb558189a61472348c6950d2155fe3768718aafb1de4a304589843a1622abdc1f10a91541e0729506a827084c06e94130b0155e60649577842e0722abac1a30e02151265cc763197155ce07380e9004955c63ba8586a8ef51dc1f1556f83121bb41cb556d8eea55ae31a8726aad31b5c1a655678ec615342bf5565843a4c6aa9ac213095654d2367c213096216020b4c6cf02d20ccaab1c55b037555860b186c90a09557e159869b0645198644e889f11ba231437287390cc1204640888a4aabb15542a98dbcaa9b0d8caa6555b86c605843658332aab306c40d9903aaaaf1b24aa788e3114221fc2c0955583a21412aa9c1730a3955461078182aa9f1b24370554d82c2533a094c12d025207faa67c769041e533aaa5c6eb0aa24f2aaa4c20d07761d941b383de90df13e4437887711061ef429a81d702f9551e1e9819703fd55160cb83a8aa8706642348546aa4701cca9155419b1612ac558553f895634aa6d1c55727f92a965528ddd159612ac6d14aa5954a12d42568d9e954b2b1c2548aa4aa7b195c07a849eaa4b12d46bc550b85c6330417554e7808e0552a6ec815104951d610a9474a98f1bbca5a54c5a98a2b1c6cf84a71af15316a628aa509462a5aa62c4b10956357aa59c35114d517c610893b30ede4e3c41183e28bdf17bc2cb85f0a91f12d43b685592a154bde97b8104a8af084ca638106a89301cc0c15419826e080c0dc541389164f6e42b889ea77f034c0e15281856a4d9a83cc557041e32e2660c12305b132f60b9851a99735104659d4190e2d30ce06e80db186532b61fc83f70a85325e0cb81c698ff118c63f47b58f6a06d2645c7cb10b531fe3a0874518db151c589c1f32621296ea5c81ba931b1edc3df498ba9721c5a3e1c55b0f85222e0f98546855f02c40e6c79d107506f665e9457111606f465e94bb1972084c25884ab1916325c32581cd19820abc4c58c6d03d60864a42849f18fe2c4c659841d0a9a32b40b1862d01a650a40e58485113a04c422087b702fa03fc84641cd837a32f4a5d81cd1971262e0de948f055f32f415783b1055631fa157c1bd197a296c4c58c97055e3304075864b093e085c0648629273a072c3948485007e17042259306855f296c4c58c9701d632f4325931108ae06f4a5d8cb9055e31fc10a94751056208410b80c9287207249ed8cb3030e525a4c5c1bd042e222c65e94bb197226344c584a319160324651c1cb24060724a24811294b706f465e94bb1972296c6518cc1039b1dcc31481cd0ea21c9a651ca5b037a328c0f58219250231fa651c1bd197a52ec65c8a5b042641e463f947510562284651855728514a0644581bd197a52ec65c821328ea20ac45084ab192e50e4659854d285141e644581bd197a52ec65c8a5b20f202fc06784ab192e192c2588c8b131a262c1e8877b26fa539c94080f31626328c038855700fe3ff2940c575093e07fc2109412a0f332f444581bd297632e42558c970c9612c4645898d1316072c90181c927b641e424f8193032a03fc2108025007e3ff265ec1bd197a4efc9408cbd037a222c25a8cb9043654ac2c38cc10efa31fc1d8948f98da519e06993d6a50332f40de9281277f296c10b93bf192e03aca338cb90b0e16143a2849f291e1124a4ac0c72739523e9df8c9701d606f410b94671972161c3a2849f01924e740e5947980b20212a33d3bf192e06f410b888b131a262c2578c8b01924e740e581c9289300fc03d9526a77f06f410b888b0952) (ReplayFast.packedGroup 6 0x3b247508ea92a1a3d12606c5990d792e9e30e870504f21aec76747ab8b7a00ec72186011d52397c2f985990b524ce43ec88b7274e1874acf8e6286570bb41bd83d307aa0f5c195458f905a2392195c389181a08e462a42e5812239c470d82e52b4e39bc7368e6b05c60cac71d83191d2616e43418e230b1e39a43008ea91d1e17cc3d5458f9cda0c647498e231cde1d441e987490712163c3928d048b1f1c3c744432b9cd607b40fa81310646071c34d80391cde163c2748e811d0a1a2c1958e690c023aa474785f30b3216d435b8705268210d429285091cfa10dc73a432b86f60f4c1ea83d707120cac5c18b1784722e9a195c38906f60f4c1ea83d707a204e40d58b17182e307c611832b1c031dac678c6e119c3239441683e2962f0f4c1ea8b1718df08e41bd48058ed60f8a2c7c11705c6163c2c9858d18de33c4737458f9cde0b8c08b8ce11cd20e2401c82c3100a163a670c6011d523a3c2f985b519e1163e41d88df18dd0b9670d858f1cd60b94670827f1cd60dec1948e011d26388e2768e889c03380474084e11d1133162cc85a90d6d330e1e983d507a2330c66283bd174d38561e983d507a2315462b83af171d380674787510e9207d4092868b09ba3a242a38ea11cd21c9c1e983d51cde1c441c48cc49bcf170435b4ce19cd60dec194834f07a60f5471d84e909e63a04749868b1cde0c6c62a86bd071216647548e688b1f39ac1bd832907aa0f442c78ccb06ea3382356c34f0639163e1bd832907aa2c721e3c7ad106e101a048d5b101220f1c7388e1b1d021ab4171858f1d260c5c71d8df109d209fc71d8e6f04f239a474785f719e300e41e983d1080e20ec41a87b1116e051c30e83bd119f0edc678458f8122386c63780912b623a041e38e1b0d5a0b8c73888cf2b9238ec2c7933f1cdd233e63785a91d5239a42fb95b11d02139c34082e31cde1eae38686af119e22dc9d346adab620f4c1ea82d919820b6c08a868d1d263a047388e3b1cde1eac3568c6f84fe3a3a3d5c7510e9209fc39146ad89e600e41e983d106121c3499f8c6f1902234c1d78e9c8b1f388c46943c781220f1c2dc8e70878f0244ad883d307aa39c4749868d05c20b6c18b81151d0238ec27480390b6a16342c7837b044e0f4c1ea868d05c20b6c00d82e31cde386c74786011cd20f1c3d58865099213fc23b8e79012a1e0402680511bea39d42eb844b08610f1e0a381b11d110246159837b012216f42dd8eac81230dec77b83c70d5a38040488e371bca3d5a048c3c71dee1ab47008e1900760c2cad88e2d1bce0dec11380909c033854700409184a2024270ad5b106f6385427484f31ec237941288eee9c2b56cc70a4e2390724cda70ac03b06f60f5c1e8825104fe0ac477a82790cb63aec2fb8e09880e4d0c30c4e019e3656cc72346ad9d321ab26f8c1152b9d1ab61e38ef706f6094c3568e19021e37c2356c37b007656c411386ad1bce38b47118de51c6e0c2c048c091114537961e983d51c011ab61bd82531bca0c2c3564de5821e3792700c68d062a0b6a6f2c3d507a237f470a831506f91ab61bd8253007656c499c810f1bca024470443c79dee0acc1bd8e271c9a3c5c77282531c01024634084eb02320fc41bd8227078e1f5c3ee87db10ca1ebc45884c909964cd40a286ad0d5e1b240b186eb0aaa062c101875f0dca4c9c471804d104207943c080910a6d3c6e128837a9d5b3ab479583152bbd38060878e009e2f0b8c1858eac9dcb09fc7928ef9006e56c478b82b307a60f5499c87dd0fb61ebc458933f1d5a3cac346831505c23b9400a801b1e3606c478f4ebf84f23afa78dc119028205e478d8e0108a6020299fc4eb0d024cfa77bc37b07a60f5466083131dee577e1288ee4a5cb08f413187d49eaf09447114ef787aa0f4c66083132b924b94ad882b31eae3bdc1ea83d12bbe23bc77155df8076225c3ee8839080a10d47bcc59b0b4617b277bc37b04a23bda754c3d307ae3aa27abcf7909ce13b47ab4f799ec213847bc460187a60f5c3008ea8abbb0f5c1e882b0a6bb4d7430c55db8c5a0ac2aecc0cb05614c3604687d70fba1f643f5879b116e09a405893590c32187431f8761261a23daad6c3892b594c26984845cabaf004498355d587ae0f449c682b0aba71a2c9f053138b824c4aae8c7112b853bde1ea8ef725ca3b42ae7c11907a60f54ad882e10d1a3d82422c8450fa11efe40687beab9b0c94ae4831cab970e0c18d55c987a60f54ae3c12305c15716990817eab730d6467055a7ab1639b2172c2e51cdd53fe008801b02a93ad61e983d507ae091c00d82e10b460922758c2db05b2168c00d824e9d5b0f4c1ea8f2b2b4e3b52754c09b04ed3a9e04680b09d4b1e0c41888d69d430f4c1eb8e9f8c16029413b437b9bf20dea74ec7af028d3a661ea83d111dd3a5e2fc845c901f53fc4074e678ada03940f247858f0e1e1271fc9fd06ba280270fc86d0fb937e61ea83d727bd0dee74e8ea11cce0dec0198e1f08f23ad42db8e971d3e4bfc74e8ea11cce0dec0198e1f08f23ad474b81f50ea211d42a38ea7005a37e40018ea91d623a6471f845d08be12242968ea51d5a11149f9859b08190dee74e8ea106f63ad423c8e9d1d42171c1eb83d10cea0ac4adc938cab831114206437b9d3a3a84733837b05c6570470f84751d4e3a7cae1c5b72672)))) (q (q (ReplayFast.packedGroup 6 0x39f61e98e7cac9f00d4203564d8b6a4c5a733c3cf1ccd55762a7955ca9e70844a7954558aa65152b25c20b28bd4c0e2a993028afb159c2be5373879e4dcab24c769120159162de96449c4b00ec71255818da25602ab7c3b72add55b637b956ca94b081ca52564784365482a76c20929d94f261f593c8905f1dc441752f18ae24bc2b22c03b0805590eb21964513560ebc4b1564587620ef44a95643933a27041db8954ac83448c84984f3222d1eae2de84ef0f5558fe04685f704d158f62d685ab25ea0094212851aac77152ca144ca3842e328ab1cc46701de126ab1bc0590892021265ec6d9197958d62e08453282958ce2e985d50eb558c634683150d79397e2ec8e5eac5f1b2c1984d9d84da3a4a54acd9d152958b60cc8544ac57086c2c256298ea61d3434c8646ac471be4b11500fa01e10f421d9288a01f403c21b9006ac4f07c40f481c4ac47066426785449b3b588cb1384a709663672b13d6231542129456256258bf616fc2d75623896212bc2518aa2ac43349c2538d1aac3f0394322848eac3b085c07481fea61b17dc986561b8d220b7ab0cc57501d607fab0bc20d02fd58562a79440ac27081c108820d13ed58464488868ac1f159c2b58dcaac17582cb068c75026e2cdab06c13f02722c0ab05cad9172604f45e25609989a036c56356078c9e16bab02c46318fe161c0f381eb0a8e1d34988560381b612d497b93ae999f1dc4667448d81ba12b431e848cac031a3435b55ff83120ecc3b482090a9e510444e88991136237440993870dce4d9c17b81b8a92b085ca4a55fd84324df2afdc18b2bed2a7654e84a9157157e610481b8abef08240dd54f5840e53d2afac35d06b62dd2af9c7692a9d57c634182c0abdf0c5416e55e98a9e2aaa74ece9d17d54e8e01e95e891a336246dc84ab155d228e11288a327462342af6c01f08e157ae21a9306abd3015cae455e7866a0b7400d8e44abcb00dc0a255e3ab5e20d2af0c3132615573e18981232b97010c0aa55c9821e01faad3c045260d4be610992f8ab3f0d9c0bf945907bd554e0d980b4aa0b1554a70c55b1b61537e1d48f88a9371a9c6e0547381520a029f6c4891eb907360e680b4a77f00fc9f78154a6bf08543b883e326de50a2645c7b30305122e645848aa66b12ac06e9456a65f048c16f532d9d6650ac79b52ff8c7a12a43b6857b289e199a972c0a908f93e263468123062e0b7a7bfc6dd1ec323744554f5d80a2173c20b4f578f123cae4268e469e4b083c78fc76928823c6ea0886e49e2f058c1078763286a5102786c377264d3c262fa886910d6213441b845f0006237a781c7110c393bfe3b4932e8f1717d42968458885b15cc2ba842c888b1e2c41b442d80b211142164ef98ade15c45f88db70a9e36f277bc5710aea3bbe052860b08e1137e2b9857109bd3b9634686be9dbb0394a824ed584123b4e764857e9da31dbc31e8211095a3af675e83e29d9b1db425a93af1d93513c3344ebf8f2e1e2275ed46910513ade10a87710dd615341dd93bf1d5f537c38b4ead8d164fb2754c12509b1137e1fc84de8e371d8c38d4e9d97e23a662a68be89d271c040d183a8964f0ef41db8b26800f16e446688d30ffa20e400384049d1f1d9437594e09c1316d47044e89875a0bdc9b34e818ace155c350857d28221b8273ec77326bd39e60f3949a9ceb17647224815915e20541cb486d811e17d475747ad8bae10ba3ccc7ad0f31200e43688029cdf1bd42a04e6b860a06b499693389cd308944514e5f8526092a726c0ff016d392604780b09c8f023c2fa845c9c8b0cd41264e438dee1c8a71dc33505b9387e1128e1f114538de3a587431c671ad43914e2d8db2554a713c08f0bea4bfc22e481ba6720f0c40d87d89c4b00cc0168f889c4709cc0cf83a29c43047417682c318464ce270dc0370712045c13587ef0fd620043eb82c30b1a4ce270cc3192b15341601d85bd080d319e2de803b2671316e3b583df18ab163c3704c238ffa1f5a60fd4a50f1a208a300c20728e50cae08e868509950996172809104ca3b4c77c8e491c4a00ec2de82f326721f7441c832b1e12237c30082791d79180672484f31e1a13a477f868b06563c2401d85bd1da60bcc99c87d9116e17dc60f861c865700ec2de8ed31c920bcc99c87d707d6180475e832b184613bc7814c2386f6089c1e983d507ae316c6338c0f05764b92195c3d507a2572a132c2e5012209947138e211c3200ec2de82ed26721f743d7832a983f1c146f3432b822e0cac0a384ef1c650cae0d88e3284cb0b9404882651c9a00dc76a82ed04fe3c942db93390fae1fac3fe8ebf022e0dec1c485f7184608aa132c03b0b7a0cac17193390fba20e41328e45080e13bc76e4265807616f417193390fae1ff43f58c17183e099413c8e4284cb0e2462a826704ca164c637c00d058531561c4827f1cbe17dc637826b001a08aa60fc03b0b7a0b8c99c87d70ffa1fac1bd8117183e0e2411582c30b26308e11c8266983f09e42778ec8982f0b8c606c5bd0f5700ec75b432b87a60cac6068e4505da319c1c487aa981b0f4c1e8830518ce31d41d780d317310cae1ea83d106563c6c1bf8ed0974f17dc30e432b85da0cac3d584e909e613bc60f85bd0076305c60693390fb222dc5d34c1f8c023b22606cf7f1eba3b343458c0d1d512e9e2fa8ba6982f) (q (ReplayFast.packedGroup 6 0x1da43648f1aaefb04bc26e5683ad065df4544836f14015df61b3836914215a0e0de8a4b06ea27ea957d299255e10e480e54b3a9665a0c54454b3a9660da41ae8a46a96752cc0de577b91521c1c36e5741858e5d041d35699ad324c6abbcc6cb06ba59d2bbbc74d0e8a1c9ab50c0512d415dd601e80809c7f5dd471f837506c6297abbaca8914220d6c53557738d461a9c559577184261da42588f1aaedf079c2c34a638d92298abb6c4a3154d5886b108a84aea7405cba9924aaed7052c0e156e58e9a1d4cb7257698ebe353abb3c2c71c455aa63ac8757024e5aa2423c0a1255510fe423843e87bf1dac1ef4cf3978e33cc1db8d4eaecb48741769176a417454c90582f524f95d8e0928150976b0ec45da57618d1a0b72bafc0eb09355d763b4876b1a9559d63b5967481d303a4031575b8e9a0e9c9555759805200ac81d56778ed659dababc2150412083c56c5755973a2e7c2a68ba4a557181413b500fa01e405c949843925555d4e0bc90f6aea31704b84574f81d205bc03156ebadfa5baa5dfc3ad07720eec5df574d967a080c5e3574b803209da669c36919a55d2665f83bd1741342e0c581891a15093e5bf83bd182902663ac874d0eae1d1412740978132025c0ff5747a89e5a5a127d3eb049d5d16571813f161d5d0e16393e52e8307c41a4573f82e65bec1a6573d803e0542b98c3632e615cee1ba97288e4318a439056e78d461da4b7357398ab64e24ab148c391861b8ab9bc87f10555cd60b186c906de5c02b99c6c902c65716ae286e4ae631d7c10181390d425c9a061c2030185506e09c941a8cab194432a875307f25bec9e8822d06995cbe10984ab0b0150a62ab9428ae5b081c1de88e90b1e5c12b95c5a30b521962b45c2032d160f7ab94c139041a0ef42ae88e92d17209c41587b70f8e5a2ab93c1610d965b62b92c36703795c8e1a4834702de092ab8ac763026e156cb8a54b98aba52e2b90c16128695c4e3af82092e255c7e1078e80ae3b04e4b6c56cbad9605fab8dc2c7074d5c661168231068d5c5ea0886e2ae270efcb8957158406510444e889b0f6e4e1cb45d68b02fd5c4e2ad86a32dcf5b9ca2057119aee1bb41db970f91d61c5ab86c885115d5c2e2e985e8ae13174c2f356078ca6581ab83c2cf074d5c163af86a10dc150ce2ac81390af650cc0be5703a642585ab80c13d0d4e5b62b7fc04302a15bf61fc83f50a295bee11883f90d2e16bab7cc3fb08fd5bde1658348adeb0d7405b56f38612460ab78c2f7226950d61078139286a503ab76c13d2dd95bbe09e87672ddb1a9c0c256eba5ea146a373c68b0d791b8e373872d0dc55ba63508716adcf227444d88dd117e1b8439993d4ad77146cb5d8514adcb15240f8851cadc704f409c8b7eadc31a843518b08a9731c5ca5c81b8adbb5b7461f96df8d5206f2b6ec6a30d42303aa14c3bb28515b6e09c81849d7f3afc05a56d9ab8a1b82b6bc89d10e613e2b6ac01f003603dab69c2c726755b460b9834cad9f087cab84901847224025d1cba30e355b36b6796cd17415b3e09b813919415b3609e8beca7134e24a2056cb8f76238c05b56c98ec6155ca2056c7858e0c8ab62c4c30a095b0e2ad83bd28515b06254820f29a55afe0b083632d4a02dab5ec51f19795aee0b684dc8823058c20856b983e20d32b5bc1612c5d5ad62a38541033a4f82407c769101d104620896b38d92141a407c20f101d5ac63b68580ad5f05840bf56978eda15e23dac2030f6a05faaadd6970f65203e407955a82d305a480d56ad8d960d8c37254d38eda534ab55c41d0cb126364c6817ead5304ac0ff56a78d96058499256a5a642060ab51c7110e1a497ab50c5cf08355a7e0d1819b09b95a760c193210dc15a6e0b9834aab5f006c04052adab5e1f620b4d29708724ab20acc15902d15a660f4851aad2f202c1995695840e5a4e1de88e8ad232214412568f826e05eab46c4c325a538ce3a687451c65061637388e30f7606060c281d103015a2e0eb81b8ad13130427c5687861613cc60647c38ec61f0ab42cc9514b212ac65b568394be0d5c525435586aa5a0c4fd835713f95a0e1b1836f148d0d5653581bd06aa284262fd683037a317c1b18b10ad075a0c1b7835716415a0e674835516f15a061bb8b3e849b017c126567fa27a3e9c21e9142acfb4d341a6567b9f6245c421e9162acf3018412553238d964c8ca914d299a5212ac6a55677841a59d61ef96738b1e1b92a4dc6a3293559c63658e80832306443c4566f9a6a351c2a88d528e431d343a28720862304f43538310acdb1d7c35186e0a7631b2c0b093b0acd7015c02a834cacd31da41078580accb44f4b328fa6accf4d0c46f5665887244fa423c8470b01598e0158faaacc304f40bf565f82460b72a14d42926de20ba186c2b306193c6e78d8580816f1b2c37240b3816e000c059565d889601643d6565ba8221602b2ccf610dc9230e46e88c2acaf085c0e1565580b210bab29c683022e0b0ab28c147001a02d2af8c1172be139162cd8597066a391400d82e09c431a147104e1b85de386a9a0c5b5268158f6368963caaa70234aa9533f86124cfa735c0331cd53a063af8e809c9b00a472654138956504aab1c2092ac541e63b19078aa47082ca9154d1896253423e1c3b50f8558962e99624ac2b0824b0a56038426580aafdc54f2bf5) (ReplayFast.packedGroup 6 0xf8ac18c76d306133863b4836919c257cac1bc41d2a791fce3b380db26ea1fcc9b958358ece12d4c18889d113e237446286dd30671ce43345831842612d42c0582f86ea50fac16c61b2a2602cac15c0453053170c9835827829a033c0e545ff8bfe11c2c12d6330bcd60862e39306b03712cc2568c828de711c43798726a9df53bc1a657cf84220f82b93c7670cd15c06108858eacfb168c2f356738bae179ab2bc07514b951b61b9858e956b59cc1f14a758cba1c4a532c6350e5124860f581f3018e595cbb5814d2ae51bc631e84a50cd108ce37a8ac10de208ca480c5e30bca4e02378c6f530360aac5414233b0421bd4c0d8a83147a1bdc53a83cb0dd21d2c55f863f141608cc52a86f1157a159cc1286c90d962ad4532837902e65a6c99d96792f9d1bc63b393b906f2240453242338dea606c5419821157e282c3b38a3d0c7e1bdc53a83cb0dd25c0411986f1156a1b2445488d9304e1b82378c6f50dee1bc43a593b91241248e3b384af28d924865058abd041e0b8c3b38aab0d4e04f4b938a6502e64cec997934d0a3a248486642338dea608455f876714165c041718a3d0c7e1bdc53a83cb0dd21d2cc1198250d922ad4b3e8233157a147c5558a9100ee5bba119c6e90dee1bd451e8abf0c7e1d9cc10982314ea0f2c5059701304a1b2455a817305c61d2c1078233069a4d3428e946d124312a42578a9f083a2a42119c6f530422afc50586f70dd228f431f876714ea0f2cb8098250d8e1b1449089230e0a08dcc1386e311b22394470938f0fd2231414682590cc6098c1199354b04f1a9c555567d82e632f499896792cf960963b39658ae0307840ea873b2e022aaac11c2e30701608637a83771415607e1c2933ab03b0854a80581b8dea1d0456083730e521a6c2c78201042a161c55e4149870a0d220a1c149000a050ac0cc5d7089617aac0bc5bf0b4217a276ac76d1da9176e1fa85daaf4f2f0c67783b71a5933cebd38cf297f715642a58bfab02b13cca96533f8b664cfa999c54b2665067e139819eaf93183cbe457698ed25da2bc3c20b2f0d5d763b3975cb0271bd42a356f78da65bdab5bc3632d6d530632294c0b0231bd4a50569b8db25a6ab3cc5e12cf156060b69580aa871bf4aa1448b8ada122aa8dc4b32a35603e35a85ecaf8b5f14b58580d86e20dcc5b145db8bb616bac05c61530134d0c1ff5807845e0a02c02c25b30071f8c41358018ece2402b9fd73f2661001e2dc80068cb3174c32c47e58fca1ee2bffc41d19795ff6a2c83daaff7015cbed48918abe224441a453d814614f40d257f989d641f2bebcc21184e0ebc5c3419f833e0ea284fd09f2fae429284fc4e709e6427abfbc03900764272003c0070d5d5fce15697f2afeb0dcc5ba57f38c6a38ccb8557f18bba0922a31d4632f7146ee8dd8ffb04a6455abf7d1a71fbe094c89d57ed858e505abf5c38326ff38b429151b1862a0d327dfcfbf22924dfc7d94fbfa3624dfc1288fbea3633fbc12991b0a6ff095c12a9120a3a347449bf901aaf67409c8ed8253230158fe9d492e72c7d518ea3197b2afd301dc0c157e789da101a74bc0951d2d46b600b91acafcb13b42709022a367095c12991b2afc70954891552d98ce16f401d952cafbb5f741c150cfa18e435c27390cea993319ca649644afc30c94bda831cafbf0c94beec33506455f6e2ee824aafb3177414d824a8a27144c2a45255afb213cc2749254afb348fc27592369fab1a043418fd49f375f647ca8f9b09ce3e82becd7d909e613a481157d9a01a13ac80257d789d245f2beac6830d5d5f4e45897d18d021ababe1d161213613ac8b451cf8b7e17aa8d6c0230462054419151ab9fd6451412991aca2370ebcbe14ed38eda3b4a7f3d01722e2094c8e74fbb9fce446c7dd8faca237095412b911a9fcf46ac8a182531fcd3eee1288fba96370d7458d56a984625aa2be7c51d2efb1a5cbbe57cd806e3e52945d28b1eba472aa8ac5f7011a545405857cb806e570abe4c5b527315f1e2738c0caf53025470d574daf525d32be2c76d1d915f0e0c48600af830d8c66457bf8ece04e410183632e4d5ef63778536aeaf08341ba97b8ae9b5d5cba6458f8ed6163c1f144d982521362afac20d1285344eafa8d1306ea2c7a880d10109ce43babddc18b0a9e57e2bdcc76f07c55ede3b78666a89f513c3325501aa0250fabdac12302a123b610188ecaf671dbc33157b188c6126abd7c76f0cc651eea31947aaf5b005c01182312f095eae0f481f90225140e3648502af535d5c106820715c55e9ebd383b1077a2ee2bd3cd0f075e3012bd2c0cb08fd5e8e375818b0aaa14d2bd0c2e10645344eafa8ce69817302c1d883bd1779302e60583af1a255aae2ed96aaaf3f1da4b2d95f2af3b5e3c54548478eb21d5c3028277108e027c0ff562fac5e075c1cb4cb98d42155c65c579b8d46163caa45799949e128c5264d15895634522c7c58f0dc55e5e9a68e2cad4b058cb52954e99eb0eec67a47d38d8a1b1c3e9547f8aba51fa9a9c75f26a55e3ebc78a1d076e29babcad4050b5d5e4e20e851c979b0ecc1da8bccaf23109428e57698ed65da2bc7c3b1077a286abc6c58f2a9d5e2e18290fcaf1318d4bbb5787841a080c50e578582a20c6abc1c2150b015e0631a93b499eb0ed467a46318c6216babbfc41d1c595aa6b5480249e37))) (q (ReplayFast.packedGroup 6 0x3c643858e730b6215a42b3810d1c0600f413c8ec10bee187445d88bd112a1f7c2b18e69034e5d8c727410d800210642df8f271ce616c40168f210e1609e477d8ec1269617dca454097888e101a028c51f273d012e2b685691ec5000620c8027000216fc025805080c31a0c17a82be80a316c446b8e131bee00ec9d6404b906e224c0258e131c1e13b420d404b90621e0c2cd85b10ada15ac0178051009613b42798f671eb2396cacb98551e69012e0178837112620ec3ef804b08363a2c9a58f04809715a42b38f750abe1c3c78540018832009c03085b10ada15ac000804b00b2025c1ff8831106e1e0c449841508363cd204bc00100b2012c2b6856b09da139c04b88310f06105473b810d1e61025eb228e8a8003000496a8061012e38f42799337106e224c745841b8ad2159c70e409780c200ecb22883b0fbe4d2cb22883b0fbe39a4725406180020184b22883110761f7c3c185bf012e4b547348e60812f15b42b5804b00b2105479c405189ce106a000c0f90b3615b42b5856700a213cc273809730f612e442e885f0f0620cc9d68001082a39dc71e8e832b2e3a1a04bc0f90b6215b42b3809730f2100a028c0f90b62014220dc405285a15a42b586810989025e01d80618b7e3a42028c56d0ace12e4c2983fe804f16fc0138f271ce616c40308f1108763c7470180970fae1f743ec87830f3622dc0288e29021e4c7a028c43b1c0615b42b5803300a23a9c0588ec10016106c2e78ea300ae397a028c56d0ad612cc30c93490b223b0420d804b00a2397c75140978b7e3c9c73980971c5200cc9a58efa812f16fc7938e731bd2167c2ce859b0aca00f47348e4f1e42381478c81252ec64f840e081bf0a1a025c9e14e058ad215ac34084e31c0a58442624e058ad2159c38584e30abd01860138e731c0a3c640308e4f09d6387cc404061804e381478c85bf1e4e39cc21a94791c0639947148e3900c2094c7514e65805a1a042b4856b01fe39943eb87dd10ca1e6c266800d01613996a1e830105ea094c7738ed727263a8a71cc681008638e43eb93ab1df538e62cf859d0ad215ac41e886510c213347898115013a0092702c027086a3c74203c59b0b2e39ea013c4350b6210f421b8e65004e38347998e872cba00ec71c8f551c0a101c74ac4ed1ecd381602c859f0b3a20c441d883d0fbe21847a08e691cb200fc09284670049009e2cd8597004e37dc702803b1c72382c73dc5090862006c9f04e398ad215ac71c40278ad215ac0138e77007604347988e3989ce1a0471c88de821b39ec0868c0c9cf70b8c18595931ca13876385855e821b13b479a40278b2e5974adf8509004e3a0c08684f32c6e3952086c03b0b2e56fc284805911be20ec3ef8e69010a3952013c0590b3e16742d885690aca15ac2738681098a21ac7848837080e4cdc9e48027007638f470e82e51cf602742498081004a043498a4e658b7e16c42cb85690ad63ce47488e131eda56fc01d85091ebe139c34084071c7350b42624e178f061052430c56d0ad217d422c44199cca3cb42e18f0f1c2e38e42b685670832210443084b70cb6503475c82531d2910667878e171cca3cb471c856d0ad661d47328f2d0b8638e42b594150bda3ae42eb84191e753c3e73295891e593a960208451010539967528e651c7200e42b485671ef613bc2008837112615840d88f0e9ec7023c22d4e399d4a399421a8e391e5a00e421e84371c2e3dcc79d85d72b7e14247b184e9310221ac41b84070b7a3a5271cc4351d4a3994ac88e1708763cec7b985c30bae4c1c0088045086238e428480ff1ec64c3cc4084e51ef54c3e2e1856d0ace219c42f930f0979564621a9590b10315a42b58119098d61fe41e888eb0eb110cc3a579587e61024bca587386ea5b62752cea530e561de3bc8582b0eb3cecc2ac04f08293a962b6856b1d2a16f4c3b8e1730ea615479d804f1d4a1052c3dc56d0ace61eac2acf731d2a61dc70b9875088e6154c3ec65b0bdd61dec3b803f1d2a15b42b39645106220cc3c1885f097203e403f856d0ad6012c02c84151e7561eeb229879b0a612e2c2ac56d0ace6152c3bc4371ee658dc79d5875887a61ce796943b1ee506363f5809304d606343c042c18d0a0b02c38c4e1181961be2fa845ea9d35ac4a748506b0db1db42bf586b8e1a16cc30b5869896a12b46495867847202dc12c98658fd22392786c20b00e23c322f0c0610bc161763bc864b0b0e07ac24f50bfb0ba0c2c17a90beb0c72c140388a4c8bc31784217586180ee01d44fd585f8daa146ac2ed09b05ee44c2c2dc5a10b3217b2b6fc6a12dbd6166349868f0eb5615e368875b0d2614728b0c4e322c145ee273917aa14713b427990a2b0ab591425b985390c220d2c28c6890d0e1d6abc6c2110ed65e341f1584f8dd61544389549d8422129ca4e57bb829605340764cb38ec6155c35486ed196615e2a23c0e5288d3bce1de97ba9de33bcc77881feb09b1dc410a984b87c6209c46e9846aa031ce437254598ede085425795008c630dc4a2c46258c4a18c2c24c63d095a199ac1fc211307d611e36486e4b08b10749bb984383f2127ac20ce492652391ac1fd477020d5166038955128b250fac1ec1630d921dac1f188270f6e21f446e96172ac213ac37056b382c65acac1dd45d26e951261059448b0735164bdc472d8e5a) (q (ReplayFast.packedGroup 6 0x15a42b389409bd7159c2b489e507f200940928db11c0a3d9a4f3c56d0ad2159c6cb8721262215ac6e18521084e02644f283f9043e000420c84650b5e17ac4a0cdd50ad2159c6d885650d42375c6f5877330b11c862b48567013215b46cb80011cc914862b38569013215b46cb83f9000239cc2b3856913ca15b46cb856b1b86087c00081f930be148428d40998ace15a46d8821f000210642b385690ada365c44a953d188e15ac6e18cbd19ca27941fc96390e4207e497a8171093e102c04c8455007e08e48574721b0be4ddc290c7530da21264287c4650b5d087e20c856d0ad215ac2b38721043e25042908dc31b2e143c28484990e8a1d346ea86a11bae18d4391450f8e42087c2b685690ace14846cb89e50ad6370c4f38941000210642b28e510a1e22542138d711d224c440f981eb03fa03ac55e84b31ba6380c73093811d81380e7018e0b260e01140e14e0b9c163c642798e549c17139c7274e038ad2159c55e8d7128762dbc03980871c16139c7014e918ad2159c10f85210e4215ac6e1856d1b2e394444a864b00023a42730c5690ace2fe46eb855d1cc1394624c849b0ea62a7e0fc851c8a431c8454f888b088e1482727c4eb1c9d1486390821f0a422a7a55bc4992ebe192c55b84b31b911486589888b0a121482445c49909361d344454b138a82150c3a68b12953f250410f84190ada159c54f8e139b421a846cf4d5f90da50f267ec1a3297d2a7e10f89410e42159c2b6981117c21bd42a381e70ace15b45aa81391b3e3c441a7837507d2349a4edc5690ace36c24a0c21f0ad2159c6d8821f0ada159c6c380010e42087c4a0856713b612641fa89d91e15276e3a680010e42087c4a0856713b2276cb0384cf0a81250610f86fd8ad6159c6d544b9ac0a365210fc4b9083215a42b586fd1b8a384c5b386a11b8e54ac3ba8bf302723c441a783751a76087c9be46fd89721c8420c86fd2c0a15b42b58ea28dfb1dd478744b98a3e17bc20c8cfd00021c8428f8941153e3c9c6cd856d1abe52ec3bc858703ce32b42a385430dfa130428484b916b22f946d381390aba394479084371e693c9e988849903d6109c2c38f138ef2179a54fc0010a3e2a7a6cdc56d0ad2366a54fc6712e1125062b294cb2ae254bc0f58941153e3a0e7329310953f15b42b48d59153e36645a98d2500e60dd47414f0faede604a785c4992622142421381f30df215226afcd5f0d42358277dd6e5093135ce55584b31b651be637c86fd0b5d33f62b6952f1e1e33f4b028d8a99fb147ca978d730e423c3ca41873b0ada0754b028d21169e33f41ba8e832cea01cc1d88a9b2996363272dc64b262135ce6b4873b03aa1cc45a28f0b1a2d34662dd84e30e1e0c1cbe847219a32118c2b587210ada159c6c8952f1a4610646c98d73089a360c5a88f0913a535ce2b6856b0e4234642318d930ace364400084190aca25046ca86a11b05274e1ba8f108e4334642318001083215b42b287211e26147c4a08d8b1abe369c4e984ed09c613c43878e511df5274e390856d1a32118c78989d30a3e362c2348001083215946f78e5b1eb235cc3bc85ee9e271c8468c84630ada159c6cf4e619eb2396e27384eb1e4250ec72d4d7387ee14ec2678e608e43346423184190ada159c3908d73089a361c5aa8f0906ee3c42784c4f309e23c826b9cd190ace15b42318721083235cc6d086f5281217ba760c7730eb535ce2b384630ada1a846c347219a32118c23483f70ada147c25c8d571d722d3a25cc56500022504a9784190ada1a843908d2d1ac20dd47418f11087612e24a0d5710eea1bd40f6940730491c862b6856516b62504ab887750dea389c0f6875b0e42609268cc0010ada15a47608f090a3e54bc7878d191e262d4a68cd52f083215a47938e771ae63464a95837517a604e47884f27800215b42b48eb91b323c4e2f785ed0bae6172788c73b03aa078439895c4897313c427584b91e693c3e39d856903aa1cc46da8b5d1a623c2e1ba8ab49e1315a42b38f091b613ae603b8eb89e1315a42b38dd508321a845328dd69dcf03ac24f4e918ace15a46b8856d1b2e3a446e94e51ab0650ec6f98e55087614247284ed7808e4c1a760c56b0ad2159c6e1952f1a7610646e28da90ad2159c2b58dc30e76078439886a11b8e54ac5b38bf302720dd4b8186e49d730ddc7414ea39b06364c3508d949d2312cc55e80eb2e12179c2eb849e9d170004743c4270bd93a0e39d81d503c21cc49924e7b86c64cec6724e779ac635d43508d729ce7127c732c64b2e113986b1985ae9c7b005c01181509c73004cb9e4e29af561472713c5d50da216ba6cdcd990d42366a70fc2932cf13876385861a9c2715a42b58da89c1f224c2b04e0589e239626fbd853080537a6019889688c315b42b480950bf2118244ac56d0ad215ac2b38dc3083a365a419c7752ac900062e180008b9f2184c3f841a8abf10acb2a8e0d0a12382a25ccf590a123d9a209c85f1095101e00d8150821b22cc98b4097802601fa013ce270d5250f2000c001083215a42b38f210b7e3c9c739870b021a38a401388bb117a22543ef8563287a39a40d382e30112393a013c5bf1e4e009c3858e051e3216c42b6856b0ace18742c88407097221743c184131e22025c78e440781f203fc701808708a63c72086c00108323c842df8f271c0a) (ReplayFast.packedGroup 6 0x144e022841f260d125e04085690ad658146e244298dea1d6c0f68586843f0ef42144081810207ac10f84970b0e143a230c64b08c1143e2b485671ba9125e2b385690102087c28785131ae210740758abd00021a6c39d856903aa0784398856716de157c6728363092d157e34d8e2d2efa4cec1a784968a27087c28785690ace3ae45b7450f810212e60f58586892f01c4b4e44918e961444290421f843e02040f98c1303fa15940008461b0a2379a10fc081092e1254445409981a211fa040c09901021074bd840818102087c294445b8b3e16b435b44298aba262ca3f421fac0a026604c93110936192c20e97510001026604c8081000215a42b383f7043e147c20e89e50832127a213c653084e127a10fc21f093e109ca35800081330204000869b0e7615a439885670d1602647bc421f8002192cba840998a3e10745b78dd52a7a4e547168c471ba633941b186e111b24e3c4059368810300042b685690ad6026410f87530cae020433d868d0d16250428c849103e23d047aa8edb023a1334434884d08c2116c763808b2eb502063a996fd0c9e0004b5d841d085202042e49307002e176a040c001010210662e09606843f026400085652622127c10f841d084e10a420c80810b8210be1fb850e810315a42b38017138627944f09565010110661fb85c9260e005c287409981324baa10fd8510d161a1c0fd851881331034000821f0d161d4cb7e864f0ca602642d7440d8b82000210fc75313ce250204cc74d013207c423185130935026600b864b0ea6159c28d937709224c1cb0289c513d612cc4f08925021e11f2000c40d043e160c217840d0132087c00084190ada1d0c3a096fd0972157c2c281e703d2151c2a294050a36133c3d6844311291eb64e68bde8abf157c10f840d09721de420c856d0b0a087444a8d571b1212cc54d455f843e103421787430972000498380110b0a07a43d6851a8973087c21784b909ab1d143a198448973000410f8099085e1d0cb7e84591e26103222cc5a30b4e109c6b6442f881a02642b6856b085e58146c9442f881a087c2c18419085e1a8420680990ada15ac3ba84b8885f15b42b58d8301325814206c419043e116444a842f081a15ac2b384d5139e10bc10f856b0ace157a4e7c42f0132087c000856b0ace0fe44e7842f081a15ac2b384d4939f36ac26789d91ad9157e4a08daa89ab10746d5445988b2087c04c842f08c61034221849909361d4c0fc80ef01e64ddc21783f3081a0264000856b0ace277cb0384d50816009222cc099085e118c589442f881a026410f84190ada15ac2b38d911542361c22c842f280a07c42a34459956e1034221856d0ace000410f80990ad636444e789d10abe2a8421a85690df2335c26785af0be63ccc7068f41009e1054420884d08b1335e2a481f10886145a560c19d00492a860008ab708ea157c2b6856713a2273c2b58d91081a026410f8ac1099e2a845efc4690b5d2a862b585670ada3644a0297ab16aa2a840388e0c9583103455b844308ea157c2b685670ad6364410f85172f562a8470680ff1c612ade2b3856d043e10646c388959d2a3c722afd65d083210342b685671b0e087c228856b1b2232f466b8b551e12367c1b18f10885f15b42b386f51c25103610f80010ada159c44a8d5b085e2f7c2068f3308763832217c5d70ace15b444a8d5b043e000420c842f0022157c2b3856d1b0e4c1c7aa84e71e39157e2178011043e000426093070abe10f478e48958132087c00084190ace22541fc8ab7099e2b044e28d652c0e35b421385af08de4c440f98c131af61a846bc4d6dac0e126424f846f03f2617c2d74ac1912a026455b84cf07f2087c0008ac117be4c1c23180172c0e12625efcf1d086e3cca560ce8b156f026410f856b0ace35b42318ab71582175cadf89e0958315ac2b38d6d0132118c55b80010bae2b0255bc56b0ace2ada560d5d70861225604c84631129278678e843d1c19225604c8001112a15240f98e82912b02642b58567112a277c4f080010e9a528c37c49e78e9a1244abd8518912b087c74589408a4307cc24985488133087c000856d0ad215ac2b380990a42370c6cb8941112a3a1a4a0c5170a2a07e43a9849e8e430d8c99145218ad215ac290872113ce371a390c521043e000420c87211282366c20e842730ee179a390cbdf043e026428c81e926361de428a852100021064390841d15812f7e10f856d0ad21d0c3a9931b03d62f7c9888d8497bf087c04c8743263607a428b83f50daa1b442908001083215a439089d70a1d148610f89d28133087c2b4856b013214845ef89d31b8d2f7e2b585690a42279e20c8dc50d4236a2290c21f0132148420c8941083a1c8410f809913a71dd42c14941a73e15b42b4894103d207ac10d851b0ea6127c6c28d251b322d4c5ef813913a5250698d87430e8a1dd428d98430e41162620f8653093d148604c89e7043e00042b285212aca162410e8749025259f426e45218132087c20c85690b061de43ba8e770a4235cc25989409ae735cc6b14ac1884e179a4f3c21f083215a40f5931b0ef21dd473b872101d614842598db3128337643508dda8e4315b42b48d9b1b0914865558ac10d422b0a04cc21f083215b42b4856b0ace370c6cb80991ae21484214872113ce03ac0778abd0966374c6f5801509ba))))) (q (q (q (ReplayFast.packedGroup 6 0x125c7a685752cba137c79b418d88a63da204bc019012d01360268e110ade3da42298528809b38d41f88f7d0c9e3d0c77b8ecb011a10a42dd804d006608946f685730aca15d41298eb328563cdc1f685ab1e46143c239852101623ddc7a687930bee545498693cd2c7e06343ea870d0e121c1ca1e82b70c86173440a45ab9dee3b2c04685bb006616aa157c2af11ad193e1f88f7d0b7638d4019808f04a63acc2ec864f0b563c8a327c4570b86193c343c44d1ed1193e2f5840d8cea12021f8c3f1009b15cc2ba804d009e4cb21f8ce350e9e07dc3278f431dee3b2c0468ead1eb60fc4290840d023a1a1c72e464f9c6a1d3c0fb83ef011e3ab47ad8521081a047472e864f0d0f537c76f4521806608943c487970a41193e22b827b090116ae21588d710761e74290c0b10a1f03fc7a644df891259144188783107a3d7475985d900ae092c74b82931d9510ae21a85730aea10e42158f36892f15d47a68437087a3cdcb2e8e1088df1134a0a440d8232045c20644298d061a04206cedf09be3d6a0f0c7631745054e1ab82b50d961bb40a988d92cd9054e40588132c5d0206c18936f2f71008e442887a800315b400080230ad21034040856b1b1e147c6ac8d991d722d4a000c40d0102008c000869b0e7615b40ea81e10e6215aca9781530a3e360c6918d9316a20dd4b8e96d917ba04c410fc21b0332071a0a9c0812a5e008c000869b0e7615b42b281d503c21cc424b8153166a34ac690821f17865c7409c834f06de0d8c6398cc90db24cecb6983171c965e9c3ba8428843f020410f800082a702040008153043f54ac3d686b70b9217140eec0d30909054e040952f0046000434d873b0e6a15b40ee81d503c21cc40a9846f1b162f9410f8b5888df008c000869b0ada07542378add06ea163a237c0812a5e008c000873b0ada11bc5a78d8d06ea0ef4b3b446f8d361cec39a856d03ba07540f08731043e2d6c1de855d1e09087e10f846e82a7020420684970aca1dd4ab881e702a6142c214d7890851125e292840c8857175c215446f9b1a369c69683752e391036206856d004615a4040939f1a4a2d4c2378d98881b00042e080812c56274c9cf802300021cd42b681dd03aa1cc42b584970a1e348c5ee8d951b061a6c206450f80021a1c34586890a3207c42a244978102274c290440d843e2d42040c5670ada008c0408be1081a00020d0c1a1158110362b3856d0d361cec0ea81e10e62361c6cf8b5502720ddcb6c40818002008c2b685690ace365c20680810e7607540f087310f5a2d5424b869b0d6e367c37a981108e6072c9da813130e6349a24bc7ad08ea604435b408181a60004011856d0ad2159c6cb840d090a020467f81cb0e021eb40cc83a7062e18d435f40818ace15b401185691b2e183c0cc81c90432349c04086351b410206000869b0e6a075439883b10abe1c52011c02318fe0202248c5290a4610741fc446f86ea1242040c02308de159c2b4850f0102125c1b98d44892f159c2b480230a1e020424b85ab1ae1125e2b485670ad6370c1a787450e8610741fc8b6f2efa39ea040c50f0102008c000869b0e7615a40ea87310ace125c37085c111ca1adc41683e30eee35122d5c0230ad2159c3bd8dd309660aa455e45218d6e0002237c775010211bc000450f8a1e125e040802300021dd4237c40d0d6d118610e85848103008c040877d08c211bc2b585691b8a34ec4c5849180021a6c39d81d50e6233c2237c02301021de4000868b0b36168c3a2874307f210742f3408188c2000434585ad0b56166c01187490e8a1d0c2b4856b0ace370c1fc841d1ae2020428c81f103d207e40b68b6f2622119c23785690aca159c6d88f551c1a57049e18f1d09d23962237c5690ace019403989e1157a11d4bd540818ace11842b480230e861d14000868b0ad6370c04083f888c3008c3a0874500021a2c23184990a424c421fcca9f093d020620e852880470004011808108c20fe42cd86890d1611bc728841d13b61484741446f8102008c2b4856708c636c222cc137193d0fe623080810046159c24b83f908b22764206960708c63c2a22cc0010b82118424b83f90102008c2b2856713b211621fcc3f907ee0fd477d4459ac0e11646b686f90b5e11bc98881fd09221d6a24bc0810046276a230c08100461bf220cc41d12810206011856928c20204b028aaa810310642c1851f2a5e008c000869b0e7615a40ea81e10e6258146988b5d1ac636d403980808833008c2b4856b2c0a36a2040c3752d39008e0408461112a54ac3278081092e1184000869b13861d342c3952f03ce271465685450d164f840118418938b1cec2b481d503c21cc42b5898b2e3a2d9a4e1c08108c2160c2c381eb093e111c292498b8ad215ac69d837516cd2256230945b08c2020432784612c0a000424b86bb08c202042b4856b1b8e225469d8b672e62338c47ac37927712256b9d8b668c9f15a42b5960517e5118604080010ad215ac2b38dc30c9e11845fa87ad0d6e17242e2886988c611ea3d6c6890d1658b2230c56b0ace37342b2855d1bde11842b585670ad2370c39a81dd03aa37246e6869b08c652145898d070d160edc35b87ad0b924b923d6ca5b2795193e04080010ad2159c2b58dc30dea118cb5a868b1625176e0d18701074d157e47a882d07c1125e04084972c1d) (q (ReplayFast.packedGroup 6 0x3a12113cb91177e2f345d940b59d0a3d9405a842d044e17241e981fd07aa330476c82ed0ea21d240f681f526360ca435f827d0d161c447a985451ed611e42398e2f03923cfc0d9852d17390ca63a887492ad509f635f8ca519761a2c2a58545196908f606981c8844f3dc41e981fd07aa330476c82ed06f61d443a483d71eca1c3c3928c63047230520fec37b03f607f40f681f5044e3b6413e8e57062608f4742427d9d0a089c76c95b11ea63d942728f0103620464171837b03f607f40f681f5006e051c3d788d31a323dc46f2823d84a23bc2113ce85044e09f419480331c5d089e7b281ed1e0208f4762838907a607d41eb8e57038e06c411343299e0208f47628389016a10b41bd81fb0ea207f43a481ed03ea10ac23c83190e4e3bc40698328885709f401681311eca07b43a4931b1e0208f4762838905661d441e983d11ee20c74392870f069e33e46878b310ee21eb213ecf6503da1d2498d8f01047a3b141c482e306f607ec3a883d303fa07d41288ef106323dc43928683112e16ec38787db1a1e22c440e86af0ab20f0a11ec23d006609e4717423d87ae0f4c74f8f3f04f63dac78082e32ba23d92113c42b170502d6780845f139e3a141138ed91e0202d47b5823d0b8a00ec2de83fb06f607ec0fe81ed03ea38bc132827d1d8a0e2471082511ea63bc434583190d7d273e74282271db23c04176823d007616f405a8f6b07f60dec0fd81fd03da07d4382845f1c5e099413e93391d8a1f6c1c4881d1c4209441e18f531de2069c092831925bd117e7b28e85044e3b64176823d007616f43a881f5267261c43d587dd1ea6395c3cd958f2aa6151c7508ec4847b3a147b8823d1e0216f401d88970fba20e47b283eb89da593a11ece851c5e3c0405a8f6b04fa3b141138ed90076225c1c487d70fd64f1423b8f3e844f0f4c1ea82271ee208f4171830b1982395a11ed5b11ea6089cbe38f70844f56c47a983fb012216f41e9869b1f12395c6f884e91cd63c0205ac3d307aa089c7b880b51db256c47c4868d1d0a3d4c72b82db09d2305a05ace85016a3b142da803b047a4ce43ec88b7174e3c043888f64847b08f405483fb04ca089c7b881fb03fa07b40fa82e71c323bc211ec0b51d8a38bc7428f012b3a0bb43f587d7287902d605a803b1d0902d678083d707a63a7c79f82271ee216d411e82791c5e3a1404785f505da50f4a4687d70fba20f43cd845f016a14ac1db958f1c423d4a11ecf0107ae0f4c74f8f3f07f6395c177823d0152099211ec5b51c5e023c0d680b50f361f7499c8e84844f3c04742803b1746139c7a995b11db22f74341869b0b6a183c1f5837b044e1d441e9874907ae1c349a587230fae1f643fe88b72c9a3cfc7508ec50bee0e244e787d5047a3092194c32919852f761788f0097473a141e983d5181a0b8c18582f51cae330476c4b6790562164256863d01ba533406e84ad105620a43d388c5020a6124054860f090115ce2b9950896bb1a4417041098532092a081c10303a604225a9c767104e20a446e88c516a360cc3724b1d879a05843e54b17a2fe13c48c14ab783e20e9a27ed44109fa21c6438889a95431d940c585550c012a7e369834b069a0b2c1c247f58fea2d8a4f3c2550dc91fd655087f516ca5b3c15082a9140e2d7c4e68af28feb0aa4503875f156e2c244f38b5f27720aac150834f06f22d845798b1d01b61b2c9b987f511ba1b924f3caa113ce2b7c2ad875f0552281c25a8a9e96271becb834ab793ce2b7c1b6952f156d2b0637b93b4956f2d8cb898b5e95430aac5b04a9fa75e53ac1508af293cf279c5b14a5b896a513c9d749e793ce27ae3be945a93cf279c4f58b5e82a70ed40a949eb842608641558b61096a27845b2875f05422bcca75956701a654845ae49e78552281a4f0c2190eee0a84a8849db86e650fa4e8c3792d35273e3418389057d1d5e3a687570e8a58cc9bd49cd8c7e27163b69831096a3b222cec5b70b39270e92a90ce93170dac1bb81bc912b5df4716481586260e123d6c1810f33083493a42c1823a0b023cbc11d18460b0239dc7532ff60d2a39ac47d0bfe1212384d77d2b1e0c72383d0bf24260bcc87846fd8d6e168c2f4468782e623ba327c035275902be01993392b3202ba2e6c0351bee12fa2d5c3732d0116965bc83711aa116760198d5e8aeb16842cc85e88acb16942ce85e88a43169c2cf85e88a1f32f4b3c969a89bf0b241a244978b86175c22185ec885b39c41bd95b32bbd10ae1bd83d307aa2c5a214c3d307aa0c4c16c43f1841a0844506422982c618c2026c04d1d190896a8995a2831b08a40468780828b1e640a2404d844a01340c68f230ade15d47a683f11c2211440878a9487e3063479185c3044a094c75985d90d0e17aa112c2250b6e19d47bb4225809a063479180450b8657ac33a818d1e4601347a6865b08ea3d0c0228f770bea18644598783107a0894708842d08a2043c79b80830912015c7ae8eb2844b0634791804d1e9a11d47a185730aea094c759942b1e6e122474b83f0831b01342de818d1c2210ac112865b11ae20d445b86751eee4d241f8c2791d9508960c68e11085616f446b883b04a61f7c7598c670bb24dec7be83071e0d0636026810f092e3d342ba85bd007601342b782251e863bdc23b8ecb1eee100c41a88b72692196c0c68a94844b) (ReplayFast.packedGroup 6 0xf6a4f2c255223925f63df852292f315644d7497792ba0ebc4d24975923a24641d7890c92db156ca6a496b92da27944b5895c92db25b44ad854b12b125b62a7855913ad25ae2a989d892d30844bdc49678f7e1492498c3731d591ab649886ac929b01c449e4931854a1482487d0572086094c7c248e983f20a7a3dac01d002e01fa356c6ad12ca1ed44be8f0912d625e44a694a510561e9c3e386ad055a243c1de88e912ee081c1e480a9154225d41d5960512d225b40c4856d01ba06d40f2810102ee24c23dac6ad11d225dc3bc8979129a3c244b58231045a08bc782862b12d20a041d781890152161ca8b893103d23c441b887b5069a05844b348e992f225343568f0912d608bc3b888e912fa3c143b9862b12d20a04054911b0a9e1c9c37a897491d33c244b5877112f225341038231045e0ef42ad88e912d20eac1d289750dd22a84a7180a90c1e601a474cf0912d625e44a6820711d202a488d497b80e206024bcc6ad12e3034c4b2c62d300d23a63568f0912d6601c307862b12fa0ec437694e28d5b3c8479989791e1225ac4be88e9129a0ef435689651e5a20ac41188290f8e204c462897b12ea0eac4b4956f08be3bcc4b8897688bf04c417b845e92f73c244b5818b0aaa384c49846ad92fa3c244b588e9129a0ef41038f3312f208c43569693105620a43e388c506460c74098897b12ee25c44b483ab12ea15540dc49719e1225ac1de82070ede0624a1181b50aaa02a44ba98072c0a183c4b698491e02243a356cf3304621ab2474cf33046223a41a78f0b1e1225ac1b3893091d325f479389690dda3c244b583b112f21dbc78c893112e208344748825117e1c642ab855112ee25d479ac0d32c8d3cce790845a9e6315547084f2d9e1225acaa489309e4f08c41178df69e4308bc79080cb1e393c8e31a80d3300d3c8678482b09e3b18d41404f19845e183c789c0d305013c4609c89709e1f36d471e4f0b863a2592784c59f0b4e0aac2f4445f8462117c8ae4f07a382457412990008757068c1d54ef3877a156c1048e4b1de657e44b48975030e0eaa4bdc1311e0e2294104935312f53c1e104882d0f7a5a544b5837912ce5abc4984f05846208bca0b4f01a99625f42ae89708ca3194414f4efb8ed660fa6e1c74b0e86370c1d340b78ed202da77bc6cb02c21edc40688dd02fe5adc3708ef18262557a76fc215095218f47564edb89de13a49294ed9993e12d45284eaf8eca3abc1ee4ecb9faa3f7434290229d9300bc9a04dd78aa615742ac8dd69d8f0edc6404ec5a0ea49e40d790de875708c4117870107553b06103820512393af62ad87189d733ae41dd83b917e13ae665283bd17313ace2948cbc9d5b1dbc75e4ea39cf2070a74ac20d3072585a748c5b908093a363b8981c9d1707a49be4e8783e223fa60fc3c90316307a742c76328813a0e2618e7b8a0a075ca0f4e738d9639ca73bc6f7281139ce1b1971e9ce31b24b8688fc9cd70834bdc4e658d3629922b2c35d287d0fce1f985649cc30d84bb8482f87760da44174e5d84264fea72cc2c70635395e25793749cab0dccb614e4f846e511a725c3b72841390e0f383a89c6b034c0e54e31877a2a823ffc6850ffd38be12f82809c2b1dbc3344e13877a50649ec95488373081c0c581b89c231bac3b287169c1b023c2fc826a9c175374ab74e0583ee1d6a3ffc11d05870e2416187ff2789212621b848917be21247234e03afa622e26fbc197074513362b585690999363e94d84e521d92efe183830522112ade6c78bbe868f0b1c1a383450e962ada6f8c5b50c324d0c46b4def841a0dc4bdc4deda84e4a9488484e925a537ae3a587229bcb084c082457f84264bdc2bf4dc981a611f26e3c6bf08bd37163b380dd095a18f4a214dc383ce4df26dac21907d136c63b38f0c9b5318f4a694da7a93e547446343f7858e0c721f9c3f307ee18b423d4d9f827e1aa4a5c4d9ba59e4a8427392d89b33192c24c472b81ea1caa6cbc3072269364e37594550ebe1a84441970e838f064c0a581c69023083c9a988112d6d363e1de8226977f089c5df95a49b17493c8bb82f924f936166c2830708bd36166c290a505e242526c2c2ef061244e26c1c75b0a761c926bcd853097535ce16383849ae30edc10497389adb4a4c96384f321ed358e1d8957e9abf028c2384d5b894632da383d0bf0e0d35662fd85fd0eb5355e0b083632aa1351621186d92e7d34c688490a105ea4302687c4b51449341e18082f9250d33e631986270b5d33c6b668ae5027e2c42671cbed1a6a36e4b618dc099af4b1c87b92b522e2228c8fb4b17962e4282661d16322f213a48504cc18d161372656c4b50f8531be1df8cf8984b1b641c04c178eee390a5f9d10709e64b6a5efc0350805134e01c840287eb0fd4211816d0a32134c2d74b378fea2cda5eec38918de09aa5d9c4ab16ad2e8e136829e972308242a7857e9707454c12b8ff8939f08d42f448d38eda12bcc1d47bf8db25b42383c70722d11d2620e8ee68e4b616426e46bf85ea0c1c18590bc88bf117c1798305241d117e87382ed218510ae06e856d104e20ac3db87a703ca06a60bd81a902010ca62ac8cce84fb05843df96b683fb06241db81ba83db5e5c99d40b59e0207b40fa80b51cae071c0fe81b11ec907f60fe827d1c2a0dec1eb823916fd09f605a8e57060a))) (q (ReplayFast.packedGroup 6 0x8ec0c4899d134a156c9fe423b9e1202bc0d396430756162c11d882b11e652944db83dd0ec608242ad938884773c2405781a72c860eac2c587c70476204c41188eb294a0f76117899d136e1bb43b195631e223af211dc8210f8e228478480af034e590c1d5858b0d5a0a0c111822d07ba241c4ce89b72ade0e642ad94ed2ac60984afc93710a7200c408b89b5056226e407c84a91d4e26b43c984630f0208ec8db43dd8f8e08c411794a5104a22fc1ee89a50ab6558cafc80a902620a04307871b0d360c8c4bf86bf08be44ba1eec3dd0ab615744ec458b875602bc2c585208ebb1ab4141822f2bb20a022c5cf09034e590c3ae858b0aba26823aecf0908b6162c300c55d135d14e611780a90a71162e11691bd22b255f412987b51ff9116e1038189034e529441588230f8e204cab783dd0aba259405481b508b63bcc22f89848a7319d414043dda94a209445f8765031208bc6b18f110c010eae78480af034e590c4d583ab03123c244e082070d5a08bc1ee89ef0ee2180405484318502183c31689f30c7e5eba1eec18907560f7421882ad03123c244e089f328fa20ac41096052f7a27a2218c92b0f6a3c047fe43dd834e0f7449587b5129601c44ee8e3d02723e4a1eec6ad1e1227044ea8645040e08bc15689f30ede1804054828113ea183c1b994628757062478489c1040e08c411683dd13361efc1d5853913de153c4f4843113aa162c25584a912560ab44f94431803a169c23191511116094c218927308a63fda29ccf091382081c3ae89d51e122704118859f045a169c29c81e903d60d343a187530b06127c22385ec8ebb08c411687bf13c6081c35683cf0a7207a410e83451256252c1a7964b00e2058c215458b8d5a039432283cf046208b4a83848b10b6056c4168e13068914e6118822d0f7e278c35682830b4e161c3a1972313ea0d3c3649674875708c411683dd1336062478489c1040e1ab4117918d233246dc1c985390b1627bc1d589d5288e4e3c41185870eba0f822c5c6ad0a9e51d44f48823271e118ca2389d48a7308bc116918d04621efc4f1856b1e12270435683cf03d20d341a286c3069e27d41ed876b1056208c454828903ca058c4a543dd9e12270410386ad045a08e41ac91b707b6208c9c7944713aa0eae086846313d104362a989dc815f3c24118822f07560e941d18f370dd21d040c381e7032e02bc4e0899b13d2258c1ac8207021a0f7429c853687bb223441683e30ed627d2086c6ad015e3cdc4cd8239046208bc1d1819712c60eac4f481e7074a1d0411683dd0a72447c79c8387021a3d0229cc54f0b0e27ba086d3c50b6e1fac08643dd870e02bc79b899b045e115c35682391e1208b413f83dd231a445482c93c525ce38321eec0af1e6e266c118822f0746065c4b1827f0d5a08e411683dd20a606cc8ca43dd815e3c244e08231045e0e8c0cb89630772263c1c38f37133609fc22b86ad04720d6411693c50bf202543f8879b07ba14e4706905520ae418470d8319205d14e6116903f2226448c0d6831921250f761c393c50fd61f5c3f788010fe21e6c0578f0904623cdc4cd827f08ae1ab411c822d07ba444481f883f1e990f76118822d112e20fc0199054815f08c411783a3032e079c0c383a50e823cdc78486ad07ba275c11c8b1d12aa0d640578539046208bc1d2874d0746065c78489550eca115c0f986ad0b160f8c411938f288e4c444ab458b8422032c4864539875614e44ad40af9e1208c411783a3032e0f7479b89d7163a25541ac86ad0756256c11c81e7030e0e943a086e9070e0a0405784570a73161c4ae854d057a5a44a4b40af92aa0eec4a78231045a08bc057903f20aa414c82d8f5320ae17e404a87ef0fd6386c40087d7205e0c64830883f112d02be4aa83bb0d5a256c118822d045e3d0c7aa80331e7646448ce808d279e162c3208e21015e14e447b87fb11193cee116822f278a465479d895a9eab08b4117910f278a44627a1c95b045a1fc43cd8e0d1e76447a706c0331e992c763568f09046208bc1d1819707ba3cdc4eb823907560ef44da8555163a3d0c7064f53845a08bc82993c520b53d363568283045a08bc31682b101f23a9c058808f2321383611783bd05020eac4da8555077e1ab411883a3032e3cdc4eb8239070e08b48ca911f20be02340198f4d0fae1f743f5879b1c1a4f3c9b8864111121fdc47b80b09e9b08b488f81f303ce1ab41418c67239219d4ac4811305613d0e13f8f39845a477258ec3ab1e120ef44da8555077e3cdc118822f0746065c4eb860f05023d0479c8b1c9e8308b41179194963b08b488f85f7045e183c14080a9046208b42db91a107563c244da8569046208bc1d18187074a1ba41c386ad1e7e14d444687c9036e386c06f8b1d12793cfe34295ad1c41275e4c983bd12a10f7678486ad13ae08e41ee49d7846208bc1d18197074a1ba479b83ab132626544a882070aaa2a8478894e287bb3c241c383ab046208bc1d18197045a46340c386ad13ae25544ad876506b20f74415882310424e3ca238f3b11f2525a79dc55112b1275e11691bd075615742aa89d69e73032c7604f37846208b411783a507461d2cb5c4f338eda3cb6a7598309e4f08e4b244f2181a63c6610c95209e23183ca394f0b845a08bc8c68253224d3c06038894a9de7116c8d64e13869e) (q (ReplayFast.packedGroup 6 0x269c4cf82ab0c560ab44ce8281021a02a441587c711f257ec8db84631345002600b83e10ace020c04287050d5a0f3c1188223045a098c1ed9199222a0e4415d82b504c218fc3218289057251d441581e502c2251c31591bf0b6e18749aa88bd0012563215cc521045a4454042870504460aac31589070b1646fa130c231045a0f6c8cc82b501060e4c1c886ad04c6005c1f08567079e098436682910ff20cb40f282b902c20aac49e432d8ff21fdc0f2832d0e7d1b360428635045a1ab404180e5222a0214382822f050246fc2db861d116622f441e87df1d2e319c8db847523690986118822d07b6466415d808307260e44356826104c6005c2b383cf0ee251d42e8882b1046036c07187c711521b3430091bf045a44542db801707c2020c042870504464d540da89048c0318d404245d1a8ea4e44148458b8b6e4d521f0c215042608244aa82a912190ae63b4876d13e1005e0e9899701061ab4118822f010a505c4d2826107c2162c13189090e0a0074116801704fe08e48cc9115237e0aec15c82b50ba257247db45d18b6e1ab411c8223005a4ce43eb87d90f021f5445b80e3009e190c366861726e61fec2e8458b8d5a08b411c905887c3021411780a91e39074e78481d3136e2574118822d0f7e277c2b58207045e0214a0b89a503121ab431a82810196249406d83e110565f3c3b589ec87c3021435683cf046208b42c581e483a73c24118822f010a505c0e98187050a18d414080a9019651d441587a707c2254c486818f2a6a256c609895687c3061c118822f010a505c0c4818b1232268ca9a8c13133d0a164ce818912a9074e78486ad0c02036c0e983e11239074e356860101b63c240e983e11219074e35680830c0251d441587c7050a037c07180db03a606d61169115046246640428705044608bc31a8281237e02a406585f70b6e06d4481861d022e00dc45b87888c03159c7848231045a021435683cf050608bc35f82b10ee618ac14080a90e32180438d82090f1a162e0ad858a8e374ff44aa46018f82208cafb86008e33021439386678dea25aa300d47512a9162ea8b834c88b702141188f0f0635020e784808287171bd49da408388b6020c4db83dd137a0ab411780850c561ab448e80db0cb6159c4838705079e08c4111822d0ed2162c4c982390d9646348c49197221e0a2c1c582bb0c3616dc3fb873f1166190432187d48b171da4156891d046208b43df89b31e1a24f2041c45b046208bc04294170d5a020c1d7895d0ee20f74156897501b625844ed8373104e208c46e938f2a020a3a041c59f0b4e020c2f443dd87ba0212041c22f010a1c1432d82ad0c5647b430d88bb107208bc893801d002e3c2c7e280831d4a10d4b2291ea88b708c41178085282e2694118822f010a505c1f0899d0d5a0a0c1588231045e0214a0b86ad1232036c4a982090c560a04054845b08bf20ac3d3810100e224e222dc9db13510f8604282ad07bb18d43ae43db84721ab211dc555283107f641488c510561e9c356822f2f6e3c44a79410da8ea5f3c49240af80023bf2042c6bf015e3c243568283045e0ac44b8862d2c860a04054808512aa258c486876501b608441f0882b0f4e0f72042c0af0d5a0a0c78482b112e208bc31682810152590c32d80851d8207f44d5892b0312036c086823b02023c2c38d95bd07574bf430d423b9e12270411887a10f4a4e1c41481b507b604c41a783650636263a086c6ad03fa24ac06d80af13563c244e08ec105060ac4117862d050202a411d81010f424e1c08694f4847707f4780892a83fb3c24057823b123a2534356891d01b626747608283045e0ac43168281015204043d093870c0207f211dcf091d8202bc3568283056225c4117862d050202a4b218085294a2a8441587a708b6246406d81011e1617e404a95bd260209aa042c0af1e121ab4141823b0756117c4aa80850ccd117e22f8f092c86021435682830ccd021610d801d0042031cb23946124061d147c6962b022658dc2c5808488bf117c78486ad0506258c35f866792e20ac222fc6bf08bd162e2278ee70e69117e3b28f090d5a0a0c1588971121a036c10897cf105625943d380a907bb0404038892c875702bc1ee83ab08be27bc1d889a488bf0eac78496430d5a0a0c2c58667056255e40cc87190762117a38cc9ab0a9a268a333cf0912e2590a2c5cf092c8625c41d58f090d5a0a0c1588f092c8610c429c83b113d21dc410a86ef296a220c44c94408a7324e41b8935e87573c24b2186ad046208bc4e0899d136e1bb41da87630756260406982810c1e14e415689b90c7e10c44da94b5110e222444187b7118a23ac333871309521a6c4d68323063a5254098834f00ca060449e4431833255e21eec23b015e3c241ee89c112aa26744db843107571ab4141854d075626d2218cf0913821d8c37686ad050608bc06982810c1e55fc4798821296a26d40cc95792bb50f7611d83dd12c627bc06982150d5a08bc218445f93d2152c4ee43dd84761d9422f8825117e0f742c580d30e311c6e11695288e3325742ab89588b17162c35fc2ad0a41162e11782811e1214e635682832bb5117e1f094752be90f763b2823b015e08bc1ee87190c1e0a049fe80d312b90f7678486ad05061bac37689a312a60eae0cc89712af20ac211dc0af1e12069cb2183ab0b16) (ReplayFast.packedGroup 6 0x39f2348c04d0d21270602695468253013409447f1809a1fc24dec04d270923ee02688fa937301349f549b7809a4d924dac04d26291d6e026875a83ff01340ff49b38ebe5ba24d7c37326bd1a3e01e95c88163003400280b08b23168c34794af069911762c8845c935b0dd4c2649aba87a00ccad549a9855a29324d3d3ed09123cac42049a5966e2d941d88b2883df17644b2404d83de01324d1c4550bae17a24d0c2930501267e2cd85e8933b0dcc605499ba81a0d324ccc9650bde265e2eb8454932b52a44c9c2a52819264615585ee931f168c35e49898bae10ca4c2c5d90bd525d61c48f3e92cb19d49db42af81fe0aba4abc5bb05ea5f52357c6af0b264e9a3a7c97517b11d1e1b995b88ae30a94124456f92ca361a0f7c1ef0e9e1d1c393863503df07bc2b789571df115be2b785711bae26142a58551180926162b8856f1bae2ffc2ab8bf892af07bc2b7857112ae3a645f549578ade15c4a8245d1895634820fbc20d12ad039607286450ba107be0f781f7047926065558557158525fe354855d0e2d25e61b7979a92ef1d8ca684975976a2f024b8cb2715ae0ec456c48f191e62084478887d1d0525ae1bc8dc32e820d243a08e8a92cb12ac2568db892c700f49b54961acf232f24afc123062e05524adc5b909da1c2c22288de92b34d1472392fd269d255e0b1959e8477062c11d46698eda19a2496c55512592556ade883d2609254e35081391f4125460d187012e35253e0d187012aea136c1d3494d914a20b4c17494ba2ba0bdc897494781e600924a1c1df0305189631282751c6e16ba49ec0cd017a1ed249cc68b2d3e4f92496c18b283e5a44b4a492b896a084ca054929854a3a7a422c845082d249e81392a3087a4b122d3c5a70bb2175c0318024924b1bd439149218dd6153445488991d09247605d81129233011cac349158d92152c26195550af90fce1f98cf88c4b0fcc31246f987e61be2486c3f31c4d06861f981a092170fcca93490987e62482483c3f32f7524161f994c292030fcc480490387e65aa247cc3f32c0d234e1f9962890b70fcc651484987e6589241fc3f32ae51fee1f993d08fe30fcc9e140b987e602e2323c3f30c8d1fbe1f993808f830fcc97947b587e64bd2012c3f3004916be1f985ae8f430ed494047898a8a1cd23aec1f51c091d5e1de8f308e370dcc76f47198c7e3852366c5b510911afe3658e608ccf0f6455b461d8eb21d5a30ac20f11a5020610a80808c030374a4e459f8ee25e0a1f5c5b907d50fc610a83f089bf05ac26f4429824610a2000c0011ca5162e0008f148acb0004703453980023d2a22fc0011d55116e0008e7e87c3000471543dd80023d3a1edc0011e790eb60008f46872700047a8439180023cba1c6c0011e9103b61f982830d5a03b21acc3cd27610cbe1019432865b0dbcb764311840651fa15ec3752ced0aee1df971485730ddcb7742b58c7a5b02144c36f06210a163b4955684fb080c9a94263875a2f32130c3632a45064e0c9976a84471dacb7a41fda326094c7e440858b6a1852004c0091e4602120e9c2110f3e1e949c7882911ee1cbc1f141b580e20402086c2ab0705020eb3483631dee2272004c6bf01061ab414180090561020e155808280130024b678084810702142d6859f0c56020c39483832f5a1af2071c77526f1020e04280090eea08c4116862b2a2e161c0f4834c802f00047614009846208bc04294170d5a0f3c11680830012005c07182a9021a26944ae8925071a0e24102823901b63a6c4f6827d1285043607182a9002e1ab408681b5096a08e44949649121504361f0856701c60aa408680170012020c118822f010a505c35683cf134e249c1c6838901b627c413e8946836b038c154822f0d5a18fc3008281015206d4b018ed5121906d607180850cce5e02071c0e300122554118822f010a505c4db810d13721ab431a82810152032c4ba89792c05038e11780851e3a08c41178085282e00244bb810d002e1ab407183af134e18fc0658975096a07f42b289a881c708c41178085282e00244bb810d002e020c4a9895f01c60e243568231045a08e48cf410d802e00240418231045e0214a0b86ad055618ac156828112ea02a40868977036a254c1c4823906b20af44138823101a4e3c197873911ed06d610886ad01b60ebc22f82bc821b08bc042862b05020aac32d80170012020c11894170e0a1ab411689b712aa26741c483b30472468c888861b116622f441e87df18ce466c23a919d2342153cade4017846208bc04294170d5a0f3c1168017021a148415587730c560ab44c98955050a24743df80db13661c6449e89bd02c63bfa086c017001208c41178085282e26944ae8997136e0ecc4c4837908b5038e25a80cb12e9005e118822f010a505c00489770a4202143158773002e1c649af837312c1005e11780850c56002411894170ee60ebc38c8538801308c41178085282e074c00b80091322254407189930ee20f743b9862b050202a488d854f0e4e1bd44ca40e3810a254435682a9055624544cc84b50eda53ac5c8899501bf1bd4bc04009802e0f840418231045e0214a0b86ad0012254c08680df133a0aa4155891927ba269a06fc6ad04721ab4a3a85d11056076406d80e301be1f1c0da410d846208bc042941712a6005c04186ad045a1cbc31f8645050e)))) (q (q (ReplayFast.packedGroup 6 0x4e0674f8b1327f14de64f48540a6ef1ed428c4cfb875e33ea306c6470c194a9e49281a4a53b028413b4f7da54e3df494e8ca2a6e304a4392536f8c8e1d6a2b9c5730eb546e68dc915304a63fe29b5c64d2fe14d9628d82e0a6a7017c12553378d160c8a996c5e50b5d4c96386901ca647455c606926883eb06640fa5321840e0f8a98cc9e3278d4c561b283730379441e37b9106a61f1bd43ad4591aefa164426e4ad782c650da0fac1f50eba065c56b530d842e032408953099f5253247f94fb79f6e095c12a91149f6f3ea41288fb6a0bf3e4c8548253213137f63a5905e9beb0dec6fe825504a237d2982d00505823f42980c5b53012186297ec8bb1072235c97bd6451f4d37f61bd8dfd04a639b297ad39b1fc14ab695693389f7b095c1288fbc93730dec4dc49b7a1ee45c496297cb25691b6e2d085a90db626da4b0c9610f7d464e8c98b3306e62d2a979c24b00323c3a975c21d02254b9e7ad8d72a5cb108c2128f58a50306842a1475183ea1d4293ac1f1014e1f02939c4db1bd949c61cf812b05c1498e2e286b683db07b4291525587aa1f0401281ff02560d32922c17503fd47b619191d705c147ae2ad8bd0a3cb08e458f51dd936a05428e4c239288d46fe4f186b6a36f262c8db836506da2d028dbd1b7037946f6368851aa36f0ddc1b98b02a3630f4c0ff51ad8086277a5ffc54b17fd35e621e8d789ae70d2c6b9834c9d673acc29351a386760e0a8cfc9b52dfd46763e08382a32f165c2d186b6a32b0ddc1b88bcaa2a344748b5918922d9453e8a89189229d464e1bb83711a3946262fc9188a32316d4276870b3015462604a848926124fb28c3c009004912ee1ea85af1eb61a44b9144138912391c20984baa2375fd459e5119a036095c8ba51118baa1b6a887c97115d1441e3b98722a203278c3488322a1d71a5418e50cf889a11f285fc047304142be7ad834c86c70d8c1b78c5c8c1b18342d743f5ac7a0fd4ac0509593b24dea849c7670dc9422e3b4875f1bbd41d6b718ad1027e2baa830c5b90b7a5f248c34f4b9e963fba7bdc5d730bd146e1e9875b136e3dea0fdc75503f6146a82fc60d1219415e3a59056a0b748f47f78439248941668b1843722d5415e3068f5a95af2b5c3814175803205d282ac9e927c1119e2339310a0a7083cb73503fad9a33c45b0503980be091a817cf5b0eb5408e7ea916509e245a27eac4ef09e646127c6c4ef19453df665184f3254d17f62fe8f7b8df616ba2b9c5730daa16ba785cb0f06c63172698cf0b1a990bce69882f32de2460a7bbc4f321213d365118a7f155a5b0c5594ccd999a3d346a64f75956629445588a6102a629c24c0c9810a9615345594f73841e28027b8ca9b09522ab27b6c4e909e6422a7b5c12927c13da681a903d09ce40e27b3cf6709de13c491f4f67a47613cc92f4f6389da434a7afc4f309e24a827adc6d70da616ba7acc6f91eab06842a34f538c0e1d6a5f9cbf3254505d600f81749ea3458c85084ef22fd3d3e34886c09e733ce47a78ff5086e3fca7a7c43b087a498a663ccc706ae34727a6c36316793d2e91e843d24993d267e191e7087a47927a3c0090ee624043914f43846e0dec348834315ae16ba6bcc5b51af2235a251d621094629f276cced919413d06bee83849e7f170434693f89e7b48cc18590c49e77048c6ad42d785ae16ba760cec124f93ce69388ff90872499279bc71f13c53cc654f83829e5f5cac4244f2b896231ea181c30322b93c8e09180249e3b3c7479189fb027e27da791c139027a285a78eca0714a204dc5114f15a7a63a9a787c6f91d793c2e1ab8ccc9e1333643ee4f01834215122a0c6f90a813bfe0d887111749336601887af0f3659421adcd2b06b6336277ec7110e1e4b3277cc5ed070a0e0c2ea91b08ea31d442a34ef78b6e16ec8864ef38f6a145a76fc0331c91056636581588f274fe4240418d9d4e06343c94ed5af32295a761c39b05013b0618590de9ca70c2c9434d5b8d220b72252c4a50946377a64ace53192a12946ad4c959ca632542578c929d7b181c238453f8a7e1d72755c7110c353a96960921923ee49dc3ff92b49d3745d48b9871122a53a66c0283e29a2b345453d4e8b9d1636842538ac89d1712c4bb64e8384f2120273fc6f90a8d380e2d9870b1c0638721d0c3a104ed051601881451c9139f6244984085e734c418582f3244539868219147035e425a729cc89190612a46434e3b83360092715c54508e1056611c836102b1389e257859e9c4312c47464e1b907e044a4a6c94d2cd1371e749977c887f1da41098075087d252e6e3894b2131385621e939a9c272434b75496b858e25aa4d9c55d13653836076829e80bf017c02d81fe9c0f397c1404e05895228326e1c12f0d2e38ea157c02f055d361eb4d84da9b070bdcaf84d63803e05526acc1bf03fd33e601f89de9947328c67c910309da43aa67cc4e109c643c2651d10122152f363b496ad2642355a5dac0a103fd2e461bb86e296cb081c1b3968e96bb08648eb4b278616605258ed67d0d6d0136026936a92c701344b14ad7809a356255bc04d1b051c96026872495430134a1849f5809a2d724f9c04d2a75136602684d893e30134c2b49ef809a586a4f6c04d304927a6026985893c70134c2849df809a4c624eec04d2c392766026963293af01349e049d5809a) (q (ReplayFast.packedGroup 6 0x28c3668383070a3d4c03d831500fa112c3c791a3014a20cca1b40a588961b34085811100fa0e0c0518385062a3d4c151807b0f1e029413d844f2f490296004942d014a3b9c3a98bc6a34725f4087810b05c609ec1519589001210d44cf85c1281650b42ce478f8222042c19e91a30f1e07fa7a9cf530d9a114c2304f538d9a043c140844b0d9a042c088807b00fa0e0c051800924120a8c2e286350efe3d4c35b52099dce1d4cbec963924a9453e893914f22291b360518009012e4fb41588385062a1b34904827b251f562424252098012025c9f682b1070a0c543668383050217144b2940d2e1623a4ab446cd870600f49d18279233a1b32051c0a307093b06183978a87ff3b048a940a38146112c1ff8383263e32f27bec5af08d21832424c03d2746383240ac4f322ed0ffe05180970012112c1c1884908a2114c2f185e5102a00f49d187c1153e16bc7be83fea0ff56dc5db4f7d9efa4fc21ffc6790cea196c21a827906460ce4939860307fd205605188490cea41fca5885e508a611441c1844b086a482421a838305c6002440a82811eb6182c2ce52098cea0b8c904859c94ef2b241d88a76a4130a0419182c71251427e1658322a0ff0a944244e33a96a2cf26c8d09f2f8521261c180a327da025c004844b086a0d3c158953d08a2114c4248485007a4e8c13c92090f8203b483f94ef053e49cc3a28e3305c6034c2c18d908b3b1674a074849933e114c228844b01460ac41c18009086a259413f827b1092176483f829f03e607ac0e18383056209ec83f832324e654f431a858505c60d3c6c8cce31e9a3644a075209a7464822933c4db0645482615893ed012e002401e82790f8203b454f87fb053d41fe9f68097001200fc9fa83130f821b3607694ee8b3b1674a64916d230245ac366904c8b3b458c947907f0b3a4a8a2e8ca7f0ba234ca87cd295299245ca6efcddf21f22b242568da0a1f312a425a8aa698df31bc87c88d099b7058466d478f83e20d34149878f295d028e087885b014545bea64916f09ce45da051c10b00fa01ec0048111070a4824012838302a20c8c19b81ff0146043c228847ca1f312a487c5209936a049c191494b9b0a252a877c76d0ec236f2840d2090582499a81ad0ef210206c481a54b998162f2a877c1b3035a43ba217c41f085d52d650084ab1669528e4948280a1db4284876910927d643826c8c4ad096a2a946c88db116a92ece70284b51765151637c8544a93b0c1463350578ea6415a580cb010379523644a85229bbf2b346ef84ab1b494e169dd875a824f049c9c24449a66211247164ceb86be33aa7c6c2e12b4216a47154d5f88f6127c6af4f7d807a06fc0e0804c99473df465184f11f192c061bb8b00a7634ec471653718a7e4dc28d8d7610d1a04ae095812723620b6a1a9c3531645522e5a28c85026e2f42987c777261d3d4eb9589e28c07180c7a9547f97da288c25a8beaa8fb23e47734a4fad0a61a452784a914ad475e10b91d6a8f30bc41839132a8eb323c64f84a9194151ce1ba97249c0b283c7028a0496030d8458050f9896a2a6a0fdc1fb0ae540be1ea902ea10f49e484381ad21f151c684681ad2209518e94884e32531514638881b33059513e04b96ea8b4b16ac2d2544396ea0d7c6735437933e379a219c6d70db23d6c2328432a86715642ab8bd8a863065c94e542da85a3a7a34cc7530e9a1a6447c542d8bb63bba4cfc5a3133d50ae27092d299db0ef46765269a4d253248ab5427845e04bcad0827300492ede5db8bf107622f12a11ca7f26be2ab2a10d2a1299245fa67fc4b5095a33faa0cd63d280a0fca5f1cbe3145212ac600540fa52653248b8540b91f2127aa03c53b08f90e9e16383a727fb1d2c6b953ef9eb624124b0d3312efa25829f6c01527dd2c5e58b94c922a14fae18394c8902b025c01f807f120a2054b3542af887a0aba4bfc3bf12fd23c62a888f0a7cb083cb304c1f840e307a9eec20d30794f4e21b9188887f12c421f4f2f8cda3cba9e8c5b7174d039e073891c8de31dbc37842cf8df60b3a845c76721154d8e1049362a79f1a34af753c38ed2503a95ec4ad28e149c634a9270937308dc4dc442b841610aa959c2032e394ac61b09866983f15a460f46618ece19826cfc3bf1b3d37c62fb8df0a5131d9ca284d938aa6364a6a2cd45197932ce1da8cb299c30854670485b8012216a8ffd1fd256247649619189257547ce1bb8a88a3e34cec12096faa3b70c1418390d685af066c16b5151a5424a9427890ec87ff45448ed85b507fe20d445b9349269e47ca8edd1db257a4acc962918923fd45468f8928f238e4a248c49292a257568413a96fa999744ac8a891708c1b002430647478e8e332c1b08d36978f59ac92a4803a7862f1c1dd83bd173d0dae4018b3d06d631ea401c36506e22c3a195c32b10060b0294fc3492e321f027c6c4e51f1a4a7a9e4c37306e22bf29e2c37306e22d6288dd11b06e20ddc6a64bc798f60efc5e353c3980a353c1dc8cbaa78334e41df8bc4a7631a5cb4f934ca7370d141a582311eb52416b8c8904a7130dbc69b4cd386d20d9c5b14cc7998e0d446694d1393d21462666cd1319990b5e00482d707514e1609581fe859f0b3c1d24e499c92544c9a74ec7859a0e8a637cdbd1a020ec469942d784ea0b5c1d34c659d8e3192131c26318dd) (ReplayFast.packedGroup 6 0xaa41e888ce9c57501c71548cf85c6233c934827f28fe18d481a91f31d825084a64870f230538aebbe933709b9339e6738c4d2c124dca1ffce2b07fd3b066208ab31b7a27346e04e2b9d8245dc184909c9c070dcc5734d31837a2c1c1ba8c729a374f1469583771c051866a7186188a931be42a44cc79ed23db4bfc9082990b2f542558bce86bb23c4c27435186a206f463d835d18b931663b4965b18171da436e4bb58fde1c8a1a8cd3106a20da46734b638bae51aa4f8d6670c35254e663895293df027c5da4953837a31641ae8c708de7048c4f744bb96c62cdc1b48b0887fb288c555855515650216276870b0109095633a8254859b4144a64908284ab121412a82ab059a23bcb4d85250bca178c8db89f10ef2002433882a5097616a4a5d80d124c2545c7a142cd84aa0b34292969b04f219c415589f10ef2196ca5d80c101a21bccbf0808907fa0bac9ad89c318150ff6292969b12a63d2cb3f8f490bee4d7497a83fd1a35254e0de8089160a2e54642910f26023d4c4a946f39ef21de42e086b728d6038c2eb847b30ba1bca166c5e313e21de415286710012179471584bb0be60f5421a865b2976462498c82cc9e1f41fca6492f49c5727c412a851f088e17942f1867101521de400494bb01824624044826508f6161cc2e94c303ce3c3c2d489e91c5553be2858ab69e773fac79d92389f2f10dc7cb4c0b91de346c6054f2b9e56292a930c0c101a2241292ed6a324c21c3c92e533d9ac22a642558d7aa1d70e7499e5011886e404281dc2131d093f8e875860c9eef17dc9ae4f679f3a13cc8144f639eee40ea042c08511bd29de53b8a849e7710e49214e159ece431c7b190d69c1317dc70449f193e219d429482549a374bd46fa8fbb1c2a10dc7d38fe3181a175c79d4d159a2a346a79dd46b05c63ceaa71d343080549d60fc9274a37b5a6c29149f1a37a27c2980d10f2dbe302a8dec67501a6178c2f286710cf20a9412a852308fe0a040048e9f237a4fe24f8c2ab0cea0954291969b11de4c040448675090a19d412a84470bca178c33c8671086a002432d80a90182034413287b5263227c42d785f305994c06155867504aa148cb4d88ef090a462633a86790ce210d432d80d12fc237d4887870523e5302e7df93010bee302a8a0c205141944fe109820913ed2c0646c86dc86a70d4c5804085a6860212889c02f00763e9a83fd13f224a450c889918922810b36980910f2dbe41fa0cfc19f074a0b341d4802529bf07c40f98062a9bb0a94b3c54d580121fbca0454d3854a092a689cf7b0b5e24346894255b0ee09529aec5b726ba4ce2a68d80d166e0ddc69b545193d2135a8f9c9e31bcd46fe8df837123e546fe50083731421380e9e28b3484eb09d42d7460d863a571c19244d38b6a578c202425584aa0aac152865b09a648243068e03046918362f685d7201e464c91c8feb24b216d430688d689a7134c2e182551c67505466a44d384aa0aac152865b09a6380e8c9900f2cf22792269d2391fd6496492590d10b6a10f4269860d906a22dc9a491e90c0f09e424243aba5862ffc33b42558cf219c42f185e507562cc430682a5055a002415588ef09760f5430186070b524fe48db82e30a1e446c32d846508d211d426b8727237e380c12a92c5258e4b043c992c29c07409c80f902520521e4e2718e0284ab095471989810f264b5a719c4ab00e24f147194793a3b247f4941908d06864f341c492208c1b0a9433c86710bc600242f282ab11de12ec2d491b70bc61794004840b0f26120430680d312023d0a97ec25722e10eae59884430cb63fac92c924b2486495c1d5847520da03fc8c5d45124590eae92b924b24b212049248279091248b48f4871107563a5a3c9c2790f25443e7df92f50c3616d497e4b31854a1154b3c8cd492e325c48878b43075e2cc2605d1252316094c7e14bc798162f1a99ec6090e05341e683933ca99b1724ada54c38b5e444430154bf884a018aa5ec6f90e494d8ea5e9362a9734514a649238a96b127c07994a8a6033efc98092f4a35727642d74cd593ca46aa15accdd19be0ad466a54af8b865032a26cf5b06953d0e35b97e081eb195c07a422b822e08aa07ac0f5053d09061208f42880f004420353f5ae464f7a4cbc997276d4f066c395a0a747268c2f75295824e0b8292ad67908a948260239828a34f01c41058dc4963f0d8458f51a38816031402446b184a6469a355c6b10b1a1aaa7e6c30724553ef624680dd289927967de89e49e773e9c7f882f506163f3479d8f90a0ff3fc47a9d1b32295017e02f94a8849b4cc497685150a2e177c1264f3d9ef24f1a0b8c50f048e59e4124817130bd27964f28fb09a0f341c8ab82fd23053ae679e913a9b1f049c16f435393160db41a94d3991f21262661d7b907c65d746ee4bff9bae155c5ff4bc7a97233dc1db8d548b2305cc2c88448976f3ae49e08c748147028c1ea8382919f508466194c91b1d20cea9e87348147028c3c7c0870d9b0ab42f74677a0fe2edc4678d388cdf3a7c140459d9a2e35ac1de8bd0814b274c6f340a3814a028c22583850cde19dcac4827b04f20b8c21a85e30bca19e433889e327f2167233bc2ad263d19be05180a5070a0c541c182ad012e00243378281007a4e8c03f919d2cd62a7c3a1874b0e4e379a337c5c50c5619bc33b91be814b))) (q (ReplayFast.packedGroup 6 0xa7614e8246953b3c5c54e4abd93022af2a88d2c3258e138c9605509802a56baa83c2dd0a3954163498514aa03251c24f526fa1b20c2c93754f5a9ea29642588cb6a9eb12cc2578a56a9d70f4c16c4549834215229bbce392ec64dda233c025128e119a991d323150d538e8a981b32091530e96183ff1a8951e60f5931aa8c70b1c9fe83a4a8970e74379542b837a5b7c8564833888e20caa10c49108c64fca991d3231509017602e80f6a06f06c40d99036a81f1c7438f909493db1c7438f89ec920f241c0e1540780e237129e2cae3144e30048d38be097cb084c5f28da9180d376e5cf8a17096a2e826a2cd451bb52af65568ac90aa22af2370c7690dc14eee10d9466a6e300bc01c8f8ea2cb136c8b28322a6b702f406680249d630cd475852df80864b7c97d933782420e8a67dc49b093203ccbed4ceda7ce3aa42d18e7e98cb01c457c474f976e089c6028ca2838707cc0f581c2873f0cdc19c839f0eba07fa166c1b30e1e0b32131c74f19f633b41c383b70e9d089e63282270cce098a991c4a9096a29f2980cd7f1af612a46b04c658cce319411352a5895a349a5aace0516aa12b45b9529b847228fa8f6c63f1159064e0c991eca4e7422c3b1876d1bc5251e0778946a3a746d41298ff28893407412991d283eb07d42249197276d28862548a20889307d438f871d089209fcaea9094a4e30aa41c2520baad20e0a526ca4d096a321a6aecd5d241549ae1508384a3370c1418390f0a15b320465793dd1629358e0098d629b2342b47cd82531b2144c63df86151c593f467e8919b04a644c2934d15f2386094c801526194fe288c1d78a70a41b29fc55983bd1445473600482171212044a8c4c0a70f693f1e1298fc6a2fb0ec4757496792ce0e0a887c9d9276d43e65848c75129a327a876d2c3258e13b494946958d2a55121cfc1ff073e363a83fc7c10699386e876907f221d07d60fa8449001209ec13f90f90b7e5034b85952f070a0e0c18982c900923834158821d1c3543e60fa952f0892002413d827f0b7e0e0ca06970b0aea43e28bdd161267145be82280ff22a545964f493e6a2c3308c8404d9bae6e5aca6cbcd971b35443e8b09168a1f33d6c1a681f92f56266267dccfb1a3d43b68c2917b22c9266e7ad899a9f03147c2f74f43a2b253249354ec1afca4014271900c8e571cac1584eb5994a153464e4ddb993e2e642ad86351949365e6cb84ed1e85365ea1592a4996b152c2ab8cb493330a7c15841f583ea26625a2cb4500e22a3a4ccc44913313016749977d180935166a285590aae18d45d24d45973e157431a8cba980b0e941d186932d3d2fc625a8dda96ff06642a1497d92fa0e0a4decc050aa22fe20fac63503e914f675a853c83eb07d41c185230db205cc1ea85290efe09fc319940d12ca111c6b989d92776501c716481180e21eb20fac44903ea26623f9d169201a094c8e64715a00e471c1299162856b3b049918d970e1e50820fac1f506f20b8c1f3827b069e0ad43f983230a5210d429182a907a2002413f860f0c6a18cc3138811133e2594b85844713b21ba44de83f90a3a4b8c38a90f922de518a38acaa51bbe422c35082cd0dc6236c45f87150e2606cc2ab88ce90231d2c3a985728fe70c4c6e38ca2856b0aa415081f50fea0f441f38379089209ec13f86350c660ad22efd679049240e4bf885df03e207cc9b8851c856b183c76085290a460d3c4cf89652e16175422389d90fe60c8c0988811211626f428e82b525c6080c21149bda80e4fca15ac51d07f2056cb6582b4902330fc5588dbf139a36ea3f9c52305660c4c6e381cb07f2108c15a8f81280601c44088aac8c2b443cbbe4423a8fe1fca0fac6270c6618d415083e705520f941e88449001209fc21183811eb607d40de908b137a18540e593d725c65034b8586f3069926f63fa8c9f181e3b648768ca083eb0e041f383e507a207d42f7940d2e1635144de8b5d01124f5c37941f580123d6c1f383e50bde267ca06970b1a8a3b048dd83bf17e207d40e4461581122c5cc308f8115a62dfc5cf86151741108e15083e707a2148c1c0842327161efa211c5290a46002413d84231c5a5234887ce932699108e31384232d561a441f950eda9d659a229ec249207249c44dc412d825a14f283fc4ed09c245f27b6cfb505e23e925f8cbf10fe911260518449273e114c7a44bf197de2f9c5118bf11ed31d7c7864f4b806a41226cbd18329924a926aed4792ec92d765ae8d5d05e2365a6aed22305da460a5aed287241a0bd48ab48cf97c6289c2568be08893112405142dd8e961d4c3aa8572825704ac16e45ddaa7a4bb407a4449889210d4a2544499e92233c224859186f2028a224c0a30552233c9df93ed05420f9c1f2827f0c6a18cc313844929621aec1ea8d4521da1644a078ed91bda5c2c82a459187fe252c4de87f5026e51fc5ae8d5d133e363a224c6270c66002413d827f0a4616442248e93099e501c9a683f3205e17743df472b81ea4bb43954f49a896028a467c0a3119e512a7a1c4e32535371e6e395a0937b49cc4a547f397de2fb45d58b870fe6288a467c0a3119e114c1c082e3281d233e1f382a907ca0f4446789bd07024fc40cb8319033225944ec8a65277538ae8ac9099035e4112467c45307ce0aa41e8827f07024fb42df89652e16276471581cb0542) (q (ReplayFast.packedGroup 6 0x35146764241944211cc205827b04fe18cc31380f50012090448c93bf01120554aea962b0246233c17583491d4a08643958a4e848303d471a82fb04824e7c150903713162342120c2fb1c6a2884239840b04f609fc319863501ea183c00482b1236e0a0c24e88a30482194c1138585092250142fe8e42944309fc31980f5086a07d451093bf1345288671a82fb162e2c245cc898b1cc20b64a96903491a3495c54a8d448adf23442b78f708e074a0c3819286919f480c55081ca8483233cba68a4f0482492a233c42108cd286e54e859b27cd25ee17d930b05d5233e17d92fb05d51fee17d965f05d50b3693a944c83db034cb7f40f5859a07b400486270c6609fc13d88cf2a5e0ac41218325063a113c71c938b01ea1cd46ce87fb11d3267c30647fb85963d6c1a587fb11d1233e13d827f059a516c901952f0e8a0ac49c5829e90670dd4be0442188425402330ce530af9091612283f2810720cc84593c51ca616043308ae501062eba387c37712f5113e20597e085bb286c5dd84b517710b3622382dd04f609fc3198627089e07b400482cd081611cc29197e109220de41f385f92a0d0b3631986270c6a0b7422781ed0c1e07d419282cd27e210d41718fcd064a50342f4899f2e16175486794211bbe4bd4a64914b228e1c3c89d42cd864a4fc419282e3086a50342f4899f2e1617548678ec1119e508432a8aa51bbe3edc1bb8361059a38145aa8a5b1641233e004896b289a07e424f8655154a377c7db8377076e381467f8b2c85bb111c16e483398062f94515449183e207e48c443499eb60d2216ec27f089e07b400486350c4e18cc121877f064a0c74091852302a238e416e840b1066267cb8595cd0c1a4d8439284910e6920ceb4d8e2d23e20ac232acbe3119e12d432a469585b206cc0d890308cab2f8c51088ce8bbf2fec2ac854b1a1d15be25a856e889f148c0f6800901a6195410c869503ea0de422784410816480c97181c900c60f441f382a10bbd1a5632a821901a6148c0f680092bfa1d0c192814d25c63c640e487092f2119560f68e3501a64b8c901982704860c740a586270c66002429186350efe0b74069827b056219540ca8c6f004a371cbc846558a460ac41eb827b0c4e18cc00486350efe0b74223851d1b8e1a5c32a8ab68393242c0e443a59d8a421a16cd0c5245e06bc8344241837a0dac53c8da91a6107b622681ec823f047c28e41ed94ee07d413f81ed277202246b182b12c8e20ca0f6ca7703ea10d412082a103da40dc4c58fcd149e02240fa95fd0e861d1431985e9133e50841d241ed94ee02240fa82eb04820a8413d8a772bfa0b643a09545237a59e40f6424184f629dc0fa86330c6a0024158908501121dfc15891b7086a002412086951f9a177452750858c6a1dfc13d81f50c660bac044824185b246f414d824085b3048c16c5029a25a48fa7e6d143299248d234ad33b0a450b66b2f869505b129de0fa8635086a09ec13f82fb14ee4ee48db81cb1387270c89d94c9244d29de0fa82fb04fe18cc21a9029054240dc4c58a77281a114c71a92f51f9a376a81bcb1113f62c3c4e68aeaa05307d421a91b7056229dc17ec2fd149d3f36a648e609d7303440244349a4ea0d22729c20f227d31be93a819529e20092181c5a30da65c8a17ed8370a450bee7298c6f05f60c0c84c42fb85fa0bec8524e539d72476c8a58309212d073601a81cc9b17394c6c582fd0602454a78bc40704953b06a068fba9ca7362c7e691429bef09b49974cd7a27654b49134c8984da3012637c2ff05f20c048734bbf98e64bfc63e4bb79d824ef24e1c227176e30144e148a3a27643148f19233114648a254ad25b245a0c248684a7998fa0dd45884a77a19a493c8a18b272469213e6448bbf2de642823ffd20125a64afc3ff92228487090c2f74751af3a5e3c53c83af1459194e0de8089176e50ac8568f170aba0ef4b05910a848707d422681f5048609ec329470389c649fa329c5850b0607ac3a282b1295e0a7a2fcd7630b8f371c191424383ea090c13d85c7260e11cc02382b10506127454a852919ad0eae20f865309310e9620f8498859f09fc0e5894b1a8a530c1d2908d220a06b46ed4243870a18d43bf82cf048607d413d832308164e2c158838305923832121c24307090e965ae8d452505090e0fa943b0c6a1dfc1678243062604c40fa840b0c6a11cc13d827f0012171c1a783a502964b8c9018df7262206545529419153a2dfc2fc83ab1ff64a0c83b80ff157917e62c883828757377c6378a770d4240a407f9090874b0c4c0fa840b0c4e18d43bf827b02430e940a8933708e60544bb181210a861c0c05a910e874b168c9db42438c6a1dfc12182cf8e9a1d64887424383ea50ec18981f50816189c31a847304f609fc00485c70b960eac16783a50746388c2d78121004a090c15845cb85c6102c13d827f0b8e052c9719203032a506454e8ea4832b065405343ab875616bc2e585f90a564fcc72945f9a3be4ad48fb9171258e48641f785f92b7a16ec341884e87571dfc3a89277075633ca729d2c3210a49dca8881b31d391d462d1875126f132268708e5322ad2936a7a8a4d191133ee24e967919f523e647c93109d8b40dc7624f1797362b4c9ee8b9299db441496c84eb259d29de53b8e04953b3aa40cc8cec94ef377c55e8a9d14ed) (ReplayFast.packedGroup 6 0x6c482815511de0b8ca5c49038e4e18d44e782810396240c6da82b1052a09bc53285e91c4605340a592e30b4d240e393890314c9273e39385e90bae17542f7899f039625eca95843100f64fcc4d1807b1c52148a4dac72b0bdd25ee2e180d312f63b5c0e5497b81a625ec6da8727089a110c31a828110b60ac4138826f2a7a072c2e180d30012011c53284811c263bbca8f92f092f718d406982810e4e09ec13c89778e52240e7118319039521ee15294a88eff084408047278c561dcc00480d314ca5e2490195170e4e17044ea87ef0502175c1528e9f09421dfa3f8d19b1d451dfe31587292a2e5ddc4ea8e3501a63e243acc281285a12023aac2ab07091cd604382548cdb390c0ff46219fb63f3c3868fdc85eb470488a82f523310e7e9f08d9682570e7c095459b8b36165caf344d58ee6170438e86210cda3cdc8d54321864213522eec26d0bb91a260c594528a5f0ab404343958ec6046c4bb4191913e077ca37411b83be515a049c37107c501ae10686c906ea3802033c3750ece1b2431f80db04160f3c0b1856b2eae17c4413882b10461edc43e81e51152060cab080930a5e046c1ca806700d6064230ec1632fd1135628f841d09aa51e424f41db8d921bac261956110f621f444288ab03b6507a2e9c76d095251749444321883a1d143a9851f2d310446231847d18da0eac20486f880f701ec22586cc80fb1a342d7407b855a044419080b500f601f4ac4810f055a121423082a90146174c13d861d0e6a1a2493147358efe443a30ec32505f61d3c6a2942f28ea49e22e9d589021e0d4e31a8484868f48eca649146864301ec08781ca859b1704b00407b80f602d4156811080f70aa4156807b0223114c2f7407b864201f4156807b0ba6042e21a85ee80f70024088810f054652c4051810b136a00fcac482ad068e17bc2ba807b06a600941668e9f08d60a042df86351e5e25947ad877f27090b36bd285bf04f60b322e9c0a306420b8cac488ef29710d4eb15815086430c8401f807d2b120444085810f0012358c1a983d107aa562c2168c6112f639b47768ee9086e5322190c07d2b120444085810f0012358c1a983d70eaa0c821a9c9b519f21fc40cc873486433c146b194b1007e01f4ac481110216043c1a9890506423184bd2827b13e60dec2168eed1d763ba49e98eea864324148d8942d050217fc2ed832086a70ab41f486b886433184a328431044e3b8c4ef407d82160ab424f96390d9a3c1430e953d2962042c24f875300fa2414088807b1206114c2e98759055a148401289b506420d4c4e74f058552028a705ce0b29491c66a3d871892f70b8c4bd4b1d8b822c7277cc6a12e2e5b226c3cd871b8d0bde17b96529db70cf41244e619cc22c3c1068c7a9d8b415c1a64ec19d825564a384ec1a1c241dc0d792829d6b06341474ea588f21ca2751d26f22993a7610b8ea29cc3083c10a8b029caf41747c582532099390e2868f6a9c771a44875875a9c47267c9e3475da822424a1d0d0c9248e13ac92040a181421d7430483a0817302e40894895912a4cea702c8b7174d37f62a98dd89b5341849cc4d95889a60aa6adc5c91dad34a691d8edb21a5263e2cb898e9a1f4ec499d4cff982e4a9a65ac90d0a3931be21c90f297ff4cfc80a4bfb9eda0bb41838fdc888b16e42224bf1a3fa4a0c91092d722fe4b3c0cac5f703292f9696b92d90e1a4a0a4c4c3f113112a861f88aa104162a12531c6cb14c52f8e10191409777146c3794bb9a322456a58dd4b124a92c5e33c860295774a6c5334aa187e2262459e4a9d9ca63c7a54ac20b00e209743f2818294ef107469c4a25a046426a510d3231a5212d49524a1b957612ac6ca49bd841a0844503498984263dca4bad4eb1ab52486b098ad8920f2c6c59a41fb921a54140fd42d7803e0b5c13b48e98aa22892389c75f0e2523463af96a4919f0844a3b810087470e8c7118e3a91470e0c12a409f84ee4a7404f9244823f0554ac3811e908b262422a483392e201c43a841cd839a2f7a3ffd35f10051cae33a86350106465c4b2441f883e502a381c54b0aae2fc204bc097196a32ec2a88cb08ca70bec99782ea86b720cc1ad463386de414a313d50b05f5189600489068bfb1db472b45f986ea4f722e5c0f32a6d0a7602d829c892315dc939444f87a24c3a1fac0c723ad0e961188f2286931d7cbbd42d18b360fd2167c5c11df10ad62b48920848b0fb442242438ea637f2120c22d25e5071e7828624832b0bb44ba4121a0b245c207ace9d17fe26f204bceb5193d020e04b82410c1e03d431a86270c6609fc13d834f03ea090c1bc8473273e0f9c1f280830626102c090847308160b8c13d827f0c6a002490192e3038e172c0e481952a6e50642b78aa51bbe286c38186a10ffd020e2058e350bf2091415a83a501050ad62b786551bbe15746764245864600242218d3909360b444a34097848209ec13f80f500120c9418e8123012e102c239844f2c56480c97181952832009450d9537056a0b3ca8188e90c66189c165824505990b3e00482b118de23ba15ad24b24a2495c92d84e30add025e1208325063a048c171827b0c6618d407a84350bd25034b8585d50bae115404b93f1007e2414b158e0d1b8e365c15a424184f609fc07a8a21081609041c283e507a24e7c4678089059e530c42786151db2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bb61e686cb2cb12d1e0388b469db73b6c83b4cdb82c6336a774c9cd15a1289e105820f144d15fe25a876d0afd34065388d011a0627346104edba1221c348474ed599da13c427292d29d23081c4024c6fa2a23d7c27792d88d5f1c342d986ae80ff01ec03f4445888a3a423c8c791087a31ba3c8cf971f3101e607f80290f221e7403c800b26b13b3e38685b30bee2e9c4598bdd8fd61ff45ee4cf3887a235a5eec68317b92b0e1fe8a2d0aa62b0a19dc33b207100ae679909d00563eb2407d669113a23743b4880f0d96279caa64ec791823a8e9c7880b26393a8631f82909d2f0d7c11c825a9ceb002448094089cc722c496e4e45866a4f3a721c5b7267106562db81949b43001499c42c38612045c34182c28ce71bd43398da085a316a4168442988523d3a302c6051d4510861068092803b00742104da18eea24924bac5571b411d4e3a989748213016c084419b83363b1a550caa1131315dc4c44be384122f8a71ec07b2619039e03d80e686f7002411b837b0ee64dba0cfc009033d357e0f98d5e998750fc6614c959c7a4dda3b1d4ef20a918662da861885a316b416842b58ec60ad2210c0110841072600481c8976b00245da4c878dd6153429840238a6a008cab04c838c56038a4d4cc871906325425589a89b43083c742473f879a1d7c365873e83230644a6746df9ec21b7a3f7d07f07011a561018205040e2802317cfb72fdd0b6634a82d920de06b486945738c5e1fbc2b944a5a60212946d284af1b412d9610683b92ffa2d9270cc107274219a2679c02d006e3e625a4cb47140612d45a442638ea233cc25882628a270664231847b1cfe1204289888a9beb14acc374cb59d2e4ca472149558a5a25524faccb51f4227d486b8257214927d665a8fa113ea42c412990a49b0b0aac05149f59b0a0a944fa4d858bb2092419a80411b0a443433a827b1bea386485c4d859b0a1764124833500820c9ca54801b2cf243d476d822d196a3e8473186710cf2275c87e843b214a252c01685b726721f5c3ee87fd10720b049d6910321e2170ca5e49f59cc60a6c14990b91bea0e1c4fa8e19008137d66fa938b221937d67228d85a14a32d47d0802d0bb2092419a967921ea50342e190f10bde37d441d87df21ce36146334e458c1e32d47d08283052642e42fb90a5005a3bdc13387eb0fae4ce4171940d0b36252a4fac3351cea391400d89f50cf2503270cc38921cd2c5e58b85749beb521c21a844d275a43c2675c2e3070932d603d931f2211324e76a84a70962324a22ec83d0f06013c244845d082d189e3da8cb4885b10b4814925e885b10b492984e7247510b689684e3246d0f561ea8ceb16f90f561bb83611649024606595dd01225624172d5b31be9024613f8e191d9e196c1e983d507a202a4216809105ca36a4ad98627063a319c63087d91dea3d9445b8ea09d9f0dec11b83d507a227cca1d88a29d434d3c70e93491e8a3a847674e1981963ba470c8df49dd717dc7814ee9a7e23b8603d8ee1010e1cac14081c1037e258e4b18ee393e602d2770c27b04f24a3a76bc2792a060a8413b4ebba4ba48cc917870b24613a9ebb482ab21150f1e08b81b109de00e41e3814693db171426a89ec9ab35424bba85292dfe0154029821b1ab10e8621d83a09d470a5c32c4e718d020912348cfc7231d04ae348812a9cdb0bb4a644e4380663a9a71bc5f726ae4d2267cc3cb19f138a671b8f5a82eb05d44f749b98e961d0c4dc8eda92eb1d0c19c897499a712c46694ab58ed60dcc55a4e018796154c67c491d83d207e448e4deb85461caa67cc6ef0ad239c2344c077041a1dbcc0280928cd7058c10185530d1204e43354cd38ed201d49fd86ce92cb02a471746738ce616fc4ec85ec8bcf17042f348478bde505412a441380f6112ca7d404180823f7403d931f2445010602091a504a644e2020c413054a17bc4b285d908260a941518847244a01047ee91390b6e10d446b94af242525962ec8413054a0a8c423922500823f749079139005a0a4c8f085f70b6e0a0c418883b106a1fac3ef88b704ce4ce41da93d0908f1cac8e7404188260a8c02092250c3f1cac043404188260a8c02b829323c20a0c020920700fe44e401e803f20ce430c17f93a48083015c7a48435014644e415492d500fe252c02094c92425104e30f841320ce52a400d81ed0645187e20990672952187ca5785ef242610d442380d302ad211e66991388c3f0aac1c291b7240d104ea588fdd0826176430f89652449187e1719139287a48743ee88390f3644e42db94b11fba00b4b3c92152952006c008822d08764ea45ef886d23c2484c90b94af18da50b2209d1390c3e104c12b92068c3f07bc912828305264784b1f921c882707bc05482812cf24854a54801b002249c40f79225045a187c158865b18da4874a1680ff0876104c90b461fa952016c2ec8edb0c3e44e477083e507ce017c0508671108e17bca579213086a27040ab8cd392965322636c6712a0127ce03d931e939f18b40fa49998b6a10f430c497b8bee17d48fa4977807200d481e44bb897625dc669938892ef06f41ba8c74927b1464004893d2c4d0fc61f883e2920709e44cc47278e8637aa0aac0d302aa170453241558e4e18d44bb87270bde240c22981cb007e273c31a82810bd2175421a940d12f636d415892d504de) (ReplayFast.packedGroup 6 0x3ac06580a3022510861518dfd07b20ab45798371187a39ac41588a1135a310403d80cb1cf230fc13e894d2af210824d6c2a31bfa0ab45798371187a39ac41588a11c4e30ac10697f3187e174c4d68e7d185d11665af845917d53ac603d91a29d4300942688f008e5b08fca5f461d841a058c30e87b30f6e21e4413872d0a0d39f63a48c369c773284a4d8dbe9bfb0aa41518c269bf33a849c88f049bef147cab24dd7aa8236ea6dbca2317b612ac5f546298c522ea2280ce230ee614024f6c00913d9363e31a85c30bde19c46b9c5ed090217544ea94a29a2b274c3ba8a651ae6345498980132ada18d43ba946b0bde21dc152950e9ae736542c14d599b7e37f46034d15889a160a25cc4b92815344e2ec90af0f7e07a4292931a99db06241cb4be9a6ce0e5c0c48be899a33b5467689f509c643fa2b9c1370161024604885728677024419d404d8122013265ac0912529318e04891dc82eb02440ba4b1781222c5a62bc0911ab127b604889ec93df02444f744d581221352095c0910255307e048919e97a302448d64bc5812238ea5ddc09126a52ec60488bba813f024404f4bab8122443a5d4c091281d2e3e04891648ec702443b14ab7812242524f4c0911a25278e048945093bf02448f949dd812241524ecc0911b1d049e04881268c07024430149d781224402490c091156d1c96048872489b3024426c49078122278a47dc0912c3123e604889de915302444ee487781222762436c09113ad04a604881289037024447d475b81221d6a0ffc09103fd1ffe3958280829f01ec0a7447d88c6066423e8481217e0712336c0910cd9128e3ff84a31a291ffe68a84b12c411d5e6d98dc11a6a38c45f646fb9ef2379a07ac0f52aba375ca708db6899313bc26446f381225cac4f446c1812227bc13b46b58416536a337d3ef11dd0bbe17782f113e912561c2825487371c3458a429781220c4c09187530d6619bc19b827b04f21ad414b86c1133e15d4997839d07361d6c0ff970b0cb2170c24a847e8d830244338944b13ad1ad618992710cf20f9c4cf8df7056119be189866f07ce0df2359c3e507090a5e048826d052e1bca339d5cb050119be36084290ce2267a333c2b32d6d191635986b50b5d128604887790ce61bd42e0902e885f2ac46df84b51b750fbe23184a087db10bc47c42c5860a00dc40d41f585da4d420c6c64b2a7a52d2058c20721b2170c05895a7040e436422690e08163081c86c9033016256247c940b1a1be081c86c80b1092e436a058c0ff213207d487280b104ae4314032905f287a00cc10390d90b86063485a82c51cfa4372162c5d9058a4fe20c6c04f07da03fc0fa90e5213202c412b90c5287a0b8c032905f006617dc9e6963f031a0e1c1418eb121790b1604885d905264f7c74f89b9066a1bec4a589d726f502c603281f521ca4264019820721b2170c2db87d70fba1ff43cd90df01fe21b49d480b121ba42d482f83ef0bb20a4c9fc93df1d3e19ec1938335070e0b1485e4207a1c2081c4f98f9285af00242d782770df60b5a103c207213114060489318899313b44fa4207840e43821f7c2572189081e1f78207088e53742f743ef80ca436c21c825720be43142ec94c905c60e041c2833505564dec4a5424f8b86175c22185ea840f094c85441f5a1be07d413f903283eb081c86c86750b7e07d413d90c5216a426404685bd055e3e4c03d872b130a094485442078cea56249c5905e8377122465a41b1812227b458e416782320dc403d83d90196046410682ad2e925ee441488c510464e3c151824f0c7e1dbc0b38e950362097c14780d50cc64bac0dd41b182320ab4ba481671d2a01ec1ec80cb1cf2199c74983a90e96081c06a92eb10064d7c0d89754840f046410682ad2e925ee41ec80cb0546093c411938f0cde18fc33393730522023c11b8d7283773bfc3ff41678cce0f6403d80cb055a5d2408c820d0546093cbdc8823271e39e4337863f03be05841478291011e097c11b93fd0751046658a83bd15a5023e047811918ae0ef46314119877e0ee4668408f97522e3c1dd8bb08063529441288bf105620843e388230eca081c1e485691d1e1bac0dc94992f461d5c9a2803107de023c9a7868102323924459883d10ca391c26480dd183e14040b388a90f0219144b741458aaa1bac0c58207105620943e38821117e06e40dd94970a6a4f5408c81448f330aac6134695808e010c2424421855a2fb45f78adf06ee1d9c5e28421104e2374c238be70d2a2fac7c084608d2b2fbc56f8377055a2fb43b38bc50842209c46e984717ce12bc2548695016e2f445ed83851756107407597b111291a5656f8375041e15dc1568bed0ba651649af8bdb17a21d2407594812fe6118c07a466f80f65eaa1ebc3cf23d90e8e004827901a20e8a1e9c7c910ed0f463cc961681230244771938d2bba0f5c1e980910cea19bc24040b587de023c7ab40918122170c05a95a686b70d6c4838b58816b024422680b485cb1a54bc38920856f1b2c370418d9e2a0adc0c6409181220f4c1eb82e507a219d41408e9f08fd045e08b814087a30f5c1e8807b0561099621a878e812302a4048826480bf37e402f4f198bb24fd2116c22d0c8e1934181936a9e0b1dbc9904f0380ae3bde03d92d49deb426c85589f304a63e5224dc9470935013605183e50099)) (q (ReplayFast.packedGroup 6 0x2e095894a800b170448385ae80030e34000844716c6005a000c391071a005c2e0800113e61592000c00b002e00041d680050b1600bc21c804f0f0620c4ada89ed0095002e2298435002e00041d680050b161594017804f0f0656d4418800b00974eb41ee400b8c52005a002c005002e1724ad3800a800b10d4228800b0aca0e4c23c847510820f741f583da80030e340058001008a005cac294e5000a159421a884b0f0e0e4a000c0010b15001600585390ada11e423a83dd0f160f6a000c00109c214e2000c00110621e0c43298810361000600b85690ad602bcc40811d098e131400281150b1a19ec2028439000237cc0258dfa80030004005803d1dc205420d8c38d0a02002c00b841508a658d403d8c571c8102be4338787009e0e342b288670f0e140400b963508bd012e18b93c6801702bc005853900960f842b4856703661a242b0400b815e14e41f081b3009613841d6838d0362000400b868b2b2e0e44250845b00960f842b6856b0b7a59140e688310016385a0d8c3e1009600d42b4856703620f7429c84ef087e237a0d8c0170b8a06c41d683e1009600d42b485670a7213bc0d78561112620dc200843513da56d20d8c04b09d2620443585ce8097162c025843507c206c400b84731ab6000429c83dd035e17bc32d80170b9215a42b381e30ac2158c27281d483c7005c2e4888f1126219445c81e30c3607561d687052b6906c602584350012075400b83dd0cea06c20eac04b07c20f6c0ea845a83c71394c4041d58ada391c41e88b310a21e7439e81d503c61cc42db8edf2a364d3a0e2c19904360712025c04b07c2162c00081cb0a7206bc00b85c90ada15a42b585670836102c2668be112ba2fe45fa846325ca222a266c539002e17242b6856b1a2a56d41d684e517b60c845f3441b8ada15a42b38bcf17aa58145e9404b87c2005c025858b0886356a025c3910b1656242b2839310862104449884d00960f7429c80af0ad2159c0d987110ac50476342811d09990fae4268860872715b42b59854802f0e4c00b83dd0a7218ac1f5858b08361a2644985cf906e341422d43eb8a7218ac00b83dd07260fac1f084750b9e0f6a315c39309da13c42c5838d287600021f5c01707260f7429c845b07d6000427881af1cd20c2c78443eb8e160fac2c5943b0719128621a84a0804f391c42887df0b66009a280c56d0ad65a82025c47300960f6a250c4390f1e159221fc837035e383a1f5c5690ace0fac2768890802f0e4c13f8016882b013c2b2401784f60f8400b845b015e00cc6f487dd0f36554c29c404f8ada15ac02784390829029e73c80a6884301ec208c2a9236e031c8e643df8a021aea1dcc211156908a6039820b113a227c3db87a50306077c35a4223888e11340c6845304a900c611187990772088c0188c3f022628e4108876b045230ec57983e300e2209c3db94a7186e147cc3b422995e630fc3b58113147208441dc8223006250fc4a6822926be18c40388811105612ac61b81df02621e9c6178101083a02a40d7939503862e1a1dcc2230f320dcc61f4223987a30fc579837715e6088c61d8113147260c444f88c5113a237425a8c3f04c35c9c39c9092844730fc01881131472088c61783211b6230da111c1131472469c61f4031987e30ac5798113147201cc0188c2f01ba129c11186b50f461edc43e87e311ba09842088c19186e0ddc387825d04b61b8c185823713a2303a111c031187e309c3b58113147230bc06e8c2b094e0dcc03a983e806300c46158c3f1876044c51c843f081e1afc60c807504261da4579852906ee4c9c65e8c36806361f461e864b00620aac11183df188254ac73b83b90a010f7e3158c268447309c61097d7076254ac6204031b0fa30f43cc8223069e61f461e864b07b20f7c0188c4087bf30fc0898a3904220f7c4118813104e1f8c61586ad2a56616c03a8ab504b65de436187330d9208dc60c89d5186e1efc2508c2105662fa2111c22330fa30f41558c270c96108462080310c570ef4a5d8b868063309c61e94bb2c0a2e1c61c8e310aaa00c2210cc3d2a560ee461381131472084461f977918321dac61e896f12e61ab4641862b1872616cbe78373156a38a441192310b1e1b1436389d5102616cc71b94b718410ee6beb89d51cee1754c074223b0fa30f41558c270c961de4607822307760ee4620952b170d088e0898a39042230fc607836907be208c409882711ba59d4bbc86e30d861ccc3648c192dba1d6c61b933b18821bdc37a82b32a562fa46104113855a37f41518af3187a0dc4735876f104e1f8c46e8113181e088c615807704ba1eb461f830b0dc5088e1518421183237f415682a315e60dc461e8e6b104e23741118c3e8843044c1518dfd07b230fc1c282a3084259e40898c0f1bfa0ab45798371187a39ac41388dd0ede0834c238c372d7a22546878c3b0ba625e46178c13188110860898dfd07b20ab41518af306e230f4735882711ba1dbc61f8385308e5a6c61b41139bfa0ab41518af306e230f47358829118a209c46e876f041a108461d8c3f28da611c3728223186e1ce460c8663022630ac03d8df70a3e5af43ba967918821c348dd4113854637f41ec82ad15e60dc461e8e6b104e237461f876f308e30dc2108c3b044630640b986e50d86087441488c50d121bc411b8c2f0696) (q (ReplayFast.packedGroup 6 0x32642448ff5088617822f5c5d90bd607bc7ff45eba87a1f6445b8ffd0b8638747fd865b089a17aa30fc5c10d1a1af40f78317016200dc17185d90b82002434685af0be63ffc9bd865b26b9186621a93088ac33edc3588fde8a030a8413b87fe88bb54946be44458ac2522a21dc52900f110e62738444886f0224b05807c855f022403e42358d765b7c4fa407980f23fac11a9589247108d6157925900f23fac92584390cb608d401e8279082645148f49243007617dc21b8618846b41b492c85b507f648b48a2823517be4faca5c8e6d106a496c90288b70c56186a11ac235086a10dca2292428873492c03c8feb046a60649218437055e49641fd91452c8a20d445b84850b6a09e48f4922d1dd6495a157c0790c3e3faa03cc07900ca08d4719407980f210d4157925904f247a42fb8439247248b48a2802d26821c4492b443980ca0252157c27f00f301e4157871d0e550abe03c867500ca08d438f407980ca025492c914520da00a4032923919aa10e49d694b910760b8c3ce924b055e01e472691e9034e04dc72f815700f9025604a82350de1025621c843b20da140433a9259228a16dc22192432496196c7f5827923d2025423a9248812b4d3c04a845d1165140621d873520d910ee925867524b23fac07f865b2316495a21ccfeb0872492c21d8497248510e621a8feb247210e4398850124851cd611a95a68e6308d421c967324851c7e4c28cd48e3b01ec11a82ad0de3503466a46df8c1e38ba361cbb316a91afe5038b61166e3b445a7446f8b8611ba356c03b26e11a5e01c80372cc50dfe630837f00f9133626692ae8d135b3404480b08d0b1dac3b28de2849f0ab412746479b1e2c72302c10f12c5171e6ae95e11b15002e171800b05f5049e1928323024e0cdc17042c3a4f6486c8fc90fb259a0b0c95b45bd860a0c1c4fa4461806e0c14ae84451892216021fec4610e55090e1fe8ac30aba23a2022c0cb008902fe8d7914704a63fb204dcffd22b2095c9174045b05611342e1804508a24e7cc3b8585295e5c2c0f58902808b11e42e18475001260ac2268443008a32f405f85bd0136090c28a8e390b8d16f600480450b8609e430240bf817e384c77985a92a865df49f9832288a3034c2e18475001260ac2288443008a18a42a085bc8c535d8c93345bd84f23a9423c982b089a03d42de83231d524b5c96c85b317e116f613c80452fc2170c7528475001216f4c158451089a110cbda86470c5215bc9614629886a178c1558f410c5115062a0854325021764a6f45419eb2150420392668cf72ddc6e68db11bc1191e1918cd1025e5df434b84db290632f41704629a3fe03d473f94df1eb1181612196ea8b7b60ac22185c308ea0b661d58d990bd1099693d870b24f108961098e1883eb0ef44b641bb844a4d2203ed0cd04ca431c03e90311b2a434203ec07d1f220994ac490c680fb06ec86a90970b7a432c13290c70b8603fc0548009218a0a04305807d0fba1e6c16c80b280fb16dc0148253269607d485389f52176176403e45bd8376435484b80ff0052099486385b71c92610432d8489049e43220ddc265218e170c33a90970c0a09ec8598265218e425c07f8443219206ec2de4605930a094c85345bd88e6432a132c26521aa187c7c8827b04fe42cc2de903084cb18a432d82651f2210f484b94c904a60bec85383df8b825032132c265212e18a432d9645299220c417187830c8e429c33d90b305f61704c0c90c91eba121c30283de8cf7425cb228835116e0b8c314865b05f64f4438286b88c8f425ca6485d926f60bea314c6292166191c13c90308c53425c01d8647206209fc86a85f71eee186431482fa8c8f191c7c8867b216616f684b82af811a16f4157467b8c8e3e4407f843d212e094cb2290a7107643142ec879d1cda4fac76f90bb13ea3cfc86546478f1e114c868462b85c617043828ee48c5310d421b8b632191187e03d861e8bcf086464b45cf83c6322a199c23911ee1ce41994565806a00bc01d8f828ac315842b28ada899b133421e90108b8b111c2f345bb86de34aa1adc4ab06b51636964870d2595162e15685e50b861cd22b6c4ab1a3513ae96092c709d643da2b5c1632d8906a60388203104e20ac3db87a7035207922b4d44903be52aa2b3c3770d96355c0b082392ab5159609c813f1609158e7ce93e9203d158609c813d1729132e18385bb0d02346429688cd11aa21943ef8da1099514feba386688a73002432393648a03537412a44e5a14213cc8c141fb8b5207ea26ac02d2f99133694c928d08764032066c0cd0091131e3b189dd0e4a39fc285853e86a3254ca5984b106a1131664989a8894316e4bf3446daefa24e208dc4b50ed201c41bb811b299d0e369c3838c88b70aa422d445fa6864f4222dc31507090b4e00f82d304ed10fe23684808837321450f44158012191a1ebc71d0e3e13545d5400180020f5a202c0010e7d10060008eec87d70004b2c43e180021b7a0edc00103b50d26000834887bb00044c643db80023dfa1acc00106b10eb60009710872700046bb4391800222aa1c6c0010f990c0e00087ce83cb00040f241e380021e320eac0010f95073600088ae83630004456411d874a4a7a057c4b50cc9013e8a88c6f09924412025c64d06065fc412a4017802e35ec5ea855d1ac9005ea1991eb1ad5) (ReplayFast.packedGroup 6 0xdeca0643c38b7e1a346f385bf0b821ec42df813102861504274810f2c62158c40f93c1070e1c141e190e28ac70fec81093e304ae34a2118c10f0b7e00e43d88141022a050c274813107f608c42b1917904ae094c03c8e4523a908c608785bf0f62050c2a0813107f640947a8825704a601e48ec83151b85043e2df80390f62050408a800d0fbe1e742fd89f3021e319ca7e904c821f574c01e82310b82104c65e810f1b8e1b54895410f821e00f4a2745fb8f62050c27487df18ce27cc8bc45bf8fbe1ec40a18c671fa91506277814289a3380c56c44a59d2e1f849c7880b066504ae1f2812a88fb037431e822488e711d424c43dd82c20f72216c21928cd0ff635486ed076a41e216dc54d207504d609a93451c91085e0c5878681e708346cd8804819f259414740c98022006411f8904802f032454c82a9002d032606480179a3e0dd400b8646819335ec155811b1afd005e6b5801701922a646c08d7b169a347cc178827105621f445080cf2c7635d2064cd7b1b0235ac5a680c9114a20b4c1782a91a3d032610b82ad1af6083c3b49669288212942a580c908fa35d2067c769139260c4b978d7f1ac250e423181eb01e603bc4458b7f08fa103c06796b3004a13446b742d58c7a1db4a0942d1acf20632127c5a905aa09da113c8910dc5080604d872a82cf059c25884b316e5059e50784af1419054604d86cc81cf183416d40c785c6194a053c40b05a25e5204dc63501360ab403d8151302e039c00485bf086a09ec06589cf08e6102c86780a7049e031c1fe8e130c52150407a827b055a4e2c8ff4151855a50dc1568ba881cf49c404dc09b0c6a01ec15480e704f60ab430786370e9a17ec06582a31cf219641d4939d292a089c1008089016240fcbd7960a818f031c42d409b8c6a039c15686b900f654cc073808900f654cc31a82a901ce10d413d82fb01360ff48db844d1385026e17d807b2a6618d415480e70c1e05442218d451dce026c73082ad02ce2efc4014151855210d413d874f1a8a3d0a073c63504fe16fc15686fd00f6039c42d82ad064a0c7409181510816265a073c2ad286e01ec73c97ab2aee002415182a9064a0c74091842d11de039a216c5bf055a101ca5485752899039e21a82e3089a0d1c03d8e792f5655dc15182a9088e09ec9ef8f0f01ce08742168e9301e910b618e82e3089a10d4ad0842d0cee335a073c31d04f623ec07385ff1d263f8c7c6496d955a57a451149638246539a4aec6ed22f90fb61f6940a92a717dc26949399e1606f230cc5590aba32ea094c1290c31247683a803091ff0dcc49883e30e723152474d4a52d225262197c4b5065e077c49543d387a606da46ac6bb00810e4646e83908fef18fc3fb88c527661b7cbdb48cd91de0e0c03c48b9a7de2474a2648678aea266a41fccf510cd1d4e18981230ea620fa132c26524f922be0228454915b415c83f48ab8e86161a421c2ad0012178c37c872b0d62210c2348e8288530cd42144893aa9e2246a08857c878b1c341e2488f8e864df2435cd7b1aea152c6b5486798fa0ec46354215842a084c54442f185e23b3a301c5a92222180a432c4432c7121860ea88a484770efc11d46d18ece4dd219dc1f10675107e2cb841e85a31b4416846858ede1a122e2c5d70b89135601d84d48dcf1724373401d80360072428c3190112055435d484d980e28ac60193af1132220c5de94c717f9212e76c90f8908700247be48418eee33fa41fc2311761188e4b59462874f25ac1d340918c4602420edc55103b50e5625883948ff70f6466147cf86ce2d923e6c02f1331107e2d1841e8f970b8c3fd435b9c7e0d6c666479b81ba36223ccd1b711de0b1c1a2478d88c633ea36bd3b90a451b4e65a8322838f5d0cbf686d70da6071a396c1730e5905fe44e889b0f6e4e1c0bf81d7036d0f4e1e984f88f176184c314787a94a0ef49ec8310832f065c16388fe84c3227444f88dd118a09822afc6a10abd1cfe2378fba8e7b011c63140a78042007c009883f00f6029a17ccd9504a9081e17f82f9040d1cd6207848d16b51cc610d93d68e3f08441058b3e8e3b1a8437683da8de70a043ff941c8de353e414046cfa6622112358c5e326591a6688292d922fe5a1c95040058ce200122b2c565007600cc83d45659e96457a24dc009093500a62b28e251f5600a482346479af64d7c68f462b8c563e1413f8fef04f23f0c7f085b504aa176432d9349117620e497b86990c8e34147d34699886a51aa323cfe11fe213b47f6462b8152187e33a84848a4f149c03c46198de61372094d6d5025108a625882290d9d157e3b2855f1c2117aeb3c97f1093d178619183848b37126424d81230d31142602b807e86fb0aac1be448988ca34e2208cd950c8d0f7e28484472b2a006c7bc93e08607166ca064301889a51ac8cb8d150a510b9e18187f7051d07be7db825709120c040f782e70c3e3f3a0f7c1ef1ffe18641ef430184ae3edc24485d920020c042f085eb0cea473c3958deb08223c5a2f5cfff0bd6186632d8ff300764c247bb8f391c3e3f122f5c6190bdd17868008ff3016213cc6068ff2891317842e185d90bda12242e184430c3e176408481ef09020a042f593f9272a267a2f5c48105020a4ca1645e19b2a3fea244d001060217ac7c3804508ea11e47528ff91fee33ec7ff8ffd0e16)))) (q (q (ReplayFast.packedGroup 6 0x616c0048773070a0e0c18a8d130a51052659b8b29075e2b7a048c091012610d429782f88127024c09ac6750e5104a61bc86d28127024c048843530b6002400285d701f760ac8074093886a14ba048c4350122170433886751ae5024633a8773086a1c8c8838091294611fa048d82900260a94378408789e61e42039c087194204d4048807317da2d8416686890766340c7118c16812301cc5f68087194237041df868916c1021e5b08093155e01c46df809106c2021c6e0875f00e62fb410296a68123021c6e08dbf00e62fb40498aaf19be2d840488d3506f225ac68183b703121bb47b48dad26760acc1cb8817114209f49dc8db8810f36fc0498aaf16c202440388d35010e337c07d8db90ace0a8401840fb81260244b678d34810f0de4043407396c205240fb8dc100e61d7c6df407380e636e45b081291ace024c55780fb194223d46df872119bd03ee0948d6700e636e45b082e301f6024c55793b905420d3c01880db0d6a1e8c46e81f71b7e38ec37140739b7e07dc6e081291ace024c5578b6100e60ddc1ca41f78252359c07d8093155e54ac6dc8dbf0ed207dc69a8db5069e08a45b041f79b7e0f64746834f0e8e0da40438ca082532d84049823b03ee36e40498aaf041603ec9dc82a100e20d3c01880db020e1e8c3db81830252058447a8cde8253024c557820b03ee36e43be807101f60a8401880db020e1e8c3db93b9069e086c0c094a7026236b410f851f06423094094893c8477024469a4135826a34d20fbc093155e082c07d81351a6a05546e08f211b66559c44f87a5054200c40f3c0db292103ee04981e701f634d20f3c093155e079c6b384b113d636e20f3c2a102aa37040498aaf0062079c6dc805116c236b46df820b02c61d7c1bb93b900e2529cb5287b31c764e3c40583790666337a0f3c1551b82024c2bb856f1e4236cc5b08093155e01c42a6821305b6227444c87b7110636fc1bb8d570306529c66f815b03ae36b436c97930982507a0e3c1610665052669a8093012104d604980fa8227022481f807c81270aa45b08d35041a071c6d981131b82532c6dc877102aa2fb4b0a88a5105a024a089c1c71b661bac69a87650e0a2d8410680f90ae60f8c4158825104222fc089814917da1d5c1de855511d214b409a968a829300244848e3c822734d43b2857316c208341f18823102620ac3e381c71b66032c65083bb04762fb4089813107ea340c3d093671d12337c1598eb71b725184b1387430291044e5b0820d07c6208c9c788271012044c3d683d103ee01940b08dad292a337c6c49447046e094c18687be838f34d42b1843117da34d40f38dc1038e32840658b61041a044c67196952c0a209c41588231b7e362440688130b7e399c0b08cdf12a2340c1cc825f084f0b3414041e796c234d41068a651b7e534434d858e838f2d8469a843117da04dc171808906ce0e1403e41a9883a118c44540fb96c2024655780911b7218c41b88aaf0122150410880711b7250fc41587a7099e0f6428c409186e20f640e38bed012206a407d87a510525a520e3caaf00e20dc4108952b1b821d941f1882710561edc3d381c71b12529c6d683210bdd071e1b882112a5637043b283e3104e1edc03886011ace58aca53851f1b5906a60548371155e08441ec80fb0eca0ef4b4a882b104a208445f81a9038e3624b028db311d2155437589590a59071e1b8969500e20f24215815b02c2058c66f8dad0db2079a0d4c3bd0422183c100852d1ace36cc30096051b1102461b880910f4a20a47488dbe81232abc0d4807106e2069c10883d9001206d43bf803101aa077c06e87cf1b1254f424e8ca10cae103c2408d670c3a36b40e38465084e1dd432280910e5112065578211036a00c4038877f01ba3624a9e840f03520dc41908dad01e636fa0d4c07106e236e43b888cf03be18c207dcaaf00e234d41b88dc104220f242408db90a8250fc41587a7099e3a3407d81a90a33058c6d698370561133e5578d890ade4db2240c6350152345424241e7801218046b3851f0a3213044968db3099e120424284692f29071e69a87570efe58143cd41b581b606d2043c087038e079c69a41c787b22d840aa81c717da340c1d785eb104e208c46e938f1a6a00c415897f31b7e0dc43b585ef0bf6611c6d645fb8e925a6c7278d8883cf021c0188b6102aa2fb410182a927720fa45578db903ce07a406d80711b7e0ddc3b48cd300f24cd46b386d71b121b6499d979318265df2043c087054234d2043c1c71a062d841b8828302262abc0aa8bed16c20b8c1d780711fbe021cac4843519ad17ae5b0820d28bd16fe0c4818b1a0636cc4a885db0cce337a2b9cd350ac70dc45b045419b7238846b3452d91d25e8c2968e8e8a774b9c1c1445d9eb62f1485743c387ca0882166c67502a226d2123c7630a7657b211ac0d3011108c63828234800b19e40024143877e15ca0a0cbe3144d045e0448f1d00f904565a2807700ea281a02dc24700b617aa087c45d152d00e63d88039022e043c08a87df059904564f987b1028613cc01c8117021e01040a0811509d21504118437b80121ac2166cc67226908c69108fd9243e1a2cae98cc10a1644dc12991a106f6379a087c0390f62050408a814309d2150409885bf021e08c41e182cd1c8a158c34695d31982142c1bdc6f50b82) (q (ReplayFast.packedGroup 6 0xdc91a82ff26721f5c3fe929902f20bdc9489211025e009402b825123850f1e1c383d300420f1c1e8817925220c949a64179a2be4a64874817924690f461e8907b00860f1c91a915f04ae0944801850923850f1e1e983d120f6573c010929907a60e1c8af90e91cd20f5c3eb87fd078e49a44f9929287af457c73487db11625684948933f24c90f4e908838924c90f4612f8f1082f3239c94989f302f10f1e19383351b0648421d9d2bd27b64eba1d7c5a5223612bc8c9439f86d22d621cbc5bb1a610c6ea498e1085fb155c35496d712e901fe01f840700fd0b3e26a9338853f5f8c7a9422989b233420fbc1f7045227d41838f8e84530c141848fb483ef02c4783830b1f51027e17e8a4c8043012c0028229055201e418d8201086a07dc114877700964e7c38280210b82027ca06800500120a841f4970b0bd207a40f585d50bae21dc7bd841f1582113ca7c8ebd018a278c95a92c5258647dc96089550b6e332a114c009059e0084114809f0bde0014025840b053e01e2167c78f2b1208042428279013e1704b85822900f64fb442482b0853f027c00285c10aea50343374229813e012c2e093a283ef00240fb40218636080401080c1087e0b3a010c29f05b6012c01081551c720014154939f2c72027c06082a11d821954ba9822915c5008601081f6859f0b3c16d8021003e004c04f80050b825c2ca0688ef11720ac41acc26f1c190c6e04f85ee85b70064009807e853f027c2eb937a813f19e43388907053e00242e08675013d0b3e002804b00f1027e04f86b6853f19e4002804b0b821e3ca0a82ab0b062334b4d89e50a4d089631f80db096a0892114c9f71dd22b920cacb7700e22b2205cd745027204f45cf40a58ce25c2a04fc9012a71001605c804b013e0b3c2f18009000a16a405240b98096027c9cf80090b820e141c1831510ce07a42c2409f8012170404f82ad00f6116ca0685e90bae0aa41c188672e9e07a40fc816b0171027e2e082cd059e027c2f18009000a16a416d86b6813f09f418c8315059e00242e0940d0bd25c2c2ea809f01460e0c158886703f2240c14f826f20fe102c024409f8b8217a48cb83e7156e09f41bc85c10bd2175c2ea85752e16267c18c831504520f0c166804b089e1bdcb5d82a1013e0a040ca86052b12357a0cac99f0b8217a42ea804b0bae5aec26b970b281a0b3c21a8229059a268c23a8473032a47fc2b786c30caa154c2ef81392376342485b838921810c36812917f04a64762180c5b725590a9e1bc82a727bd0be62d4846514ed0b3e2f7899105f23cf418a85c1282a002416682cf054a1d6406880c123390be62f785c10bda175c2d1941500120aaca0581f9059d09f62e08e23131e1af4a8685ad000908a6004815503ed065690c91f725824b1493b819522e107de2e09197198a00142f4412d918a4a2205dc0dd0c7a4e0ca4f409d8d2e426a025c3010096181c10089f30b820c040fb404b8452111c4f9804b0012170434d827d26f65c2c4cf940d0aea50dc71185d507ae11ec2428457013a05540688397061a04b41a788512c6201cca0b907f06364ed422782a10fea148c37484711a02108c31383ed0312130406a82f9085e02ea17cc0310c7e050417c876706b225b4c1a8cdc872f038c3ba84b908e104b613e822900960024a1b83d7090a170423d937b0baa111c04e80d102aa5c2c7118575281a27cc34d812d061a2144b18907f0636113c15080bb0bbe0e5ca0085531ba62dbcbdf8ce4872f2e2c6008bad15c66004601431b90a20d3c2e0940d088e27cc025869b056254f418d86e311ca20b405d86551d22288205dc34f086a02ea18dc851069e1704a06843513e6012c55280ba861b002429186272ec60c6a096c27d0452012c004943707ae12142e0847b26f61754223809d01a2055405484571c460b8cb858575281a267c21a85230c4e1ed4bb18c05025a0c341a7831b9b0e0c6a186c4c100121a6c1a39631078625f4857866d276a113c15080d50dd20be44268d0b17c60f4c09c8b7916ea15fc50842f98dc6238c46c88a110424e3c40586610a6233946e9931d188d09f611486710cf2277c00485e3000a206c33a9516845327cc2e081f7a8d617bc42386fb055607da062c6c306ee2a9205dc22904fa49a2025c2f9055a171403d85c12b7617bc290937b133e50342ba830d0136012ca3e847b018a02ec2389197072e1bd429180e91d410e5ea658523072b00243da430d855a56ec2f7809b09090be622d82ad072a0c3416685c10012121406280bb05f2545ca0687ee872b1134208430d859a0ab42e285c1062a0c6400486cd089a3ac49bd970b281a15d4242847b0baa3b9c05d847120fe0e0c227919685f30ab4a1b404ba996012a0bcd00302f243a2025c453089a1704a1b86b72c021de4025890685b7545c40d427f841606d213ec5b505c60c54a64909d22e6454c1e391328453113421a924d252e214487d91752c8a20ec3ef949d24f507b60f6830100f107b611481ed1fc2113403c41ed84020fec24281ed04fe11ea0f6cfed1fc211dc7f7827d09c213bc7f4807d024a07b213ecfe10b6a3fb47d38d05106a22dc7ef8711174e08ee13c8fc284531704423421f873e365c092804e81270de49ef4091886a02442ec867528d61ca2048c093086a0244004985b0556299400281f78b82) (ReplayFast.packedGroup 6 0xab49f891b700420c9203fc9f300f100ae015862d004200444f98d851b1601fc63387d9116e0484962407f805601864f991708057104401581fd05be0222015c279054a008400883fb0c5a00ac03090fb259a05a45934061802200841ff827900560fec03f8061016246e459394dd1e7101fe010807f259501860308010805700841ff80112fee07f431682ad0cb645dc8ba91531f5a00ac38680912cad07f6155801107f618b4010939705be0ab432d82e3083e47447dd91b9082209e40fe91771f5a44a4386802f0bee185c4598bdd22660c4c0158207012201d490641fd882209e420f91b90c5a474417180210022196c01d81fd089217dc17f441f854a52a416f80210bb2092420397de88270a9458d941480c3319c3ec88b700c10c163868ca485bf034c2084207902a4272090c62d0cb6099430d407f802201fc3168207004209942088043024200ec32d827905be13b496691fb0b8e3dda16fc6790ce218b46c280210076196c60689f11aba10a48e8407f804204841fd8d8b181a13b487689f300fd081e1038121007618b432d80b121f61c444f884c9009643da103c12102621eac18283ff040e001491541218c5a196c8ba8e9b02425fdc20f909c8243104413c84110086196c316917522a63aac45d883907f644a401085f722ee0b7c8c8841313e6048220fc4ef13e10b7e31691750b6a0fec32d8fad005e235c04282df2cf509960d5826488231044008416982d259e48e8441187f6187a201d19509a10cee9a582ff0fb6164c73140a1867602840ff43f58dda26ca173c3cf05cd0fa60c685ee87af02a43fb40e595262a340728a3487a73e6c07f8cc687a3059c5a443c78a4601e21cdcab31ad6129c6c643599d164cf219eca1f14f62a644748a9080b754f402d4319803e004c1ac43018bee1f320d8c6cb03610b7e025917684d73d9c803408784d6021c16f804e85ff1c3418042df84a608dc4f98ef50fe613c4804408784d6094c11b82df086a021c3c78f66810f27cc6c883df010e133216fc26b05be213ca6442df8992094c4f9902b09e63e7a135ca250992428c8c2425189ca458a01bc2511f81009615685ef01960092015d153213a45d489491770e1a17dc27984d2804b0bdc03d82df0056026c21a80f9001a09ac201883b0f3a00dc824909d004a02ca01bc00d05be10d401b94c885bf0b7c171809b05ee09ac2b2800d086a03e420194c9107641243ce80b329c645ca16fc07b05460aa4bd58e7905fe52a416f42ff9152055a17bc3fb00210b7e1c28fba858b1a84aa542c39d8607fa153c08900fa02e605c8458850f193c46b8f8484eb2f14191426b804236a2127d7e1011106ae77e858c82f3170c2f64011802200340d585d9001250ec0bc80050b860b341278313008a482422194af054e0e0c19e8cbd04d6234c33c886d0a3626541528281003253e2135c12527c21a4c436424f859a53fc04480d31c0d06ae008800d287656247f34179ab1250ec80b943b25fa562404a4147a0364c947fc4011801a5624008403780420ffa012c1ad22a50046008800d004a0a94add8fe6804b170c4c94011801a00dc0088147004a11347f34025804200940bc83e707ca26e42e1805f281a19c405041799e8200920a3c147002660a20a3c0250b8600842f6985b0bde09dc15585e10baa0e74436412f8b865052012c0091f76397c01085c3059a006400d83ff064a01fc097941527be170c2ec844d2ea6009478c92770e4e0e6a012c24f04ea0b7a008c037001a004401082cd025e00945c1922a825f4464926402580fe0c941ff802b0b6604bc7cc8fc91f5a17dc44b80250fb63f4c458861517fd04be03f83ff005604bc39f9170825f1c342d9933904ae1f6470291e680ff45dc80e8257249d004601b8009001a0b34010801123a246e4097870d00fd04be166802107fe04bc0228280825f00847f382cd069e56ec22682ad037a1ca460a8a5d191a036c15580751df6320203fc44922ed0046006802107fe170c16685d929524f7cb3c89b90022006c19a846f281a21b46368241058649dc097807f13e904be38689b680ff45dc02091fb12f65ea495c4057866a0f941f3853c806f5624006c037252e457c0109299001a47bc13c926520f637a43ec88b700ae018632d934680af015c2f784532525015e8018037252e008494c800d23de457c93293ab0fae1ff412b9269246a0a4c72f93df137200641938335242201841c3827729f221b42ba4037801a09ec8f7400d801a4a5c10085ef001a19d494b40258d0656b45ee94f6801b009480186df001a034c03f4025a2be00dc8af802d001a17dc2db9265004a0b8c18983192672484494c8bdd0fad0096012802125310096006802520f64994069804322be00b42fb8897060e1f5c5ee92fb242100968af802d078e566c3f587d700424a6444b9264801b457c0069003004a00de12b9234804b43a41a783c70bee457c2db802125320c2c73487d70fb61f643f5881d116e099c932870d30d60b141e0863f03563ab2006d15f21d200dc1e385f70b6e00941a79265060a4ce43eb87dd0fb61f643f587af103a22dc1358267001a0a0c01094b113e64a646b691c30e1a61acaf28147050e0f041018eac804b457c8748037078e17dc2db923505fe4ce43eb87eb2b3609ac83d808b0042002401e915f21d2))) (q (ReplayFast.packedGroup 6 0x195e0128abc8cab0094a7a4653801254022a4c0090a91193e00489468c8f00943614645804a339a211c025084518c6004890c8c530094930461f804a394a30ec00913d1186e0128f2a848700941214619801234e230bc025237d185601287508ba300942e8460f804a377a219c0090865181e012947e8c03002477945ff804a293a2fdc0250ca917b601293ec8adf00942b745eb804a508a2ebc00927dd1726004919c8b8f002473f45c5804a3dd22e0c0091eb516fe0128f4c8b77009478e45b7804a26022d7c0090df1068600481a08b5b00244854233804a08ca2d1c0252d0516660128e3e8b2f0094bb94355804a0d522c6c0251549161601294028aff00949fb457380121f0207bc02501ed0ac601282b08acb00944894563804a2442110c025044115060128a068a7b0094507453b804a247a298c025123514be0128a508a5b00945244527804a2972290c0251495146e0128a468a3300945294509804a295a279c02513f513c60128a6e89df009453944e5804a27fa270c0090b5d135e0128a3c89a7009450a44d1804a28c2267c025145d13360128a448973009451944b7804a28fa253c025154d12860128a36893b00945514481804a281223cc02514f911de0128a1288e700945634471804a2a3a22fc02514f5116e0128a9888b300945014449804a2a6a220c025144510fe0128ab2886f00945304431804a2ac2215c025155510a60128a7e884f00945384421804a2aa220fc025157110460128ac487e7009454343ed804a29621eec02514cd0ebe0128a3a874f00944fc43a5804a290a1cdc025142d0e5e0128a0c86cf00945044347804a27f2185c02514210bfe0128a6c85bf009456742ad804a297a154c02514390a9e0128a28854700944fb429f804a286214ec02514d50a1e0128aca84f700945344273804a2b32117c025148108760128a00840f009454041ef804a2a120f2c025151106460128a8a8227009455f40eb804a2952065c0251415026e0128a828117245c012c0cb004a0aa40458384811f34c41b38396810b010c127407ba5c257f2012c0850552009421a843b0552009421a8085040d0096065802504e60642012c07b054607940f7819101360214156822f04be46dc01280eb043a5d342428089086e044c205840900fa5ee41f6891d104616a431f938f051a08dc11c88b9011e5fba012c19103de07948db809b010a009415686bb050e09ec0448437054e044c17d84a928ea2e5c30c935e850f0a8c156942d2f4a56ec03c427b80f63a744b1848484e7026c140421d80f652520f7c1ef03ca46da0f7c19103ca02141e3807b0196026cbd5807928ca110439495170dce14720f2c0cb011506ce0108a648323464c042843a830316d414340f9acf22252042c0cb0546021410e807b1cf2017a042c0212772021421091b711de0c9404584df2dfd021603d862f055a17bc04d8fbf00420214add8da9086a00dc01280f925ea4fac0c08fa705c60bec1758cf32616022441d8043034e1e74059890e83031c3403d93eb1f4e00bc764859312b60d1a042c07b19a900de01080851fe200dc7da4085a3660a7a01dcfa91ff237fc0c08ff300760b347ff81ef1fbe00148008ffd09da1284385883702d222c47e289571f9e0a5c058830b25de1aac2c9867d0cfe021432f865d07d506060109001036606440588e6906161f740c08ffc836711e47ff8021200216dc23a8ffd1fee1c2c98b88bd0fbe39a40588191a8763fea050c29313720ac41bc83e507ce0a74bf880a083033e1c0d78cd909e2008480040ad80e202b209ac021026902b60c89668802f005c54c40ab854a258200bc21107b2464c1f188270f6e02ac00b80ad17b1005ea5d8016815b00ac1ec9193055a005c5a6960500e20e6c09c8180815708441ec919307c620ac4508d811aea02ac6bd857d1aea21ac055d4bb17b2062c015857704220f648c983e310464e3c41587a707920a9461680db03ca272c4e3862d0cb62d3413f815d02be02a405680ab0f02217425b8e2f1db903a635086c918b5005e6c08017169902fe1e683dc81170b34242808b017e0ab4a0640bf811602fc03d82a3055239e4abb85970b92092c2038f40811702fc04580e882a309dc00f8e392f4103a6166807b05525eac73c8383074e0a8c1408e9f055a17a42e197a48117168405f82cd05020a8c0748e9f04ee022c2eb82cd00f6009415682e308fe56ec2f784352f6605448b5916d223a269c826415180f603e44d58e5681d301ecbd585a10b2e0aa4004853a817f054413d8021017e165c2d0800900f65eac2ec944d0c1a175c074831d064a0a041398695074902fe13d800907e609ec03d82a31cf255dc00482df0dfe16bc05f82490496101c72c40bf8b620aa403d97ab055a03e43cc890f2fde170c2f792f5086a2f7c41d879d016606cc05f42df85be01ec15182810b3209dc0098e792aee0084bf042df855a17a213dc07b1cf22c4c2d485a305460aa4bd5827b059a0a0413b801904963cc213dc5a3055a09ec140809b239d09ee03d82a31cf22c4c2d4957704ee004c00f97850d1a5f82103c025055a0eba0fed15703fa365482241fd815207f4025915d2876113405495891f52456c8b79159039638ac394870b0d9a28b20fec27b084d05a622f88de824334b454584ab1a9d0246a5d807f0556) (q (ReplayFast.packedGroup 6 0x6f43b386c9004654ac5818c8118ea1bac2a881db2dbe23c453a402398ea2e4c63984e309ce10e46388c7d0a4212d463d832118ee581463c84c30aa606f40c582050d922c0cb0681630ad6008c44087370f7a075407e817c89cf46dc0de84e7160631ec29084e3023631f2273cc73037a139c58184e318fa14841908db118ed142e4e296b10e721d72273c1bd09c631f42908c7116061d9c27388cb11ca2d42273c7a90f7a15a2271c4e3297604d4044960b190208c463a44e398f6138c638802b0a4212ac25a8c7301de31f2271c61b00551196044846489c31da444943f598ca12da1bac3b707e90bf609e82fc81e70dd407944df81e21cb2041c62d0105137601582b083db00140f64145877a05120f4c2cd0909049e0f4812682ff080c0bf44cb89c6132a263c3711021076e3af81da83630f340d844938a3e58aa244cc5f06aa12d449c44658b7602c221cc521096631f2219ccf1096616ea1adc1bd0a4e1464290852f09e65b7c03542d9992217e464742d78ece198a116c4b51cba60c2111c429096a34ca02dd2ed00b507f60fe914c83f7102c75c41f196261bfc270418dafbe4f7a0b8c0890b7608c204ac5e3012a113422982550ae2111c2f285e3112a1b6416c4095854a143c04a939f11990256152850f01de00ac04a82ab06b502560c682a502e2025412a418d81de0b6cac4844b031a145c300851503e200f43a58788831b19e422585e50ce207ec2f685e510861372077c0ef0c96007416b800505560e141c1822d031a0c8c16486d4831b0b5c002818d0c5a088c219987701de11ec23180f50d3108b616b82ab070a0e0c00280ef045a427c1bd422d8c5a16a41164433800a39d20c6c62d05ae0aac1c18385000a125c0229395031a07e454f822c868345fc9ae92d685af0aac11185e50c5a192c00e8079119a46dc1a082d70d1e12121a0c01d092e102c4ca84df0ca50b5e4ca8254844718b4014822281df19e407740078c5a001a077c0ef0c5a192c00e85e5132a0aac0038ef71662125c023834081df0a9415580210bca178c1c284650866125c02293951b321ac436980ef0c160b5a219c4650c5a0aac32585e50bc61d4c15280070706007477b899508aa10cc0fc84930d2e09e421c4433870a18b472d843301a616b49c082808867396c1c18e3908661ad2232c62d0d2910e6316849308fd0d069ca86b103f2048c1a288cc845b17941bd848908ca125c23f4029809617942f1800700521d5411685230a160c8cbbe82d98b5e21b2116c7550052012c003851f24cd00a63aa82a5088e012c22682d9000e19c44eb802913e600ec1918f471f360d0428f822d07060b1ca2d8676845b0de41f2822c86834dfc08640298ce200a216cc7790ef65faa014c029021908b61bd83230bca178c88886030db614e416c86d7025100a6003867913ae0dec2f9804b064604d422682e3088e10d44f9802b06f24dfcbef8339058e1d6c58b8609013a196ca5d867d2a624d748a74007809600ac32d943b13e6092421a85e30bca111c155822d070a0e0c1718313064e3d1c31086790ce2131c9bf8577005236a41a0800701fe173425f885d10c6217c3fe87df116a420499c9167268e45a2003cda9000e532499c90650f2e41f2003d051208e4114827904120961c3434184e7000d0d060148da900763b2c1a086ad1f563ed421c8fae8d5b532499c8c23260918861c2831305c60e0c4f9943b0096196c0698043080e38e4bb185c9054a0e8ca5482790d721ba42f984690c421ab401d8f431e0e1b9c5dc914c8dcf00b4a64935d24d91ab64b8867700e22eda310c61504863d0a116c6790492178c2f289f32876095411686210d5a111c26386e6845b08b420a44c7824a131a373ce2d0ae11ab6a5d85228c4309244f9943b04aa178c20394d2868318841a0870d0c9b3ecc9f5900a868340347368fb484930aac29494bb04920e141898967080e21ea125cb4d00e2116a116d36b0c9a08b41a096f729fe092a124c9f32876095402585250a521ab412480432976093a356d4bb011109262ec985b054a1b9c124824b2da65d2a26ac36d2e4e1ce4b36409d8d5a135404e40a1887e36c46d74025804a028200bc025002d04860128120867b009419e441b804a106a1e8c02507a1039601280e48a8b009450d4359804a0d6204fc025013d043e012810e801300242a24195804a065217cc00905f1177e01285de818b0094062405d804a0172378c0250f150506012814088bb002422e43c3804a0f0a08bc025022d085601282148dd30024456435b804a0d6a0b3c02502cd029e00480a68dcf009437946df804a53122cdc0090b35122600484888a03009428046d7804a5b5235fc0250d7d07ee00481fa898f002426346d580124d6a369c0250ffd131601284c486a300941a846cd80123a82361c0251bad1af60128db6822b009408a442f804a10ba172c02505c9128e01284a28d73002485746b7804a3402026c0250099098e01282628a27002428946278012189a35ac00920fd1ac60048c6c8d5700944254111801204421f8c02507e11a5e0048ec48d2700944de468d804a2a82345c02513111a260128be28cff009454e467d804a20ca33ac02514c519be0128aba85bb009416e4083804a020a336c0251441199e0048f5488cf00242334661804a376a32fc0251499) (ReplayFast.packedGroup 6 0x7e419f816f02e621b442285af0e7a08a404e4007806602ac04a862d0026017c23f85e5001200ac0778435012218ac003811701fe00d2055c62d0026017c019847f0bca00ac07791b7037602440034033802600cc22698768067004c226802b01de04a2004c013005603bca5d8009055606ec04a4009802652ec09a844d08860aac1c18cbd000a0e1453282e30d1a56242f1834f0812069c01580ef086a196c33c867100662e3c05580ff01661e5442f84bf021a00242f5935f1df205a2004c65703320022086d4bb002600ac077854502420b7c21f85f908ed02aea5d862d0026017c01580ef0cb63b6c847909121120654090879326bd005607f8e30802702ac0098015087502ae1559193002a06040154013821a18b402f84853052004c0558379008e00142f040138156017c31682c705020a94c14801330b609da019c32705c6017c316865b03da3e2c7d89027025e00cc7bb82c712523f2a097c05f0c5a196c0f68f8b1f62409c7eb943d00664d747bb87d70b263f2c3fe82bf070e24a208ac05f0c5a0a94a168280815702aca6e80ab092e0aac3c784948157008453282ab005619e4010811502f219242e1812f2b123de4c2d80ab002a05b436f84c509460d6435183bb1e0d05b602f862d0c32127c23181f908ba0a0208ac0ab002a04543c78eb3201d045600a82ab23260e1421d40ab80560df400a8f7900421f2c1558351002f1e3c3788002802b0aac120824d048200543c78779002e581432594d1022a278c00180ab070504d6316805f090900563c7801730b60084015805f02da0054c3b82490a4a092c1e9401582da1e3c3bc80171ef20084b02864b005604d402f862d0cb6278c9f9977d0e4a093400a931b305207ac5f9826b272a40b4179825101fe14443788f771ec609d4831416d8f1e1de400b8f7930b60084b02864b090e00aca5d81350aee017c316865b048612f443187df048e09049f9977d0e4a00540b6982908fe115c19e824d0c3a249c13585b11af25d648bf8707267109363bc80172c0a192c392801530525df43c783df07d2259c12a4241848e005c3c7985b00be18b412084850497192c2378497049a0fe2120c941092e0902123c52530ed005e15598770a4a092c00b8687048d092e02f862d0baa05e424240178492149409a86fb002e1e3c0158247049605cc286838300060e8408a424d8db218c41c1858a848f19c4c2d877900be21b4125851d048e1032125c05f0c5a125c2424017a97604d415580172326092c5a58d1d17ae5ca46b4424ba3261d7c1258d171666117c5e086a100e25b6a125d19305ca1e3c2c786a1022a092a00bcd811a3e1dac00b424b8b3a00ea120d331049a228a11dc25f0da507b602f862d0cb6409c7c590131f6217d4ad441d397f600ea003c021054a09542ec93df048221b42098343000e0c7a07dc0d9020d017e02f878f01de017c07d809108a600ac1558129837601e207dcd8500bd03964eb812880bf0aac02f409d8d861af42e885bf07721b246d78e551b55017e069809d00be0394077862d00520e0c07d80432ec6101c36740fb80be179404e83850706001419182cb082a0dec16482c706723d04316802901a603942f18435005604d432d867910da16bc3048725087219dc01d823b2a61039604e8005008a0e1202fc05f1b2a0aac06986790ce2027402f8007000a04d43168385070611ec19182c90672248465181150076001c00282ab07065b1c33b405f83da017c152967901f5017e15282ab013a0d3c0f6823705a2074c01580a930ee128c34680d30eca0fc41e1841b1d3220ac02f83bd0f8e061c0729563168d074e015813501520d646b0845b185a4e7c06e824b1a3e074c3bf41ed855607b211dc23b04a607f46f891268477463418091b483db02741c28383000a07b4bb382c70646010c13c85c90c4507b6c3b802b026a034c13191ba831b1a9c1778040813b027415582a5004207b412a94dd0476464c0c6900e84772c6c0c6c007031a46da0f6c021013a0aac02291b6813b02746ca8078813b09e412a94dd03da008404e41ed800e01e204ece15013a000c316865b05f607b411d914b2cca44f4892913b0e1a254a11dc65b047648fc19d9226847754b421e802a83db48f48a4905b2a5906ee30b856d2235060688d84b10c2d025621d8095078d05a66a6953f03c9023e0478d31073e2cd2085c2931e2500d601a807908de243a01ac02120e6000c821907120d6060441d87df275641a2001c1ed1fe200d47f082cd1fde042c7f285f51fda00ec3888fa708c20c1c9d3807d0996570c4598fe9000620f448c8df50e11042e085807d006a3f84a1d8078821700d47f081ed08ea00ec7f88309059a3fbc3948fed0262072c1928efe806b00d41668fee806b0fec0b48fed1f4e00d401b84ed021505a67f68fa7222600ec38881bb02d208ea0ddcfed09da139a085cc0d060e00ea01acfe1006a196c0108ff10076042c9f540359f0a3f847d381bb1f8600d470f803b055e4d1c273c1ed1fe10abe7f088bb117a20e43ef964526963cec0258ff0837700d42da81bb1c123ddc0d382e3027e0aba271c41d06f20e2c44a4439800a37b20eac75f0d9215ac43c8b0081fb1edc38740239606008c2718c7d0a42469c0de402389c631f42908c7309ce12d421c8c7b18e20c84b028c7718f2))))) (q (q (q (ReplayFast.packedGroup 6 0xd3411b80710e1e1f9412d408f86c602fc62e4067802a12d41bd83ed005260dc608841d00ce0fc41ec80db011202e41b5837f0be237e412f82372261019e0aa8015096a0f641b58c9f01e632ea014c4b5002a32a40148c9f0bf211d2014c023096a00546548cb1059a1d9c64f84c300ce1a6cb6f8cbb0eee278460b83f10052154c67c86370c7e19744f18c11013e4b42033c015096a32c46548c9f09861b243b386dd11c621fcab08474802b0c44033808f2c0a0c1410a8015042e04621a4c8dd00d50466586811915a62c2c6c98b14842f17e45cd8caf042e329a00ac06704220f640479605060a08543b38ca509762c2464d8b99193a005456b4311aa5e008a047c305095a3244a978023160e023c03385f902c60c4474a4305842a12b415e981b1932014428f80232c562e5c647973b160d0af6190830080d719741a440678ede0f242568215037a0c04b1580670a3e19741ae86c9071a17e4035830505790e3610a8b15160e5b84b0283db0dd62c321aec1bd195e2c2c64d947301e75b7cb804067837a069c3b782152c56147c0338b15160e5b845848b0b2c0a1b241ae8b0c80cf06f43b7821528e65d5c41288bf071a5e342fc80f3194a261c4c18c8f081e019ca9e96dc871b08546578c9119365814b6f984f194d0d2e0de82150a4e163cb6f852e83f307e4084834a800f001c2224311991e04dc5ed421594ca012c4e9415184f61a9c117411182a20a841c1402783ca09540718d4d096a08543b683111aaa009c5e594ed0ab6226444d8813270e22fc0888cf7178e32b43768ced1c9606f477887168223367412a8c2903ca038c6a680271796523c69b402783320c446aa81e504aa038c6a682cd1a6e155c9d7889d10e6009c1d984570a86034c260848307f613dc0988e34804f038c6a681e504aa0c446aa8d370aae4ebc44e887303320b34695846329ae52b43a684c101a6120c088852907f6423496b917f2576009c27a431181c635340f2825506222f2ca6c98111a56115c16a431181c635340f282550622038c5a0818704aa35343b6821503ca12d416687290d3634dc2ac8139265613f405483fb0906115c23182d51a550c46c098c1308ae34ac1d985591a6d038e24e8cf701c6062479a8bca81c707945a0820b093a33dc07182552c0a34ac31e80dd095a0f2c18892bd091621540b193871a8234dc1c68493093d0e362518d5486230e340f28b4101c63554b028d2b093a095422b94a117962f1c69b84ad0c7a1d8418894690f89128e5e58bc706210e363a08b4101c63554b028d2b093a33dc1c68d41093e147c2c1449f83ca2d0410582551aaa1d8431e80dd093d0e363a081e501ba058c0f2820b0796516c69b8bcb0aba04e40c4838d1c95127ea8d8d1c81c718d4071449d83461c042a384570752079412a825f04da30a49d987f910b24af4b028d2a8937114c03c449784920d1c1128aec892b0ddc58f435f82520d7c158449186160d7c14e4489aa7a1372152c071054911d658784f3096a09aa239c0f1006509c6138865088df0a0c01943d787ae53ca230c20d07c6209c3db8943307d117e077813d00e5117625984af08e510cea9e8032800f001c219445b800e1222012c00700490f4600383d0813f001c04f410f800e043a228c0070bbd031600380c480e7001c0394167800e059a21ec007107d10e6003871e885f001c3424423800e40fa20fc00708a1106e00386be882b001c6ac4413800e10ba208c0070d6d10360038658880f001c35542dd800e0b721fcc0070cd90fce003870287e3001c33043ed800e197a1f4c0070ca90f7e0038a7887a7001c32343c3800e108a1dcc00709210e8600387fa873f001c307437d800e181a1bdc0070bfd0d6600385fa86a3001c4cf4343800e15ba1a0c0070b550cfe0038574867b001cbae433b800e59ba18fc0070b190c26003940c8607001c2f44301800e17ba179c0070a790bbe0038ba085db001c59642df800e3442168c00715f50b2e0038b56857f001c24e42b1800e2de2157c00716e50aae0038c42854f001c20f42a5800e1042143c00707e509ee00383ec84ef001c1534273800e2f22135c0071621098e0038caa84ab001c6a84251800e32da126c0071a95092e0038b6a8493001c5904247800e2b92121c0071a8d09060038c4e845f001c1434229800e09ea110c00704e507ce003822e83db001c65f41bb800e373a0d2c007189506560038bae8303001c5b84179800e25120b6c007183905a60038dd8826b001c4a4412f800e3772094c00719d104860038b3e822f001c69f4115800e2fda089c007181104360038c0681df001c5bd40ab800e354a04ec0071ba102560038da48123001c628405f800e378a01ac007022500ce00382b08057001c1814029800e31ac29684b518d1006600385a48027126c092859a80130bb402040078556004c003862d005261dc00985e30bca001c1c2862d00be00240f981f12946017c2064009800e004c2f185e5000a0e14a6a802b00120884077805f0c5a07fc00c83130e7a045423f4019800e004c2f185e5000a0e14a6a802b054a028c1c1800900be40b40fd96c70066006400d81a50b5e21b419c83228067004c1c282e30c5a00a4004865b2952068479880f506f617cc1a0402b801208840098005014618b40148383069e178c2f2802b01de) (q (ReplayFast.packedGroup 6 0xacc1c0807a80bb0b8c04482191ac615dc0b980f30af232cc44e84e510e6270427c84c1266238b41508529083a0172079c6d90aee0b341e983d1083a1a5408f40e9818615dc35382130afa227443988dd09f2005c26080f3049203ec1e983d12efe03a207dc6a7018602e417186bb259503a6079821301861a9c074824a8047273401140f3818603cc25a82130afa227444f88c511ba1352079c6a70186084c2be889d10e613e426088dd002e226442980b90aee2c9406f8b6d01d30db427040dfa6621b640b98e2d0a525e4c39a40c38d4e02e42ab8477306a03ba040c369010102e603386a702aa091cc1a82a280ff037c06598350301019e35382e3034e04fc044802113e9008e1508aec802f0d5c15b400780ce0c4405c800705ee019c10a86bb01f6008c0749473037a005c07988270f6e02e4003807f01fa17e40618d6d0a3e2e6a07ec067042a1aec05c8007059a099465240fb80fe0222011c07f011203a40de80b9000e008ca3981df1df605dc0b1801700ce085487b851f195e08c464d40f3817237bc07440b980ce01fc177821503da03a405c81bc81d306f413580e9002e008c1088067042a001c07d8caf064203cc64c40fb800e019c10a86bb00fe2b4c58496e10aba4b2a074c6c900fe019c10a80e903da01cc17793152e5903ae364970481d3008c98a8969000e2d4a03fc0230422019c10a81bd085e03ac074826b2dc201fa074c067002e03a4a3980eb042a10bc0de8321004608441f1882711ba03ec64d96df172103ee108984a81d7019c00b80e9037a0c8410a8b15195e17e465240e980ce008c108821501d603a40f68c990ede2d9cbe740e981d2019c58381bd002e58ac28f82d881d306f4011821101d2001c079c63d126103a60de80eb00ce005c011821107b20f7cb15851f00e603a413140eb859a019c10a80f301d63262079c0670046084410a80f303da2c543b781bd16ce5d5a079c2cd01d70f6403382150d7606ac00393bb087902e6b9d8072815f13049984017a62a005c1ec83848047019c011877d042a149ca2d81710a5d01fe00388fe8047168c2798023037a09ec0038b531cd5019e033807f0a5d023e36582b480ff023c033803100fe02e43b680071e59023e15081bd080e019e03f808f0046019c05c8007236e333a04bc1331d7d023e15080af099e2bac03f80b9023606f2033c06700fe155c2a5808f01f603aa047c07f0aae019c05c8023011e0e6c98a8080811f01fc05c82cd02aa149c04b80d3011e115c23182d5193102be033807f015e152c23780f301f75e0437a89e1173903ce237807f015e155c03380eb974a3c8404b40af8172001c0de807f2d2e227c46286d080cf019c0de406980d203ea033c07f041202e4003855930da227c46280af135e1b440338022815f01fc10480b9000e1564c3680eb00fe227c46280b9000e262c0579727306a18ec31c86a10d3e1a9449b893526a903ae03f82090172001c2ac826130d902fe3658361212502e60de827b00fe01cc13580b905de108c9e180fd113902e603f81bd00e609ec10980b902aa3be40f640b9931609aa01cc4c30071023e0cc808f039502ce2318c13124a39bc0ce81a92ba5027e2ac8072811f150c48c848280ff2c3c4c5850904a2001c03f8023161e1dbc038846080ff09442848007161e0a8460880db29561e9c46486d1037900a624d8002802b01fc0014007837a00540038029042a54bc1ad4007802a00a410a85270a5e023c28f84f3000e27ac01185a3041a0d2a003c007011208c2047c01500520854293852f2c564e7c1cd80232e7613ca033c2a1099d00e643c88831cf500a600a850907da1d9c297802901d6152c01c83fb0816102403385272dbe023c28c86c9098613d443a88e31815023e1bd83ed083a0be4b1c8627098211d427a887112e9019e1f6840907f614bc284854b06f60b340aa83f12786062c10488991136220c9c38067011e115c1d593c3113a21cc2a580b3035a027c27b87450986126420e85188167062ca0d84f2813f08240d68bb50d3613f201cc015013e00e429380d306a500e601c80150a5e142401480eb0a960dec1f696df08ea07544ba8e730a32227428d841d10e65a2471640398172115c04f81a7002a00a407585090a5e0fa416685650ac61d9c05f83530d76149c37596df01e61974309861100723ca484183db0fa602ca01cc13112ee13a49d68c871076220c01c889912e903ce375854b25521c4c27488f31042321a05fc0d3013d02e66e4809f802a14bc284802901d6152c166876707e24f0c0c582091132226c441938700ce115c23f80a9011f16ec0db4067831614242a5837b07da4c0c299851909821074716847508b65c8428d402986f60b34231847b07da0dec23185cb0756102c20481a10b8d005625a8015059a0fb41bd802908c60eac2e58c9f011e102c20481a10a261524c09891900ce32ea047c2cd10d20dea033c0b9046100a600a84b506f60fb40149837182218fc1e78cb10ece327c0338023161e023c4f08cbb0dd6027c1b18c5d0d960e44b82409f802a12d464f83ed00ce008c04789e119765b7c0148b0f06f61074bff86d902e62254a46834f069a08dc0388b9130ca096a047c015096a00a4587837b07da60dc60880db083a32c41f88205031602e404797ff0db205cc44a948d069e) (ReplayFast.packedGroup 6 0x1bac03d839706161a840b893b911ea0a841a78347074e0f34365863f07c101ee03380cb0a8201ac23b86eb05e61d8402e82a30316187c6cf800700f61394150896b074e0d1c1e7863f011e0c2a03dc06b08ee019c06586eb00ba0a8c30f83b719720c2a035c0670196017415182f3042a0e5c344830b002e4f0c003889d113e237446280bf068e0de44b5806b09ca174c22c9333090201ec1b3407f80ce032c02e82a30a9e15541cb821508ed019e02e82a3017211dc0338007077e1192033c067074e0bcc03f809911ea0c2c1a38ea311b202fa04cc2cd018602e423b805d05460f4c1e884630b960eac06f83b709ca068c74989510bb633f40f894270812026206fc0c305e60e5c2a0805d054602e423b855b0d12019c1d383cf06165b243508cb9113a22640f08733069101fe05c847700ba0a8c033821d294a208c9c7807f09ca3a4c4a8825f01bd01fe05c847700ba0a8c10e94a500fe0c2a061c2f3017211dc03383a700ba0a8c061839701d2001c078821d05ca0ef438c40f185e60c2c47a86d11d8e0d1a074c0b908ee019c1d382f306161b44351836d1185030e17980b908ee017415194ed113a227c46e88c50186001c26a830a8187019c05c847705e60174151861f0186139438081a30752097ca768899271e254406fc34705e60e9c31f82390519030ea76889b117e4e1c44c88130ab61bb41db87c32ade392c9e58ef1000d02e602e82a3042a1a241cb86f505e6019c1d3863f2f020c2c49184590166150410e830b00ba0a8c00b8329284a001c2cc895109c9020616680808167085416683d3010331fc059406780ce11dc37a9781043a0bcc10a830b072e522438d848080cf019c1cb805d054654bc10e94a5061601fc6ce84e480ff209445f805d05460dd42a040678aee019ca4483d280cf017415181f50542087202ec067000e01741cb830b002e1502035c2f3054217f41d3405d93d6150410a847700ce001c10e83bb00d61aa402e80cb0aa2168c757405d842a11dc033805c80d7085423b86ed09ca1bac0658f2100d5019e033815508ed019e040854100fe019a040c0d30a8201fc10e82150e62591c23b84e50196154418586a10c2e257203fc9e108ee0bcc18587671e420a8406583a70a821bac2a883cf0c7e1a8403f88f527720d1c1a7840080ff0bcc3b3839707b614fc36586c907a60f441a3836706f201ee20e889480d701ac2a0405d8616017403584e5000e054c1a3962301a60714997981e80bb01ac272805d043a0d9c069830b0d4201ecb2380ca80f7154418d88fc80d74eec033c05d043a368c1cb405d85e601741cb868d0aae019c1e984810c7a3b4a033c21d076213941dd80070066065c2ee405d843a0ec49dd84e4804703c436a8624802f1a9c02e80170046019c26084db00f601ac03f824b2e2e60c203fc6a7002e008c03384c100ba136c03d806b04261b241428e81096a0554077406b80d60d9a03dc2e305d2055446a406b8d921b84471887f0a0a05540e88e8108ed019e011876900ce01ac10980b930625104978854b030101ae00b86a706ce01ac670821c80d7005c1b380670aee148c02e81310ed21a9c171836d2a9e238c43f891500fe1aec6684067804615dc00b852300ba0b3435382e3113a226446e808100ce0d9c36495f3069e05542d186bb08ee01ec96d8f6f00d5020600b86a704960db4af94067804615dc00b852300ba04c417184b502aa019a03dc52302620b8c6da80678d7613aa011c01700ce1a9c151861f048e2b8425a836d2f3d005e03385770d4e01ec01182a3048e60c444e889911ba214c00b8ad50db205cc7169331081e14a4246979315b9008e0aa802280f7008c0aa802300ba019c35382e30546091cc188081113a582c46e801715aa01ec9a680e9267501ee1668c17139a11b46ce891c8047017403382e3018602e4452882d00462ba4123882f2c160a84774402380f603ec171934d00ba04c42f380230d4e017417186bb00f6030c05c889d10e6130406f84f50aae03cc22f40df8aee0f4c09884c92595008e353857705c61aec06f841d0352008a07dc6a7018602e444e88dd05c61aec02e804105d21b8a011c6a7018602e444e88dd002e008c44a80e9869e1b8a06fc52907a24b1a061c07b09820b8c35d805d026215dc35384770aae030c44e889b10e622fc27a83fb01be03a40d4852907a235b2074c57707a60ffa06fc2f32efa032c0c682c4818711dc2ab82f300f6130417186bb00ba04c43b485771d0a15e40e783d307a206a4bbe80cb031a507ca4982c480f7017409880670aee1a9c03d802306ae0adc47188a1017211dc15181532ce213942f3868c8173084cc1896c901dd008e1a382490102008c58c407b9c5a4cc4223852880bb1a9c05c80c300ba1a2c2be889d1132229443988dd10a620b427c8017098201ec06f8477105e087206fc57701be20bc58c81210db205cc7169331081e14a424697931669037e07780df164901ee02e80b900f603a407780f381022d0a074c0b900ba01ec2bb85230d4e0b8c35d80c30d1615f4452882d105e048425a92c680f70b8c23b821d0b4650a202ec2e30d4e02e435d89f5011215dc074805d0a460d9c79080cb1d525a3202ec0b901d211dc06182e30d4e1aec4fa80890ed201741a3835502a61b2c15b967109ca23640e8880b0662))) (q (ReplayFast.packedGroup 6 0x36ec9588cdc817b1c341e040bb852a0a02044c08928760b340ee40af80864c2c04c407787de225203ac07500ee0172056c2332f01012e21a83008083113410084850096034c15082e50a3e114c10a80d1018209e4000842f015a04c404496ff049e066c1a783e3104e237402080b5007602bc2c2841b308e131c21040b5800218542638970815f0a846ca80d1018202b4229824f07060c9c04482e32ec65ed40418da9086a00ec70d802d267253248b040ad88a6019c7a083850706172419182c901da461c22380628157034c07840a780020d9400388ef0156052c0a680a7037e02f40e086d50ae611cc0ff40a7815a00041b280070156053410094d111de029c1a792e324065bdc01989a1068a09c44af939b0812087a056c00106ca001c05588ef014e0d3c29180d3029a00cc10d81c911560322055c00106ca001c477834f004e5bdc0aa8de700cd029e1a7801911de185c053851f08a6446c25a9831113e1e94477834f26760b24b4d861700320b3400083d701e21b5426f93c8814f4cec164969b059a32f428784250daa268204dd6f9002101062238432804f05ac0b786d52c4d00060008027167a00040138d4d03de029c04d83011b6202ac0798d3c804f029c04d876d015a083cb58889d113e2374462802706ee2d42013c09b014e02b410796b1113e1e9444e87b7004e26ec4df81e51a6e01a46a480712956152c08181df01ae0cbc020817c815b029c04d8b4100ba24ec49f8b373062227c4e29835118a18e431d869f0d421a949aa8664815707bc59e91a71a4d029e0008255049a026c1438213068202b4090409b8136029c139800104aa0cf4126828701560484038951900e502ae04d8018814f000404d825507f20c0400c8001049a01cc143821302aa02acb64889d11ba03ac0538116813702d405784b503ca00041fc83010d1a088c77c81910102026c2a58e65044d02d605784b50c2d02be00081ef1a9a0fe41808b3d1b6234f4053d8370065025e5d18032808304ec04b400186020004143812100e210e40208215067601cc05582430dd6095408c86a10a3e2334b15933104e6130409c886e80830004039800100320a1c09080710052028c21c82552c0a085405581190a3e58ac812855d023d00e6364812b1601000602080012c0a0c8424380fb0072079407d8001090e0c84b02804100722d0405380fb0002121c1909605008200e40388d49008203ec00084870642581401c86eb0aa2130c3358bcb043658ac229902101a63aa40e184d8814f03ec0008487064258140208d4100731d8435080a7007226c459c8d3b041601c41bb8b910dd615440c288e311b604ec09987bb0f4e208445f8183309e077c0eb815f020202d429b40398d421d843648db10dba2cec46c85510071029e103809b025a0172020c4291a6e2cdc000832101f9000600084291a4234dc8d38b3680030004229851f01f601040538d231a82469c59c40a7814e34ac0718d49168212b42a880712031029e3b08db10d921a8459a86dd095a032a020c0010a3e03ec3b08479040e079402e86170c7a1b24350816303b64acc04d8f350551000600080411a4611e46958db11669010602080012c5603ec31e84ad055210a40f2855d040e1d8436486a10dba0eb447184f1104251544a7809a80830b3407d802104c90006166962b01f61d8421a800101c635240f28d2b17961bac10284ad01ba15540c580111b4e0fec22b847f1a6e02a46cf8fbd2992103c0308454800303ec3b080010176160c3a082cd008232f40b98425015e11ac23486cd014e034424240bb813602ec69240af859a160c23d87410816199a020d62b01f61d8402080bb08520ab415480fb0ec25cc405d805c808302bc5e14001ac5603ec0008bc3008202be6648d212e622cd2020c00101f658ac5e1855503164cc4260941f110623ac2958d2112c20dd46448cee800318f407d86eb0a560b34b158761042a02ec29d82a90a6202bc16b86130c2204144438889111a220c410888510e6215c3e4881911d606c41568cbd2662103c00086c50d8e165445388010fda010409f84571dde123cb0f80e104d20e6460284f0827f0aa40c5855508fe02a421488ed00b9010626085550dd614ac1fd94cd08525df4350837512fe13ec1158040800318f40e68001079612e464484f0820b58ac15480fb0dd61d84bd184c126620ab42cc8400815f1bac46488c510421014bd180af055902ee166962b095a0374008928901760fec464845708fe1e9c05482e5020904ae26188791106140c981840f08ae126207dc2151aaa08545a180fb064204aa096c6a103a9046614380ab04aa10e403986a1023104ae0558191234e34b208fc2a904e6501c5e14119850e006409080ab022e01c446840fd9b6234ba07dcb43032236c46a140f3883a1222078c9a1006503a61f3812a81cb001c044813f0461037e102820300b9032e09688e081872fbc56f844100e636c45f340bf8982394205cc4952885026618e82eb000d023e22e812f096208ba03fc49106ee017203dc06707ce0f9400580e5000d01ae191800680cf0bec192800680bb01ac02e8477042a0e5c185806b043a01fc4d7405d8616087402e806701960a8c03d8145294901ee02e82a3043a0ef403380cb06160b9403f855e80d7019c065805d05e6150403584770ec2) (q (ReplayFast.packedGroup 6 0xdf2045c2cd158100e601c803280df15dc06a839e807302fc01c8051896a01741bb84a90aee0b34057805106f210ec1e380bb015a0e2c1a18ef9094d01460188f2706ee12d431f8769059a022c21b8ef905fe27841c5829f08a24f0c09c94352a3222640bf81df02ba057c037938f1d6900e605f84b500ba00c47938377000e02841c0805100720a7c09e8db50b89028600380bf096a01741bb84a9015e00c431f89230ed215dc05087050d463be45c8841108e2112446c8393076a1b24319842101ab06a42db40a1800e12d402e8377095202bc018863f1246028406a82b9027a1a9c5c888e311b2236c3dd938f100e4f940ef828f052208dc1298289061e0acc1c487bf09dd035600380310aee104406e847108922784040837d2bfe10aa050c007096a01741bb8769015e13fcb9a9733014227842dd40bf815e00c431f97c481770de407c89d081730a84018409b86f2001a03ec07d086a026c00180ff20d2002c010906b20e64fac821409b80fa0a84018809100ee25ac06d80c5040a026c059863f01722dd42bf8d0d015a00ec0c48dcb076e058c33d82e701020e3c6ea866b082502e6059863f12d60f3c3b38377165602b45b486c9017202045bb871d0fe902e63b3863f16de38045af40b3825e0ddc157409b80ee25ac06284b501360ddc17680a5015b5a6c20e878d1129029625a8179026a0b8c125936301de02cc0c093330fe9026e03b896b018a0b3415882df00e200ec1db805f0102138c0b4841303761bbc335407d859a126c16d80c500ee01f4048c00713160db415884b516e901f6150828112d6140474f92ab0b424c440f5888f03f101de06584b5017101d62a780ac80a3001c09b836f007301e4044807c806300c401c8051189900e60188afd007200cc03a8c5313c22e3403b854f2f021bd4624407780e200c4052824080eb0b3401c8031048212d457e807100ee4ebc97c892b113202a40ec8c331106026c22b846300e901de01880330ab615345c68f21189101d6a4b8c4880730e94018c03900620fd4028d52f006500c601c803300a20384018807100ea156c2a68ad11e422bda03ac039006201c4497893301c612d402880e100ea02bc7668a5b0e7218e431d86130022235c41887d50d3a3162018c03900a202bc071805d01da00c2028c039060202bc07187670066278405d805100ba0ddc2e984a10102135c2a7961503163c9444c87330d92220c46383af0a6a115c20e80be80a300e401989e101761c1403880770a9e014203bc03901c612d403a80af1da6296c31c8ec900210146bc086f515ed00e618080910ece00e4019805115f20ddc014807706f2001c15c803080ef03cc57c40518122014408d892f096a02bc21a80e5090e00e4c189835138a08b4285889d113e1ce431b86390c7603540ef80d9069e037c43e88c50cca16cc03b8af529d239c42824077883a01da028c0910ece00cc02e8377179a00a402884d081cb024401c80e5015e03c408d85d3094103c6078805d08fa2bc2078c4a9096a1282072caf9096e469c61840df892a0ddc1b0849681230b441808039034a1da41bb802900662f340b6805186f2001c1968030807300cc10a80fb0072001c1b680910d46037c0f982d104165a9415580510601037e1808039012200cc3be945b01be2b442698db1234e2e241908b8481bf03940184091842a024201cc2150072024604884cd15fe36c48d38c45057a30d201cc03327720de407a834f042a03ec07882d100ba2bb456883cd0d96037c6e28af100965814577805115ee00c457a86eb0d420fac31b803881e300cc9dc837901ea0d3c10a80fb00621a840c2813901e103ee3b3875f012103d64f5803281e32e0407884d281e712dc60d80f184165afa076c37702363be426640eb800e341c044806681c707cc03882d081c313340388afe8177134c0388ad0815f084c107805c814b0cbc018409781b64dcc591864500e2089203dc0db0c7e1fe49c787a7118252ac368866916e9011e16680458016077200ec00704fa341a009cb4115ce2df47058b2e801701ec02385c3067e0294184800b0602113403c8013273e00cc18c85d711dd004e180844d001601e41fd8013018a0042009c5c300f60c04221844d0016011401080a50606175403c8047059a004c2c4801d10ca118c901811d0e5203d45f283d480f700840058066808b01ec010804480f7002c01080af00cd002e0028301089a0b342e180e101c6025c1f283e705020294181833f0baa002c9748c1726c2213c05d400b80f6002c60b9361017709d40034097870a02ec180803301c600142e1958906120294181835107060c6404b8323024e0b240fd85a6817700cc07082cd0175038e0708301089a0b340718281008e170c07683e506f20c0c2ea80eb02ea27bc9718c9481d703b40708301089a0b34071828101d60cfc0128313000a562428085db182e03c407a830c81e30b340708281067e3b5a076c0e1059a038c140833f004a0c4c02385c3006609bc1c185c10d6903ae07180e1060211341668281004a0c4c02385c3273e00cc13783030b92482a071c0e1059a0a0414b8007060211340028b5c81c30c042268443000a562445782350602110c002844d2b1222bc427800681bb01cc6de89cd087d035e753842f07723532065c35f06ee0d8412440c98062) (ReplayFast.packedGroup 6 0xa0c02c87f3003e4b742c9868100a656841c3826d04ce1a42029c017200a094c8e2403d802e008400182cd1b520b8c18982cf0fb222dc3ed88b1001a013c19a804b2a5a01643f986af003d0036010800305c60c4c180801b088e54f4020804b001a0a847a0400d859a005ca6480590fe6003400f870d0e520e7a001c01b00420c940018301008e0d44073826d00a5000e00d803d05420b1c02381b30002005c001825700f100f601082e30036005c01e8301086a020c02084470e5254f402d825707aa03140a3405b8e523aec1cf8fcc807b008400d82c7060210d4041804105420084192872902620b8c06b803d021646f201ec001002e000c05a825719ae48cc91384ed245d000e01d899d0005006e00d803d059a016c09182970ce5016e01e803300ae006c0038017004216f43f8804b01622c9c783401b8036016a02ec0170fe601641e2801e80b700f417183150626012c0198057002e013ca968714803f005c00f401b807a0c54189803306f2015c00b801b1b22371c13c81e8803700f416682e3062a0c4c025803307b2015c180844706a2005c6d482cf0fb222dc3ed881d11621f5c3c1952d0fe6016400d838707821c3400f401b8066015c1bc83e500960b8c166801a803f402c12991ca80370b8465a801f003603dc24386af2515016600b91d2807b011c01e4043806608649dc8523047a066405d403d804203ac01e8317010a010c01982cd007a0c5c6d482e307b2005c71293390fb620749ef83510c1a0e1c00b8fbf006e02f42b04043806600f44b5805900865ed202cc03306020cfc71c850080a70214369403d8042019a00bc00b059a005c242403993e6001c010884e802f00843478053002e01943c7802901460f94229803d01a600e400388f9109d00e600b80650f1e00a405180d305421a3c02983e504f2307c01c4051853a003c1ee403980ca00a42c880a308a64e7c018803d009a061c347805900aa00d619183cf1b8e145c66887f500e6050466d81830b9e1ecc06d938f101610c421b867526d1006606582a10062037ca2182250921005e1a7802100ce011c04240158022017425a8f330061004600782b1001e08bc01880db0066004400783cf015e06ec0b18301002a0d3c4c580cb12d60b7c00b810d02aa017c790807302d225d40c78860802f036c1e780af0aee06240f1879f03ce09fc054807c802b00cc008800f060206ec0b1803101b601c416680af002a060c3d987b90f6e4e3c40587a5113a0ccc0f3827f01520144140944104be1cbc1474011802e00440078031059a02bc11781e70f461e7c3d2880d271e227c00c86d9083e167c2bd80012eee113c0aa8414803308bc06581c70251005e008800f006215dc18f808f045e043c03880172ffe032c09481610949005e008800f0aee023c087831f0062006400b80328033114c1178071019604a402d8015047205841c0800b05c62a54a648fb8802f15dc047810f00e6114c1178071063e0c9c03480ad00a2001c044813d1f3d0046158800f806202bc3b480390032160444e8899114a23749c7882d060200d44ed8001001e01cc00b800700220b2c03480cb016e0922034c37901590046a2391c9046e2744124400f80ba02bc3b48581113e1e9406d810700da37940348179026a10d444c938f113a237443e824b0d92279ca2388f705161904321808d0dba01bc340800f0b720042037c6c90a06141420b81650f09003e3e88245001e05942834035807202bc00c87690b02227c3d2803106ee079c01a8f1b054d00d600c880f007200c405787690b02227c3d281e704522534000889910a64e3c44e8873006a01d47168073098201ba03ac095006101be0038151027a0bf427c8075044100d620794c10602107415f4019801601bc01a857702ce0f4c01c803100320204045801700e5022e003837900650206124838100b608e4171911d2992471a00cc06f006a01742bb83d307a200e403980790032032c04897ff12d6092c1769333014a0604790824680df00d42bb816707a60f4401c87690062002c03780730a46005c05680cb04924f7c9588239299246a2037c035007200cc1a782cd015e01cc00b80071df20de4077824913c20e2c36584510cfd014603789e11e420142037c06f013e15dc1ac819506f2001c0409485022601cc1fe82dc80df1144039403586ee00e43b48031015e15dc019803500e23c34037856706021ce479286e511c623943dd87a70fd21c3c0c1827f04b604c40ad80a9035e08dc0e58359022a065420e97ff03521b64a46834c806b00e40458075044215342ad80351e4209da03ac2cd13c201d413b408b86ee00e401880af0afa3c9444e88990d961b2446e938f04520a9c371808b012b0de44e88237288e0c0405682be81170544039406f80620b3405780db00de15f444c889f271e1e9404a406f80720c0401884b10ed23c34166808b13e6027434d872900de460494293eb00164a8a04ec0db06ee1b8c47188d90f4e4e3c04ac0cf04fd022e03887691e1a036c1bb808b0dc6238c46c87a7271e09fc14780a90475022e25882cd0d361ca4037803b00161932037c4ab0e16025404e81a900a30fcc0394039806218fc05797c5060212d402e837700721da4057803300a2001c04585971722238c45094410b6e0284037894e814315dc77c82bb085a)))) (q (q (ReplayFast.packedGroup 5 0x2667580050062002c027800108de08040aa834f01560e0c00380730d265ee441387e3010200244d28071087e0ec42134037810a0a02018cceb000200141a7800b08de00c40208447014a5d341d088270fc601d40408087068600da018c00b000a00041a7804f05ca0e0c05b80732f72209c3f18081001200be31480710291004600880b2805b0b8c017401b85c600b2003c0310036001a01ac035000d007e141801f000d010e0038283008500461418010803b0b8c00e40978506025a028c28300a1000e141800301910106020803081130b8c044401585060052007c283001d00e6171803880c3000c0304023800e008c01840e3934200c2070c2e30469037e14182d281b70a0c36040d987ee001a06bc28308210356171913081a30a0c20640cf80062a52065c2831635031e141866e817f0b8c0a740bd85060f0a05dc19f000d02deb638006816b5f8400340b18326001a057c2830e7502b6171932e814b54f401840a18592001a04fc313000d02760019122812b000c88e40938006445a048c003223d023e001913c811b000c8a3408b80063e8a042c26f0061020e001913a8103000c12e407d8006452203cc003224901d6001825880df000c7d2406d80064482034c0032229017e0018fb480bb000c8a5405b80063eca02cc26d0061015e001915480a7000c897404b80064572023c00322b500f600181fc806f3a342bf8b53054a0aba019c365000100ae001802a805f0b0c4ec402d80ae0a6414d80e88057021cb204025805e256c38585931d91006e163826d1d0e188a00bc00322e100268ab8003859a000c00d834f004a034406980c104f20c0421a80030016002417194c9000a0c8c6d48017046e06cc00f82a1000210bc1c182e5064e08fc74c83a3230e00b433e812522f5007e0498032802f000c00b8691003e3f4402c82f10fe5002601280d30006005c00380050012074c4a582530d660bd42ec810917a10096001801b060210d401582e32992000c00b8281004a002c712801f1fa2390c00283510fae1f6c19187fd103a00dc1c183270f7e0b049f38052806f009400f8059002e00143f9870d06a20cfc17183d906f201741e081a7070e0442015c0070006005c1408005067e00240e9894b04a61acc17a85d91342397c5dd943102ad006e01080988013000c18380088007002c0014013885e0f8a006c37106e6004a001c003000e008400d830106a20034149802b00ce011c06392df0da50036001801b000e49ac00b8561060e00da001c003001a005c180803d2726115201ec2e30042000c189800d009e012ca96803d002e0b346d482cf0fb622c43eb87eb0036) (q (ReplayFast.packedGroup 4 0x27c00f87290b0e004c2428279002a01c4028823900da024c04e80250121005602d805f0076022c178806e802700548f28b7700da01a4386809c801f080400584848007001c1a8833f07ca0f9c05c80050006252cc1183370672003c0698013088e000c00380051296006cc1180b907ce0f9419f8351066e0ce4007827901aa07dc005802b0fea148c0618071042a050c21f401380060014427400f801608041408049005a037c06d864f073a03443ad4003800e0d441f280050136004c0058eb9001e111c00380b9003e0d3c002802b00d6026c1008009015209e406087f51b8e01cc00b8523017a0e5428e874b0e4e02ec06e90ef01ae000c0c48d70802f01cc10a851f19b6033c21f8431086e10843b081588027034c058400f8016001c05c801f069e0014015806b0136002413c939f0fea371c0078343002d003e20c801719b6104c04a80cf001e031a004c00b03d1001e0518007001608040ee400799d60d442378009000a0d3c0058201086a027c0098383064e1efc0038023008225f2011c00102624f9c6cb80c300e63c14413882b0fc61f1c040802f008e012c01e805300ae00940dc832a802700041a7823703660b94009980300e900260058031019a0014100846f0012111c0558ceb070601ac05080270046018c36a8037230d) (ReplayFast.packedGroup 3 0x2c10081b3000211bc04c80e30566034c00288ef01b20032002c435005200140474013804200260018066800f000c01080990016080421a800100660d44237807d0106023c05683bb222601649a085f700f1001603e805d004a0232001c003000e114c9cf8065000a0d3c0058201001204c401f8f03009a02e402282db0bda210405f808101361f9c00987bb0f4e05040bd816100a206d405481e88013000c01c8003000e114c9cf844b00ca00141a7809b01720f9400482790d1e181402a818701a600d2001c003002a038400a8003011200141008281052e2d7200ac003000e0f941f380b9000a002c10084350136))) (q (ReplayFast.packedGroup 2 0x48c005800700865bfc007400b800202e4001800b01963352002c0030402002c0024007802201fc03b807b139a125404b40018042000c000849b0066029c003803f0169001e229800b009e5342000c001000e004a000c00d0042000c0058201000a000405388ef08060dc4317837301b24ffa006c0210006) (q (ReplayFast.packedGroup 1 0x14032849b08a64e7c05c80190bda0084033803f1dee01540578467018a0182002c021001200140018089003900160018001277202e400280090132) (ReplayFast.packedGroup 0 0x18080030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36626 : (runProg 6 (evenMask 217) (s36626,get4 s36626 0) p36626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h76 h82 h84 h86 h88 h94 h102 h104 h106 h110 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36626 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3559,(R Z6838 u94 94),(R u1 Z3 1)⟩,⟨Z758,(R Z4740 u76 76),(R Z7482 u44 44),Z758⟩,⟨(R Z1734 u38 38),Z5187,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2733 113),Z5990,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3724,(R Z6997 u110 110),(R Z189 u76 76)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z4853,(R (R Z7719 u94 94) u110 110),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z5541,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u49 Z2920 49),(R Z6210 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3885,(R Z7159 u110 110),(R Z374 u24 24)⟩,⟨Z1303,(R Z4966 u76 76),Z1303,Z1303⟩,⟨Z2205,(R Z5689 u106 106),Z2205,Z2205⟩,⟨(R u127 Z3166 127),(R (R Z6514 u44 44) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4378,(R (R Z7285 u44 44) u82 82),(R Z589 u44 44)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z5089,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R Z2479 u44 44),(R Z5788 u124 124),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3317,Z6713,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R Z6870 u110 110),(R u65 Z29 65)⟩,⟨(R Z810 u76 76),Z4760,(R (R Z7623 u44 44) u110 110),(R Z810 u76 76)⟩,⟨Z1798,(R Z5447 u106 106),Z1798,Z1798⟩,⟨Z2781,Z6050,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z237 65),Z3762,(R (R Z7048 u44 44) u82 82),(R u65 Z237 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4879,(R (R Z7759 u44 44) u110 110),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2029,(R Z5569 u106 106),Z2029,Z2029⟩,⟨Z2977,Z6254,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z437 65),Z4029,(R Z7186 u82 82),(R u65 Z437 65)⟩,⟨(R Z1338 u82 82),(R Z4988 u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5725 u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3224 u110 110),(R Z6555 u110 110),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4486 u106 106),(R Z7328 u110 110),(R u79 Z659 79)⟩,⟨Z1493,Z5112,Z1493,Z1493⟩,⟨(R u113 Z2530 113),Z5834,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3393,Z6747,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R Z6904 u82 82),(R u65 Z65 65)⟩,⟨Z961,Z4810,Z7654,Z961⟩,⟨Z1846,(R Z5493 u106 106),Z1846,Z1846⟩,⟨(R u63 Z2821 63),Z6107,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3826,(R Z7102 u44 44),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1259,(R Z4896 u124 124),(R (R Z7818 u44 44) u104 104),Z1259⟩,⟨Z2083,(R Z5586 u124 124),Z2083,Z2083⟩,⟨(R (R Z3017 u106 106) u124 124),Z6311,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨Z480,(R Z4090 u76 76),(R Z7230 u82 82),Z480⟩,⟨Z1381,(R (R Z5010 u76 76) u124 124),Z1381,Z1381⟩,⟨(R Z2342 u110 110),(R Z5741 u124 124),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3248 127),(R Z6611 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z708,Z4550,(R Z7352 u94 94),Z708⟩,⟨(R Z1522 u22 22),Z5138,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z5851 u106 106),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3451,Z6778,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3691,Z6931,(R u65 Z130 65)⟩,⟨Z1037,(R Z4831 u106 106),Z7687,Z1037⟩,⟨Z1897,(R Z5519 u124 124),Z1897,Z1897⟩,⟨(R Z2880 u52 52),Z6163,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u15 Z315 15),Z3862,(R (R Z7123 u44 44) u94 94),(R u15 Z315 15)⟩,⟨Z1287,(R Z4915 u76 76),Z1287,Z1287⟩,⟨Z2141,(R (R Z5636 u106 106) u124 124),Z2141,Z2141⟩,⟨(R Z3094 u44 44),Z6446,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4182 u124 124),(R Z7251 u82 82),(R u15 Z518 15)⟩,⟨(R u20 Z1403 20),(R (R Z5039 u76 76) u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2370 u38 38),Z5767,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3266 63),Z6670,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4680,Z7422,(R u15 Z737 15)⟩,⟨(R Z1630 u24 24),Z5168,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2636 113),(R Z5871 u124 124),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3508,Z6819,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3566,(R Z6844 u110 110),(R u1 Z7 1)⟩,⟨(R u15 Z762 15),(R Z4745 u76 76),(R Z7578 u94 94),(R u15 Z762 15)⟩,⟨(R u102 Z1750 102),Z5191,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2744 113),Z6006,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3738,(R Z7022 u44 44),(R (R Z193 u76 76) u84 84)⟩,⟨Z1145,(R Z4857 u124 124),(R Z7736 u44 44),Z1145⟩,⟨Z1978,Z5548,Z1978,Z1978⟩,⟨(R u113 Z2943 113),(R (R Z6218 u82 82) u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z379 u24 24),Z3959,(R Z7166 u44 44),(R Z379 u24 24)⟩,⟨Z1307,(R (R Z4972 u76 76) u106 106),Z1307,Z1307⟩,⟨Z2217,Z5698,Z2217,Z2217⟩,⟨Z3188,(R Z6526 u94 94),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z621 15),Z4406,Z7294,(R u15 Z621 15)⟩,⟨Z1452,Z5096,Z1452,Z1452⟩,⟨(R Z2505 u104 104),(R Z5820 u106 106),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3321,Z6721,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,(R Z6877 u44 44),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4765,(R Z7635 u94 94),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1809,(R Z5462 u124 124),Z1809,Z1809⟩,⟨(R u102 Z2793 102),Z6063,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z247,Z3769,(R Z7057 u94 94),Z247⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4883 u106 106),Z7768,(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2038,Z5573,Z2038,Z2038⟩,⟨Z2984,(R Z6266 u104 104),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z447 65),(R Z4042 u124 124),(R (R Z7195 u82 82) u104 104),(R u65 Z447 65)⟩,⟨Z1343,(R (R Z4995 u76 76) u106 106),Z1343,Z1343⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z5729,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R (R Z3228 u94 94) u110 110),Z6565,(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨Z676,(R Z4506 u124 124),Z7333,Z676⟩,⟨(R Z1497 u94 94),Z5116,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2534 113),(R Z5838 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3399,(R (R Z6753 u82 82) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3661,(R (R Z6910 u82 82) u104 104),(R Z87 u82 82)⟩,⟨(R Z965 u84 84),Z4814,(R Z7662 u44 44),(R Z965 u84 84)⟩,⟨Z1853,(R Z5501 u124 124),Z1853,Z1853⟩,⟨(R u127 Z2837 127),(R Z6126 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z288 102),Z3831,Z7109,(R u102 Z288 102)⟩,⟨Z1264,Z4900,(R (R Z7828 u104 104) u110 110),Z1264⟩,⟨Z2107,Z5600,Z2107,Z2107⟩,⟨(R u63 Z3024 63),(R Z6334 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z485,(R Z4111 u76 76),(R Z7236 u82 82),Z485⟩,⟨Z1390,(R Z5018 u76 76),Z1390,Z1390⟩,⟨Z2347,(R Z5745 u124 124),Z2347,Z2347⟩,⟨(R u127 Z3252 127),(R (R Z6635 u44 44) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),Z4586,(R Z7358 u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5145,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2575 113),Z5857,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3458,(R Z6786 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3701,(R Z6971 u94 94),(R u20 Z147 20)⟩,⟨(R Z1046 u22 22),Z4835,(R (R Z7692 u44 44) u94 94),(R Z1046 u22 22)⟩,⟨(R u102 Z1905 102),Z5528,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z6174 u82 82),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z331 79),Z3868,(R Z7130 u104 104),(R u79 Z331 79)⟩,⟨Z1291,(R Z4920 u76 76),Z1291,Z1291⟩,⟨Z2145,(R Z5650 u124 124),Z2145,Z2145⟩,⟨Z3124,Z6458,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),Z4322,(R Z7256 u82 82),(R u15 Z531 15)⟩,⟨Z1407,(R Z5043 u76 76),Z1407,Z1407⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5772 u106 106) u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),(R (R Z6676 u44 44) u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4706,(R Z7429 u44 44),(R u79 Z743 79)⟩,⟨(R Z1655 u94 94),(R Z5173 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R u116 (R Z2695 u84 84) 116) u124 124),Z5915,(R (R u116 (R Z2695 u84 84) 116) u124 124),(R (R u116 (R Z2695 u84 84) 116) u124 124)⟩,⟨Z3515,Z6823,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,Z6855,(R u65 Z19 65)⟩,⟨(R u15 Z766 15),(R (R Z4749 u76 76) u124 124),(R Z7590 u104 104),(R u15 Z766 15)⟩,⟨Z1770,Z5427,Z1770,Z1770⟩,⟨Z2755,(R Z6016 u110 110),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z207 1),Z3745,(R Z7030 u44 44),(R u1 Z207 1)⟩,⟨(R Z1154 u24 24),Z4863,(R Z7748 u104 104),(R Z1154 u24 24)⟩,⟨Z2015,Z5560,Z2015,Z2015⟩,⟨(R u113 Z2953 113),(R Z6227 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3993,(R Z7175 u82 82),(R u88 Z396 88)⟩,⟨Z1314,(R Z4976 u76 76),Z1314,Z1314⟩,⟨Z2229,(R Z5705 u124 124),Z2229,Z2229⟩,⟨Z3197,Z6535,Z3197,Z3197⟩⟩,⟨⟨Z643,Z4422,Z7299,Z643⟩,⟨Z1464,Z5103,Z1464,Z1464⟩,⟨(R u49 Z2514 49),Z5824,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3359,Z6736,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,Z6889,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4800,(R Z7641 u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1815,Z5484,Z1815,Z1815⟩,⟨(R u86 Z2797 86),(R Z6083 u44 44),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3792,Z7067,(R (R Z270 u22 22) u38 38)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4887 u106 106) u124 124),(R (R Z7787 u44 44) u110 110),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2048,Z5577,Z2048,Z2048⟩,⟨Z2991,(R Z6278 u110 110),Z2991,Z2991⟩⟩,⟨⟨Z459,(R Z4062 u76 76),(R Z7217 u82 82),Z459⟩,⟨Z1364,(R Z5001 u76 76),Z1364,Z1364⟩,⟨Z2316,(R Z5733 u106 106),Z2316,Z2316⟩,⟨(R u63 Z3235 63),Z6579,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z690,Z4529,Z7341,Z690⟩,⟨Z1504,Z5126,Z1504,Z1504⟩,⟨Z2541,(R Z5843 u106 106),Z2541,Z2541⟩,⟨Z3420,(R (R Z6759 u44 44) u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3670,(R Z6916 u82 82),(R u1 Z104 1)⟩,⟨(R u20 Z972 20),(R Z4819 u106 106),(R Z7673 u44 44),(R u20 Z972 20)⟩,⟨(R u116 Z1860 116),Z5507,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u127 Z2847 127),Z6135,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3847,(R Z7113 u44 44),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1271,(R Z4906 u76 76),(R Z7835 u44 44),Z1271⟩,⟨Z2122,Z5607,Z2122,Z2122⟩,⟨(R u127 Z3056 127),Z6402,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4138,(R (R Z7240 u82 82) u94 94),(R (R Z507 u76 76) u106 106)⟩,⟨Z1395,(R Z5030 u76 76),Z1395,Z1395⟩,⟨Z2354,(R Z5750 u124 124),Z2354,Z2354⟩,⟨(R u127 Z3256 127),(R Z6651 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4636,(R Z7381 u104 104),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5150 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2619 u52 52),Z5861,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3464,Z6808,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3708,Z6980,(R u20 Z158 20)⟩,⟨(R u86 Z1053 86),(R Z4842 u106 106),(R (R Z7698 u94 94) u104 104),(R u86 Z1053 86)⟩,⟨Z1923,Z5532,Z1923,Z1923⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z6194 u82 82),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u79 Z343 79),Z3876,Z7136,(R u79 Z343 79)⟩,⟨Z1295,(R Z4958 u76 76),Z1295,Z1295⟩,⟨Z2155,(R Z5656 u106 106),Z2155,Z2155⟩,⟨(R u127 Z3151 127),(R Z6474 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4342 u106 106),(R (R (R Z7273 u44 44) u82 82) u104 104),(R u79 Z556 79)⟩,⟨(R u20 Z1411 20),(R Z5048 u76 76),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5779,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3274 63),(R Z6686 u44 44),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4722 u124 124),(R Z7448 u44 44),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5177 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R u116 (R Z2699 u84 84) 116) u124 124),Z5958,(R (R u116 (R Z2699 u84 84) 116) u124 124),(R (R u116 (R Z2699 u84 84) 116) u124 124)⟩,⟨Z3524,Z6828,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R (R Z6865 u104 104) u110 110),(R u65 Z24 65)⟩,⟨(R u79 Z787 79),Z4755,(R (R Z7613 u44 44) u104 104),(R u79 Z787 79)⟩,⟨Z1789,(R Z5436 u106 106),Z1789,Z1789⟩,⟨(R (R Z2776 u22 22) u38 38),Z6030,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3758,(R (R Z7042 u82 82) u94 94),(R u65 Z225 65)⟩,⟨(R u88 Z1161 88),Z4867,(R Z7753 u104 104),(R u88 Z1161 88)⟩,⟨(R Z2024 u104 104),Z5565,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2961,Z6242,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z415 1),Z4002,(R Z7180 u82 82),(R u1 Z415 1)⟩,⟨Z1330,(R Z4980 u76 76),Z1330,Z1330⟩,⟨Z2238,Z5712,Z2238,Z2238⟩,⟨Z3201,Z6547,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z648 79),Z4458,(R Z7321 u94 94),(R u79 Z648 79)⟩,⟨Z1471,(R Z5108 u106 106),Z1471,Z1471⟩,⟨(R u113 Z2526 113),(R Z5830 u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3376,(R Z6741 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,Z6895,(R u1 Z44 1)⟩,⟨(R u20 Z922 20),(R Z4806 u106 106),(R Z7647 u44 44),(R u20 Z922 20)⟩,⟨Z1822,(R Z5489 u106 106),Z1822,Z1822⟩,⟨(R u63 Z2808 63),Z6099,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u86 Z276 86),Z3814,Z7081,(R u86 Z276 86)⟩,⟨Z1247,Z4891,(R Z7802 u104 104),Z1247⟩,⟨(R Z2052 u38 38),(R Z5582 u124 124),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z3013 u124 124),Z6291,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z472,(R Z4074 u76 76),(R Z7226 u82 82),Z472⟩,⟨Z1371,(R Z5006 u76 76),Z1371,Z1371⟩,⟨Z2321,(R Z5737 u106 106),Z2321,Z2321⟩,⟨(R u63 Z3241 63),Z6595,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z694,Z4542,(R (R Z7346 u94 94) u104 104),Z694⟩,⟨Z1512,Z5134,Z1512,Z1512⟩,⟨(R u49 Z2549 49),(R Z5847 u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3436,Z6769,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3686,(R Z6921 u94 94),(R u65 Z118 65)⟩,⟨(R (R (R u20 Z992 20) u24 24) u52 52),Z4823,(R Z7680 u44 44),(R (R (R u20 Z992 20) u24 24) u52 52)⟩,⟨(R Z1892 u38 38),Z5511,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2855,(R Z6151 u44 44),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z305 15),Z3858,(R Z7118 u94 94),(R u15 Z305 15)⟩,⟨Z1282,(R Z4910 u76 76),(R (R Z7845 u44 44) u110 110),Z1282⟩,⟨(R Z2131 u106 106),(R Z5630 u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3063 127),(R Z6430 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4162 u106 106),(R (R (R Z7244 u82 82) u94 94) u110 110),(R (R Z511 u76 76) u106 106)⟩,⟨(R u20 Z1399 20),(R (R Z5034 u76 76) u124 124),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2361,Z5763,Z2361,Z2361⟩,⟨(R u127 Z3261 127),(R Z6659 u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4658 u106 106),(R (R Z7388 u44 44) u110 110),(R u15 Z732 15)⟩,⟨Z1606,Z5156,Z1606,Z1606⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z5866 u124 124),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3491,(R Z6814 u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z163,Z3716,(R (R Z6988 u94 94) u110 110),Z163⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4848,(R (R (R Z7714 u94 94) u104 104) u110 110),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u102 Z1969 102),Z5537,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z6202 u82 82),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨Z353,Z3881,(R (R Z7154 u104 104) u110 110),Z353⟩,⟨Z1299,(R Z4962 u76 76),Z1299,Z1299⟩,⟨(R Z2159 u44 44),Z5662,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3162 127),(R Z6494 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z579,Z4358,(R (R Z7278 u44 44) u82 82),Z579⟩,⟨Z1421,(R (R Z5054 u76 76) u124 124),Z1421,Z1421⟩,⟨(R Z2475 u44 44),(R Z5784 u124 124),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3298 127),(R Z6698 u110 110),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4736 u76 76),(R Z7472 u104 104),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5183,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),Z5966,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3542,(R (R Z6832 u94 94) u104 104),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3560,(R Z6841 u104 104),(R u1 Z4 1)⟩,⟨(R u15 Z759 15),(R Z4741 u76 76),(R Z7567 u94 94),(R u15 Z759 15)⟩,⟨(R Z1735 u38 38),(R Z5188 u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2738 113),Z5991,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3733,Z7000,(R Z190 u84 84)⟩,⟨Z1129,Z4854,(R (R (R Z7723 u44 44) u94 94) u110 110),Z1129⟩,⟨(R (R u102 Z1975 102) u110 110),Z5543,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u49 Z2921 49),(R Z6211 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z376 u24 24),Z3895,Z7162,(R Z376 u24 24)⟩,⟨Z1304,(R Z4968 u76 76),Z1304,Z1304⟩,⟨(R Z2210 u44 44),(R Z5690 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3175,(R (R Z6518 u94 94) u110 110),Z3175,Z3175⟩⟩,⟨⟨(R Z590 u44 44),(R Z4393 u106 106),(R (R Z7286 u44 44) u82 82),(R Z590 u44 44)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5090,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z5817 u106 106),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3318,(R Z6714 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,Z6873,(R u65 Z31 65)⟩,⟨Z811,(R Z4761 u106 106),(R Z7626 u44 44),Z811⟩,⟨Z1799,(R Z5452 u124 124),Z1799,Z1799⟩,⟨(R u102 Z2787 102),Z6054,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3763,(R (R Z7049 u82 82) u110 110),(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4880,(R Z7761 u44 44),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2035,(R (R Z5570 u106 106) u124 124),Z2035,Z2035⟩,⟨Z2978,Z6255,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z440 65),Z4031,(R Z7187 u82 82),(R u65 Z440 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z4989 u76 76) u124 124),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5726,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R Z3225 u94 94),(R Z6556 u110 110),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z660 79),Z4494,Z7330,(R u79 Z660 79)⟩,⟨(R Z1494 u94 94),(R Z5113 u124 124),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2531 113),(R Z5835 u124 124),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3394,(R Z6749 u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,(R Z6905 u82 82),(R u65 Z66 65)⟩,⟨Z962,(R Z4811 u124 124),(R Z7655 u44 44),Z962⟩,⟨(R u116 Z1847 116),Z5496,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u63 Z2824 63),Z6110,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u86 Z285 86),Z3828,Z7106,(R u86 Z285 86)⟩,⟨Z1260,Z4897,(R (R (R Z7823 u44 44) u104 104) u110 110),Z1260⟩,⟨Z2084,Z5587,Z2084,Z2084⟩,⟨Z3018,(R Z6323 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z482,(R Z4106 u76 76),(R (R Z7231 u82 82) u104 104),Z482⟩,⟨Z1382,(R Z5011 u76 76),Z1382,Z1382⟩,⟨(R Z2343 u110 110),Z5742,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3249 127),(R Z6616 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4570,(R Z7355 u104 104),(R Z718 u94 94)⟩,⟨(R Z1525 u22 22),Z5140,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z5853,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3452,Z6781,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z139,Z3696,Z6936,Z139⟩,⟨Z1038,Z4832,(R Z7688 u94 94),Z1038⟩,⟨(R u102 Z1899 102),Z5520,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2881 u24 24) u52 52),Z6166,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u15 Z317 15),Z3863,(R (R Z7124 u94 94) u110 110),(R u15 Z317 15)⟩,⟨Z1288,(R Z4917 u76 76),Z1288,Z1288⟩,⟨Z2142,Z5638,Z2142,Z2142⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z6450 u94 94),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u15 Z519 15),Z4186,(R (R Z7252 u44 44) u82 82),(R u15 Z519 15)⟩,⟨Z1404,(R (R (R Z5040 u76 76) u106 106) u124 124),Z1404,Z1404⟩,⟨(R Z2372 u38 38),(R Z5769 u106 106),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3267 63),Z6671,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4690,(R Z7423 u94 94),(R u15 Z739 15)⟩,⟨(R Z1631 u24 24),Z5169,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u116 Z2679 116),(R Z5872 u124 124),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3510,Z6820,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3572,Z6846,(R u1 Z8 1)⟩,⟨(R u15 Z763 15),(R Z4746 u76 76),(R (R Z7581 u94 94) u104 104),(R u15 Z763 15)⟩,⟨(R u102 Z1751 102),(R Z5192 u124 124),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2745 113),Z6007,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z194,Z3739,Z7026,Z194⟩,⟨(R Z1150 u24 24),Z4858,Z7739,(R Z1150 u24 24)⟩,⟨Z2001,(R Z5549 u124 124),Z2001,Z2001⟩,⟨(R u113 Z2946 113),(R (R Z6219 u82 82) u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u88 Z385 88),(R Z3974 u76 76),(R Z7169 u110 110),(R u88 Z385 88)⟩,⟨Z1308,(R Z4973 u76 76),Z1308,Z1308⟩,⟨Z2218,(R Z5700 u124 124),Z2218,Z2218⟩,⟨Z3194,(R Z6527 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z622 15),(R Z4414 u124 124),Z7295,(R u15 Z622 15)⟩,⟨Z1454,Z5098,Z1454,Z1454⟩,⟨(R u49 Z2510 49),(R (R Z5821 u106 106) u124 124),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R Z6726 u44 44),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R Z6880 u110 110),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4766 u124 124),(R (R Z7636 u94 94) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1812,(R Z5466 u106 106),Z1812,Z1812⟩,⟨(R u86 Z2794 86),(R Z6075 u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z249,Z3771,Z7058,Z249⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4884 u106 106),(R (R Z7777 u44 44) u104 104),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2039,Z5574,Z2039,Z2039⟩,⟨Z2988,(R Z6267 u104 104),Z2988,Z2988⟩⟩,⟨⟨(R u65 Z449 65),Z4046,(R (R Z7197 u44 44) u82 82),(R u65 Z449 65)⟩,⟨Z1356,(R Z4998 u76 76),Z1356,Z1356⟩,⟨Z2295,(R Z5730 u124 124),Z2295,Z2295⟩,⟨(R (R Z3229 u94 94) u110 110),Z6566,(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨Z683,Z4510,(R Z7336 u104 104),Z683⟩,⟨Z1499,(R Z5120 u106 106),Z1499,Z1499⟩,⟨(R u113 Z2537 113),(R Z5839 u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3412,(R Z6754 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3663,(R Z6911 u82 82),Z88⟩,⟨(R Z966 u84 84),Z4815,(R (R Z7668 u44 44) u104 104),(R Z966 u84 84)⟩,⟨(R u116 Z1854 116),Z5503,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u127 Z2840 127),(R Z6127 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3832,Z7110,(R u102 (R u86 Z289 86) 102)⟩,⟨Z1265,(R Z4901 u124 124),(R (R Z7829 u104 104) u110 110),Z1265⟩,⟨Z2108,(R Z5601 u106 106),Z2108,Z2108⟩,⟨(R u63 Z3025 63),(R Z6336 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z491,(R Z4118 u76 76),(R Z7237 u82 82),Z491⟩,⟨Z1392,(R (R Z5019 u76 76) u124 124),Z1392,Z1392⟩,⟨Z2349,Z5747,Z2349,Z2349⟩,⟨(R u127 Z3253 127),(R (R Z6639 u104 104) u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),Z4587,Z7360,(R (R Z722 u94 94) u110 110)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5146 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,(R Z5858 u124 124),Z2594,Z2594⟩,⟨Z3460,(R Z6788 u44 44),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z152,Z3703,Z6972,Z152⟩,⟨(R Z1048 u22 22),(R Z4836 u124 124),(R (R Z7693 u94 94) u110 110),(R Z1048 u22 22)⟩,⟨(R u102 Z1906 102),Z5529,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z6182 u82 82),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z335 79),Z3873,Z7131,(R u79 Z335 79)⟩,⟨Z1292,(R Z4952 u76 76),Z1292,Z1292⟩,⟨Z2146,(R Z5652 u124 124),Z2146,Z2146⟩,⟨(R u63 Z3127 63),Z6462,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4326,(R (R Z7260 u44 44) u82 82),(R u79 Z550 79)⟩,⟨(R u20 Z1408 20),(R Z5044 u76 76),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5773 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),(R Z6682 u44 44),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4710,(R Z7434 u94 94),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5174 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R Z2696 u84 84) 116),(R Z5935 u44 44),(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩,⟨Z3517,(R Z6824 u44 44),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R Z6858 u44 44),(R u65 Z20 65)⟩,⟨(R u15 Z767 15),(R Z4750 u76 76),Z7596,(R u15 Z767 15)⟩,⟨Z1786,(R Z5429 u124 124),Z1786,Z1786⟩,⟨Z2764,Z6023,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z211 1),Z3746,(R Z7037 u82 82),(R u1 Z211 1)⟩,⟨(R u88 Z1156 88),Z4864,(R (R Z7749 u44 44) u104 104),(R u88 Z1156 88)⟩,⟨Z2016,Z5562,Z2016,Z2016⟩,⟨(R u113 Z2955 113),(R Z6230 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3995,(R Z7176 u82 82),(R Z401 u104 104)⟩,⟨Z1317,(R (R Z4977 u76 76) u124 124),Z1317,Z1317⟩,⟨Z2230,(R Z5707 u124 124),Z2230,Z2230⟩,⟨Z3198,Z6539,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z645 79),Z4426,(R Z7300 u104 104),(R u79 Z645 79)⟩,⟨Z1465,Z5104,Z1465,Z1465⟩,⟨(R u49 Z2518 49),(R Z5826 u124 124),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3372,(R Z6737 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R Z6890 u94 94),(R u1 Z41 1)⟩,⟨(R u20 Z879 20),Z4802,(R Z7642 u94 94),(R u20 Z879 20)⟩,⟨Z1817,(R Z5486 u124 124),Z1817,Z1817⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z6086 u110 110),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3810,Z7070,(R (R Z271 u22 22) u38 38)⟩,⟨Z1235,(R Z4888 u106 106),(R Z7789 u44 44),Z1235⟩,⟨Z2049,(R Z5579 u124 124),Z2049,Z2049⟩,⟨Z2998,(R Z6280 u110 110),Z2998,Z2998⟩⟩,⟨⟨Z463,(R Z4063 u76 76),(R (R Z7220 u82 82) u104 104),Z463⟩,⟨Z1366,(R Z5002 u76 76),Z1366,Z1366⟩,⟨Z2317,(R Z5734 u106 106),Z2317,Z2317⟩,⟨(R u63 Z3237 63),(R Z6583 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z691,Z4530,Z7342,Z691⟩,⟨Z1506,Z5127,Z1506,Z1506⟩,⟨(R u49 Z2546 49),(R Z5844 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3432,(R Z6762 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,Z6917,(R u65 Z115 65)⟩,⟨(R u20 Z973 20),Z4820,(R Z7674 u110 110),(R u20 Z973 20)⟩,⟨(R u116 Z1864 116),(R Z5508 u124 124),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u127 Z2849 127),(R Z6143 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3848,(R Z7114 u110 110),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1273,(R Z4907 u76 76),(R Z7836 u44 44),Z1273⟩,⟨Z2125,(R Z5615 u124 124),Z2125,Z2125⟩,⟨(R u127 Z3057 127),(R Z6406 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4142,(R (R (R Z7241 u82 82) u94 94) u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨(R u20 Z1396 20),(R Z5031 u76 76),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2355,Z5751,Z2355,Z2355⟩,⟨(R u127 Z3257 127),(R Z6654 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4642 u124 124),(R Z7382 u104 104),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5152,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z5863,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3465,(R Z6811 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z159,Z3710,Z6981,Z159⟩,⟨(R u86 Z1057 86),Z4843,(R (R Z7707 u44 44) u94 94),(R u86 Z1057 86)⟩,⟨(R u102 Z1956 102),Z5534,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u116 Z2896 116),(R Z6195 u82 82),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u79 Z344 79),Z3878,(R Z7138 u104 104),(R u79 Z344 79)⟩,⟨Z1296,(R (R Z4959 u76 76) u106 106),Z1296,Z1296⟩,⟨Z2156,Z5659,Z2156,Z2156⟩,⟨(R u127 Z3152 127),(R Z6476 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4343 u106 106),(R (R (R Z7274 u82 82) u104 104) u110 110),(R u79 Z557 79)⟩,⟨(R u20 Z1412 20),(R Z5051 u76 76),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5781 u124 124),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),(R Z6687 u44 44),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4726,(R Z7463 u44 44),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5178,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,Z5959,Z2700,Z2700⟩,⟨Z3536,(R Z6829 u94 94),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3601,(R Z6867 u104 104),(R u65 Z25 65)⟩,⟨(R u79 Z788 79),Z4756,(R Z7616 u104 104),(R u79 Z788 79)⟩,⟨Z1791,Z5439,Z1791,Z1791⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6034 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,(R Z7043 u82 82),(R u65 Z226 65)⟩,⟨(R u88 Z1162 88),(R Z4876 u106 106),(R Z7754 u44 44),(R u88 Z1162 88)⟩,⟨(R Z2025 u104 104),(R Z5566 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2965,Z6243,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z424 1),Z4005,(R (R Z7181 u82 82) u104 104),(R u1 Z424 1)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z4983 u76 76),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2240,Z5713,Z2240,Z2240⟩,⟨Z3203,(R Z6550 u44 44),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z656 79),Z4466,Z7322,(R u79 Z656 79)⟩,⟨Z1490,Z5109,Z1490,Z1490⟩,⟨(R u113 Z2527 113),Z5831,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3378,Z6742,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R Z6896 u44 44),(R u1 Z45 1)⟩,⟨(R u20 Z923 20),Z4807,(R Z7648 u110 110),(R u20 Z923 20)⟩,⟨Z1825,(R Z5490 u106 106),Z1825,Z1825⟩,⟨(R u63 Z2811 63),(R Z6102 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u102 Z277 102),Z3816,Z7095,(R u102 Z277 102)⟩,⟨Z1248,Z4893,(R (R Z7808 u44 44) u110 110),Z1248⟩,⟨(R Z2053 u38 38),Z5583,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z3014 u106 106) u124 124),Z6302,(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨Z474,(R Z4077 u76 76),(R (R Z7227 u82 82) u94 94),Z474⟩,⟨Z1375,(R Z5007 u76 76),Z1375,Z1375⟩,⟨Z2338,Z5738,Z2338,Z2338⟩,⟨(R u63 Z3242 63),Z6599,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z695,(R Z4545 u124 124),(R (R Z7348 u44 44) u94 94),Z695⟩,⟨Z1513,Z5135,Z1513,Z1513⟩,⟨(R u49 Z2550 49),(R (R Z5848 u106 106) u124 124),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3437,(R Z6772 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3688,Z6924,(R u65 Z126 65)⟩,⟨(R (R (R u20 Z995 20) u24 24) u52 52),(R Z4824 u124 124),(R Z7681 u44 44),(R (R (R u20 Z995 20) u24 24) u52 52)⟩,⟨(R Z1893 u38 38),(R Z5514 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2859,(R Z6155 u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z308 15),Z3859,(R Z7119 u94 94),(R u15 Z308 15)⟩,⟨Z1283,(R Z4911 u76 76),(R Z7848 u44 44),Z1283⟩,⟨(R Z2133 u106 106),(R Z5632 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3068 u124 124),(R Z6431 u44 44),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z512,Z4170,(R (R Z7246 u82 82) u94 94),Z512⟩,⟨Z1400,(R Z5035 u76 76),Z1400,Z1400⟩,⟨Z2364,Z5764,Z2364,Z2364⟩,⟨(R u127 Z3263 127),(R Z6660 u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z733 15),(R Z4660 u106 106),(R Z7390 u44 44),(R u15 Z733 15)⟩,⟨(R Z1627 u24 24),(R Z5165 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2632 113),Z5867,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3493,Z6816,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z174,Z3718,(R Z6994 u104 104),Z174⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4849,(R (R Z7716 u94 94) u104 104),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5538,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨Z2912,(R Z6203 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z357,Z3882,(R Z7156 u104 104),Z357⟩,⟨Z1300,(R Z4963 u76 76),Z1300,Z1300⟩,⟨Z2161,Z5671,Z2161,Z2161⟩,⟨(R u127 Z3163 127),(R Z6495 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z586,(R Z4362 u124 124),(R (R Z7279 u82 82) u110 110),Z586⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5055 u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2476 u44 44),Z5785,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3299 127),(R Z6699 u110 110),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4737 u76 76),(R Z7473 u104 104),(R u79 Z752 79)⟩,⟨Z1712,Z5184,Z1712,Z1712⟩,⟨(R u113 Z2727 113),Z5979,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3543,(R (R Z6834 u44 44) u94 94),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3561,Z6842,(R u1 Z5 1)⟩,⟨(R u15 Z760 15),(R Z4743 u76 76),(R Z7573 u44 44),(R u15 Z760 15)⟩,⟨Z1736,Z5189,Z1736,Z1736⟩,⟨(R u113 Z2739 113),Z5995,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3735,(R (R Z7017 u44 44) u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨Z1141,Z4855,(R (R Z7725 u44 44) u94 94),Z1141⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R Z5544 u106 106),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u49 Z2932 49),(R (R Z6214 u44 44) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z377 u24 24),Z3903,(R (R Z7163 u44 44) u110 110),(R Z377 u24 24)⟩,⟨Z1305,(R Z4969 u76 76),Z1305,Z1305⟩,⟨(R Z2212 u44 44),(R Z5692 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3177,(R (R Z6519 u94 94) u110 110),Z3177,Z3177⟩⟩,⟨⟨(R Z591 u44 44),(R Z4394 u106 106),(R (R Z7289 u82 82) u110 110),(R Z591 u44 44)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z5094,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z5818 u106 106),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3319,Z6719,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R (R Z6874 u44 44) u110 110),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4763,Z7632,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1800,Z5453,Z1800,Z1800⟩,⟨(R u86 Z2788 86),(R Z6058 u94 94),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z239 65),Z3764,(R Z7052 u82 82),(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4881 u124 124),(R Z7762 u44 44),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2036,(R Z5571 u106 106),Z2036,Z2036⟩,⟨Z2979,Z6258,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z441 65),Z4034,(R Z7190 u82 82),(R u65 Z441 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z4990 u76 76),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5727,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R (R Z3226 u94 94) u110 110),Z6562,(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨Z669,Z4498,Z7331,Z669⟩,⟨(R Z1495 u94 94),Z5114,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2532 113),Z5836,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3395,(R Z6751 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R (R Z6906 u82 82) u94 94),(R u65 Z68 65)⟩,⟨Z963,Z4812,Z7658,Z963⟩,⟨Z1848,Z5498,Z1848,Z1848⟩,⟨(R u63 Z2826 63),Z6118,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z286 102),Z3829,(R Z7107 u94 94),(R u102 Z286 102)⟩,⟨Z1261,Z4898,(R (R Z7825 u44 44) u104 104),Z1261⟩,⟨Z2104,Z5597,Z2104,Z2104⟩,⟨(R u63 Z3019 63),(R Z6330 u44 44),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z483,(R Z4109 u76 76),(R (R Z7233 u44 44) u82 82),Z483⟩,⟨Z1388,(R (R Z5014 u76 76) u106 106),Z1388,Z1388⟩,⟨(R Z2344 u110 110),Z5743,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3250 127),Z6626,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z719 u110 110),Z4574,Z7356,(R Z719 u110 110)⟩,⟨(R Z1526 u22 22),(R Z5141 u106 106),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2572 113),(R Z5855 u124 124),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3455,(R Z6782 u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z141,Z3697,Z6961,Z141⟩,⟨(R Z1044 u22 22),Z4833,(R (R Z7690 u94 94) u104 104),(R Z1044 u22 22)⟩,⟨(R u102 Z1900 102),Z5521,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2882 u24 24) u52 52),Z6167,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u15 Z320 15),Z3864,(R Z7126 u94 94),(R u15 Z320 15)⟩,⟨Z1289,(R Z4918 u76 76),Z1289,Z1289⟩,⟨Z2143,Z5643,Z2143,Z2143⟩,⟨(R (R Z3096 u44 44) u52 52),Z6454,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u15 Z525 15),Z4314,(R (R Z7253 u82 82) u110 110),(R u15 Z525 15)⟩,⟨(R u20 Z1405 20),(R (R Z5041 u76 76) u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2401,(R Z5770 u106 106),Z2401,Z2401⟩,⟨(R u63 Z3268 63),(R (R Z6674 u44 44) u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4694,Z7424,(R u15 Z741 15)⟩,⟨(R u88 Z1649 88),(R Z5170 u124 124),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u116 Z2685 116),Z5875,(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3512,Z6821,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,Z6847,(R u1 Z12 1)⟩,⟨(R u15 Z764 15),(R Z4747 u76 76),(R (R Z7583 u44 44) u94 94),(R u15 Z764 15)⟩,⟨(R Z1762 u106 106),Z5419,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2750,(R Z6011 u44 44),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z200 1),Z3741,(R (R Z7027 u44 44) u110 110),(R u1 Z200 1)⟩,⟨(R Z1151 u24 24),Z4860,Z7740,(R Z1151 u24 24)⟩,⟨Z2002,Z5550,Z2002,Z2002⟩,⟨(R u113 Z2947 113),(R (R Z6220 u82 82) u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z390,Z3978,Z7172,Z390⟩,⟨Z1309,(R Z4974 u76 76),Z1309,Z1309⟩,⟨Z2219,(R Z5703 u124 124),Z2219,Z2219⟩,⟨Z3195,(R Z6530 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z630 15),(R Z4416 u124 124),(R Z7296 u94 94),(R u15 Z630 15)⟩,⟨Z1455,(R Z5100 u124 124),Z1455,Z1455⟩,⟨(R u49 Z2511 49),(R Z5822 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,(R Z6727 u110 110),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R Z6884 u82 82),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4767,(R (R Z7638 u44 44) u94 94),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1813,Z5472,Z1813,Z1813⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6078,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨Z258,Z3773,Z7062,Z258⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4885 u106 106),(R Z7780 u104 104),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2040,(R Z5575 u124 124),Z2040,Z2040⟩,⟨Z2989,Z6270,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z450 65),(R Z4050 u76 76),(R Z7215 u82 82),(R u65 Z450 65)⟩,⟨Z1357,(R Z4999 u76 76),Z1357,Z1357⟩,⟨Z2300,Z5731,Z2300,Z2300⟩,⟨(R u63 Z3233 63),Z6567,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z688,Z4522,(R Z7338 u44 44),Z688⟩,⟨Z1501,Z5123,Z1501,Z1501⟩,⟨(R u113 Z2538 113),(R Z5840 u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,(R (R Z6757 u82 82) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,(R (R Z6912 u44 44) u82 82),(R u1 Z91 1)⟩,⟨(R Z967 u84 84),Z4816,(R Z7671 u104 104),(R Z967 u84 84)⟩,⟨(R u116 Z1858 116),(R Z5504 u124 124),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u127 Z2841 127),Z6130,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u86 Z290 86),Z3842,(R Z7111 u104 104),(R u86 Z290 86)⟩,⟨Z1267,Z4902,(R Z7832 u104 104),Z1267⟩,⟨Z2109,Z5604,Z2109,Z2109⟩,⟨(R u63 Z3036 63),Z6342,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z502,Z4130,(R (R Z7238 u82 82) u94 94),Z502⟩,⟨Z1393,(R Z5020 u76 76),Z1393,Z1393⟩,⟨Z2351,(R Z5748 u124 124),Z2351,Z2351⟩,⟨(R u127 Z3254 127),(R (R Z6640 u104 104) u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),(R Z4622 u106 106),Z7361,(R (R Z723 u94 94) u110 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5147,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2608 49),Z5859,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3462,Z6806,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3704,(R Z6977 u44 44),(R u20 Z153 20)⟩,⟨(R u86 Z1051 86),Z4837,(R Z7695 u94 94),(R u86 Z1051 86)⟩,⟨(R u102 Z1907 102),(R Z5530 u124 124),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u116 Z2886 116),(R Z6186 u82 82),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u79 Z340 79),Z3874,(R Z7132 u44 44),(R u79 Z340 79)⟩,⟨Z1293,(R Z4953 u76 76),Z1293,Z1293⟩,⟨Z2153,Z5653,Z2153,Z2153⟩,⟨(R u63 Z3128 63),(R Z6466 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4338,(R (R Z7267 u44 44) u82 82),(R u79 Z551 79)⟩,⟨(R u20 Z1409 20),(R Z5046 u76 76),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5775,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),(R Z6683 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4714 u124 124),(R Z7442 u94 94),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5175 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R u116 (R Z2697 u84 84) 116) u124 124),(R Z5938 u110 110),(R (R u116 (R Z2697 u84 84) 116) u124 124),(R (R u116 (R Z2697 u84 84) 116) u124 124)⟩,⟨Z3521,(R Z6825 u110 110),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R Z6863 u104 104),(R u65 Z21 65)⟩,⟨(R u15 Z768 15),Z4753,Z7604,(R u15 Z768 15)⟩,⟨Z1787,Z5430,Z1787,Z1787⟩,⟨(R Z2774 u38 38),Z6026,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3747,(R Z7040 u82 82),(R u1 Z213 1)⟩,⟨(R u88 Z1158 88),Z4865,(R (R Z7750 u104 104) u110 110),(R u88 Z1158 88)⟩,⟨Z2019,Z5563,Z2019,Z2019⟩,⟨(R u113 Z2956 113),(R Z6231 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z406,Z3998,(R (R Z7177 u82 82) u94 94),Z406⟩,⟨Z1318,(R Z4978 u76 76),Z1318,Z1318⟩,⟨Z2236,Z5709,Z2236,Z2236⟩,⟨Z3199,(R Z6543 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z646 79),Z4450,(R Z7303 u110 110),(R u79 Z646 79)⟩,⟨Z1467,Z5105,Z1467,Z1467⟩,⟨(R u49 Z2524 49),Z5827,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3373,Z6738,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,Z6891,(R u1 Z42 1)⟩,⟨(R Z889 u22 22),Z4803,(R Z7645 u104 104),(R Z889 u22 22)⟩,⟨Z1818,Z5487,Z1818,Z1818⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6088 u110 110),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3811,(R Z7071 u94 94),(R (R Z272 u22 22) u38 38)⟩,⟨Z1236,Z4889,(R (R Z7798 u44 44) u104 104),Z1236⟩,⟨Z2050,Z5580,Z2050,Z2050⟩,⟨Z3009,Z6286,Z3009,Z3009⟩⟩,⟨⟨Z470,(R Z4065 u76 76),(R (R Z7222 u44 44) u82 82),Z470⟩,⟨Z1369,(R Z5004 u76 76),Z1369,Z1369⟩,⟨Z2318,(R Z5735 u106 106),Z2318,Z2318⟩,⟨(R u63 Z3239 63),(R Z6587 u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z692,Z4534,(R Z7343 u94 94),Z692⟩,⟨Z1507,Z5128,Z1507,Z1507⟩,⟨(R u49 Z2547 49),(R (R Z5845 u106 106) u124 124),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3433,(R Z6763 u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,Z6919,(R u65 Z116 65)⟩,⟨(R u20 Z978 20),Z4821,Z7677,(R u20 Z978 20)⟩,⟨(R Z1866 u104 104),Z5509,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u127 Z2850 127),Z6147,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z300,Z3849,Z7116,Z300⟩,⟨Z1274,(R Z4908 u76 76),(R Z7839 u110 110),Z1274⟩,⟨Z2128,(R Z5625 u106 106),Z2128,Z2128⟩,⟨(R u127 Z3061 127),Z6410,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4146,(R (R Z7242 u82 82) u94 94),(R (R Z509 u76 76) u106 106)⟩,⟨Z1397,(R Z5032 u76 76),Z1397,Z1397⟩,⟨Z2358,(R Z5752 u124 124),Z2358,Z2358⟩,⟨(R u127 Z3259 127),(R Z6655 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4646,(R Z7383 u44 44),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5153,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z5864 u124 124),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3467,Z6812,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3713,(R (R Z6985 u94 94) u104 104),(R u20 Z160 20)⟩,⟨(R u86 Z1058 86),Z4844,(R (R Z7708 u94 94) u110 110),(R u86 Z1058 86)⟩,⟨(R u102 Z1957 102),(R Z5535 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u116 (R u88 Z2898 88) 116),(R Z6198 u82 82),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R u79 Z346 79),Z3879,Z7144,(R u79 Z346 79)⟩,⟨Z1297,(R Z4960 u76 76),Z1297,Z1297⟩,⟨(R Z2157 u44 44),Z5660,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3153 127),Z6486,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4350,(R (R Z7276 u82 82) u104 104),(R Z562 u76 76)⟩,⟨Z1413,(R (R Z5052 u76 76) u124 124),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5782,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),(R Z6695 u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4730 u124 124),Z7467,(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5179,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),(R Z5962 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3539,(R Z6830 u94 94),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3602,(R Z6868 u104 104),(R u65 Z26 65)⟩,⟨(R u79 Z793 79),Z4757,(R Z7617 u104 104),(R u79 Z793 79)⟩,⟨Z1796,Z5440,Z1796,Z1796⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6035 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3760,(R (R Z7046 u82 82) u104 104),(R u65 Z227 65)⟩,⟨Z1167,Z4877,(R Z7755 u110 110),Z1167⟩,⟨(R Z2027 u104 104),(R Z5567 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2966,Z6246,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z426 1),Z4006,(R (R Z7183 u44 44) u82 82),(R u1 Z426 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z4984 u76 76) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2241,(R Z5715 u124 124),Z2241,Z2241⟩,⟨Z3208,(R Z6551 u44 44),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z657 79),Z4470,Z7324,(R u79 Z657 79)⟩,⟨Z1491,Z5110,Z1491,Z1491⟩,⟨(R u113 Z2528 113),Z5832,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3380,(R Z6743 u44 44),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,Z6900,(R u65 Z62 65)⟩,⟨Z935,Z4808,Z7650,Z935⟩,⟨Z1831,(R Z5491 u106 106),Z1831,Z1831⟩,⟨(R u63 Z2814 63),(R Z6103 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u86 Z281 86),Z3817,(R Z7096 u94 94),(R u86 Z281 86)⟩,⟨Z1256,Z4894,(R Z7810 u44 44),Z1256⟩,⟨(R Z2054 u38 38),(R Z5584 u124 124),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z6306 u94 94),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨Z475,(R Z4078 u76 76),(R Z7228 u82 82),Z475⟩,⟨Z1376,(R Z5008 u76 76),Z1376,Z1376⟩,⟨Z2339,Z5739,Z2339,Z2339⟩,⟨(R u63 Z3244 63),(R Z6603 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z697,(R Z4546 u124 124),(R (R Z7349 u94 94) u110 110),Z697⟩,⟨Z1516,(R Z5136 u124 124),Z1516,Z1516⟩,⟨(R u49 Z2551 49),(R Z5849 u106 106),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3439,(R Z6774 u44 44),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3689,(R Z6927 u44 44),(R u65 Z127 65)⟩,⟨(R (R (R u20 Z996 20) u24 24) u52 52),Z4825,(R Z7683 u110 110),(R (R (R u20 Z996 20) u24 24) u52 52)⟩,⟨(R Z1894 u38 38),Z5517,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2862,(R Z6156 u110 110),Z2862,Z2862⟩⟩,⟨⟨(R u15 Z309 15),Z3860,(R Z7120 u94 94),(R u15 Z309 15)⟩,⟨Z1285,(R Z4913 u76 76),Z1285,Z1285⟩,⟨(R Z2134 u106 106),(R Z5634 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z6434 u110 110),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u15 Z513 15),Z4174,(R (R Z7247 u82 82) u94 94),(R u15 Z513 15)⟩,⟨Z1401,(R (R Z5037 u76 76) u106 106),Z1401,Z1401⟩,⟨Z2367,Z5765,Z2367,Z2367⟩,⟨Z3264,Z6666,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z734 15),(R Z4670 u106 106),(R Z7393 u110 110),(R u15 Z734 15)⟩,⟨(R Z1628 u24 24),Z5166,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2633 113),(R Z5869 u124 124),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3495,Z6817,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z180,Z3719,Z6995,Z180⟩,⟨(R u86 Z1112 86),Z4851,(R (R Z7717 u94 94) u104 104),(R u86 Z1112 86)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z5539,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u49 Z2914 49),(R (R Z6206 u82 82) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z360,Z3883,(R Z7157 u104 104),Z360⟩,⟨Z1301,(R (R Z4964 u76 76) u124 124),Z1301,Z1301⟩,⟨(R Z2162 u44 44),(R Z5680 u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3164 127),(R (R Z6507 u94 94) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4366,(R Z7282 u82 82),(R Z587 u44 44)⟩,⟨(R (R Z1442 u84 84) u124 124),(R (R Z5056 u76 76) u124 124),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R Z2477 u44 44),(R Z5786 u124 124),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3300 127),(R Z6700 u110 110),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4738 u76 76),(R (R Z7479 u44 44) u110 110),(R u79 Z754 79)⟩,⟨Z1727,(R Z5185 u124 124),Z1727,Z1727⟩,⟨(R u113 Z2731 113),Z5982,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3553,(R (R Z6835 u94 94) u110 110),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,(R Z6843 u44 44),(R u1 Z6 1)⟩,⟨(R u15 Z761 15),(R (R Z4744 u76 76) u106 106),Z7577,(R u15 Z761 15)⟩,⟨(R Z1737 u38 38),(R Z5190 u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2743 113),(R Z6003 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3737,(R (R Z7018 u104 104) u110 110),(R (R Z192 u76 76) u84 84)⟩,⟨Z1142,Z4856,(R (R Z7726 u44 44) u94 94),Z1142⟩,⟨Z1977,Z5547,Z1977,Z1977⟩,⟨(R u113 Z2940 113),(R (R Z6215 u44 44) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3931,(R Z7165 u44 44),(R Z378 u24 24)⟩,⟨Z1306,(R Z4971 u76 76),Z1306,Z1306⟩,⟨(R Z2214 u44 44),Z5694,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3182,(R (R Z6520 u94 94) u110 110),Z3182,Z3182⟩⟩,⟨⟨Z618,(R Z4395 u106 106),(R Z7292 u82 82),Z618⟩,⟨Z1447,(R Z5095 u106 106),Z1447,Z1447⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z5819 u106 106),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3320,(R Z6720 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3616,(R Z6876 u44 44),Z35⟩,⟨(R u49 (R u1 Z827 1) 49),Z4764,(R Z7633 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1808,(R Z5457 u106 106),Z1808,Z1808⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6062,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨Z244,Z3765,Z7056,Z244⟩,⟨(R u88 Z1217 88),Z4882,(R Z7765 u110 110),(R u88 Z1217 88)⟩,⟨Z2037,Z5572,Z2037,Z2037⟩,⟨Z2981,Z6262,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z446 65),Z4038,(R (R Z7191 u82 82) u94 94),(R u65 Z446 65)⟩,⟨Z1341,(R Z4991 u76 76),Z1341,Z1341⟩,⟨(R (R Z2293 u76 76) u124 124),Z5728,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R (R Z3227 u94 94) u110 110),Z6563,(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨Z671,Z4502,(R Z7332 u94 94),Z671⟩,⟨(R Z1496 u94 94),Z5115,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2533 113),(R Z5837 u124 124),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3397,(R Z6752 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,(R Z6907 u82 82),(R u65 Z70 65)⟩,⟨(R Z964 u84 84),Z4813,Z7659,(R Z964 u84 84)⟩,⟨(R u116 Z1852 116),Z5499,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u127 Z2834 127),Z6122,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u86 Z287 86),Z3830,Z7108,(R u86 Z287 86)⟩,⟨Z1262,(R Z4899 u124 124),(R (R Z7826 u44 44) u104 104),Z1262⟩,⟨Z2105,Z5598,Z2105,Z2105⟩,⟨(R u63 Z3023 63),(R Z6331 u44 44),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z484,(R Z4110 u76 76),(R (R Z7234 u82 82) u110 110),Z484⟩,⟨Z1389,(R Z5017 u76 76),Z1389,Z1389⟩,⟨(R Z2345 u110 110),Z5744,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3251 127),(R Z6631 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4585,(R Z7357 u44 44),(R (R Z720 u94 94) u110 110)⟩,⟨Z1553,Z5144,Z1553,Z1553⟩,⟨(R u113 Z2573 113),Z5856,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3456,Z6783,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z146,Z3699,Z6970,Z146⟩,⟨(R Z1045 u22 22),Z4834,(R Z7691 u94 94),(R Z1045 u22 22)⟩,⟨(R u102 Z1901 102),(R Z5525 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2883 u24 24),(R Z6170 u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z328 79),Z3866,(R Z7127 u94 94),(R u79 Z328 79)⟩,⟨Z1290,(R (R Z4919 u76 76) u124 124),Z1290,Z1290⟩,⟨Z2144,(R Z5648 u124 124),Z2144,Z2144⟩,⟨(R (R Z3097 u44 44) u52 52),Z6455,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u15 Z530 15),Z4318,(R Z7255 u82 82),(R u15 Z530 15)⟩,⟨Z1406,(R Z5042 u76 76),Z1406,Z1406⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5771 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),(R (R Z6675 u44 44) u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4696,(R Z7427 u104 104),(R u79 Z742 79)⟩,⟨(R u88 Z1650 88),(R Z5172 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R u116 Z2694 116) u124 124),Z5879,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩,⟨Z3514,(R Z6822 u104 104),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3578,(R Z6851 u44 44),(R u1 Z18 1)⟩,⟨(R u15 Z765 15),(R Z4748 u76 76),(R Z7587 u94 94),(R u15 Z765 15)⟩,⟨Z1765,(R Z5424 u106 106),Z1765,Z1765⟩,⟨Z2753,(R Z6015 u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z201 1),Z3742,(R Z7029 u44 44),(R u1 Z201 1)⟩,⟨(R Z1153 u24 24),(R Z4861 u106 106),(R Z7743 u44 44),(R Z1153 u24 24)⟩,⟨Z2003,(R Z5559 u106 106),Z2003,Z2003⟩,⟨(R u113 Z2952 113),(R Z6226 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3990,(R Z7173 u82 82),(R u88 Z391 88)⟩,⟨Z1312,(R Z4975 u76 76),Z1312,Z1312⟩,⟨Z2223,Z5704,Z2223,Z2223⟩,⟨Z3196,(R Z6531 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z634 15),Z4418,Z7297,(R u15 Z634 15)⟩,⟨Z1456,Z5102,Z1456,Z1456⟩,⟨(R u49 Z2512 49),Z5823,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3326,(R Z6731 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,Z6885,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4799,(R (R Z7639 u94 94) u110 110),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1814,(R Z5481 u106 106),Z1814,Z1814⟩,⟨(R u102 Z2796 102),(R Z6082 u44 44),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z268 u22 22),Z3774,(R Z7063 u44 44),(R Z268 u22 22)⟩,⟨(R u88 Z1228 88),(R Z4886 u106 106),(R Z7781 u104 104),(R u88 Z1228 88)⟩,⟨Z2047,Z5576,Z2047,Z2047⟩,⟨Z2990,(R Z6274 u44 44),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z452 65),(R Z4061 u76 76),(R (R Z7216 u82 82) u94 94),(R u65 Z452 65)⟩,⟨Z1363,(R (R Z5000 u76 76) u124 124),Z1363,Z1363⟩,⟨Z2314,(R Z5732 u106 106),Z2314,Z2314⟩,⟨(R u63 Z3234 63),(R Z6575 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z689,(R Z4526 u106 106),(R Z7339 u110 110),Z689⟩,⟨Z1503,Z5124,Z1503,Z1503⟩,⟨(R u113 Z2540 113),(R Z5842 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3418,(R Z6758 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,(R Z6915 u82 82),(R u1 Z92 1)⟩,⟨Z969,Z4818,(R Z7672 u104 104),Z969⟩,⟨Z1859,(R Z5506 u124 124),Z1859,Z1859⟩,⟨(R u127 Z2846 127),Z6131,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3845,Z7112,(R u102 Z291 102)⟩,⟨Z1268,(R Z4903 u124 124),(R (R Z7833 u44 44) u110 110),Z1268⟩,⟨Z2121,(R Z5606 u124 124),Z2121,Z2121⟩,⟨(R u63 Z3037 63),Z6346,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z506 u76 76),Z4134,(R (R Z7239 u82 82) u94 94),(R Z506 u76 76)⟩,⟨Z1394,(R (R Z5029 u76 76) u106 106),Z1394,Z1394⟩,⟨Z2352,Z5749,Z2352,Z2352⟩,⟨(R u127 Z3255 127),(R Z6647 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4634,(R (R Z7378 u44 44) u104 104),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5149,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),(R Z5860 u124 124),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3463,(R Z6807 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3707,(R Z6978 u110 110),(R u20 Z155 20)⟩,⟨(R u86 Z1052 86),Z4838,(R Z7696 u94 94),(R u86 Z1052 86)⟩,⟨Z1911,Z5531,Z1911,Z1911⟩,⟨(R u88 Z2889 88),(R (R Z6190 u82 82) u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z341 79),Z3875,(R Z7133 u110 110),(R u79 Z341 79)⟩,⟨Z1294,(R Z4956 u76 76),Z1294,Z1294⟩,⟨Z2154,Z5655,Z2154,Z2154⟩,⟨(R u63 Z3140 63),Z6470,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4341 u106 106),(R (R Z7272 u82 82) u104 104),(R u79 Z555 79)⟩,⟨Z1410,(R Z5047 u76 76),Z1410,Z1410⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5778,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3273 63),(R Z6685 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4718,(R Z7446 u104 104),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5176 u106 106) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R u116 (R Z2698 u84 84) 116) u124 124),(R Z5939 u110 110),(R (R u116 (R Z2698 u84 84) 116) u124 124),(R (R u116 (R Z2698 u84 84) 116) u124 124)⟩,⟨Z3522,Z6827,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R (R Z6864 u44 44) u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z786 79),Z4754,Z7611,(R u79 Z786 79)⟩,⟨Z1788,Z5431,Z1788,Z1788⟩,⟨(R Z2775 u22 22),Z6027,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R Z7041 u82 82),(R u65 Z221 65)⟩,⟨(R u88 Z1159 88),(R Z4866 u124 124),(R Z7752 u104 104),(R u88 Z1159 88)⟩,⟨Z2022,(R Z5564 u124 124),Z2022,Z2022⟩,⟨(R u113 Z2958 113),Z6234,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3999,(R Z7178 u82 82),(R u1 Z414 1)⟩,⟨Z1324,(R Z4979 u76 76),Z1324,Z1324⟩,⟨Z2237,(R Z5710 u106 106),Z2237,Z2237⟩,⟨Z3200,Z6546,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z647 79),Z4454,Z7305,(R u79 Z647 79)⟩,⟨Z1470,Z5107,Z1470,Z1470⟩,⟨(R u113 Z2525 113),Z5828,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3375,Z6739,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,(R Z6894 u104 104),(R u1 Z43 1)⟩,⟨Z917,Z4805,Z7646,Z917⟩,⟨Z1819,(R Z5488 u106 106),Z1819,Z1819⟩,⟨Z2806,Z6098,Z2806,Z2806⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3813,(R Z7077 u44 44),(R (R Z273 u22 22) u38 38)⟩,⟨Z1241,Z4890,(R Z7801 u104 104),Z1241⟩,⟨(R Z2051 u38 38),Z5581,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R (R Z3012 u106 106) u124 124),Z6290,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨Z471,(R Z4067 u76 76),(R (R Z7223 u82 82) u110 110),Z471⟩,⟨Z1370,(R (R Z5005 u76 76) u106 106),Z1370,Z1370⟩,⟨Z2319,(R (R Z5736 u106 106) u124 124),Z2319,Z2319⟩,⟨(R u63 Z3240 63),(R Z6588 u110 110),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z693,Z4538,(R Z7345 u94 94),Z693⟩,⟨Z1510,(R Z5131 u106 106),Z1510,Z1510⟩,⟨(R u49 Z2548 49),(R Z5846 u106 106),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3434,(R Z6768 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,Z6920,(R u65 Z117 65)⟩,⟨(R u20 Z984 20),Z4822,(R (R Z7678 u44 44) u110 110),(R u20 Z984 20)⟩,⟨Z1871,Z5510,Z1871,Z1871⟩,⟨(R u127 Z2852 127),(R Z6150 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3854,Z7117,(R u15 Z302 15)⟩,⟨Z1280,(R Z4909 u76 76),(R (R Z7844 u44 44) u110 110),Z1280⟩,⟨(R Z2130 u106 106),Z5628,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3062 127),Z6411,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4158,(R (R (R Z7243 u44 44) u82 82) u94 94),(R Z510 u106 106)⟩,⟨Z1398,(R Z5033 u76 76),Z1398,Z1398⟩,⟨Z2360,(R Z5761 u106 106),Z2360,Z2360⟩,⟨(R u127 Z3260 127),(R Z6658 u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4654 u106 106),Z7387,(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5155 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z5865,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3488,(R Z6813 u44 44),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3715,(R (R Z6987 u44 44) u94 94),(R u20 Z161 20)⟩,⟨Z1075,Z4845,(R (R (R Z7713 u44 44) u94 94) u104 104),Z1075⟩,⟨(R u102 Z1960 102),Z5536,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u88 Z2900 88),(R Z6199 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z349,Z3880,(R (R Z7153 u44 44) u104 104),Z349⟩,⟨Z1298,(R Z4961 u76 76),Z1298,Z1298⟩,⟨(R Z2158 u44 44),(R Z5661 u124 124),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3154 127),Z6490,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z567,Z4354,(R (R Z7277 u82 82) u104 104),Z567⟩,⟨(R u20 Z1414 20),(R Z5053 u76 76),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2454,Z5783,Z2454,Z2454⟩,⟨(R u127 Z3294 127),(R Z6696 u110 110),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4733 u76 76),(R (R Z7469 u44 44) u104 104),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5180,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),(R Z5963 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3540,(R Z6831 u94 94),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3604,(R Z6869 u44 44),(R u65 Z28 65)⟩,⟨(R u79 Z794 79),Z4758,(R Z7619 u110 110),(R u79 Z794 79)⟩,⟨Z1797,Z5443,Z1797,Z1797⟩,⟨(R (R Z2779 u22 22) u38 38),Z6038,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R Z7047 u82 82),(R u65 Z232 65)⟩,⟨Z1181,Z4878,Z7758,Z1181⟩,⟨(R Z2028 u104 104),(R Z5568 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2968,(R Z6250 u94 94),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z434 65),Z4007,(R (R Z7184 u82 82) u110 110),(R u65 Z434 65)⟩,⟨(R Z1337 u94 94),(R Z4987 u76 76),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2273,Z5716,Z2273,Z2273⟩,⟨Z3214,(R Z6554 u110 110),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z658 79),Z4482,(R Z7325 u104 104),(R u79 Z658 79)⟩,⟨Z1492,Z5111,Z1492,Z1492⟩,⟨(R u113 Z2529 113),(R Z5833 u124 124),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3392,(R Z6744 u110 110),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R Z6901 u82 82),(R u65 Z63 65)⟩,⟨Z960,Z4809,Z7651,Z960⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5492 u106 106) u124 124),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u63 Z2815 63),Z6106,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z282 102),Z3823,Z7097,(R u102 Z282 102)⟩,⟨Z1257,Z4895,(R Z7811 u44 44),Z1257⟩,⟨(R Z2056 u38 38),Z5585,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R Z3016 u106 106),Z6310,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z478,(R Z4079 u76 76),(R Z7229 u82 82),Z478⟩,⟨Z1377,(R Z5009 u76 76),Z1377,Z1377⟩,⟨Z2340,Z5740,Z2340,Z2340⟩,⟨(R u63 Z3247 63),(R Z6610 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z702,(R Z4547 u124 124),(R Z7351 u94 94),Z702⟩,⟨Z1519,Z5137,Z1519,Z1519⟩,⟨(R u116 (R u113 Z2568 113) 116),(R (R Z5850 u106 106) u124 124),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3445,Z6777,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3690,(R Z6928 u110 110),(R u65 Z128 65)⟩,⟨Z1023,Z4827,(R Z7684 u110 110),Z1023⟩,⟨(R Z1896 u38 38),Z5518,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2873,Z6162,Z2873,Z2873⟩⟩,⟨⟨(R u15 Z314 15),Z3861,(R (R Z7121 u94 94) u104 104),(R u15 Z314 15)⟩,⟨Z1286,(R (R Z4914 u76 76) u106 106),Z1286,Z1286⟩,⟨Z2135,(R Z5635 u106 106),Z2135,Z2135⟩,⟨(R Z3093 u52 52),(R Z6436 u110 110),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u15 Z517 15),Z4178,(R (R Z7250 u82 82) u104 104),(R u15 Z517 15)⟩,⟨(R u20 Z1402 20),(R (R Z5038 u76 76) u106 106),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R Z2369 u38 38),(R Z5766 u124 124),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3265 63),Z6667,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4678,(R Z7416 u104 104),(R u15 Z735 15)⟩,⟨Z1629,Z5167,Z1629,Z1629⟩,⟨(R u113 Z2635 113),Z5870,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3496,(R Z6818 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3722,(R Z6996 u44 44),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4852 u106 106),(R (R Z7718 u44 44) u94 94),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5540 u124 124),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u49 Z2917 49),(R (R Z6207 u82 82) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z366,Z3884,(R Z7158 u44 44),Z366⟩,⟨Z1302,(R Z4965 u76 76),Z1302,Z1302⟩,⟨Z2189,Z5683,Z2189,Z2189⟩,⟨(R u127 Z3165 127),(R Z6510 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4374,(R (R (R Z7283 u44 44) u82 82) u110 110),(R Z588 u44 44)⟩,⟨(R (R Z1443 u76 76) u124 124),Z5088,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨Z2478,Z5787,Z2478,Z2478⟩,⟨(R Z3316 u124 124),Z6710,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4739 u76 76),(R Z7481 u44 44),(R u79 Z757 79)⟩,⟨(R Z1733 u38 38),Z5186,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2732 113),(R Z5985 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3557,(R Z6837 u94 94),Z3557,Z3557⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36626 ok36626)
