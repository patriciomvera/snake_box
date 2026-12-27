import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s33905 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 6979616776) (lf 57349)) (node (lf 8486322024707295297670) (lf 927833887449874448) (lf 945863679390810148) (lf 8486322024707295297670)) (node (lf 59928551661581) (lf 13422395464) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642281) (lf 105013292859412) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624254603) (lf 3359063) (lf 120952453791752) (lf 13624254603)) (node (lf 63225610002451) (lf 1080981565829988368) (lf 7453367409167124955186) (lf 63225610002451)) (node (lf 63228026216531) (lf 7896107289032050409536) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679219) (lf 122606687289382) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537312389) (lf 3539325) (lf 909804097522712588) (lf 10537312389)) (node (lf 12953559227) (lf 9298167905236374257692) (lf 8117477222917199183932) (lf 12953559227)) (node (lf 12691900407449987498056) (lf 119852807913548) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 140754200477880) (lf 122608700719172) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 121508719730829) (lf 1008913531800387648) (lf 7453367392674450538516) (lf 121508719730829)) (node (lf 8486466157489704943750) (lf 8855446054063609479208) (lf 1098987168514900038) (lf 8486466157489704943750)) (node (lf 1843297) (lf 6375637000) (lf 1843297) (lf 1843297)) (node (lf 8658067569) (lf 1099000918718709842) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1204359) (lf 3506491) (lf 936846584397053960) (lf 1204359)) (node (lf 7046766601) (lf 12885426192) (lf 114355115524132) (lf 7046766601)) (node (lf 131405666967751) (lf 13825114190) (lf 131405666967751) (lf 131405666967751)) (node (lf 15772246187) (lf 990873288258060308) (lf 15772246187) (lf 15772246187))) (node (node (lf 10537246859) (lf 3244381) (lf 7453151215494289850380) (lf 10537246859)) (node (lf 101717107859607) (lf 9297915703657241051164) (lf 936846584934170674) (lf 101717107859607)) (node (lf 8929206034056095482002) (lf 8043744292016778559552) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 1098983323848310826) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12416458901) (lf 878307490923020316) (lf 1098955282677694476) (lf 12416458901)) (node (lf 1564855) (lf 11274911784) (lf 7453376426261984362564) (lf 1564855)) (node (lf 138003407855771) (lf 1135030259721961548) (lf 138003407855771) (lf 138003407855771)) (node (lf 2072701) (lf 108858631249990) (lf 2072701) (lf 2072701))) (node (node (lf 1564833) (lf 13086916684) (lf 8117477200926966628372) (lf 1564833)) (node (lf 48933166948361) (lf 9150404811357684154414) (lf 990902974870650954) (lf 48933166948361)) (node (lf 876645) (lf 114355585286152) (lf 876645) (lf 876645)) (node (lf 17248952545) (lf 122610311331932) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 990895278289027080) (lf 4630683653)) (node (lf 12684976269) (lf 963875879145439248) (lf 134148204101668) (lf 12684976269)) (node (lf 53331750412361) (lf 123159932829786) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584210991) (lf 107764957872164) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140957193) (lf 3178857) (lf 7748380185467472363532) (lf 1140957193)) (node (lf 12953526455) (lf 7379562406379015110684) (lf 7453367412465659838520) (lf 12953526455)) (node (lf 64327403610133) (lf 1117002666804346952) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147507) (lf 1004418177973239864) (lf 8121147507) (lf 8121147507))) (node (node (lf 12550643867) (lf 12214362166) (lf 81370840072212) (lf 12550643867)) (node (lf 1614019) (lf 864783493069537320) (lf 936856481612562500) (lf 1614019)) (node (lf 68725718605853) (lf 9298167932724164952142) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224522429) (lf 111063493050442) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6510092321) (lf 117660831105108) (lf 1098959680724205588) (lf 6510092321)) (node (lf 43435877294091) (lf 8265105211006091182126) (lf 990906274479308880) (lf 43435877294091)) (node (lf 1990819) (lf 134153237331976) (lf 1990819) (lf 1990819)) (node (lf 3260681) (lf 909804095508938760) (lf 3260681) (lf 3260681)))) (node (node (node (lf 40134926016521) (lf 3408207) (lf 108858899480584) (lf 40134926016521)) (node (lf 1071961176664227982) (lf 123151745384464) (lf 990883184466690086) (lf 1071961176664227982)) (node (lf 101553901350691461298487368) (lf 8043744286519220420662) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129722695761) (lf 120952655151140) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161191059) (lf 3309941) (lf 7453367388276404027404) (lf 14161191059)) (node (lf 103916399648939) (lf 981870486714155036) (lf 101162049798200) (lf 103916399648939)) (node (lf 1108007568553951382) (lf 8265123239698251857992) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 936856487451033668) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736230924) (lf 16107724912) (lf 7748434233061047418900) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 92364614500392) (lf 1098986069003403332) (lf 1630279)) (node (lf 139103322218653) (lf 9298140915524447191126) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105591) (lf 114356457824336) (lf 2105591) (lf 2105591))) (node (node (lf 10773348921001831055364) (lf 1117012567442522202) (lf 945853783786012708) (lf 10773348921001831055364)) (node (lf 59928820162635) (lf 12482936890) (lf 7248609368) (lf 59928820162635)) (node (lf 7449944167) (lf 909804096918732812) (lf 7449944167) (lf 7449944167)) (node (lf 3375389) (lf 945837291111350280) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548869) (lf 3309867) (lf 882796790993436680) (lf 548869)) (node (lf 57727112241189) (lf 1116985074618007568) (lf 107759387836452) (lf 57727112241189)) (node (lf 100344827939109294114947084) (lf 123158724870216) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807456308923179341512744) (lf 882810540257738772) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624369291) (lf 3178841) (lf 120953259130888) (lf 13624369291)) (node (lf 133603213631667) (lf 1080983764853276688) (lf 7453376416366379712562) (lf 133603213631667)) (node (lf 102157552558725185994768402) (lf 9150485886046581620800) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662547) (lf 122606687453222) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691175943) (lf 3506559) (lf 936825694213242892) (lf 3691175943)) (node (lf 12953559197) (lf 7084333443002902364200) (lf 936852083566051388) (lf 12953559197)) (node (lf 67626206978123) (lf 138546787287116) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615675) (lf 909835982755938374) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117414157133615939724) (lf 109962102145096) (lf 882786897804951572) (lf 8117414157133615939724)) (node (lf 57729259987013) (lf 100067235512366) (lf 108858899759174) (lf 57729259987013)) (node (lf 106389051217826615441096736) (lf 105014769303560) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8658034785) (lf 6980100184) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1597579) (lf 3375425) (lf 97863514603528) (lf 1597579)) (node (lf 12349415590) (lf 688144) (lf 115454627168292) (lf 12349415590)) (node (lf 131405532717199) (lf 131955220676686) (lf 131405532717199) (lf 131405532717199)) (node (lf 68726792478797) (lf 122605479460884) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5301739535) (lf 3375457) (lf 666609717912698892) (lf 5301739535)) (node (lf 7010591510958326464662) (lf 105563585773596) (lf 945853784188928050) (lf 7010591510958326464662)) (node (lf 48933972369429) (lf 8855446067257749012544) (lf 48933972369429) (lf 48933972369429)) (node (lf 13724918087124272316500) (lf 945860937054306354) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12349259924) (lf 107212853379100) (lf 76973062553612) (lf 12349259924)) (node (lf 96718788228421268288241696) (lf 119858042454056) (lf 891820485338775620) (lf 96718788228421268288241696)) (node (lf 9224371956933029609626) (lf 1008919572671791182) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 122608834936902) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564827) (lf 123156241842252) (lf 936830092259754004) (lf 1564827)) (node (lf 57729796874249) (lf 864786791604420654) (lf 990902975675990090) (lf 57729796874249)) (node (lf 942115) (lf 6376062984) (lf 942115) (lf 942115)) (node (lf 3187075) (lf 7248609375) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3293511) (lf 936856480001851400) (lf 13221666949)) (node (lf 12617859212) (lf 1135012667535654928) (lf 7305757421183091310630) (lf 12617859212)) (node (lf 53331750412305) (lf 131956428636256) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194347) (lf 108858027065380) (lf 16175194347) (lf 16175194347))) (node (node (lf 5435957257) (lf 3342697) (lf 7231952416195958210572) (lf 5435957257)) (node (lf 16711622839) (lf 9150449837458353291292) (lf 882806689014251576) (lf 16711622839)) (node (lf 64327135043605) (lf 8265069196502723313736) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798647) (lf 882808887433527356) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627467) (lf 12886237248) (lf 747678907909849108) (lf 12550627467)) (node (lf 1613893) (lf 8855301938875533361192) (lf 8117513256112264724548) (lf 1613893)) (node (lf 68725987057741) (lf 1008923970718318676) (lf 68725987057741) (lf 68725987057741)) (node (lf 9445872513900345000124) (lf 111057922941002) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1581217) (lf 131954482479188) (lf 81371109064724) (lf 1581217)) (node (lf 99740291179273090748661770) (lf 9150666020136072118318) (lf 1098992666073202768) (lf 99740291179273090748661770)) (node (lf 7852597349) (lf 666609717040283660) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 990868890009567240) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205152082650513412) (lf 3178833) (lf 111056580591624) (lf 9740205152082650513412)) (node (lf 7583686697) (lf 113255335444496) (lf 828755795830571050) (lf 7583686697)) (node (lf 123709085573321) (lf 8265006138411358617658) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584161873) (lf 14966128676) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161240211) (lf 3408249) (lf 8117450174931155845132) (lf 14161240211)) (node (lf 138001394393259) (lf 7896134290838605381660) (lf 990893080339775544) (lf 138001394393259)) (node (lf 48934106603593) (lf 9150593976835685220424) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528306077753) (lf 1004418178778546244) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 103914386186381) (lf 878307492667850806) (lf 9002812830075578630164) (lf 103914386186381)) (node (lf 98531217821735768226848834) (lf 1116985074618302504) (lf 909835983359918150) (lf 98531217821735768226848834)) (node (lf 1135030266232520860) (lf 9150666042126304673878) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056439) (lf 115455096979538) (lf 2056439) (lf 2056439))) (node (node (lf 30239724216359) (lf 1135030264486920288) (lf 1098976173398310948) (lf 30239724216359)) (node (lf 42336231399437) (lf 136351925076026) (lf 1098999263142936668) (lf 42336231399437)) (node (lf 7449927751) (lf 1004418175020449804) (lf 7449927751) (lf 7449927751)) (node (lf 3522845) (lf 81371108376584) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 286739) (lf 3162419) (lf 882798990016725000) (lf 286739)) (node (lf 3825541157) (lf 900815587817930768) (lf 1098987168514752548) (lf 3825541157)) (node (lf 61028197556295) (lf 13825065036) (lf 61028197556295) (lf 61028197556295)) (node (lf 1925227) (lf 1004413777510744084) (lf 1925227) (lf 1925227))) (node (node (lf 15944059559947) (lf 3293529) (lf 134148204068872) (lf 15944059559947)) (node (lf 1089973376418857106) (lf 1117024657037197328) (lf 891810589734125618) (lf 1089973376418857106)) (node (lf 133605361377491) (lf 1008911876090331200) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 882798991828877354) (lf 16846315731) (lf 16846315731))) (node (node (lf 1499287) (lf 107215269134352) (lf 9002947933666353479692) (lf 1499287)) (node (lf 1135012671898730652) (lf 7895990182247599030312) (lf 945859283089244220) (lf 1135012671898730652)) (node (lf 104576584825608357357895706) (lf 1117010363385823308) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 1004418178912763974) (lf 16980599003) (lf 16980599003))) (node (node (lf 778273) (lf 963880284506996808) (lf 7748524305053594992660) (lf 778273)) (node (lf 44535120453641) (lf 11677564974) (lf 936859779073704010) (lf 44535120453641)) (node (lf 141302345474257) (lf 107758515421192) (lf 141302345474257) (lf 141302345474257)) (node (lf 8657838145) (lf 134148203995224) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 872488965) (lf 3522881) (lf 936849882931986440) (lf 872488965)) (node (lf 10994736881380318601250) (lf 16107044880) (lf 6980042788) (lf 10994736881380318601250)) (node (lf 8781650092566125297806) (lf 15033172052) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788193594314408036) (lf 1099000914557960212) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11745222791) (lf 3490145) (lf 891789696731217932) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 10469670940) (lf 990889780731117618) (lf 9076653868811560468630)) (node (lf 64327135158341) (lf 9298239982621621616704) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028069) (lf 1004423675128807474) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1946378259) (lf 11275624488) (lf 801722100888141844) (lf 1946378259)) (node (lf 1153027620231151800) (lf 138549740404776) (lf 7748542345840383574084) (lf 1153027620231151800)) (node (lf 53332555817037) (lf 8043744299713359953998) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672658288700) (lf 936859779543466058) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1826967) (lf 136352529055820) (lf 9002947938064399990804) (lf 1826967)) (node (lf 114362699792580) (lf 9150449847353957941294) (lf 1098989367538319434) (lf 114362699792580)) (node (lf 1990885) (lf 122610311200776) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 134155384815720) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764803079) (lf 3244363) (lf 107759387836424) (lf 4764803079)) (node (lf 3154468903) (lf 963880277192015888) (lf 882796793409601574) (lf 3154468903)) (node (lf 44535388905489) (lf 138554572243056) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040943823) (lf 114355585286180) (lf 16040943823) (lf 16040943823))) (node (node (lf 1812111379) (lf 3260781) (lf 828739303156154380) (lf 1812111379)) (node (lf 16711622825) (lf 900805693018800156) (lf 909828285704781880) (lf 16711622825)) (node (lf 48934106488855) (lf 1080973869248577608) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130775) (lf 122608163815484) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537051025429) (lf 1597516) (lf 7453250299084138692628) (lf 33537051025429)) (node (lf 97926681079912863791333380) (lf 900812290088566824) (lf 990899676335767620) (lf 97926681079912863791333380)) (node (lf 51132995575837) (lf 1135026961187029076) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056879) (lf 945870277333106768) (lf 1056879) (lf 1056879))) (node (node (lf 319523) (lf 1008923977362178134) (lf 91265370996772) (lf 319523)) (node (lf 120410416439435) (lf 12214435894) (lf 1098993765584666706) (lf 120410416439435)) (node (lf 7315693637) (lf 1004393985764278284) (lf 7315693637) (lf 7315693637)) (node (lf 3408145) (lf 81366276538376) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2885787659) (lf 3293521) (lf 1098989367538040840) (lf 2885787659)) (node (lf 4362412049) (lf 1117005965339246608) (lf 891806191687614506) (lf 4362412049)) (node (lf 1080987069898670280) (lf 1008908577555447866) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175186128) (lf 134153237332004) (lf 16175186128) (lf 16175186128))) (node (node (lf 46731190509587) (lf 3539321) (lf 7453376395475658784780) (lf 46731190509587)) (node (lf 9224227824150619963546) (lf 1008892084881096732) (lf 7748515319844572790844) (lf 9224227824150619963546)) (node (lf 66526426882121) (lf 113255335444556) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445950812216) (lf 990899676537126980) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 103914654638229) (lf 900825483422752832) (lf 7453331363877431509012) (lf 103914654638229)) (node (lf 98531217821735768159698950) (lf 963862685006069800) (lf 936857581124190278) (lf 98531217821735768159698950)) (node (lf 794719) (lf 122608700391487) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 115461539561554) (lf 2023663) (lf 2023663))) (node (node (lf 100617059377319) (lf 85767007469584) (lf 101160975794212) (lf 100617059377319)) (node (lf 51132727140421) (lf 113262583201856) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040911047) (lf 1004423672578670604) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 101158828146696) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 846774590507466760) (lf 1204357)) (node (lf 57728185999397) (lf 1080959575597105168) (lf 111057654333476) (lf 57728185999397)) (node (lf 100949364644900102929432590) (lf 15033172044) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 1004418175557320724) (lf 16040943819) (lf 16040943819))) (node (node (lf 42333143965709) (lf 3473755) (lf 6567707499954620760076) (lf 42333143965709)) (node (lf 93696104730989123407855638) (lf 7379454319987958022172) (lf 909824987169898546) (lf 93696104730989123407855638)) (node (lf 1089990970954113218) (lf 963875879145603136) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2007157) (lf 1004423674591936554) (lf 2007157) (lf 2007157))) (node (node (lf 12282159239) (lf 119857706909712) (lf 9002956940865608237068) (lf 12282159239)) (node (lf 516151) (lf 100066832859176) (lf 990895279363031100) (lf 516151)) (node (lf 138003542139083) (lf 1117012562409111628) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 990900776048754758) (lf 16846250203) (lf 16846250203))) (node (node (lf 86441664369572614215221262) (lf 1080973874818842696) (lf 891794097328144404) (lf 86441664369572614215221262)) (node (lf 48933703852101) (lf 123156980039726) (lf 9002947967751213940810) (lf 48933703852101)) (node (lf 1153045214564941984) (lf 122608834625544) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050817) (lf 120953259155548) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 882808885621522440) (lf 1409392645)) (node (lf 11745452171) (lf 102259682131984) (lf 120953527566372) (lf 11745452171)) (node (lf 44535523156041) (lf 119861129461846) (lf 44535523156041) (lf 44535523156041)) (node (lf 13429788193594314358860) (lf 105014769303588) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 9346855575561) (lf 3195235) (lf 76972793561100) (lf 9346855575561)) (node (lf 66524279136297) (lf 136349911810076) (lf 9003001997752602951730) (lf 66524279136297)) (node (lf 64327672078421) (lf 963880277192048712) (lf 64327672078421) (lf 64327672078421)) (node (lf 136355885498596) (lf 97863783407666) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 3959644179) (lf 1008898686447255592) (lf 936830091722522644) (lf 3959644179)) (node (lf 565315) (lf 837761894768394280) (lf 909834884116725828) (lf 565315)) (node (lf 68725718605909) (lf 8265123242996786741326) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245757) (lf 111057050468426) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 4362346525) (lf 963883583041880142) (lf 9002956945263654748180) (lf 4362346525)) (node (lf 13960290500) (lf 927837185985052718) (lf 114356189331536) (lf 13960290500)) (node (lf 1990887) (lf 14966128648) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 76968229961736) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3391821) (lf 945864778902454280) (lf 11208417415)) (node (lf 131403384971407) (lf 1117002666804314128) (lf 936839988938145830) (lf 131403384971407)) (node (lf 62128917192777) (lf 8265006136212335362102) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040714415) (lf 12818513956) (lf 16040714415) (lf 16040714415))) (node (node (lf 82814444134824463330082835) (lf 3482023) (lf 7748479264659274694668) (lf 82814444134824463330082835)) (node (lf 67624059232307) (lf 9150485866255372320796) (lf 936849884811231288) (lf 67624059232307)) (node (lf 118211661586583) (lf 8265105225299742343240) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 1004411581708681284) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569877) (lf 14362894422) (lf 765693307761541140) (lf 51131384569877)) (node (lf 125357748953282) (lf 8855337967672552390696) (lf 990899677141106756) (lf 125357748953282)) (node (lf 105181121531399715726983196) (lf 1135043453861691476) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1007711) (lf 990906273606893648) (lf 1007711) (lf 1007711))) (node (node (lf 1400995) (lf 1135024766928781398) (lf 882803388063301668) (lf 1400995)) (node (lf 1053962173196812426) (lf 138550679928886) (lf 1098993765584830546) (lf 1053962173196812426)) (node (lf 6778560549) (lf 882782499154460684) (lf 6778560549) (lf 6778560549)) (node (lf 3195157) (lf 882786895388639240) (lf 3195157) (lf 3195157)))) (node (node (node (lf 5033517067) (lf 3227987) (lf 115454627168264) (lf 5033517067)) (node (lf 1369155863667130408) (lf 131948912214032) (lf 990885383489945642) (lf 1369155863667130408)) (node (lf 1080987069898670280) (lf 8265123232001670463546) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1990771) (lf 1004410480183771174) (lf 1990771) (lf 1990771))) (node (node (lf 1243039678052057092) (lf 3391869) (lf 7674755338759085572108) (lf 1243039678052057092)) (node (lf 68723839311931) (lf 8265105201110486532124) (lf 882808888305942588) (lf 68723839311931)) (node (lf 66526963769417) (lf 1080977167783411788) (lf 66526963769417) (lf 66526963769417)) (node (lf 140754200477940) (lf 107759119622212) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 121508719763613) (lf 107215269298240) (lf 8117414150532183326740) (lf 121508719763613)) (node (lf 8486466157489772093634) (lf 1134999473396285480) (lf 9002956972751445442630) (lf 8486466157489772093634)) (node (lf 1843423) (lf 76972189384712) (lf 1843423) (lf 1843423)) (node (lf 1958079) (lf 115455969452114) (lf 1958079) (lf 1958079))) (node (node (lf 6715398561535624495238) (lf 11274616848) (lf 990895278289027108) (lf 6715398561535624495238)) (node (lf 51132727140365) (lf 123158187999296) (lf 51132727140365) (lf 51132727140365)) (node (lf 15503777959) (lf 76973062479884) (lf 15503777959) (lf 15503777959)) (node (lf 3260709) (lf 111055640756232) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90117) (lf 3162411) (lf 7248052232) (lf 90117)) (node (lf 1384489) (lf 92364614205456) (lf 107758045659172) (lf 1384489)) (node (lf 59929625468941) (lf 113263120072776) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129453998121) (lf 81370236092436) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476787339) (lf 3408215) (lf 6980042760) (lf 11476787339)) (node (lf 63225878437907) (lf 1117010363385823248) (lf 7674728338052042227762) (lf 63225878437907)) (node (lf 50033618214931) (lf 8043681241621995257920) (lf 50033618214931) (lf 50033618214931)) (node (lf 7718199347) (lf 1004423674323501094) (lf 7718199347) (lf 7718199347))) (node (node (lf 85771907383428) (lf 3359103) (lf 909804097791148044) (lf 85771907383428)) (node (lf 12685107357) (lf 9150666010240467468316) (lf 909830486070214716) (lf 12685107357)) (node (lf 12691900407449987481672) (lf 123151745450060) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 140754200461496) (lf 1098986074036666436) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 6936696433977169445004) (lf 1080971125838446656) (lf 7748515297854340235284) (lf 6936696433977169445004)) (node (lf 1646665) (lf 9150593959243499175976) (lf 990900776652734534) (lf 1646665)) (node (lf 53332555800657) (lf 14965571592) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658067553) (lf 120952655151192) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1597575) (lf 3522875) (lf 945853783786012680) (lf 1597575)) (node (lf 57728185999369) (lf 13422362640) (lf 114356189265956) (lf 57728185999369)) (node (lf 114912858267791) (lf 117661569302606) (lf 114912858267791) (lf 114912858267791)) (node (lf 1126030764498567338) (lf 1004423673115541524) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10537246853) (lf 3277149) (lf 7674512144379207122956) (lf 10537246853)) (node (lf 135802102669479) (lf 95667980976156) (lf 8117504239017405317170) (lf 135802102669479)) (node (lf 51133264076883) (lf 8265105220901695832128) (lf 51133264076883) (lf 51133264076883)) (node (lf 112434676557187077582389332) (lf 882810542271004722) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 101165808402580) (lf 900827138327379996) (lf 990868890815528972) (lf 101165808402580)) (node (lf 1564847) (lf 113260972589096) (lf 7674737355146901635140) (lf 1564847)) (node (lf 9224371956933029675210) (lf 1117024657037197388) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084845) (lf 122608834904134) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1826977) (lf 117660831105100) (lf 909808495569223700) (lf 1826977)) (node (lf 57729259970569) (lf 837765193303277614) (lf 111057654448202) (lf 57729259970569)) (node (lf 942181) (lf 115461539381256) (lf 942181) (lf 942181)) (node (lf 17248952513) (lf 1098999263142862940) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 103361072824328) (lf 4630814725)) (node (lf 12617859212) (lf 1008911876090232848) (lf 7231925408891845099558) (lf 12617859212)) (node (lf 62127843434569) (lf 131956025983066) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927759) (lf 107758515421220) (lf 7449927759) (lf 7449927759))) (node (node (lf 44531361882121) (lf 3211625) (lf 9002758782482003574796) (lf 44531361882121)) (node (lf 136902151184567) (lf 864776895462899740) (lf 7674728341350577111096) (lf 136902151184567)) (node (lf 64327672045637) (lf 927851480038883400) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147495) (lf 122607895248952) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698127515) (lf 13087719478) (lf 81371108507668) (lf 14698127515)) (node (lf 1630403) (lf 7896071247040891846696) (lf 936856481880997956) (lf 1630403)) (node (lf 53332555767885) (lf 9150666037728258162766) (lf 53332555767885) (lf 53332555767885)) (node (lf 139104664395965) (lf 111057654505546) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319069) (lf 119859854393428) (lf 990873288862040084) (lf 1319069)) (node (lf 58829979639883) (lf 8855401021365870575662) (lf 9003002014245277368400) (lf 58829979639883)) (node (lf 8929278100447367282850) (lf 134148203995144) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 936825693675814920) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740061023700435124228) (lf 3440975) (lf 1098987168514752520) (lf 9740061023700435124228)) (node (lf 8781505959233624260750) (lf 131948912148496) (lf 9003001991155533185062) (lf 8781505959233624260750)) (node (lf 101553310987325458780586000) (lf 7379562422871689527354) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584194665) (lf 122610311200804) (lf 7584194665) (lf 7584194665))) (node (node (lf 12013723795) (lf 3342709) (lf 7674728317161321299980) (lf 12013723795)) (node (lf 103916399648923) (lf 1008892084881031196) (lf 101162318233656) (lf 103916399648923)) (node (lf 1108007568553853078) (lf 8855419050058031251528) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528440393817) (lf 936856481008582724) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 86322065875085) (lf 16643981347) (lf 801722103438393364) (lf 86322065875085)) (node (lf 47834058006599) (lf 963862685006004264) (lf 1098986069003436100) (lf 47834058006599)) (node (lf 138553499295962) (lf 8855446079352376918102) (lf 138553499295962) (lf 138553499295962)) (node (lf 2105583) (lf 122609506025552) (lf 2105583) (lf 2105583))) (node (node (lf 10773348921001831055364) (lf 1135026965952036954) (lf 97862440861732) (lf 10773348921001831055364)) (node (lf 44535388921869) (lf 117660227125306) (lf 134148204068952) (lf 44535388921869)) (node (lf 7986815079) (lf 936825694683004940) (lf 7986815079) (lf 7986815079)) (node (lf 3391773) (lf 81369766199304) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 90119) (lf 3326251) (lf 909818389160312840) (lf 90119)) (node (lf 2751782921) (lf 1134999473395925008) (lf 909835981346619428) (lf 2751782921)) (node (lf 100344827939109294114897932) (lf 131954818023496) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108807751456828358694338600) (lf 882786897200971796) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624500363) (lf 3211609) (lf 120953527566344) (lf 13624500363)) (node (lf 837769598262853778) (lf 1080987063388209168) (lf 7748524321546269409330) (lf 837769598262853778)) (node (lf 102158438002440724053245970) (lf 9298059838636526469184) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662515) (lf 1099000915765919782) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838921751) (lf 3539327) (lf 8117504218126684389388) (lf 5838921751)) (node (lf 16980123837) (lf 7379481348182792060968) (lf 936852083834486844) (lf 16980123837)) (node (lf 51133398212635) (lf 981902372551442508) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255135803) (lf 1004413780866187334) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117414155484147122316) (lf 109964249628744) (lf 882786898073387028) (lf 8117414155484147122316)) (node (lf 40136939708425) (lf 102266258800686) (lf 1098987168515031110) (lf 40136939708425)) (node (lf 106390194929471084095537184) (lf 105015306240008) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034753) (lf 14966128728) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597587) (lf 3408193) (lf 1098976173398310920) (lf 1597587)) (node (lf 12349415590) (lf 14362001424) (lf 115455700910116) (lf 12349415590)) (node (lf 131405532684431) (lf 136353267253326) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930661) (lf 81371108990996) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5301985295) (lf 3408225) (lf 9002677717688710758412) (lf 5301985295)) (node (lf 9076653869361651925158) (lf 109961632350236) (lf 8117513246216660074546) (lf 9076653869361651925158)) (node (lf 51132995625029) (lf 9150593972437638709312) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936101522781798484) (lf 1004418177570586674) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12349341846) (lf 963877533110681628) (lf 1098955282677825548) (lf 12349341846)) (node (lf 106115557171361) (lf 123156577386536) (lf 891820485607211076) (lf 106115557171361)) (node (lf 9224371956382669815962) (lf 1080977167783460942) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 1098987173548294214) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826971) (lf 131952334995532) (lf 8117504222524730900500) (lf 1826971)) (node (lf 57730333745161) (lf 7896071250339426730030) (lf 990902975944425546) (lf 57730333745161)) (node (lf 106994141370981130044981282) (lf 14965997576) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 14966161512) (lf 3219847) (lf 3219847)))) (node (node (node (lf 107762072780933) (lf 3342663) (lf 107758045659144) (lf 107762072780933)) (node (lf 12617859212) (lf 109956263641104) (lf 7748479278952925855782) (lf 12617859212)) (node (lf 62127843434513) (lf 136354475212896) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194343) (lf 122608834625572) (lf 16175194343) (lf 16175194343))) (node (node (lf 82209907356971112272592904) (lf 3178861) (lf 7453313345080875483148) (lf 82209907356971112272592904)) (node (lf 12953526441) (lf 9298023790048298139676) (lf 882806689282687032) (lf 12953526441)) (node (lf 1761367) (lf 9150512912042392404040) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 891816086688284732) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698373275) (lf 12885450816) (lf 747678908983590932) (lf 14698373275)) (node (lf 46734412161093) (lf 9150449844055423057960) (lf 945863680867319876) (lf 46734412161093)) (node (lf 53332555702301) (lf 1080981565829988436) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153060609606779068) (lf 122609103372362) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1843361) (lf 136352529055828) (lf 1098959680724336660) (lf 1843361)) (node (lf 99740291233316286277107722) (lf 102266795671606) (lf 990907372917162066) (lf 99740291233316286277107722)) (node (lf 7047258181) (lf 105012755988492) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 76972793364488) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205152083120300038) (lf 3211601) (lf 990902974870536200) (lf 9740205152083120300038)) (node (lf 4362461201) (lf 963883575726948368) (lf 7305793452179133595690) (lf 4362461201)) (node (lf 132505178595529) (lf 9150449853951027707962) (lf 132505178595529) (lf 132505178595529)) (node (lf 111225898279995991999184976) (lf 12818677796) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14161436819) (lf 3424633) (lf 882782499758440460) (lf 14161436819)) (node (lf 7010609527555859234970) (lf 8043708243428550230044) (lf 7305793462074738245692) (lf 7010609527555859234970)) (node (lf 66526426882133) (lf 9298167929425630068808) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528305946681) (lf 107758515585092) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 121506572230797) (lf 1080963977066709046) (lf 828743701202665492) (lf 121506572230797)) (node (lf 98530627489893313900199942) (lf 1134999473396219944) (lf 909835983628353606) (lf 98530627489893313900199942)) (node (lf 138553297944732) (lf 9298239994716249522262) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056431) (lf 122609640079442) (lf 2056431) (lf 2056431))) (node (node (lf 88858040197222780681601030) (lf 1135043458626453624) (lf 882806686598234148) (lf 88858040197222780681601030)) (node (lf 59929625469003) (lf 138550948364346) (lf 1098999263142969436) (lf 59929625469003)) (node (lf 7449927719) (lf 76972190007308) (lf 7449927719) (lf 7449927719)) (node (lf 3359007) (lf 1098959680723648520) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277107) (lf 891806189405683720) (lf 77978150488493595035746308)) (node (lf 2751766537) (lf 95662612267024) (lf 936859778536783908) (lf 2751766537)) (node (lf 43435743043599) (lf 688204) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315742795) (lf 936830092729516052) (lf 7315742795) (lf 7315742795))) (node (node (lf 42332338626571) (lf 3342681) (lf 134148204101640) (lf 42332338626571)) (node (lf 8929061901273685835922) (lf 1135039055815114768) (lf 9002902918560800620594) (lf 8929061901273685835922)) (node (lf 120410953375891) (lf 1080969471202000960) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315699) (lf 891817740988891178) (lf 16846315699) (lf 16846315699))) (node (node (lf 1761431) (lf 10939367440) (lf 945832893468000268) (lf 1761431)) (node (lf 1564735) (lf 8264925063722461151272) (lf 103361073053756) (lf 1564735)) (node (lf 121510733439179) (lf 1135024762163740748) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598971) (lf 108864469663814) (lf 16980598971) (lf 16980598971))) (node (node (lf 221207) (lf 981894683016511560) (lf 891794095985967124) (lf 221207)) (node (lf 57730333745223) (lf 113261375242286) (lf 8117504252211544850506) (lf 57730333745223)) (node (lf 123709890896033) (lf 122608700391432) (lf 123709890896033) (lf 123709890896033)) (node (lf 17249050873) (lf 134155384815704) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 101160975794184) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 16643981328) (lf 7248478244) (lf 10994736874783047434250)) (node (lf 8781650092566125265038) (lf 16107044948) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429734148749317144652) (lf 105014500835364) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13892706439) (lf 3514795) (lf 909804095509135372) (lf 13892706439)) (node (lf 1515577) (lf 117658213859356) (lf 97863514914866) (lf 1515577)) (node (lf 46734814781461) (lf 9298276011418640646208) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863588) (lf 105015306682418) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1946378251) (lf 13087604776) (lf 846758097832935444) (lf 1946378251)) (node (lf 1153027620231151776) (lf 7379517376979811090472) (lf 909834882774548548) (lf 1153027620231151776)) (node (lf 68725987057755) (lf 8265105228598277226574) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 1004417079669555274) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564815) (lf 138546787221571) (lf 945837291514511380) (lf 1564815)) (node (lf 114362699792580) (lf 900815588086579246) (lf 945870276863344720) (lf 114362699792580)) (node (lf 1876163) (lf 6979837960) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 134153237332076) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3260747) (lf 1098986069003108360) (lf 4765048839)) (node (lf 3154468879) (lf 981894675969933328) (lf 891803992664358950) (lf 3154468879)) (node (lf 62128917192781) (lf 138555109113976) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943791) (lf 115461539381284) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422724115) (lf 3342701) (lf 8117396131735627300876) (lf 3422724115)) (node (lf 1116998273120780456) (lf 7896107269240841109532) (lf 909828287046959160) (lf 1116998273120780456)) (node (lf 103367511432038939215151126) (lf 1117002666804412488) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 103361341546556) (lf 16712130743) (lf 16712130743))) (node (node (lf 33537319477269) (lf 13826023502) (lf 7674611227969055965204) (lf 33537319477269)) (node (lf 97926681115941660810297348) (lf 7896107275837910876200) (lf 107759119564868) (lf 97926681115941660810297348)) (node (lf 68725718556701) (lf 1080987063388209236) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056863) (lf 1004418179583852624) (lf 1056863) (lf 1056863))) (node (node (lf 352291) (lf 1080981569252753494) (lf 91266444738596) (lf 352291)) (node (lf 1053962173398212802) (lf 12214501430) (lf 990907373722501202) (lf 1053962173398212802)) (node (lf 7315693605) (lf 1004400582834143244) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 765693303332175880) (lf 3457297) (lf 3457297)))) (node (node (node (lf 5033271307) (lf 3342673) (lf 114355115524104) (lf 5033271307)) (node (lf 7583834153) (lf 1135020364117164048) (lf 936842187961401386) (lf 7583834153)) (node (lf 123159329751240) (lf 8265069188806141919290) (lf 123159329751240) (lf 123159329751240)) (node (lf 140753663541456) (lf 134148203995172) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1243008891726479364) (lf 3187075) (lf 891789697939456012) (lf 1243008891726479364)) (node (lf 9224227823600260169882) (lf 1116978477548601372) (lf 882808886963765308) (lf 9224227823600260169882)) (node (lf 53332287332425) (lf 963883575726948428) (lf 53332287332425) (lf 53332287332425)) (node (lf 113643749955258445145505848) (lf 1004423676336767044) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121506840682645) (lf 900827140743299136) (lf 7674692292762348781588) (lf 121506840682645)) (node (lf 118211393167559) (lf 1008898681950863400) (lf 936857581392625734) (lf 118211393167559)) (node (lf 778331) (lf 107764958093380) (lf 778331) (lf 778331)) (node (lf 2023647) (lf 115455701016658) (lf 2023647) (lf 2023647))) (node (node (lf 96218610196615) (lf 1008892084880637968) (lf 990893079265738788) (lf 96218610196615)) (node (lf 59928820162629) (lf 12885590080) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911015) (lf 105012756545548) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 103358119837704) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 882803388063301640) (lf 1335429)) (node (lf 57727112224777) (lf 1116988373152940048) (lf 111057922768932) (lf 57727112224777)) (node (lf 114912858300615) (lf 16107044940) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943787) (lf 105013293285396) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887580933094851559428) (lf 3490139) (lf 6789068428839538032652) (lf 9887580933094851559428)) (node (lf 93696104730989123407757334) (lf 756690504405811228) (lf 909824988243640370) (lf 93696104730989123407757334)) (node (lf 981902380672499858) (lf 1080969471202066496) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727597867123) (lf 122606955855914) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429642887) (lf 123156241842192) (lf 990868890010189836) (lf 14429642887)) (node (lf 516143) (lf 102265856147496) (lf 9003002003250161090620) (lf 516143)) (node (lf 121510733373595) (lf 1135026961187029068) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250171) (lf 1004423676470984774) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319067) (lf 1117002671837872200) (lf 9002902902068126203924) (lf 1319067)) (node (lf 57729796874309) (lf 131953073193006) (lf 945866979402203210) (lf 57729796874309)) (node (lf 9445746397716005126304) (lf 111063492804616) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17249018097) (lf 122610311299164) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 891816085010481160) (lf 2483134469)) (node (lf 15772016811) (lf 900825483422728208) (lf 1098999263142838308) (lf 15772016811)) (node (lf 53331750412365) (lf 123159664394326) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 93464864047140) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 3260771) (lf 76973061996556) (lf 1140973581)) (node (lf 66524816023593) (lf 138548935098396) (lf 1098976173398753330) (lf 66524816023593)) (node (lf 51133264076821) (lf 981894675969966152) (lf 51133264076821) (lf 51133264076821)) (node (lf 138554908754148) (lf 1098983324385181746) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 6107389979) (lf 1080956280485314600) (lf 945837291111481364) (lf 6107389979)) (node (lf 581699) (lf 8264979106917989695528) (lf 9002920942854914785348) (lf 581699)) (node (lf 51133398294557) (lf 8855419053356566134862) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067049149) (lf 122609103208522) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6509830173) (lf 1008919577168183374) (lf 990873288056700948) (lf 6509830173)) (node (lf 1663051) (lf 9150512897748741242926) (lf 114356457766992) (lf 1663051)) (node (lf 1892515) (lf 12818677768) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 828739301008310280) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355901063) (lf 3457357) (lf 108857557303304) (lf 13355901063)) (node (lf 855780147877691534) (lf 113254932774928) (lf 936839989206581286) (lf 855780147877691534)) (node (lf 53331750363153) (lf 9150449851752004452406) (lf 53331750363153) (lf 53331750363153)) (node (lf 8855513644349823500462) (lf 6376063012) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10134659219) (lf 3178869) (lf 846753701665669132) (lf 10134659219)) (node (lf 67623924949035) (lf 927827290380402716) (lf 9002947957855609290808) (lf 67623924949035)) (node (lf 135804116066455) (lf 8855401035659521736776) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 909834889686761540) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127537679366701088780) (lf 15033983072) (lf 7305712375291212873748) (lf 85837127537679366701088780)) (node (lf 109964384813188) (lf 9150485872852442087464) (lf 990899677409542212) (lf 109964384813188)) (node (lf 139103322218715) (lf 8265123247394833252438) (lf 139103322218715) (lf 139103322218715)) (node (lf 909407) (lf 1004423677142073424) (lf 909407) (lf 909407))) (node (node (lf 1466531) (lf 1008926174237950042) (lf 891810587452260388) (lf 1466531)) (node (lf 8634058124478159274122) (lf 105565599039546) (lf 120953259130968) (lf 8634058124478159274122)) (node (lf 16443547845) (lf 1004410478438940684) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 891794094777597960) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597722763) (lf 3277139) (lf 115455700910088) (lf 9597722763)) (node (lf 1369155862459121680) (lf 136347495596048) (lf 93465736970282) (lf 1369155862459121680)) (node (lf 131956429430984) (lf 9298276008120105762874) (lf 131956429430984) (lf 131956429430984)) (node (lf 7986913395) (lf 1004413778718703654) (lf 7986913395) (lf 7986913395))) (node (node (lf 10182981046450943836164) (lf 3416479) (lf 7748542315054057996300) (lf 10182981046450943836164)) (node (lf 68723570860061) (lf 8265123215508996046876) (lf 9002893916859104002108) (lf 68723570860061)) (node (lf 103972048137830297584173128) (lf 1117005965339246668) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1153058410315284664) (lf 122608700686404) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914386137229) (lf 963877535526600768) (lf 846758100785922068) (lf 103914386137229)) (node (lf 7896134315035445444742) (lf 8265105207707556298792) (lf 990900775847395398) (lf 7896134315035445444742)) (node (lf 1827035) (lf 122604941836296) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 122609640243282) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8486322024707362447522) (lf 864783491727163408) (lf 103361072824356) (lf 8486322024707362447522)) (node (lf 59928820162573) (lf 131954281152576) (lf 59928820162573) (lf 59928820162573)) (node (lf 1108016365720617126) (lf 122604942622732) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3309861) (lf 114354578292744) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3195179) (lf 134148203511816) (lf 155653)) (node (lf 2751782949) (lf 1008898681950502928) (lf 990899676335603748) (lf 2751782949)) (node (lf 100344827939109294114947140) (lf 13422461000) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751488355205487820872) (lf 801722101760671764) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13624270987) (lf 3424599) (lf 7248478216) (lf 13624270987)) (node (lf 11289920813158002606098) (lf 1135024762163740688) (lf 7748515314347014651954) (lf 11289920813158002606098)) (node (lf 63228026183699) (lf 8265042170506912530496) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577896691) (lf 105014501376038) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 3383707) (lf 9002920912068589207564) (lf 1237015)) (node (lf 16980091067) (lf 9298275991627431346204) (lf 936852082492309564) (lf 16980091067)) (node (lf 1794139) (lf 131948912214092) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 1098986069003329604) (lf 2056315) (lf 2056315))) (node (node (lf 8117288054694580748428) (lf 1116999922857476160) (lf 882786896731209748) (lf 8117288054694580748428)) (node (lf 44535120453701) (lf 9150666016837537234984) (lf 990900776921169990) (lf 44535120453701)) (node (lf 70925010313305) (lf 105014500835336) (lf 70925010313305) (lf 70925010313305)) (node (lf 8658067521) (lf 122610311200856) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1204363) (lf 3277117) (lf 97862440861704) (lf 1204363)) (node (lf 12349415590) (lf 622608) (lf 114356457701412) (lf 12349415590)) (node (lf 131405532717255) (lf 119860592590926) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727060930667) (lf 105013293416468) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 85771370446980) (lf 3342685) (lf 666609716570521612) (lf 85771370446980)) (node (lf 100617327796375) (lf 100066027552796) (lf 936846586007912498) (lf 100617327796375)) (node (lf 48933972369477) (lf 8855401031261475225664) (lf 48933972369477) (lf 48933972369477)) (node (lf 13724936103172250681444) (lf 882803389875388466) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10738647188) (lf 107212853313564) (lf 990868891083964428) (lf 10738647188)) (node (lf 1581121) (lf 11274977320) (lf 891820484265033796) (lf 1581121)) (node (lf 8191345281055680184474) (lf 963883575726997582) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889558125) (lf 108864469827654) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1269911) (lf 119857706909772) (lf 909808495837659156) (lf 1269911)) (node (lf 57730333810761) (lf 7379562416274619760686) (lf 111057922883658) (lf 57730333810761)) (node (lf 876647) (lf 115455096930312) (lf 876647) (lf 876647)) (node (lf 17248821441) (lf 1099000919389798492) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000375941) (lf 3227975) (lf 891820483057057800) (lf 10000375941)) (node (lf 1540266) (lf 1080969471201902608) (lf 828753596807315494) (lf 1540266)) (node (lf 44535523123217) (lf 136354072559706) (lf 44535523123217) (lf 44535523123217)) (node (lf 7449927727) (lf 122608700391460) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957261) (lf 3260777) (lf 7674647252368028483596) (lf 5435957261)) (node (lf 12416639145) (lf 864776895999770652) (lf 882806687940509752) (lf 12416639145)) (node (lf 51132995510293) (lf 7896134315027861192776) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147479) (lf 122607895412792) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627475) (lf 13087752250) (lf 1098959680723779604) (lf 12550627475)) (node (lf 1663171) (lf 8043645199630836695080) (lf 9002947964452679057476) (lf 1663171)) (node (lf 68725987057749) (lf 9298239990318203011150) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606975708) (lf 122609103339594) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12953329821) (lf 123156241842260) (lf 990873289130475540) (lf 12953329821)) (node (lf 99740291233317385855918146) (lf 9150548926545760272430) (lf 114356457898064) (lf 99740291233317385855918146)) (node (lf 1876069) (lf 134155384815624) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 945832893064773640) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740205138888510980100) (lf 3457359) (lf 936859778536783880) (lf 9740205138888510980100)) (node (lf 4362461225) (lf 136347495530512) (lf 7231925411090868355114) (lf 4362461225)) (node (lf 101553901283135817486237712) (lf 864793388137316410) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8657969261) (lf 12818645028) (lf 8657969261) (lf 8657969261))) (node (node (lf 14161207443) (lf 3252619) (lf 7748515293456293724172) (lf 14161207443)) (node (lf 138001394393267) (lf 1116978477548535836) (lf 1098979471933505592) (lf 138001394393267)) (node (lf 9076798001593970114710) (lf 9150566955237920948296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621122649) (lf 945863686705791044) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 103914386186389) (lf 16643981379) (lf 8117369114535909539860) (lf 103914386186389)) (node (lf 47833655336967) (lf 1008898681950797864) (lf 909835982286176326) (lf 47833655336967)) (node (lf 123160135155868) (lf 9150593984532266614870) (lf 123160135155868) (lf 123160135155868)) (node (lf 2105567) (lf 1098992666073096272) (lf 2105567) (lf 2105567))) (node (node (lf 1315106069256880132) (lf 1080987066810892384) (lf 990889780730806308) (lf 1315106069256880132)) (node (lf 51132458688581) (lf 123157785346106) (lf 134148204101720) (lf 51132458688581)) (node (lf 7047274567) (lf 945860934504169484) (lf 7047274567) (lf 7047274567)) (node (lf 3473693) (lf 990873288056143880) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 155655) (lf 3211569) (lf 91266444738568) (lf 155655)) (node (lf 7046766631) (lf 11677319184) (lf 108857557303332) (lf 7046766631)) (node (lf 1695823) (lf 136352864600136) (lf 1695823) (lf 1695823)) (node (lf 108807751488355205487591464) (lf 891794096455729172) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7453250302387237781643) (lf 3227993) (lf 1098999263142838280) (lf 7453250302387237781643)) (node (lf 1089973376620322978) (lf 1117015860944044048) (lf 891810588660383794) (lf 1089973376620322978)) (node (lf 102158438020455122562727954) (lf 927847081589702720) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880275) (lf 860285396771553322) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237139) (lf 1335312) (lf 936825695286984716) (lf 1237139)) (node (lf 139101174472861) (lf 783718699239850024) (lf 9002947960054632546364) (lf 139101174472861)) (node (lf 104575551798932480008470554) (lf 1008923970718318668) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599027) (lf 945864786217418822) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117414157133615890572) (lf 927851487487967304) (lf 9002893894868871446548) (lf 8117414157133615890572)) (node (lf 48933703852103) (lf 105564793733166) (lf 1098987168515063878) (lf 48933703852103)) (node (lf 106390194929471084095471648) (lf 122607492284424) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657969249) (lf 7248535640) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 882806686598234120) (lf 7158066364012550996100)) (node (lf 1507497) (lf 14630469648) (lf 1098993765584617508) (lf 1507497)) (node (lf 8781650092566125297862) (lf 14362001492) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722662989) (lf 1098983322371915796) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 11745222795) (lf 3440993) (lf 828739301008506892) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 10469605404) (lf 945853785262669874) (lf 9076653869361651925142)) (node (lf 64327672045651) (lf 9298167925027583557696) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936103172250566740) (lf 97862910935090) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12349341844) (lf 1008892084880695324) (lf 1098955282677858316) (lf 12349341844)) (node (lf 141300197728441) (lf 131952670539816) (lf 9002902928456405270596) (lf 141300197728441)) (node (lf 1810525) (lf 1117005965339295822) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 1098987168514957382) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237135) (lf 131948912148547) (lf 936830093333495828) (lf 1237135)) (node (lf 114912455614661) (lf 8265006131814288850990) (lf 111057923014730) (lf 114912455614661)) (node (lf 1892581) (lf 120959097602056) (lf 1892581) (lf 1892581)) (node (lf 3252619) (lf 134153237332072) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 3162443) (lf 990899676335603720) (lf 1105927)) (node (lf 1540236) (lf 927851479636181008) (lf 7305793449980110340134) (lf 1540236)) (node (lf 53331750395977) (lf 138553498501216) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194319) (lf 111063492804644) (lf 16175194319) (lf 16175194319))) (node (node (lf 1204243) (lf 3195245) (lf 7674674273965792755724) (lf 1204243)) (node (lf 136902151184553) (lf 900805692481929244) (lf 891813887195267128) (lf 136902151184553)) (node (lf 48934106587207) (lf 963880277192114248) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130803) (lf 103360469073980) (lf 16712130803) (lf 16712130803))) (node (node (lf 8043618171440365453450) (lf 13087801408) (lf 6567806583544469602324) (lf 8043618171440365453450)) (node (lf 97926681115943860034904130) (lf 9298023796645367906344) (lf 945863681135755332) (lf 97926681115943860034904130)) (node (lf 68725987057693) (lf 1008926169741606996) (lf 68725987057693) (lf 68725987057693)) (node (lf 1139548161054572732) (lf 1098989367538212938) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15101075617) (lf 138551552344148) (lf 1098959680724369428) (lf 15101075617)) (node (lf 99740291233317385788735498) (lf 105565330604086) (lf 115455700959314) (lf 99740291233317385788735498)) (node (lf 7047258149) (lf 76972189581324) (lf 7047258149) (lf 7047258149)) (node (lf 3326221) (lf 76973061799944) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740205152083120300036) (lf 3244369) (lf 111057654333448) (lf 9740205152083120300036)) (node (lf 7583834159) (lf 981897974504865808) (lf 882798991359115306) (lf 7583834159)) (node (lf 132506252353743) (lf 927843783054819386) (lf 132506252353743) (lf 132506252353743)) (node (lf 140753663541456) (lf 7248535588) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 882782500026875916) (lf 7748434236364146507923)) (node (lf 9224227824150620029098) (lf 8265069172313467502620) (lf 7453367414664683094076) (lf 9224227824150620029098)) (node (lf 53332287348809) (lf 9150666034429723279432) (lf 53332287348809) (lf 53332287348809)) (node (lf 66527500640313) (lf 122608700555332) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 121508719730843) (lf 878307492936286266) (lf 7231970434992514236436) (lf 121508719730843)) (node (lf 98531217785703672605851654) (lf 8265069178910537269288) (lf 9002920943954426413126) (lf 98531217785703672605851654)) (node (lf 138553499295900) (lf 9150593986731289870426) (lf 138553499295900) (lf 138553499295900)) (node (lf 2056415) (lf 990907373118521426) (lf 2056415) (lf 2056415))) (node (node (lf 88859811084653856798556166) (lf 10469212176) (lf 891813885987192868) (lf 88859811084653856798556166)) (node (lf 51132458688525) (lf 109964048269376) (lf 134148204101736) (lf 51132458688525)) (node (lf 7986798631) (lf 122604942458892) (lf 7986798631) (lf 7986798631)) (node (lf 3408159) (lf 91262015537160) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 93464394285064) (lf 1106053)) (node (lf 7046766629) (lf 95663149137936) (lf 111056580591652) (lf 7046766629)) (node (lf 100948774286038799349235726) (lf 14362001484) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315742763) (lf 945860935041040404) (lf 7315742763) (lf 7315742763))) (node (node (lf 42333143932939) (lf 3359067) (lf 666609713080860684) (lf 42333143932939)) (node (lf 1499191) (lf 92369446043676) (lf 7674755359649806499890) (lf 1499191)) (node (lf 133605092909203) (lf 1116998268757835840) (lf 133605092909203) (lf 133605092909203)) (node (lf 16309182643) (lf 909832139498405930) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159251) (lf 113260637044752) (lf 945832894541742092) (lf 12282159251)) (node (lf 532543) (lf 8855220874082240544808) (lf 103361341489212) (lf 532543)) (node (lf 138003542139091) (lf 1008926169741606988) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 108858027212870) (lf 16846315739) (lf 16846315739))) (node (node (lf 221199) (lf 1008916278633300040) (lf 8117459186528457113620) (lf 221199)) (node (lf 48933166964745) (lf 11677630510) (lf 936859780147445834) (lf 48933166964745)) (node (lf 1153045214564942032) (lf 108864469516296) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17249050865) (lf 120953259130943) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 101162049536008) (lf 2483101701)) (node (lf 10994736881380117200906) (lf 16912449552) (lf 134148203937828) (lf 10994736881380117200906)) (node (lf 8781650092016033906830) (lf 16643981396) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788193594314408012) (lf 91265840758820) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 13892968591) (lf 3539297) (lf 936825693676011532) (lf 13892968591)) (node (lf 35737953558569) (lf 123155772080156) (lf 1098976173398622258) (lf 35737953558569)) (node (lf 64327135158293) (lf 927851479636213832) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863588) (lf 122607492726834) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3959660571) (lf 878307491728326696) (lf 891794094777729044) (lf 3959660571)) (node (lf 1153027620231119008) (lf 7084387486198430908456) (lf 8117477227315245695044) (lf 1153027620231119008)) (node (lf 53332555816989) (lf 9150548944137946316878) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792886373586534460) (lf 945866978798223434) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8191210140627507527822) (lf 138551552344140) (lf 8117513229723985657876) (lf 8191210140627507527822)) (node (lf 13490503876) (lf 8043681231726390607918) (lf 945870277937086544) (lf 13490503876)) (node (lf 1876131) (lf 12818645000) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 134148204101727) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3342667) (lf 909835981346619400) (lf 11208351879)) (node (lf 96218744414351) (lf 1008916274136809488) (lf 909818391173873702) (lf 96218744414351)) (node (lf 53331750395921) (lf 837769591349788726) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040911055) (lf 115455096930340) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570207763) (lf 3285391) (lf 828739304498331660) (lf 5570207763)) (node (lf 1531963) (lf 8043681221830785957916) (lf 936849883469054008) (lf 1531963)) (node (lf 103367511432038939215052822) (lf 1135017065582329928) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880279) (lf 891820491177246788) (lf 16577880279) (lf 16577880279))) (node (node (lf 33537050976269) (lf 688195) (lf 765693306419363860) (lf 33537050976269)) (node (lf 97926681115943859833552900) (lf 8043681228427855724584) (lf 107759388000324) (lf 97926681115943859833552900)) (node (lf 68725718491165) (lf 1117015860944044116) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007735) (lf 114355585351760) (lf 1007735) (lf 1007735))) (node (node (lf 417827) (lf 1080981571400237142) (lf 1098969576328445988) (lf 417827)) (node (lf 981897982089117834) (lf 117659958689846) (lf 9003002015344788996178) (lf 981897982089117834)) (node (lf 7852564549) (lf 828739303625916428) (lf 7852564549) (lf 7852564549)) (node (lf 3391763) (lf 801722100888010760) (lf 3391763) (lf 3391763)))) (node (node (node (lf 2885804043) (lf 3162451) (lf 114356189265928) (lf 2885804043)) (node (lf 7583637521) (lf 117653516222480) (lf 990885382684606506) (lf 7583637521)) (node (lf 131955422773448) (lf 1135009369000935482) (lf 131955422773448) (lf 131955422773448)) (node (lf 140753663541456) (lf 134155384815652) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10182981046450943836164) (lf 3219847) (lf 891789699013197836) (lf 10182981046450943836164)) (node (lf 1548349) (lf 1134992876326518812) (lf 8117450201319434911804) (lf 1548349)) (node (lf 66526963769429) (lf 981897974504865868) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775554745) (lf 107759119401023) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 103914654638221) (lf 107215269232704) (lf 7748479269057321205780) (lf 103914654638221)) (node (lf 127008023060679) (lf 1080956277062533160) (lf 945864779305205830) (lf 127008023060679)) (node (lf 778327) (lf 12818677855) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 122609640210514) (lf 2023615) (lf 2023615))) (node (node (lf 127005338443943) (lf 1134992876326060048) (lf 101162049536036) (lf 127005338443943)) (node (lf 44535388872717) (lf 117660629778496) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781959) (lf 76972794044428) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 107756703219720) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 891810587452260360) (lf 1597573)) (node (lf 3825541129) (lf 12214255632) (lf 1098989367538040868) (lf 3825541129)) (node (lf 131405666967755) (lf 16643981388) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250187) (lf 81370236518420) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887797105876965343236) (lf 3539291) (lf 6936642381429482881036) (lf 9887797105876965343236)) (node (lf 101717107957927) (lf 756690504942682140) (lf 9002920932959310135346) (lf 101717107957927)) (node (lf 1089988771729391762) (lf 1116998268757901376) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528306159701) (lf 105014769844266) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14429905047) (lf 131952334995472) (lf 76972793987084) (lf 14429905047)) (node (lf 1581247) (lf 105564391079976) (lf 103361341620284) (lf 1581247)) (node (lf 138003407855819) (lf 1080987063388209228) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 108858631045183) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319063) (lf 1135017070347386952) (lf 7748542319452104507412) (lf 1319063)) (node (lf 44535120437257) (lf 136351119769646) (lf 945866979670638666) (lf 44535120437257)) (node (lf 1153045214564843680) (lf 111057050353672) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 17249018081) (lf 120959097733212) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 945859281344233480) (lf 4630618117)) (node (lf 12550758539) (lf 105558217064464) (lf 7248609316) (lf 12550758539)) (node (lf 62127843434573) (lf 131955757547606) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211047) (lf 105015306240036) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973577) (lf 3309923) (lf 1098955282677268492) (lf 1140973577)) (node (lf 1405158271937331240) (lf 837755298235498524) (lf 846777890921480248) (lf 1405158271937331240)) (node (lf 64327403610181) (lf 1008916274136842312) (lf 64327403610181) (lf 64327403610181)) (node (lf 138555110105316) (lf 882806688410271800) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 10537361555) (lf 11678277678) (lf 81369766330388) (lf 10537361555)) (node (lf 614467) (lf 7379562412976084877352) (lf 936856480538820676) (lf 614467)) (node (lf 68725718605901) (lf 9150566958536455831630) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224719069) (lf 990902975072010314) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 4362346513) (lf 1008919579315667022) (lf 81370840498196) (lf 4362346513)) (node (lf 50033081294923) (lf 1080959575597416494) (lf 1098992666073038928) (lf 50033081294923)) (node (lf 1990891) (lf 7248535560) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 882782497342062600) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3539277) (lf 990900775847247880) (lf 13356032135)) (node (lf 1071961176664260774) (lf 5637767184) (lf 990883183661350950) (lf 1071961176664260774)) (node (lf 62127843385361) (lf 900819986133090358) (lf 62127843385361) (lf 62127843385361)) (node (lf 1974385) (lf 14965997604) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 3195253) (lf 846753702739410956) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 85767544733724) (lf 945857082723811384) (lf 94905178124558541550665754)) (node (lf 1108007568553951430) (lf 9150548940839411433544) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577650871) (lf 909834883244310596) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280084) (lf 16107044899) (lf 7453286327881157722132) (lf 85837127663781805736280084)) (node (lf 1026930679425286276) (lf 9298059825442386935848) (lf 9003002007648207601732) (lf 1026930679425286276)) (node (lf 123709890977949) (lf 8855419057754612645974) (lf 123709890977949) (lf 123709890977949)) (node (lf 115457138689183988937637950) (lf 114356189388880) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1315073083908046852) (lf 1008926176385433690) (lf 909824986230177828) (lf 1315073083908046852)) (node (lf 44535388921925) (lf 109963645616186) (lf 120953527566424) (lf 44535388921925)) (node (lf 16376438980) (lf 891789698409218060) (lf 16376438980) (lf 16376438980)) (node (lf 3293461) (lf 909808493555515400) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10403029131) (lf 3293523) (lf 115455969345544) (lf 10403029131)) (node (lf 1466419) (lf 981902372551442448) (lf 828760193877082162) (lf 1466419)) (node (lf 1728595) (lf 900825483691229248) (lf 1728595) (lf 1728595)) (node (lf 8255348851) (lf 1004418176765280294) (lf 8255348851) (lf 8255348851))) (node (node (lf 1243039678521843716) (lf 3473789) (lf 909804096448970764) (lf 1243039678521843716)) (node (lf 68723839311901) (lf 9298140883638609985564) (lf 891816087292264508) (lf 68723839311901)) (node (lf 12691792317210438565960) (lf 1135020364117164108) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1153058410315284664) (lf 107764958199876) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506572181645) (lf 981891934036115520) (lf 846758101054357524) (lf 121506572181645)) (node (lf 8486430125394151096454) (lf 9150548923247225389096) (lf 108858631192646) (lf 8486430125394151096454)) (node (lf 1827031) (lf 81370235961352) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 1098993770618060882) (lf 2105473) (lf 2105473))) (node (node (lf 8486285992611741450374) (lf 900812289282998288) (lf 909834881834975268) (lf 8486285992611741450374)) (node (lf 59929625468997) (lf 136352327729216) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129454243913) (lf 1098983321835044876) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326245) (lf 5905874952) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 286725) (lf 3260715) (lf 828753594659684360) (lf 286725)) (node (lf 22542605918217) (lf 1080956277062172688) (lf 107759119400996) (lf 22542605918217)) (node (lf 100344237589254090412032012) (lf 117661166649416) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807751488355205487820840) (lf 801722103908155412) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11476885643) (lf 3490135) (lf 134148203937800) (lf 11476885643)) (node (lf 11289920815357025861650) (lf 1008926169741606928) (lf 882803390479368242) (lf 11289920815357025861650)) (node (lf 102158438020456222141603906) (lf 8855337980866691924032) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846332147) (lf 122606687420454) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838659603) (lf 3441023) (lf 7748569336651822268428) (lf 5838659603)) (node (lf 139100906021021) (lf 95668786282536) (lf 8117504244514963456060) (lf 139100906021021)) (node (lf 51133398278219) (lf 136347495596108) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615707) (lf 1099000917779185732) (lf 8389615707) (lf 8389615707))) (node (node (lf 8117414157133615939732) (lf 1135014321366990912) (lf 8117450179329202356244) (lf 8117414157133615939732)) (node (lf 48933166964805) (lf 9298239969427482083368) (lf 9003002008747719229510) (lf 48933166964805)) (node (lf 53332555800609) (lf 122606686879752) (lf 53332555800609) (lf 53332555800609)) (node (lf 8658034801) (lf 12818645080) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1335435) (lf 3350935) (lf 990889780730806280) (lf 1335435)) (node (lf 1384614) (lf 13825064976) (lf 1098992666072973348) (lf 1384614)) (node (lf 113813078204559) (lf 123159127523406) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722712141) (lf 81370840555540) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 3154255887) (lf 3318163) (lf 666609717644263436) (lf 3154255887)) (node (lf 135801968418983) (lf 102265050841116) (lf 9002947954557074407474) (lf 135801968418983)) (node (lf 64327403610195) (lf 9150548936441364922432) (lf 64327403610195) (lf 64327403610195)) (node (lf 13724936103172250681428) (lf 891817741525762098) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 101165808402580) (lf 927848736091652124) (lf 9003001976861882023948) (lf 101165808402580)) (node (lf 4362575929) (lf 117659019165736) (lf 8117459212916736180292) (lf 4362575929)) (node (lf 9224371956933029675162) (lf 981897974504915022) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 108858899685446) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269903) (lf 119859854393420) (lf 9002920916466635718676) (lf 1269903)) (node (lf 48933703852041) (lf 864786791067549742) (lf 1098989367538155594) (lf 48933703852041)) (node (lf 942183) (lf 122609640030216) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 12818677864) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3260743) (lf 909834881834975240) (lf 13221601413)) (node (lf 1392780) (lf 1116998268757737488) (lf 828753597881057318) (lf 1392780)) (node (lf 62128917192783) (lf 138553095848026) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449731119) (lf 108864469516324) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214731785) (lf 3309929) (lf 801717706465624076) (lf 2214731785)) (node (lf 136901614297257) (lf 8265006121918684200988) (lf 8117450199120411656248) (lf 136901614297257)) (node (lf 64327672045589) (lf 8043708267617806041160) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147447) (lf 882810542942093372) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111123) (lf 12885426211) (lf 7748380189865518874644) (lf 14698111123)) (node (lf 1728707) (lf 8265006128515753967656) (lf 945863679793578052) (lf 1728707)) (node (lf 53332555767837) (lf 981902372551442516) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606975676) (lf 111063493083210) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 15100813469) (lf 123158389325908) (lf 9003001981259928535060) (lf 15100813469)) (node (lf 99739700883462732043010058) (lf 9150593962542034059310) (lf 1098992666073170000) (lf 99739700883462732043010058)) (node (lf 7315726437) (lf 860268902083624972) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 76971719622664) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79791760605864921497911300) (lf 3490127) (lf 945866977925742600) (lf 79791760605864921497911300)) (node (lf 3154452497) (lf 138546787221520) (lf 801734198066298922) (lf 3154452497)) (node (lf 101553901350691461298454544) (lf 864793388674187322) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584194641) (lf 6980100132) (lf 7584194641) (lf 7584194641))) (node (node (lf 12013756563) (lf 3375481) (lf 882782498684698636) (lf 12013756563)) (node (lf 103916399583387) (lf 1134992876326453276) (lf 990893080071340088) (lf 103916399583387)) (node (lf 53332287348821) (lf 8855446071655795523656) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528306077785) (lf 945863680263340100) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 121506572230805) (lf 16913031292) (lf 801722104512135188) (lf 121506572230805)) (node (lf 47834057990151) (lf 1080956277062467624) (lf 8117477228414757322822) (lf 47834057990151)) (node (lf 1135030266232520860) (lf 9298167937122211463254) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105535) (lf 115461539430482) (lf 2105535) (lf 2105535))) (node (node (lf 1368103) (lf 1117015865977405536) (lf 97863514603556) (lf 1368103)) (node (lf 59928551710789) (lf 131953878499386) (lf 120953527664732) (lf 59928551710789)) (node (lf 7047274535) (lf 945832893937762316) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 81370839941128) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155659) (lf 3244337) (lf 1098969576328445960) (lf 155659)) (node (lf 57727112241161) (lf 864786790262095888) (lf 108858631045156) (lf 57727112241161)) (node (lf 44535523139655) (lf 138551887888456) (lf 44535523139655) (lf 44535523139655)) (node (lf 108807751488355205353373736) (lf 909808494965243924) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1155085) (lf 3277145) (lf 7248609288) (lf 1155085)) (node (lf 1089971177395601554) (lf 1135030259721961488) (lf 8117459203021131530290) (lf 1089971177395601554)) (node (lf 102158438020456222074355730) (lf 105558754033728) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880243) (lf 882810541734133802) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237127) (lf 1597456) (lf 936825695555420172) (lf 1237127)) (node (lf 16980091037) (lf 783718699776720936) (lf 945859282820808764) (lf 16980091037)) (node (lf 104576584825608357357961242) (lf 1080981565829988428) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 945864779774967878) (lf 16980599019) (lf 16980599019))) (node (node (lf 270351) (lf 109964249694280) (lf 7453376399873705295892) (lf 270351)) (node (lf 57729796874311) (lf 109962840309806) (lf 7748569370736682729546) (lf 57729796874311)) (node (lf 106390194929471083827036192) (lf 107764957872136) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8657969217) (lf 14966161496) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1089541) (lf 3506497) (lf 891813885987192840) (lf 1089541)) (node (lf 1400875) (lf 15033171984) (lf 120952453791780) (lf 1400875)) (node (lf 8191291231262545068174) (lf 14630469716) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930637) (lf 1098959680724262932) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892706443) (lf 3473761) (lf 882782497342259212) (lf 13892706443)) (node (lf 9076653869361651826838) (lf 113260167282716) (lf 9002956961756329164850) (lf 9076653869361651826838)) (node (lf 51132995624981) (lf 9150666030031676768320) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028083) (lf 122607492595762) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269787) (lf 1008913529384468508) (lf 765693303332306964) (lf 1269787)) (node (lf 869299194305118368) (lf 136350717116456) (lf 7674755369545411149892) (lf 869299194305118368)) (node (lf 53332555817045) (lf 1135020364117213262) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419804) (lf 1099000917913403462) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1564823) (lf 131954482479180) (lf 936830093601931284) (lf 1564823)) (node (lf 114362699792580) (lf 8855301942174068244526) (lf 1098989367538286666) (lf 114362699792580)) (node (lf 1925349) (lf 120952655151112) (lf 1925349) (lf 1925349)) (node (lf 3260675) (lf 134148204068959) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617319431) (lf 3195211) (lf 107759119400968) (lf 2617319431)) (node (lf 1433647) (lf 109956800512016) (lf 882796792335859750) (lf 1433647)) (node (lf 62127843418185) (lf 136355548954736) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194287) (lf 111057050353700) (lf 16175194287) (lf 16175194287))) (node (node (lf 1543675923) (lf 3244397) (lf 7748461250260765179916) (lf 1543675923)) (node (lf 16711688377) (lf 7600959364060951412764) (lf 891813888537444408) (lf 16711688377)) (node (lf 65426915254343) (lf 1008916274136907848) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130791) (lf 103361073111100) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 13423370312) (lf 7305676346494193844244) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 900812289551695912) (lf 9002956971651933814852) (lf 97926090784102505085681668)) (node (lf 68725718556749) (lf 1117012562409111636) (lf 68725718556749) (lf 68725718556749)) (node (lf 1153060609204125884) (lf 1099000918181838922) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 303139) (lf 981902379597906006) (lf 936839987327189028) (lf 303139)) (node (lf 129207314800843) (lf 109963377180726) (lf 115455969394770) (lf 129207314800843)) (node (lf 7852630117) (lf 122604942032908) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 1098955282677071880) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1138699) (lf 3260753) (lf 111057922768904) (lf 1138699)) (node (lf 7583686673) (lf 1008919572671741968) (lf 882798992432857130) (lf 7583686673)) (node (lf 132506252353737) (lf 963872580610654266) (lf 132506252353737) (lf 132506252353737)) (node (lf 17181843694) (lf 14966161444) (lf 17181843694) (lf 17181843694))) (node (node (lf 1220629) (lf 3506553) (lf 9002893890470824935436) (lf 1220629)) (node (lf 9224227824150620029082) (lf 981870486714220572) (lf 7674728343549600366652) (lf 9224227824150620029082)) (node (lf 66526963769431) (lf 9298276015816687157320) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950943288) (lf 990899682979577924) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88521223348365) (lf 900825483422728227) (lf 7305757411287486660628) (lf 88521223348365)) (node (lf 98531217821732469624815622) (lf 8855364989270316662824) (lf 936857580050448454) (lf 98531217821732469624815622)) (node (lf 1826911) (lf 9298167939321234718810) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 1004423677276291154) (lf 2056383) (lf 2056383))) (node (node (lf 88859811120682653817520134) (lf 864776894657298448) (lf 936849882931986468) (lf 88859811120682653817520134)) (node (lf 59928551710733) (lf 12885524544) (lf 59928551710733) (lf 59928551710733)) (node (lf 6912794663) (lf 990868890211549196) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 97859890610184) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 93465468026888) (lf 1138821)) (node (lf 31338833158153) (lf 963865983540641808) (lf 990902974870536228) (lf 31338833158153)) (node (lf 100949364644900102929465358) (lf 14630469708) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7181262891) (lf 945837291984273428) (lf 7181262891) (lf 7181262891))) (node (node (lf 15944059559941) (lf 3391835) (lf 6272559594774731063308) (lf 15944059559941)) (node (lf 30239992635415) (lf 7084306414808068325404) (lf 7748542335944778924082) (lf 30239992635415)) (node (lf 133605361344659) (lf 9150512907644345892928) (lf 133605361344659) (lf 133605361344659)) (node (lf 9224480056519836713138) (lf 945860936517435434) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642899) (lf 13086916624) (lf 945832894810177548) (lf 14429642899)) (node (lf 516155) (lf 9150368779262130241576) (lf 990895279094595644) (lf 516155)) (node (lf 121510733439131) (lf 1080983764853276748) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315707) (lf 122608834773062) (lf 16846315707) (lf 16846315707))) (node (node (lf 778267) (lf 1008916280780783688) (lf 891794097059708948) (lf 778267)) (node (lf 57729259986953) (lf 117659421818926) (lf 936859780415881290) (lf 57729259986953)) (node (lf 1013431976714698912) (lf 108858027065352) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17249050849) (lf 120959097700444) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 101162317971464) (lf 4630585349)) (node (lf 12550791339) (lf 1116992771199516688) (lf 120953259130916) (lf 12550791339)) (node (lf 1712209) (lf 16912449620) (lf 1712209) (lf 1712209)) (node (lf 13429788191944845590604) (lf 122606686879780) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 927837190347636870) (lf 3162467) (lf 76971719819276) (lf 927837190347636870)) (node (lf 66524816023607) (lf 131951865233436) (lf 990889781536456754) (lf 66524816023607)) (node (lf 51133264076869) (lf 109956800544840) (lf 51133264076869) (lf 51133264076869)) (node (lf 138555110105330) (lf 105015306715186) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 6107144219) (lf 107213658619944) (lf 909808493555646484) (lf 6107144219)) (node (lf 1597507) (lf 7379535391378320605224) (lf 909834883848290372) (lf 1597507)) (node (lf 51133398294605) (lf 9298122896727891165262) (lf 51133398294605) (lf 51133398294605)) (node (lf 139105067245789) (lf 1004418179181199434) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 2214830097) (lf 113262784577614) (lf 945837292588253204) (lf 2214830097)) (node (lf 13960290502) (lf 9150485876150976970798) (lf 990906273405534288) (lf 13960290502)) (node (lf 1925351) (lf 6980100104) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 666609712007053320) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3375437) (lf 936857579513495560) (lf 13355835527)) (node (lf 131403384971431) (lf 1080973869248479248) (lf 936839987864404006) (lf 131403384971431)) (node (lf 62127843418129) (lf 7379562420672666271798) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911023) (lf 122609640030244) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570453523) (lf 3408241) (lf 9002839847275296391180) (lf 5570453523)) (node (lf 33539064487979) (lf 8265042150715703230492) (lf 936849884542795832) (lf 33539064487979)) (node (lf 135804116164807) (lf 8043744296414825070664) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880247) (lf 891820484734795844) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129237020685) (lf 1597524) (lf 765693307493105684) (lf 51129237020685)) (node (lf 125907571875973) (lf 8265042157312772997160) (lf 1098986069003272260) (lf 125907571875973)) (node (lf 105181121531399715726983244) (lf 1135030259721961556) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1007727) (lf 122609505861712) (lf 1007727) (lf 1007727))) (node (node (lf 1368227) (lf 1117010368419266646) (lf 909820588183601188) (lf 1368227)) (node (lf 1053955576127045770) (lf 131953610063926) (lf 1098993765584797778) (lf 1053955576127045770)) (node (lf 7852564517) (lf 882810539720867852) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 846758097832804360) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2885902347) (lf 3195219) (lf 114356457701384) (lf 2885902347)) (node (lf 7583834129) (lf 123151745450000) (lf 93465468403754) (lf 7583834129)) (node (lf 131956429430990) (lf 8043744288718243676218) (lf 131956429430990) (lf 131956429430990)) (node (lf 17181843664) (lf 882796792805621798) (lf 17181843664) (lf 17181843664))) (node (node (lf 1243039678521843730) (lf 3375485) (lf 9002902897670079692812) (lf 1243039678521843730)) (node (lf 35738222026781) (lf 8043744272225569259548) (lf 882808888037507132) (lf 35738222026781)) (node (lf 66526426865737) (lf 1008919572671742028) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956283577) (lf 107764958167108) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121506840682637) (lf 927848738507571264) (lf 846758099712180244) (lf 121506840682637)) (node (lf 127008023109831) (lf 1116985074618368040) (lf 945864780378947654) (lf 127008023109831)) (node (lf 778319) (lf 105012755791880) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 115461539594322) (lf 1958111) (lf 1958111))) (node (node (lf 100617059360903) (lf 783718697226534928) (lf 101162317971492) (lf 100617059360903)) (node (lf 59929625501773) (lf 119859653066816) (lf 59929625501773) (lf 59929625501773)) (node (lf 16577781927) (lf 122604942589964) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 108856349065224) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 909824986230177800) (lf 1138823)) (node (lf 7046897705) (lf 12482723856) (lf 945870276460675108) (lf 7046897705)) (node (lf 114912858300559) (lf 16912449612) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250155) (lf 122605479329812) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887797112474035109892) (lf 3178845) (lf 7305577262904345001996) (lf 9887797112474035109892)) (node (lf 135802102669491) (lf 8264898035527627112476) (lf 7748569357542543196210) (lf 135802102669491)) (node (lf 1089990970752647314) (lf 1135012667535818816) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727597867109) (lf 93465736896554) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12416376981) (lf 13087506460) (lf 76973062422540) (lf 12416376981)) (node (lf 1564859) (lf 109962437656616) (lf 1098981670956892220) (lf 1564859)) (node (lf 120410684874907) (lf 1117015860944044108) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 108864469794886) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319055) (lf 5637767203) (lf 909808494495481876) (lf 1319055)) (node (lf 57730333745221) (lf 138550143057966) (lf 9002956974950468698186) (lf 57730333745221)) (node (lf 843877) (lf 122609103093768) (lf 843877) (lf 843877)) (node (lf 17249018049) (lf 120953527591004) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 103359999082504) (lf 2483200005)) (node (lf 8633913991695749628042) (lf 105558753935376) (lf 134148204068900) (lf 8633913991695749628042)) (node (lf 44535523155985) (lf 138552827412566) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584211023) (lf 122607492284452) (lf 7584211023) (lf 7584211023))) (node (node (lf 18143082815497) (lf 3342691) (lf 7231871351402665394188) (lf 18143082815497)) (node (lf 106115288719529) (lf 9150422815860589019164) (lf 7305793459875714990136) (lf 106115288719529)) (node (lf 48933972254741) (lf 1080973869248512072) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 1004417078461595704) (lf 2023543) (lf 2023543))) (node (node (lf 10537361547) (lf 1116999921649516590) (lf 990873288056274964) (lf 10537361547)) (node (lf 680003) (lf 864783492532666408) (lf 8117504248913009967172) (lf 680003)) (node (lf 51133398229021) (lf 9298140911126400680014) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224719037) (lf 1004423676739420234) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6509830161) (lf 1080977171206242382) (lf 81371108933652) (lf 6509830161)) (node (lf 58829174317131) (lf 1116988373153251374) (lf 990906274210873424) (lf 58829174317131)) (node (lf 1990851) (lf 14966161416) (lf 1990851) (lf 1990851)) (node (lf 3227913) (lf 891789696731021320) (lf 3227913) (lf 3227913)))) (node (node (node (lf 40133315338247) (lf 3359055) (lf 108858631045128) (lf 40133315338247)) (node (lf 1071961176664260750) (lf 119852807847952) (lf 91266445148198) (lf 1071961176664260750)) (node (lf 62128917192721) (lf 9150485880549023481910) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211053) (lf 120959097602084) (lf 7584211053) (lf 7584211053))) (node (node (lf 12013707411) (lf 3277173) (lf 7305793435686459179020) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 963856087936237596) (lf 990893079266000952) (lf 94905178124558541550600218)) (node (lf 999917328870719638) (lf 9298122893429356281928) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9150697582724241866934) (lf 1004413780731969604) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663781805736280076) (lf 16107044931) (lf 7674647256766074994708) (lf 85837127663781805736280076)) (node (lf 125357547602052) (lf 927833887450169384) (lf 107759388131396) (lf 125357547602052)) (node (lf 139103053766813) (lf 9150566962934502342742) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 122609505992784) (lf 2105595) (lf 2105595))) (node (node (lf 1315106069458231330) (lf 1080983768276009050) (lf 936846584397053988) (lf 1315106069458231330)) (node (lf 51132727140427) (lf 12482871354) (lf 1098999263142838360) (lf 51132727140427)) (node (lf 1892455) (lf 1004411577950584844) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 936830091722391560) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11476770955) (lf 3342675) (lf 1098993765584617480) (lf 11476770955)) (node (lf 63225878470707) (lf 1008923970718318608) (lf 7305793456577180106802) (lf 63225878470707)) (node (lf 50033618231379) (lf 900825484228100160) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679251) (lf 105014501244966) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537312403) (lf 3506557) (lf 8117477196528920117260) (lf 10537312403)) (node (lf 1423205656265465884) (lf 8855446047466539712540) (lf 909830484728037436) (lf 1423205656265465884)) (node (lf 12691900407449987498068) (lf 117653516222540) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136905708437688) (lf 107759388057668) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 121508719730837) (lf 1008911880586788928) (lf 7305793440084505690132) (lf 121508719730837)) (node (lf 8486466154191170060422) (lf 8265123222106065813544) (lf 108858899628102) (lf 8486466154191170060422)) (node (lf 1827023) (lf 12818087944) (lf 1827023) (lf 1827023)) (node (lf 8658067577) (lf 1098993765584724050) (lf 8658067577) (lf 8658067577))) (node (node (lf 8486322021408760414342) (lf 92364077334544) (lf 936856480001851428) (lf 8486322021408760414342)) (node (lf 51132458639373) (lf 138551351017536) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528037642313) (lf 1098955282677751820) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162407) (lf 120952453365768) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p33905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x86c0e786030f721eac96892e50b8a16d42d881e10fe61ea43ff88b703de524c14a868124fa1ed23d6d03323e2086c3dc87ab25a21714971861303c21fdc3d688cf1006198c3184803a06647c410d87b90b8a210497181e10fee1eb43e487f30f52213440187ab25a2184c0e7860325ca16d42d687270e524b7c95e947921a2011c0c08241045a49a403c8233049e07f4a41c01f014951e639392df0e42184c19e807307de0f2c04f850528e3053c2b55469829e517628289b38e4215aa4d6c5c503c1230e0e787f303c5210630185dc8e0709bc30446ff8e061d8437f47b9806a47c23d5d4690c064b942d985af0f560cec19f92cd25ba4b8c1ec83d70a26147420d92df25aa1c9c1fb8661136626b43ca87448f5751a481985c50b6616bca2e92c523e24b8c10d83d728f2434402381e10fe61ff43d487b910fe21043d5947125a91eae3309033075216cc2d7946907b2141430192e50b8a16d43fa87f70f561eb446188cf0c12183c2d285a70bca179c966924500ba00b4066863307ee4b7c28992dd091a1a843185479881a086c0f087f30fea1ea43d5884110d651c496a846587520fec2325471a906106c1cb92cca8db522c3fb545da8ba4b7c30192e528e251a481983a328da20d43d48841069216cc2d783d729064b541dc83f1196d517630192e528e251a481983a328da20d43d4887510820d242d985af28f251748b583d729064b541dc8cb707ea4344a42c04528fb05f40525479a8d216cc2d783d888cb030c3308464a8e3132426184b122d64b7c96e80e128f151b62e285b30b5e0d4c26184b128fa0f62a34d0330c064b942e2802501024344018946d258a0ce41d1947128d20d4ca42947925bd51c6a3892e2a8ef086c0f0547190721eb43e4903328da4b1404090d1006201bca439470a8db40cc04090d10062022c93481d300de009400f860325ca17142d985ad23e24b8c10d861503c21fcc3fb87a90f5a22dc3e488cf292e4b54a4c92df28ee4b7419f867f0b56179496683ad28d951de2d985b128ed526639384030c6d525e01883fb01860272a4ad43f106952161ff83e5290951e62d985b1096251e2a49c33d0c2616aa93ec67f0d024b74075927ca9231c9c26386aa83cb073c01d81e4a91f184c319548d9072522e47288cea9031ca435547b5851e49f2301d2e30c0652048f885db258a010c2e294888c0747c42ed92c500860ce497185c5290e1ed41a883830c051ed68f885db258a010c2e2883d0f6a1feca44c21503c1521e1f38401290b4b4404090d0a9031fec3da883d0fe61ea442091f10bb64b14021833925c217142d985af29020d441f383f325a24b5481983d72907103420d92cd0bca01441b654818bb651fe96292e1074640caa3ed2df0a264b72a3ac6dd023a0ab2a33c0c10139180e301947525a1180ea338602a8f7073c0f25471a8e20272301c3390b8a16b40378029003e4b8c97091f10c260e24966837d081a0f2442687a90fe6232c0f086030c6551d6a3a92cd07124b82a3cd2dd28ef144c24f54758b5a00a400f837d08364b541cd92e0a8e721344798834a8e30304819546f8cba11d2a36c41b06f951ae06a80f8a8d30ce41a89467806e40caa32c5bf0b620d7aa31c4b501aa03eaa30c5d703c9517e36e811d09c15176282851325ba0cfc33f80d50919516e07d94598ff21f6e46a87da8f631fe43d887db01f1515e42688f30f8d5156023835ca8a719343395451833e06741308771055d513e3278260a89b1c4429354478af21672004c3e1001118e61a294468c6b18e42d08634a897048433bc11f036919c633887630ced512630983eb0c6d511e310808b07ad51162d2860881b7037406d81b4a85b204447988da88631964218425f8646097a9ffc57f0cb210d23a7c16302de02840da80db27fd1d363a6875f0e9d4ffe0eb80a5005a058c0b793fea827076ca0940098012000ca1654438afe10c2424c8a710915106479884ca87f1ea4420543d908223cc460485b91b2216aa13c341284d475e30a861323ad50ee4798802a873210c4274007800e000c30a8232a86f044c0da487b8f6221eaa1ac009000250ce2f2836ca8631eac461542f8c16169c35148138f62204a421c7ab108550b630983c8a85721444728878a85318dc42688f31195200647a8800a84f176c1af425b8646096aa12c80111ea2012a11c8f30ffd50862f3860aa83f22bc3e9c8d90fa5046608b811b0059045608c811500595076087810d00590cce18e8332a8371c440a18526a83301740ff5417903e241447b541581be0a3a35ec7670ec608e412f46b78d7a16c435b541381be1a2c14754118386503e088812aa5a704fc0a183d8a583503c96984012581503e1f783e9259550360cf81a70311502e1c483a3073e416a0f0c1cf03c10a260eb85b905120802a03c7670ebe050417754038cce19a498e4443a80e500c2219409997a117c525444388b2110c67b5407a80e3474531845b197d501e537940599ce115452b4a6f889a114421c8a6ea807113c229843d1991500602a93ff80b206d29fec26d04ee286a9fdd3fb09ea13ac6ad53fb9ada139c6af53f9808e0d7a9fbc04502054fd625284b723694fce9f893f3006200d484a53f3a7e23f4401d8fb6a7e300cc01c803f1f71446e88d911f07fe4f7288dc40107fa446a9f7c1c10651) (ReplayFast.packedGroup 6 0xd7a16ec31705b90b7e18b82de89a715d426944d58aea135220ac577082910662bb8418878f0cf41e343cb867a0f2a1e2c33d0789123619f848c8b1715c42c545898ae216229fac4bf27e955160e09544a89b15eca26459d8af2167219ac1cd0669547e2bc951ea7f30d049fc54f38afa53caa8ac31f2a2954761a3951ca96317e4a5854d1837e5342a75c61729d552ae1a294aaa95b0d14a5654b98d2a52e2a43c345290d07962e981e4a9470d14a5148038676200aa32c04728c921361a0884ca8ab0d04a2a544f8646513aa0dc55f28350976191825c84c70c8c13144358afe10d2abac34527f10d761a0835c8a4715ec291435b86820d6a1afc34106bd0d661a0835887b70d141ed43d5868a0f521e9c34507a550560ed9414885f15fc217442d8afe10b2219c57f08650aae19082aa855f0c8415742b186420ac224cc34709310bce18f82f285d70c7c17541ff83ae07fa0fdc1d703f508060eb82008517076c145428f83b60a3a250c3470941126e1a3849a83f3075c0fc437f86860dfa272c57d09c9138e2be84e289c315f427042a986420aa2156c32105591af605686bc8527076c149428d83b60a32148c1db052108fe0ec823e87030d0c1c0437d86860df21bcc34306f10dee1a1837a87af0d141eb43d9868a0f6224fc347093d13762be84dc89bf15f426f4331863a0cc2197c31d065d16662bc85988a5715ec29545278af6149a292c57b0a4914a62bd8528a5a70d1496945978af2165a2cac5790b29166e2bc859aaa930d0caa4551b868e546a186c1c50619517e2be945e831b076c0c65475864251d2ab9c049284d55be2bc956eaae3026460e556f9466167413a8c4eaadb50641da556b81c2040a3f6c7ed033155a602083528fbb229c3ee80f8aacf16e435a556582260492443c8b3110d205e4768816aaab55545fe542da85a0a12ab1c64f0cdd557eaaf8bfcaac304441698128aabf5554597555d83860492aadc141030555663548353107a2382aabc0d329c155561388a32aaa707241995551a9c62382aa7c0552a8e07f237dc5f70df555360e5812aaa9701741da554980ba17e41c05547816202b4016435386720d4aaa2c5710f22162aa54c4532951550eaa184a7098212f48c15543aa8612d42589184aa8746cc2649346893b0d1c24e437582260dd2aa0c13502b954fe25a9348aa7b132425a934a8fd320cc3f4450f82761c2c23f850e8b1f15c42c7553b89ea13ac5bd55398c9619242e15537864204441545535915a23ae47688eaaa6715c40dd85470b1554c61f38401220954be8c6935709524d3aa96d119215612a4890552ba38e4d7425993d4aa531d843b48744a9c30ce402080f929c20d4a24ec6950939549e09f80a1030554963ca874686eb15f436c837509c51276075849caa470ed41dc841b0701143609b847f0a1954862bc81cb0f2e1662177c31f05dd547e0e585989017185403885ab046622fc413880aaa3b038424f5201a40212ac2519202a40348a425b9200aa3715ec2be8498aa3317dc2f9877a85db08dc176428583aa0a125d8c26f1761545e1a380e10939545638982ee919f1e544675513868e1272a88c5e500a2543e305950d80d2542e46387c3914e1f0aa84c111055d0bc618f82f0aa0f0c7c38982f0aa0b05040c4426186460982a81c31d038a0cbaa80c5cb0c1553fe12e86538cae194c2e1434f86720d3aa7ec1d300e208d22cec46f0f421672a7cc3b9076a10841c05325a9f24d4c1cb9324a9f30e8c1c5937c866b1e9419a54f7a9ee53e487483e7224953e6a7b94f907ca43b2a7dc3a30b960d4aa7cc3eb29ef440c87f83fd21c153d63c08730a9e7044c27054f187da0fa49ad54ef807a53a2a76c19b034a0492a75c1d300f208d2a74c5d106a920f6453883ca9cf066c0d2812aa9cb035401f84b50f625182a71c8a70fb9538641f87df904e1f7aa6fc3fd07fe3f32a6ec5b70b721c7aa0cc5f92831536e27a858aa9b31e643a554d78f4a073419954d591f223ec46b430d861a1e6419954d38f0a0ca2a68c5710f1a117c2c654cf81421d3c02a802ca99b0ce41f985d106a1532e2e794c9806a51eaa63c5cf0e5218daa62d43b0fe5530e34084c101a603e414288110fad53061a1857f0afa0e02096c7a5025952fe26080f8a97b01e411954bb847208ec1ec481191e62042507c26904e6283a096c579039a1672094c129033a04b2a5cc0eb09410a6618c8298a96f1eb441b54b5806e0d42a59c34300ae02d41c054b1853a5062a57d33d08024422a56c08107a952ae0a1813f07a904662be8119005a04f40da54a988be111c52d415b8ae216340ad94a791561f8e47d87e2a94b044c095470d8e1e1c342e141fd83ae07f2a51c08107ad50660eb9418a92752849a19493265d5286a5083e907ce443aa50d397080243e2a4fc31d06695276388855f0e95526e09b8510a9270fbc1f390e2886315fc05a8430a90f02041ec54798c3a170a95ed2bd26860ffc88752bd87fa100c871527da2164f04200933ea4d320bc458c8b31161233e324877a909b01241ae4841839a0cd20c6c69501d60a3a0c5c18b033606320f1c5cd03c5200e2f7805306dd1ffe10387bd83c21ee603387b58fea1eb647a87bc8f57193c33941ef83de4b823d4c0450149180e022817b020507be97190330f5a491402785e723e2)) (q (ReplayFast.packedGroup 6 0x1f462be94368d93571c51986c9086e1f4462587a12aa91f46a8886c99466571c36495c90f42071c3e894469047235441547d18d92571c0e387a10b32571c2368c2b015211bc6068c1d0fa22ff436482f512ca14b42b0855d18a6311461a87850e0e0ef41a5826b06062fa409d95891132227444a885b10ca208c47b8405080e105c20a82df05ba1cc4a5f85e90d02202a3e8c7d11082571aae4c6c91466312cae48bfd061e314c3c881bf0fa20bd460e85490b1a22d441895cbab9620caae6c10101fe00b2ae5c2b30459572618486c8ab8f571c51944d5910a1352ae3cc4f0d9209dc1848bfcab8b1e94ac155c3a8622332ae0c04706b55556aaa8c1cab5f115c60e55718ffa20fa364ca332ae2312c36495af0f2a2ae41858bfd03720c145f482f504d62e743d58c1d2b82154461a55c1983a02642368c2b0f2a04d40af87e1112a072cac48c452b7f156c2cc55898e160ef42885571a9ca1b241828be906162ff455c95890f222ae409a81b905ea163445587e32ae2057aad7cc4f0d920c2cad755bd8f46560aadac71d0a55560e0e49582ab5b15b429446c9ab6a313c55c8c532b5a312c2a6878303760bd451986c917fa0c4460e84550132163413588ab116a2e743f188310c9e058448195b301de0accaddc19f035a048aadcd5b109c953a6365810b09a91b262a6878303760bd44b2896306022fa4a7486458e1204d418b854d0f0606ec2b888a91156207c3f188d505be0b740ae815f0e661cc4a5f80710c2a1a0406980990c66232ca1d88110fe208cc14286c90c8a22e2adacab918a656b462595b5183956de08882acab6b15343c181bb05ea114c317858d11562354399870917d20c04ad7558b8c7e562aad6d5ad0f4256d45fe8a3304d6558c5ce55b58fa2210618e82cb108156b662795ad0f4a56baad9c23704bd56b6ad68c4eab63063417955adab5a56be5fe8277146556b63e881cd2b070b2ca4f557b8fc61fb2aafc7330fd31fa44805555887e514c61547d1ab061f44aaf554f82761442a97c19f035a04923e8c3090fa2312c629952f157206ec3c1854d2af61632a97c7d12a22312a3e8d5832abe314c0968b2f2aaa2cbcaa7952f183a28cc2378c0d08da30ac05487d106122ae23e8c06105ea15540db809901961f443f1815f026a2fa41809554ab57071c2b0859aaa9f553c60e55a9838e511aaa7d54f181a114451955a7828614a2ad2c63f082d568e2fc837eab431c1c28855978376565aacfc14b0e3a14a2acec373085d566e16f822f04bd54be627952f165d56662b09580ab2f5344acad4a702bd564e0778124ab230444169558fa4d21632ac6c111024d562e0548416ab13152c60e558782be529c2c65583965e560c51955858e2214a2ac1c27106162ff2ac0c1c70b311f3e42f87ceaaff193c12f557d8cb2097aabdc8ab0fc622a440f82f506022fa409a870905be057c1179579811e091aab7c87b1075556646a88aaaa9f553c5974335863a0cd2aa7c1cb2add54be13a8a32aa4720f43f55511a9ca28caa84c7b7115153fe3d987ea917b066445e54fb8baa5562a78c37309c553be38388e4a9d31634a72c4551839536e327825ca9a7208c45a54cf81d61a5414854c3802a008408154bf8e62173c39954bd808a533aa5dc5d5118552d61a295229017074c405542f8b9250baa4dc3212a11526619194fea9230e5ca88548983aa530a0adc1bb02b51ffe01a87fea8c3075caa75451aa8654ba286c5730a1950ce01994bea7df1e24a6d52bd8b9e524293ec5d72901283e2e7949892174af493e450f8ae6143a484c3ef29e1241e20094ee919f00dca7d470f8e1e233a176c32305d9241613a8a0e92070c54a6948fb839e539247cc33929d123d619c94b491e7185ca5e48ed868a52ea472c5732935237e0d0945090831e8442048d9867650ca459c03f28c1229e2eb947a83c7073c0f1489b8b9a52220eec1cf03b908c60e98230846b074c11a423383a608ca1e6c33d079916362b8858c86d30cec1b4436f86760dba14dc319053507b60e881ec83d707440f543c9867a0f220efc1cf03bd0a1e0ea828690670c549f74329862a0ca21a8c33906a10d3619c834c86ab0ce41aa448b867e122a1b5c33b06d50db619d836c86e30cec1b84487867e121a247c33f091d122619f84888a2315cc28844178aee105a3eac8330fa920c64198830904720cc411481b9066206a0ccc8b303311f9e45987e690cf22cc43348279166226a009c82700251ff641387fc8f9b209c3e647c5904e1f123d9c8a70f652246453889090e3229c43847cb914e1f2a43ec8a710f9219646c8864910b23b444240d991f6036246ac8fb11f1225e47d889690b323ec42c48b9920a22e23dbc9050f6d2256482889491032414440485f920a217a40fc905103d20564828814917f235446f48a391aa228a447c8d5111d209646a8824903b235440e48a191ca2282436c8e510d921464728850901f239440747c991ca1f22445c8f5111521ae47a886a901b23d440647f191e61fc23d3c8f30f4d21d647988748ebb242c3ae48bd92121d7245dc9070eb922e6481875c8b5722ec2d548b7917216aa3f8c8b70b551fbe45f85aa8fd722f42d541998fde06623eac7f103311ede3f5819881b31f5406c40138f6e004a3d9c7b300251ebe3d780128f4f1e9c00955778092) (ReplayFast.packedGroup 6 0x182ab5fc0352c895af63e18068ad7718543f856b9806a5242b5bcf1f1c8e3a9c79580350d021b9c3548e3303c55ad600a835cad6700641af56b18b6e0f5ab57c5b905255ab6aa89432ad570c7c190967ead471724b5156a986de169c24556a790f6211aaecc5cd2bb2078ab52c7b500d15a8e340968e90fb21f43fd56a18f4e5a7e3dd80689d53132ca898ea88f671ecc3fd5621ac4229bc664843f14a95a7619083232d3717e402e8200acdb00fcb36569986420c8c1e983d50b6e007c1005697883618e2b4ac5e506d15a4e2899486ad2301cc04f568f8dce1304354568d8bb64fe2352c7f9117e1a92b45c6890d655a2618f83212d0f03ac34a8292ad0b522c31856838cc618cab40c663146159fe345828cacfb0bdc5f5567b82fa59e604080a4a9fb1854a7e56778f921fdab3ac1af03420d7c0248124ace705f49fb567195522a9c17c8abaacdf1b9c1214d85844e3612b36c0f928b2078ab35c3970bca01441b75669807e3a12a80c3890bca5402b33c68301ae122a742c7b103c139fea3d86a91c6722fc3fc4d859b0a3a1471980351cfe0c7419183ab0436078c58e8b070ff61f0c135806caccb1a24a8e5663835e068409248b9862e1c2445c566197da0be45ee5571aae20782b2fc1d903ae0972b2ec79b0cdd578634995e08e671c2439955f5805a551cafa565b807e0772b2cc099036e057ab2bc5db28a9595612f8261047607d42e156538396044c2cc96518ec2138ab27c1a50a55578e05595e2ac9b11dc1dc564ba9e659263b087710cdd58460df80a92c22163ab23c1c9065d591603496438f6a0782b20c14b0e3a149ab03c7832c0d04ce3ce9580812b0254099815eac7f04d438482dcac7b1e7423a944686670c2419955958d96042c14d42cd859a5652aafc5552abd58ee3fe87eeac73423c109923cac6f17641a95559aab21cd2acac79f293d557e17d955ea3eb5654110821323e9565681a82151fe1162e0dd81370a6a56542c556358d8e0a6ab19c3170e1218fc45c5631823a13929d5c6c50de14cd6a7b8909266a10049d5562f81d203940da562da74a447c1f49354a237446c9a8562b8a92152c2a18af4ac530c7c0a081b4ac4f050417856258cb202d421955d1860e5742b11c70b2a9d588621d8455089a2932660ccc11a4610ec6a14cc188a61164660561f82825452b0ec68b0d71541e0a0950691db196462580b504c223b40f981f506fe10d20fbc0b103ee0982431c65910c5586e12d81ad056158663d28598ac2f0c24a6b56158376114ca1b56138e0e1ccab04c5452c11584620b960f90ca22bab06c0df0515582e08e84e2ac1353d4aac94d0ac0f162caac8730ac0b206c3ae56038152029c5dd5601aa8e0982affc347068a1492431c0b504c1135626a8862abfb069ca2155fb857e527cabec7610ec655f2afcc7e902bd57de3f38820aabf04d4384955f02bd57d611c825eabe7044ca7855f1834e14a2ad7d431116d53960f8825d04b61dc4a72557d83e20984a72c1ad055d21061808840989f08dc625c0b52af930ae3e6883e983b1ecc4044a33a86220da121ca332b5e313c1218437183a30ac32694e5189619ce3d08672983b090c21f8c1cabdf17d41bf54e5a9ca090aad7d5af0485577ea0e812aabb716bc2de86b8ab570dcc1d74c53912e22aa5fec15f17d31f9c417482baae20d4a121c24317fa28cc13b8c4f105619c25cec7972b552ae60e181828d931e543d542439466090c36495df189e540c13a95da8487090c3649555189d090e51986c929ae312c55c826f173a090c047884117d204d46298c1c908323dc11b83330336067c42055978ed656ca121c26f173a1b24a6b8c4b04862fa409a8c1d0132314e2a595970d920bec6068c52ab331e5cacc5507846e541a16fc13505bd57b609e813f005957ae08984e285bf0bec16f55e9912e2182ae8c1412a0d572e1b083b4ab931d843b4874aa93b027c31b8b2f8f9a234a415ca330d9220aca6b8bfd04ee09acae48c4e905728cc41586c9293a577c5fe826b173a193c5978c53188b1e543374b2f98961b24415949d2bbe2ff43c88a332ba209c4597826b173a3074622858d116a20c462586c92bbe2ff4ae58be911ee558aae5c79105f2572aa4eca3310561b24627827704ea2ff459782cb2a05090e11b8242988b1b242a4853118a631143ca949cabcf1b543bd55e5877a578e3238416abc31a3c3bd55df838a57763d18332abb70b2c59755d98c16575ea1887f4abab20bc458858eaba700f404f55d18d9206f40df8bfd29ae312aae7c61f047d1c6e38d82f092c71a1435c482b946620ac4b18c4f0d92535c5fe826b2b932e74ae3c7a12ac5544609a82f702bd258e36494d72a2120ae5198963165e20ac1388bfc905720ac36495558f46554a322c1b7286e0bec3224963983a2ae4625854b146602640db882b0cba56f45fe87910b1a09ac5ce896318a625963ca956292c722ac3f181b70d9225944b182fd0c8a057c5f4812f026e08dc622871d05e120ae60e8ab9189628cc62784771056544613b8bfc905720ac62986c9181920ae2a594d11152207c1378b9d016a1964ad98be905f620aaa1bc54d186b1e0c2c64c0d8f32554a47bc2370ebe1d8c17881a72b652106ad9876b05e120ae2a681352b2e023c3648249045e09bc5ce823717d204d416fc70905bd))) (q (q (ReplayFast.packedGroup 6 0x5a246c48e151d26129470d4e9380863a4c1a9883f0ffa226a749c39f1c353626738804305020824b4481e30ff6538c41e8d8909920d4c1cf946b1ecd362618f83211b1259fc6fe4d8980860a0410481e30ff620f47498d89063e0c84191807f047e16f41464d8986725a2474b84b3119e3622749c043050208240f182810bce0c7c190828d0cf21a2c19c828103a21fcc3f886151f6539c6b448ee5067e0a042f3820903a20c7c19083230516583414680251c1219e42de803f047e078c74787f30fe2185477e4e6b8c2a283a732c5070795397e0ef8e4da8da18ca723c3971c79372e2f286611b9537ce04f85412891372e1c786089b83019ca8586089b7719a43044009881e0024a1c94349aef35dc01b80311bad35de6c7803d1aed36d62f286089b5b1ed4b2d4da38d12544a6cdc07100e63a3c75b8eda9b0b00dc1a994b700cd1fae42487ea850337041408d850b9a172c7204d859dee176473242819b820a046c24d8b84ee09bc5d44c55829e15b23f7c4c92aad1a760608066877f16f435a42838d12545a140d69d05023b5477b8e411dfa17946c78397043600d475081e085030a0cb4e8c550d0236b41408e471e4a0efc10d96ca877f5a747928dcb0fde366c30a8eb71d250a066d682811cd636ec02183890bca1a040ea833900a2086c75d969f287e1fc41a9835106da130c258840d077e3e747bb8f470a265a62140cdad0712179434081d506720c7c19083230d3a35fc02880371b16080c0fc81fb003e16dc11f8e390c2a0a043f58e4d1092368c1eb4d8b8bca075419c8e5f1c9a3adc71c86152d6e1faa34ec681063e0c84191869d0406086c0fc81fb0fde007c2db8615047e362262ac2832d3a362c78f8e651d66010cb448db51ee2080c25881e10ff620f462a83529b170ce4b4e8d8b1c8e3a9c79281cf00865a246da8f0d040619fc25881e10fe61fec3fc883d117e233c47c86ab1ce218a43f84d8b8712362cb448db5040637cc7358f77008612c4746c82b03c137ce6da82032d120e242f28339063e0c84191869d1ca619fc2588df3040216dc2dc8293004a037c11f8e011c7201040e986152a460d4a6f9c38906720c7c1908323009a007c01082931afe16f4467823f106a38e40e996c29b6b0c7c190832303f207ec01096ae8d3b010c0e783890bca0ce40f094bb0ff61fd441e943106a60d44a8086090d3a189c3f84283850637cc6da4e3d80a201a26c5d69d1d46362c7534df3ad3a37cc7818f411b1738f40218d8b04363a327a0c31f06420c8c795c28d051616e401082009be70c7c1908df29e070c7c1908f032cfe3a8a6f9cea72cfe3caa6dac31f06423eb4b3f8eb285070a0c77b8dad9b6a5a7478f838b00a239940218fa706420c8c10981e10fe61feca1f87c3107a019c47a80c107fa0f9c6f98f971e82020475b8dad040200540528f87830209126d6c5b70bbe528c6d1c40d06d93656038809c98ab0e1c7c34283850631546c78dbb1b96366c75b8d950c2a36226cacdcb1b361fbc33c868300865a7419083232d8a080c0fc81fb2d9a007c2db8d951b4650fc1ec8389106a144c1a883fd1b595b16021969d06420c8c6ca8da3071207843fd883d06a20ff42008dad2d8a35da3f7cdcb00860ce473881d5116e1fbc42187fd2d9a080c0f056cdad3a0c8419181f903f6013400f85b71b2a366c1eb8389081a2362738d69d0bca36526e5c61307ce010ca3d87f729165a0a62acd7f05070754b4e831f06420c8c7388203043607e40fd8e411c8e39ac026801f0b6e16e42ef8339006e0e8c11f8e390c2a0a0472683d7081a2364a1f8843106a22dc47a86831b96394a140c6150672075418f832107ce01e41a888350fe21e9c141828118a939c6b4e8e711daa391cb658f24aae355c41a856cb8746010c0f087fb0fea1f0ca18866306420c8c30485df040201340344e719cb239047358e5f1ce2393272fc037072e01441f38e5e9ce300dc2f2839700a20cec0ea8eb71c721854b5b87eb0cf21a0c7298dcb1cbf39c41a84dcb86420c8c1fe84011cbe372cb62c5130102127c1ec80212d7b16dc10056b7806e0e5c02896bcaceb00dcb3a56a580a25afab4fc035072e01447385675872e3c4e02896a49cb300d41cb8e589d7700d41cb80512d3d3ade18f83231d531884045823e9d431fd4a188e9d8cc61822746c3a31cb139c641f87c500d1396602896449b833614b4e831f06420c8cb3a85ad0b8a16bc2d885db03f60804101804d003e008411f82931b825b141c18e591e563eb475d8e711f663a8419d85e503aa00d430a81e10fe650fc3f8836f0d06132ca898f7c9cb30e0c18f832105260c8c11f8e591d4e38f47598e8d1d6e0cec2f281cf006a18540f087f3287e1fc41b7867f1d5139661c1831f06420a4c0d7877503aa1a0472c84e32a263a7478996b7094e3c32789c6e7063e0c8c11f85e52d72182c71c96c311813a763408f1f1cca3dc401a84cd094e035c0f08e9590fa122a72ccf131f0e0cec34081d507060c7c191823f0bca3964a1f87f12d86236474e840d0c260f5c74a4e598fe63964b64c03503c55b0e2f2833b2d855b1e1f08632ad8b3614b3a8323064216b4100801506b55b0ea1f87f111b2185c30a840d07ae3d1a6e0cdc11b7636546da8d7f1b12362c30a833b0bca073c34087f12d831fcc0ef55afab5e) (ReplayFast.packedGroup 6 0x47348a191a50cfe086ca3b83d907ae1fcc3fd8505081a50fc43a87c31e8246641bf841b099646bc24783a90186003403345ab8b56473425391be8b5716ac8a285fd894e44f22d5c3ef0c2601cc10d81e10fe61fec3fb94410f96522c6f283cb292e027c3198637081a141429c814f0cba1c8423a856b23550f2685584a721490d9630986612d8d0a4e2d885af0b8a16b40178019002e005419f847d1e4a0d942d583c92152425485581cf0cfe17f43f987f9287650fc43a88bf24fa427434e90a10c261fc42f2909f06fe132c313909911b2425ca75945f05aa0a4a46cc5b100320b84a2f82928d3b0f641eb8505081a121c7a084cb06fe427a2fec21b13590f262e283c9239a17f48a14627843619fc06b8e952d9117f610d867f03c21fe445f86a90dce46fa242c3ab237d0f262d885af0b8a16b47bb83c9090a451489c85fd226a3b9489b83ef196e0eac89e45fd8cfe0e5c65b83ef226e0f641eb8505081a3d04423887b090e133489e44859eee086c0f087f3287e189c8d88485234e0f5c20d840d1e82466a242c21b03c21fdca4587fb0f961fcca2081cf067e01cc30983ef1f4e17f424283ca8c4f086c0f087f528621fdca4587f3039e0cfc33f869d0bfa189c46c45fd8c260fbc3f886330bfa32da46cc47d231e0dfca2f828e8d3b19fc10d81e10ff61f0c3f98875287e0f641eb8505081a1234243800d09960dfc7a3869d0756464a1e4c5af0b8a16b446c87f328ee3ddc8a29139226219fc06b83c9226e0f641eb841b0a0a103489a8e090bca0e5c028887710860db21e4c0730c260fbc65b8397226a0df41bf840d09960f24a15848a91b316bc2d6833f10ea23648a291310cfe075406b8e090916141426583d906fe44dc89a807300a21e9a46cc8750b5e171419f81cf043607843fd87cb11b245a406b8e091f4e14141ec91a691b317142d788d88c4f17941cb87f1196e189c3044de580e6184c7b848d98cfe086c0f087f9117e1fec3e581cf0d521b9c8b18875067e035c7048fa70a0a0f648cf45ab8b6216bc2e28fe91fa23fac7db867f03ca1fcc3fd87f9287621d43e588bf0d5649f439087271fae3f942d58fd51c1214141ec856b1fba053c03983ef013d16ae14882d505c253f47e943658b5e17142d6802f002e005406a88d90cfe37942d590031f720d9443a88db0cfe5a3c7fe4365867e122c24684cb0a0a0dfc1ec8ff71ff21794039861307de32dc4cf836529fd16ae33f80d5067e073c7d98fcd10fa122c24684cb0a0a0dfc1ec8fbf1f82179430985070b563f2445f87db0d56518c390947090fb073c43e4fb3839e21f47be867f01aa122c265837f20c213348424f7d8cfe03540f287f30ff61fe443a94e3117e1234a3186ab2d1e4af4282814f0e4215ac8404de58b5a37947be4f418bca0e5c028836c9d0b39c40aa88e129c6518a6f2c0d51bca16b42e28e850cfe03542d7968f1e8219fc06a848b091a132c282837f07b248cc90a920d07de0e5c65b4e8581aa086c7424fad853a07fa7bec2210cfe035407c87d70fb21f6c43a87ad0ff2122c0f184cb06fe391c85848d991b23f3c06a8f7d21793e5e1d486610c11236606a85c5005e2364920909304363a1492048d9805e236406a87b1200923660178017002a3e5c46c4fa780e60fbc3d3809d00be32da7cecee527013e5e06a8f7d843659b246ccf7701aa16bc2d692351efa489c1d583ef243a0f641eb8ee50a0a103490884cd00a22364b5384889efb3ddc91380d5196e0e5c908837d0836103490e80730c260f246fe88549eef0fec1d48cb69ee30fbc1e44f67853a0a3a7a3c39711b133463178cd09e4b16c42d6802f003200547a38f2527c603542e2802f0cfe4f8491881cf1e8222cc24687fb0ff21414a7188bf28c61aac95e814f0e4215ac9ed4f47a392472c8a08fe7214e3d1c265837f232e13348de4f47a37a3d1c1bf8ccd072a465a7a3c67f08fa517c0f287f310ea122c06b828f22cd3c96792837f09963dc47b38f4727d93dc67a3912a9ecf03547a3923f0f631ec40f24f4781aa19fc2458f419bfa21fa792cf25241e23ec9c54f2581aa133479283952122400433f81cf091621f643e88b29e4b133423e8ccd1e3f044c26f4f0d8952129c8e54f0388020d4277bc6dd2c613b962d785ad08360df475bc01f07ad3a4e021947a9ca701cc30983ef28520f2270ac03b006a3ef2409c0d7050e3854a3d4807807e0b5c0698235100e50ec40987f3050e168ca3d4e398d123896289951c9c371e2c19488f10de1385640887f29c13035c341848c9c0309bc0f648f1906223c26fec7df01f137963ee88e0877f16bc1df4d899b123792633c2fb18cd2e8e18f8323063a2e9c17c8ba29bcb5a2418f8321051658341468025063e16f4191823f1c72394c7208e0109660a0412883231729371ea1181ec9b1309f46c485d90bae3c0a6c4cd891c2a38247128dfd1c1238546c48e251b8e5a246f280431c363a4a712ceb71c493aee10281e09d6f5a2475b84b309925aac7be4eb78086386c0f087fb29c63adc0a780fc9d6f0c7c190828b1d67006401280a49d4f0d54a4686329d430d4c74bd56f091537f6b558dfc9d273a4c0f04e1b840a0a02704ce151c363822749c4b501aa1ec2738c4b50cfe520270dd6891dca23ec13e8f029c2b0c7c190960c9b130c7c190960d1ce2)) (q (ReplayFast.packedGroup 6 0x184c02188f9106a20e4a20887529160f2c70480791d6a3a6c34580df05220b84768872d0c6d0566a408efb1d0e3e6c6fe8f7509561f1c7a285071f560f9c309804101aa23e441a883f28821f7c73283cb01ea37dc03c81591d3609047684dfd9d0e3e6c7d587c71e8a520477d83e70afa15ec1a394b91d6a46647148041098a034c47c8dfd107d3a1e7d587c71e8a520477d83e727f61db43b285790af6158c2b2814f1d0e37dc0be81811c521d1c0209439231e23e46808f75107e120c3ef80f49d0f15ec2bc85650ac63eaca408efb0ba21f1c7a2861300e600f474354818af215ecb3685630aca5204a3456818eda1d942bc857b0ac615940c08746acdb58c47ba949d1f623eac3e38f450eda1d942bd8f9b0e8a12b428387271aa158c60d881a323320492ad1c49b2a36555e2d896b2a93b06c40d195730249512660c8fa7955a14d460b4f8b87d20d523e3c7c71eea3d7e2be857b0afe0f541e980250b7a12823e3c57b0afe1f1ca568df68f8f3c8c0478e690f8e092a743c7211f56053ca24949c9b7315e42bd85628f8f548c7148fab0af215ec3e384031f3636560bf85648f8f00ec7d585d31e463a6c03893fb0afa15fc3e3814f013e1f2c3fd81e11f1636e42668e868f8f00ec7d585d31e463a6c03886151b2a1f1c3e687cb2876234c3fd82330c6609a40f04f238af615fc045862107b5365601d8fab27f615e42bf8d951f4e3bec6dc80c31ebe11cc1d68f229f4f0cfc2bc857b1f4e12ac2588f9b1f6255463a185669f4f01c430a803b0ba6241c41a883f28761ff47d38232aa5b1a2c148552381de51a2a24c5790af6158c2b28fab0eda1d94a248efb2a163d141f78df703025a343a3550b8af615fc1ea83d3002e16bc1af5449a8920f9c7a254ff8ea21632791d4ff1e4544de2be857b226d53fe2668f8aa9fb0ffc1aa54bb81f2525eaa886aaa9031db43b2817f2ae61d1aa38c4fd28db222c41b4e879e46081caa48e86a7f715e42be857b0afe4fec6998d5b1a1a0ef47a283d307aa51242d7801706be3bea9fdc1b103464fec092857d0afe3e2c8cc8d251eea129c252946d1f614fee2be93fb28d233fc7c587650afa1dcc27a91991a223dd437c84a528db55cc77d54698362068c09253fb8362068c09293fb1df651247a283e71f5551262bd857f295a37dc2008faaa7f715ec2bf93fb2aee0ef42d783d31e894fee7c5857d0af615e43b287732ae61be49fd8d46a87313242598fb1231e3dd2a1ac30f0e9550a601880c127df590c03653a78af215f4908921d89e213e427b8d48a4230e0c2be857f1f1636ac1d183971dda3c5c1bd8379002a16b41ae51ab894a46646f451a981c212828ccc57d0af644e28c7c6892a3545a60c18564a273038424d5137868e52e2700c6091c02019a6efcddf2a92374289acaf50a662bba858c71d02960bc2854c59f06a53a9e30985d11d4d42860e482cf293d427e02e95a2a13315c42a286a127de54d437850978f361c0284ac2c5055d28ce51986089d3b088474e4fdf853a0a241474fdd8b925a3a029c05303d9399603983ed1cc91a76170829d051517f602485fd0d3a3faa7dbc79b0df21dc4336469d86ae0d640248fd10bae3fa434e8fe69f675a9c243469d80923f441c1802f0cc608540f087f70fea522ca1886090b4a179434e8fdb075a3f7a7d3c26703c1341623e852d1a093e7637384fa9d0b16042b64d7f8e22148a682c5230a0e0fb468049b382aa516ca3d45fd81aa0d5c1ac8383005e17f433f84b51366400480185c91d0a3fcc6bf887710ea50c446d8d0507f63fec1d68ff71ffa17943738f778d463d1e31786049a0b400c800835706b211f468286611ff60eb47a38ffd19fe1b9c26e86d11a0d341680085c90706341433883ad1fee3ff42f286e70c0935fe80190010cfe0d5c1ac8017002a122c24684cb1e8e14147fd83fb0cc234146bf8f9d0cda19347bb83d51ff13e763a087a10ac53dde326864b070233c42078ff69aff14148018d7f1b063ffc39385071a123fe4a94870f07b13d1e1d68ff7099a3ff24d9c4b50cfe03542eb8f47211e07943f987fb0ff221d4a7188bf091a518c95e86ab0a0a053c4d990889e8f175c25a867f01aa3d1c7bb908b1efa1fcc3fd87f910ea538c45f848d28c651a43554f7d839e22ca7bbc1cf02ae518c3ed87f911653dc631083d89e8f175c25a8f7c8bfb17f48494f258b8e372c786d5d703c117f680280d5005e421c25487b087931ff40f24357808e01240178017002a176c1ab8293079212a425a85fd210d1a761fd86610c6517f600a8017005e0f2425a847d0bfa54b2313c30f049917f600a8017005e0f2425484b5246a005400b802f079217f425a84a927c917f600a8017005e0f2425484b527c6086c2e281e10fe61feca1f87cb096a12a42d785fd07ae10347a080c11f3a19c4b4045fda74e16ae060846580e60fbc04e43c987923c348de43c987923fac2538fe2879316bc2e285ad079216ac31385fd228a469c10d83d703c210343f987fb287e21c47a0919b083611948d845fd8b5e17142d685fd0d3a129c8cf4e958ac6050c2b649ad8ac615b446cc1430a551a761ec83d7043607843f9943f081a3d042828875094e19fc34e848f09960dfc8c9469d843607843f9943f081a3d04253800f2326086c0f087fb0f96525c20d91a88c4f) (q (ReplayFast.packedGroup 6 0x1326a7c0d30d0250b4b5148b3839e22cca6288f299cb3a2c3738e80909310f45b6474990921fea284c7490afa15fc28447499ab21d241d584a08e9335641e58749006a173474e8ce511911d262be857f0e9133963fe85848fb3037c08145dfa8b2142a1e5c5e50bce12842f385e50796353c2ef43cba93a0f2a3d6c7ad0fb1142e01f80f887970f2c67285e50bce167c2858d71043635626b2c17d0ac933962f285e71b0a177c8c78ce51aca12941e54d858bca179c25396311ac933962f285e7231e3594254804d2d1a33926b8c043073e3a326b2c57d0afe39f4aa48f109ab315f42bf8d992a92361a6a7c6990bca179c3b287730df259bc2504d0584365b22672c57d0afe377a665c7f503c130ae0218e8c8a1715f42bf850a933f1f1442547ff809e5912312c21502b1181e2e682151b750f6e2bd857f01020f6a2c3c04d0eee1d942bc857d0af615fc66e8ad3198a335c66c8789026e056c21b866d1d69160e1c983891dd9159e0e985c72d75134631286048903013c3ff404d809a3c8cabc404d82b215e42bd804d28d2267c01d889b0ff61f2c2408f4b09a215943b6876500e636e43a3814f013e3a1c2c344d18af215ec6ca448182b2173401d889b0fea50c410a86630ace12042c18f4f09a2181a2b3c3ef0c2601cc2b3489b8076226a4cfc99f0062360a4cfce6f28d201340ac87770eca19bc61591990afa15ec79b86631b3e03044cf4c2b8b8e184c1f78c2b0f9a234cb414c2b87de01cc2bc857b013e053c2b24907a88237922b3c5790af61fec3fb87cb2916027c31b814f0e42159a2c1c58323323cdc3fd883d120e3a1c76f4907867e241c2528f3a95cb179c027820f03d92b862bc857f08ed267e53c8a8908fe2a022c3c3e91e0116162e694768b0705fc2bc857b2aa100261c780088a17179c2f285099c6e552472544cf98560d42241c5790af639a474343c38afa15fcb5a837a83131d0c35d404d811e068c0d58189009a388c708818507da38c40ac87650af21dcc70f86f90dce142c57285351a3d01360c483c3009a120c26783ed23321d943b9857b0df214242c185070946353a2c1cf810972341a285c57b1a3114261f6857b1ed6141c68c44cf878606240268483233215e42be857b099e3e4c7c084a315c1133e0ac876d0dce3dac2568d04890705647a784cf090613463738f3a899f1d943b986f889073d3c8cc8f37095a056479d91991e6e120c2678cd30756367a267c5790afa15ec1d68f0b099a357c6b285311a21120e79d85791e660fe42c18d1e890315f42bf85e70bca39ecaa48f0a879715f42bf85e70bca39e4aa48ed8809b0f0c0c4804d07963b7a209c50b0a1222f21e5c1591e0e3bb43738d710ee61d9437c85790afa15bc2bd857f1b2600c41d583cb1cf2552476c83b5199633a46728cdd082610442c385850a16142426884cf11790f2e77683ab1e0e1b9c2e485e7079501363b981890eca1be41e181590af215fc2e5803d133e53f441a8837287e50c402684830dce35642f38dab041e013c24093a71b0a030c2398f56890305642e5838309020ee26acc1590afa15fc7409549076a128479d8dab1e82103c7ab8d478af215fc23944a18afa15fc74095491e2d01360ac804d0bce17942ef404d82b23e4c1cf803d0b96267ca7e88351e9e20dca18883f0f8a1dcc3b286f90906351c25085b9009a39d46e28d55843638f2026d42302b2177c79794c1009a37141078e009a8f3e4c2bc857d0af63e04570c5071a9a13bc6a3499f898612dc7c947499d12552479445df8afa15fc74595491e5d120e2418f4f1f2612dc8cc857b1f02141c6a744a18afa15ec8d44483807a172c3b687650af215ec26194fd107622fc2418d4f1aaa14cc29a86a31ab22bcc33c86810cfe1d241838df31d55120e26185cb0afa15ec07084a10cf21aa21e1c189078512062bc857f0c12197423b43cb809e083ca8743c39e7e46647b78fa107de3e940ac87650ee61be47c284a70dce341a1b3ce832a923c6a0c4c1591c3255cc7ba81891de60fa401e81590b96463c7b78073067a15f42bd857f079633fc6808cf1133e0d542408483078620d43d387f1009a0d9c2ef43cba31e3dbc2528f8483133dd43b681890b962b847cd83ca9e8b15e42bd853b1e893e6e8c784b71ed50f2e8c783cb1ef52b862558d0483130fb48c7808f0eda15e40d181ab0af63ba42838d051a2a15142a38d1b15c20c3c0c44f75a31e3cdc79f8edf09560ffc3b687650af215ec6808d030a6614d4684943515b938668c7808f034606ac2bd8e231c22061470c85071eea2bbc2518e1e9eeb3844711918f1c32141c1f6876d1a0a15e42bd8f458a8e34521e5c403007a0d5441a883f107251043e6948b0795177e2ef94c11e353bee3458df381be0a421e5c0730c260f2c0398df29d2717647494ed18af615fca5648bb91d622ea75ac5790afa33642238cda9d3750fc43a848b0912169c1de83689d0f5a342bc81a3035615ecab991689cd31d0c2b14e658cfe525ca314e2990f61eba6fec8511bc91f1ea9a86f282b31f1c7a28fab0c26520477d83e71d0e3e6c6fe8f750a0e12ac6fb81591f6219fc246800f000a0f2ca3988f882b305647344df787ce184c43c887b10a220ec1e5800311f105660ac8e2929023bec7438f9b1bfa3dd425587c71e8a141c7d585d107ce) (ReplayFast.packedGroup 6 0x45c24f559b86961544874558fa40e084c8275579aaf2088410a8ffaab1300541be5579a446084c83a55718f22563c41948e991aa23a2a40c55b0a514c969929480a5831794aec47358a9e1cd2865d2c121aa43241f390caaab3423c83683ef1f954fbe01a93eeaaa30f9c47c41458296051424f47b9806a34141cb80510f710abe08e82ae9b8f371c3f955458ec6560aa9ac0432ae1234eb4287f6800f232c469943b0ffa001c0f041d383a61fcaa0fd41f0195014e2f78052a6e30e549b85523a75a44a41f4935ea8c7039ca314ccb901a332aa8dc1b905fa240aa88d62f093d543e995908520c20e1c828532baa1e4cac1ca9354aa1f0e2c1d0937eaa0f22547a95501886e511aa7ec36109c505862a68f0b294e0582a62d5492966096aa60c37d0162096aa5ed49700ba196473a54b780020d425c0cc29146211246244b6f96de52dc5c0524780b207fa803d247206a083480352478442082c923521ba41242ec1f4921aa973052c17951aba356486c90483e5247152de21d8b66a92f01740fe4fed9fda0834800542980b250a2379c32911e21bcaa48c6c71d2d5206841940b209551de83190910712414aa31c2e30521516e9e38663279150d63319342a35f50d48d75439a772198c9dd5437a312392c8e554358cd2199c8e451afa35e198c8d6542d8ec61dc438051d1a46208348e8542587ce23d20f6d42503d950a615081fea7f750a433393faa85348f43349224a6030704980541b8396511a9fdc66324454eae0198ff4a74f0e7c84341d3a876074a934d54524d220ca980c7912baa20ca976c65908ed494e3b187710df11f1e3e3858e9e6f07c479b51fd883a18e28fac7cb08c946ae8d5920507d647f28d5c3e707fa485a8d4c03700ce52dc47a518faa6a163a859d0b323fa0fbc85750b388020f9c8595169a6c64ec41f4912ca26b1074a514a3394660d42142c0d3050942860eb94bc9cbf174c72f48138d06204a3d8c03b0f614266b2f95f4a12b194cb2a4fb18c320f627d5c21328513e5e2e38f96936700ec4d94e978efe3a5a753c3e71d4d3a762e38e9c9f371124b084ebf897a3afa7c5c03b03c13e1601f81e09f0300f47c545878b96161a1b2c5c706c93dd605595e49ea704ecac44ee98bb23ba27a7c7a3293d3d162a88f449e6f044484a4e1580863852797c2fb2c7d3c4618295069e1706eca1b48f383965292467c339119d074e0e988f290671e444194f078af6506a774c04306a13b7e939825124b13b6600d801d2a71330625a8cc0843f47d4108821f20013b165af844916c93b0e038861504653b061d084bf06a53afe2ea83a106a53ad628983d89d5f05fc0814eab81b6040a750c6dd2c150cce0e283329d2f13d484c4e8d80fe01ec12f4e8b8b1a583c20c4e898f1a18bcaac96149d0f009400c817701493a060a185269cfb071c2cb4e7b8ee21dac34b95389cf306940ce81849ceb17c41be4e6f8ef21dc42be811b09c629be02b81b4888329bc2208a61088a33da220c45b0882296a734ce6908b611642268a629cd339a4545844f14c139a622e84511a39395e10e91f49c97130c26491c29c8b39a47228e57072e392a722ce691c8a41241c7904e9cd339bc72b8e691c9539be72290449cd3395c1d493229c97392c9a04e57873a395a732c5e703d9395e1d1838b26e1392e1d483912651391672290750712415a722c39b070a417a71fc3a30716494a71bd64300c538c6af082909aab13bc6aa4e23914221e270fce1f07fa0f9c9804e1fa5ea0fac9764e1985ee2ad2708c6510b8538063b59442839b0734b0c4de98112146c1ec4ddf8ec61dac3a24dd38f261be26e8c79f214136e629894d09b1b04bc0d3959a9b0b06ec0af4d71837254426aac789275533962be857b2b45330601f8e64850b1a041424587871255a22c1d49d0a120cec1e5857b0afe160c6dc85cb2a460134a3491991982161c6f68e5d1f1e3dac75781cf00861a0c1ed87f1106a0d441f38cdba95a3cea1edc6110c260f6c79d45879982548ca349199009a36e42e585090b06161c6e98de91b9e46ac34180d7099a010c75045879982548ca3491990a1236e41b083b50a12160c19d85871c7e395c6b884cd0d06035c2528e968b0f51a42e580431b0a20d441f883710ea1f14a188ce50b0e35546d38d8d099a599a2c3c6e128d212dc66d84eb02fa161a6c2c5790af60d4c6b28cda9ae3360c72b84a5119d33962e583cb2a0218143318d8499b7129425b8f6e998314241b08db928d246646729413053a0ed43b987650e02172c2c18cc11cba3e3c76180430432351c7ab8d71299933066a387770eca15e42be857f0cda336c3768cdd19d233042668f5299b71ddc3b2866d0afa3b047628ebf099a198466d4dcb96e213bc5b94dbb8d163d9a6dcceed0a1251a472291991dd213342e68eed0a12160c1b085790afa364c1da821b006a336466684f52921366634586b49b2b00fca2d81e09b0f44d45784d859cde086c6df458b8f12162a6b8c8372862372a672ce810a1206c40d1839319ca564c2be857b0afe0134a348dd123323b4473e8e7b099a331466b83bd19713566000835299cb3394ae5850899cb35646e88ce51d06341eb46968099cb35646e880471ae239ec74483eb0eca1dcc1af85b10bb6546c37c8e8b19ca39f42538d069ae33b446e88d59aa46))))) (q (q (q (ReplayFast.packedGroup 6 0x53f45544b9797261d8cac18bfe9727193413596110c9a2e7c0df87890c761dc45c980a912062a8c271854d1cad240e3b5863b0ee2070c181950502820bbc296818d2d9a3a2a269c243231e2a043b19583172e06fc3c485710c9a1dac31d8bf5179a2fc4b9584ef0d8a042c18c80a90776240c5f788ad11520ef444287b717ee134c0979682972f463c12180232dc609ac5cb84ef2e3e0c0c12654fd8a9a53f4745518fa31e008cb9487632b065c96126831103865c928c7c0230ee2463cb91c2c52e45463e3b1958314421d8cac182432d8628bc51a8a1d038252445144d558f1213bc8c78d54ae575c645f88bf509de3e6ab94c10f2dc102360d281ad011a5072b93c619083a0f4ab92d705048d503e0e58bab858a503a540c7632b062eac54057058ef21ddc30d823f2e0a020c0da5723ab6e581e12382e104992a063b195831501561e0118305049953de0df9586a66b1a8427a85452c0d2426a7b93351212100c1ff9338ae431574ac055878132152cac34c97877a43e25ddca71177609ac64b4bbf80fe09125d0cbed174213c45fa4bb7888a2edc5e284e9177d2e265cb8b8f09e22e22ad3c55d2b4d5c66b8c8bf8978f2f1c54656f7adf25bda96dc46f0b2935462aa853f0aa235426c5c6690cce4fb25decd8b193609ac5de52d78aaa2982646d2d70dce4b6a374d2d50dd24ef25dcc45508922ee41358c8cae3f09ac55195cb173d1d3e21b867080475c7c0e180a30ef21ddcb7082270046043c02a874f02495c7ea4196e0a83f507c2c647c78f121b1427787c6ae3b0dcc750571b94b229c421c8a64ae2f03ac24f563f8ab61d125d0cba117992e265c78b93172e58fc5c456e384d60adc5c456c39442090c15b8a1c949758842208a4a872304441c84be99ae22fa465656038f063a2aa6cc30b29b12e865c68bed17e22e845fa4c5b946a0bf44f64ba181565b0a222d603174209ac62d8c97088a32225d0d60317422edc5dd96c317894ff60cd859a995709bc5c64ca984a222ca652c46928352f0e5408bab975609bc1358bfa97572e6c13b8b8c95032834518826d1441285e5d58a81142d2eae5d5826f04d632925d5cbab04ee2f0a5e4ca15147e09b453c4a81948209b45404bc7978e09ac6554bb199522ec4657826b17912ec69fe8bb099535c5c5484badadc632a4521826f17595c661358b98ae2f4ff452340278036009c0525715a06603048685713a1e60e5c88e5711a67a4eec91085d12a69520e00a9482ae1f3acc14856558ed61dc4b2a570d871236d2b85c1351b095c261818248ae0f08f4046478f8f1e0ca2b82c0872de932b63c5832898d32b1c63482fb19594bfe86d92ff07d24bcab81c5f107015c06985866326115bfeb7f86690cc641dab7fd0750cce423ab7ecbf517b62fdc2878bf2adf71a2c14756e9add22fea565c7890f1632a2379c78b0de52b0e561862f15954dbe2f28e9ca0b701443dec0350f790e4602c96d8871f4dbc1c883a9071e416a1c8d08307224df29b7d07326de0e5c9dc5439a87219a433393e0adf35be41cf83ab20715be697b83a120855bde98992f3074640fab7ac61b047d5bce839933d07464ee2b78c5f106f1386670c8be4993b07641234c999932327427884eb18fd53e6a7c85f107695bbe27c84ef190105860dd816098b3328caca8c58addb524455245418aaa150468a4bd58d8a2f528d4c5d123515bae55182fd173d5ba655b82f717cd316e6448ca7192e135462d56e18ef21dac3bb87632dc15b663bc876b0eee1d8cb6c56e78c320f5ab72d38307164d62b71cc4904da2e62b70c22d044e0b14b6c4ec580fa01ec0da443b9d8a280421d89feadbf005400b80b6adbb015c1be4b618a962d82b6dcb8309da2df264ecc8909d2327264ccca7190213dc64c56d9aa320802b6bc64d08e55b5614882b0ada71864a5156d187463f1ab67c6a115615b361b084e48a6715242998c16ac871adc9f2561b8a96056aac4c2b30449497e0ec81d703b6586a737d25f0442590a2cec1cb0b3a192c32687630ee257ac2cc95891cdd5b2e24894f28d2f124434b4903837e11242c748f183720bf448188f12d89196e2dc85bd0cb505762a9815cad93108427156c7a99e517a708c6551c215b163bf86a10de15b0e22284d4ad774b8c962840121a15ade1a3834309b95ad608e82b128be076c1a386950b8557ee15f95fb03e2237ab1fc4450152135292fd63f2c8547468e88215040a497ab59c6890d715abe3a186b69caf0d84745421f9cae087ab55c1cb0b3939be1bc837d2aca0084737816702055a7e1628200ad3b0054100569985a2425ab47c4f109a95a263508730a9fb044ca7e5685816e06d24f7c1bb13dd36166c28588ad0711f429556818806439aad1c4e32b461372b36cf531eeb57a47ba56558a56069427244d5821613523f4c707026e057639887e902b959163508b2489ab0d8c36584d4ac873ff410a9082ac3338fc928500d842a081480646e98dd24ee28e7d1cf2c311cd646a8734ac7f084c9185619a446081492c51cf842a08348e751d38442082c10991d28e6b1dfc3508734ac2b157cad348e991d21bc2b08c44908aa2ee23e7c7cf0195582e08e82b0ac0b0fbc84255f584264502762c58108aa3b12af2c10b09a53616a538d84abab0c6436596052b29135626a8418ab97153417e9268ab47) (ReplayFast.packedGroup 6 0x5dea2abc5730aea19fc25685571c46121a2abc5730ae21c9c2568556aefb3a94a588e76aef7121cbb0c4a71dd55d7ebab8eeb074e3642babc39d073236a247cc5730aea12c433f975711f15d663938556aeaf55bc2434e2faeae5d7c71797591e095d7627e8051111250fc1b54e2faeba38bcbb08f7f1f225de62ba8571095213f4bb4977790ea2222bb0d75f2ec216bc7da83fb07ee0f846ff8fa32d263d32bb0d76127f237fabb0d7612ebd5dce4478846aebf5dccbaf57758aee15cc30983c4aebf5d7c7d757739f5e370c43987fd1a0a39cabb8c0c908c55a562bb85752d295dbe10c8f84aedb01cc1e3434f808212cc1a7976baade5da62b9857501aa1222bb3d441113d5d5ebab8dc2aebf15dc2b88f91074a19a4230575daeba3c147da96cd2ebe39cc7d787f51a0a370abb2c6d129e519ce65f8cb50ce632f2bafc3832ebe15dc2b8886b08c219847d7576380a20daabafd7632ebe3d32bb1c3e11f695d7ebaf97611bfe0204bae8f05009251f2bb0c3fb1f695d7e7d183f71f6959ee022967aaebb39cc6e197572eb25d6e06485770ae23ba4b97846288cf119c43687f6999715dc2b88ccaaeb30fcc7da5757874e3e4209cd43b00ee08d409c87a686631e6419857558a2e127c24d86d52bd53aee2ec8ebaaea71fcc682575190965d3e3fe8d04ae9b1e74a8f574b8f1a1632ba4c7290b9e18c2b10c45f0896309aab8c1c12ae1292e5259621197a112465a57478d5e1ac4708574586421b4c3bd4f7181163dc2ba0c05d2e815d0e0e58596a8035004100526ba4d649bc1cb9010ae8317e41be573f859e0cd2b9ec6d909c55ceeaf0828cabef04d416f95f72cb15ce66079735180939fe2eb8e7eae6f259cb9a8956a31747148c583e523495cd63508242ae671a44346877aae631e8cab14ccb9dd25cbc2304279999609e2a0bc77f0e120b7ca0b8730ae5f21b441c572d8d0e1a143bd572b8d9e1b342e157298c9e5972b92c2f529ad5c8e36886f8ae3f0dcca78971b835a10cab8bc6d31e6d374e23686738c9a19ca5a4c78d16910f461e8843497931e4c3a24b49837e117c2c74b158d5e374a24bc6d109c501b624b852a80d701b4000806a93ef27dc58a8a0704d62d225decbbd17912c262fa877a93f753b40c249f793f609dc13689f693f72c2413789faade3427c13086592de12e163ce8598827f040407f83232a8e06d409f95cc94132d2c50482771709098e0eb8262ae174ebc9f4850727ad5b8e29c847f27a9516601f81e128b203cab70c689093123364669360adbb13a44e556db8b725b72b66c04906b55b1e30e83d2ad1f0c2c606561f8ed61d7c3375475ad8e51d2b0ac75f0ed21be2158c111056153e62c18158a97b072ca4bc79d288d03f606087b500c503de07e800501ed524e6198bf304ee28a23d9c1cf040e013c3d981dca903084c7c54dc180a2198c2e382210bca0e5c6e05339832a105a961d3e3072e4e02942c0d501a64a1270cc34325852cd654b8b4d05f62cd2634ce1918d14b66264882a9d8300cc7604cc18bae3302738c5cf1ce1463e2ec918e95971e1c56551358e22520275fc0371d7d3e2e2e98f8a9d4f1c44b0a42af8dba0aba73ac5f9292d337630c9134999b0c1cb0f44138ae6104a62fc0d50fb92eae2ce94f8974333345d58ce909ce33725adc0411d4d0ad65ad82b505720aec62b45f38be652f25cbcb9717410ad662f82b5191110862108e74a58717c42e15103a926440c1f983fb07c24382866d2d9219a0fcc1fd90c8a19b433420092c2a5b34b6496583f521a92eae66684f5175533366678cd309de3332881d10307c60fd499c5103a1da0f748815683a8a2550c25f84a523715846450883896df14fc2a58d4c96bf022428f814c919b4f5c25991ca90932dbc5af8453109118d643588cd0c69583e2f981faab0f4b84110903296b72cf45ad82b7166553f61f4953496bf2d942238b5ea9c30fec1f090fca3a74b5481983a925c146d61d1838b2715403625484bb27a93fb626084b9094e46d2749d1d3201a3fb23dac7b503b920ae74985d9008620aaa69c0d5096653829ecc5cd27d9463e2e885cb2479395e2e685d30bb24d7a6c2c5f303f931ee34086aa977719fc3554bb989e213dc4e04bb78a9606ec6c24bab89d6336222ccbab089a11644d54bab9352113c4f24ba196b62d5c2778b52972f5b6c27884f916f52e4e5c9935526c6129c9a64b939726129425e93d897274f9425893ce97131a54b8b4b05807e3f6255fc5d303c12a060dd970a94f7583caf14a37ac5e126a50dd1b50962461a481c5d92a6916761a1834107690bc611b814106060bc226ac237060a0912269cf0b29a60b7a222c44505f20bf455f4445960a0bdc63d40ab97da09ac5c740238046072c5d58a8100465aac2ce864d0ec6560c31d844501562e8431d826b171102ae22280231502072c3b195012d561674326863b144e28745068a2b144602acb4744459502008cb55859d0c9a1d8cac1863b09a6111464c826b176d134e540864d0ec6560c5dd8a1b0156008c2ce8a832d56296451b971b0c7613542748a7a8047008c54084d30c92091c11f801f2dc1134eac380230ec6560cb94972500461dc4b91918f0ec6560cb8c8243231e5ca4540864d0ec6560c01184d317722e4c32687632b062e5c0df87890c761dc45f880a91206)) (q (ReplayFast.packedGroup 6 0x5ccc1a385730aea246453e8bb589ae0ddca3c877a951315dc2b98cc71906294c32694431ee209ac6258bb494db15dc2b98cf508a229b252fca5f2f02338a52fcd171512113c52f4d1788a2117468b57839f120e6477c577d886e067ca23976d8f425db2230c5770ae61184693576d8ae65db4bbe97819976115c529577d8ae6113c22e8a5eaedb15cc6718d1708a22a22af8d5f119c15d9e25e8ef8acf315c42b995f0abfb15cc2b88c40abe32a1cadac4511a294ff60d684e49d5b29fc22b8d0c9ce310b4217876b2be1352e29185250ed657f269ec14b2b6934d64ca891b08a226a2439c5770aea21ca542c797150929d653a84571a9533ee6888d130d4233fa230c5770ae61182542c55b27fa44d247ad6550859231e38a87190b8521ce6928d350d4234da438d6a706d521b62ea9784906f15d42b88d0d19b2114453f4635950a1a8454146058ee21094272445988b226522abc62f1dfd119e67e86a119f5118669e86a11a7d0d36717834d106e19842bb85750ae2119c43886050c6a0fdc2ab8f69074a1b9c25c846110da13ea438c5750ae23bac77383a50dce129cbad84fa8c0b119c439834d0cc2031471785770ae2118c3028f691e7255dc70e84b52efe21dc43a886b11b6118473883fb1d9a37ac0c0886f808e59e2302c0c51c5e181426084a72aee385a302ce2f0dce0d3433085c910e2223c44588c511ba18142d386a88c6b3e0c7b683a5094e5d9a233ce2f069a198423383a50aee15c431a846110de223c4634635869a198423383a508c638bc41b83f707f618d476e8ef11bb2144cb4985bd2a3a382c7568e428c6b0d341fd866108ce0e9471785c90c6a03149fc44679c5e0d3441b80c51dd6119c1fd93f91bd5119e6d4834d0752119c72d48378b920e6c1f997712eda21ac41b88f51b51000e2bb857300055dee25c8ef0aeef5a546cb576f9a0a396a436c86d11195d9e7c18f6d10e25d6ebbb977eae471ff44494d2d8dce34b2b51cda9098235f2a43ce2109823e0aa35c4b9098e38722c2c0c900d50d361a68873018a38bc2ba85712aee38ac7c686e7098213ec44987fd06be00bc73685851b790d364398e2f0b923bfc1a683f528d50d364398eff1c5e0d34258977f10ee222c4638f8c869b17241a68f4907ba51aebb68f8c869b17241a683bb1ef217247cf97810a2616f4a8e8e2b00825d6c7c64f9d807a5cbca3983508c2f15dc2b980790c2e0f32767c5770ae615d42b88d5b06e634e268ecd1d0ff53ab62e484c1007e21c44448893111650fc3fe88dd2d2a5dbc0f096a31dae3af410182092ef9031606288731cfb3e241d38db69c475dd4bb3975899f32e247564873874a0ea46d444678cc215dc2b884612e9e21ca231c5770ae20f84bba846110d6213a062c4671c5e03142314cc18f3a5c8a062c5c50b5e03146608cf89a1f50fcb4a8f149983198402384370ce2343c10a8cc11c4621cc3fe81de9c4715dc2b8846107ee0f847c18f390102521cb4980a51ed215740be8d53096a3872660c2151981347644885009a1f198402385770ae2396c3738d0f08c20fdc1f08e611c9e0204a439693014a39542ae84a71aa5343e2ba857110de223c2804cf98b8a39b433482151f1a330637388c70c1e223c46248c78dce15d42b8850090e315d42b88f9c8c6b18d46e640c58aee15c40628e6d1b9a19841fd846110de223c2ba85711cb6206e37385008ce715dc2b88672818b17140628df90cc218d66bc803504362afc3fa94310c1e1b9c6f544638c6a37d47338fa903ca3ea41fd85770ae21fec4388463018636da31ace671f5216bc717863510363ea42b98571086e19c43338d171a3a21a62ae8e7c9037053c1fb83e11f323d0cb49817d03023dcc7138ecf0e52330231ac467008e3ea421b86710cce02942bb8575086e020403d8f4307c232fc687959d19f1119e2d78e2f103618d44348eff07f60f846ec8edd2d263b9c711887f10ea1f7c46d946a818b15dc2b886691136031423348698c6a206c717975f0aee15c477f88c72f0621a43338460a8d716bc04096931dce5deca3580a4af0716bca2088752eea3b74b498e231dcd231e40d8dd910363bfcbaf85770ae2031423188730ffa07947214635903638bcbaf8eff1de20fdc39385770ae2199c31a84608c0f0fdc77f43c58aee15cc2b8866908c221a44389441118e0f142d28606869b0fc4261976d2f060d32bc5c3f11f3d5e0e41b886b1f1a5dc62bb857107e61984230575b8aea15c425e86e7078f5d6c1a94003908a50fc4288835078e000c1a8576d8aea15c425e86e7069a5d6ea3684faae5f15dc2b9976c903738bcbaf85b12f0620d441f972f28821ff440d8dbd1b020fccbba804311f236746d285132a3a3df46be481b906e21ac2e285770ae200dcbc2975b07e65dc214dc81b05355e0e2e2978b006e23d4bc294cd2f055e2e6de8d8100865332b97c83b11465cbc6de8daf07e6130cbac572fae5e5e2625e84c31f055cbe2e2978907e65cbabc4c5c5006e5e14badce6d2f065d6ab97c0c92e5d5d662b985712eb15e0e1f89782af0b12c4bc25787aade0d4abc1c3f507ba5e0abc2c3532ade5dfabc1c5af2f033e7c6fc8f492d263de2bbfc5730aea19fc243572f8aee15c4231972f06995dee0be81811c1639c4764546b805e011470584b528d5388e33f85730aea) (q (ReplayFast.packedGroup 6 0x15c44e246058d12149c0d281a90c0a5cb253ad75f197929ce1d781a10aea15c46a44a698ae215d47564a5f918e170c1e7852893b7156c2ca48f1856e23c24d5c57515bd262634386891d01258e35b80c492275a34705484f82961c7417741a1875e06842ba8571187511667bc84b31dfd0ebe21b941a834310dc0d0819f035a11641d794470ae615c45438d6d109e56d4670484f8da253c21d7c459034206b406285730ae210dc370884f122633841b983af12c653c2489c4592cf2213e0d0819f2a0111660d0819f086e511c22c467387ea37e222cc1a1036615bc062884f2e5a15c421b851d0cda10b41a286731a6a1164a3c46738342213c28e8913086e19b42168513079e1b6436881b30ade0314b968571131219cc1d7c5db075d262606286550b6a1ae232ac345018a10dc32a9478923303147c183f107f23bac6f585db2ae9244e4278437034214743368bb490d732f452a845719cd19b63b484d708c114760d981ad0ade10dc3bd851d06860ddc21383730ae210dc69a88c710e619b47348cbc8a3b139428e842c909f06840d687710856138a32ac5db0923124432a46078ade1244303877b0a32195677883f31f3d181e6b983f31ae912461f8860688c7176c1ae801b0b850e1632a83770865068606281a110d61dc41c2868929e50e163b896b70ca20314ad18373084a0e142ed835d003638621c2c64d0ae612447088873070a5d7c427846319c521ae0d0843708660dcc2b9843728a6297a248c5730ae210dca0d89da88bb176c1ac43859dfe3e3425f84a51c5654747bc41a1886e0e14a21843306e611641ac81a1078906beb968689035d06861c28437288610cc1b98459034203141f98490834310dc219837706e6510c1e78345018a15bc2b8867308ba170c0d081af8d0a06bc270445d8ae211746e989a88ce70d1434485130b8616544d44491a88610cc1b983590ade35cc77584911dce135c28e877a892315bc6b9972d09463bc428c877b0da21ae222cc0c50ae210dc2ed866d078a11647758ef9074a1984a0d8ce688b303142ed83c50ae210dc1f997570ce632f433085951f12144c2528f72878b3bfc7c684a5096e3de42898f9e870b03142b884370c9a124422c85db078a144c2128595070a0ebc6738cbd10d65e2c77f486b87e6118e3308ef888b3031421b84910d121dc4b5b86510caa11642e143c5818a176c43983c5109e3b747758ef9074a1984231484faeae213cbba8f431c9e1984665484fa88220d4427886b2ee23ba473343c590e603142ed8f491dfe3ea4736839b078921ce06285db0c6b18d47a483dd1dfd12463b88bb509c210946ae44598ee210dc00d849106be1164ad49447004e067427184252205116632687710ae257cc22c44918ae210dc248819d288e26a2248c64d0ee253c422ec9ab1312117448941a1918e1deca2186d5079e170a062c491086e506c24880c50f4215dc0d08d2b19e2119e22b8a68834315dc71784910f3a1e5c06284670f4206846a286a11a85068606284910f2e1e74717857708ae068231ac3e107e63b720d0ca730d4229c2062c635018a10dc41b8359086e18d40d088378ec61d84b8f434d8b7216ec1bb94788343031424887a103421e5c21b8e2f069a18d43b1883712323ea466a8cd1196d20de53a842d06e60d643874635892215d431a88370f3a1e846b48d1108ae2a0a41bc4372836124231ac4910342031471785770aea10dc41b88730d4218d42ca94470ab6067c69b8a75288518d671788730d4212442ba87a10f2e18d46894a759a2e33a2439c491086e15d467f941b0f4229d241bc6e1092206847178575086e1d8c2ca855b19f621cc3268a750c6b1b84350863508ae35aa248c5750ae220dc248948706e630eaa43c43709220ec4a438837092210dc2ba8571076e0dcc6a454879c5e03141a695771cfb3e242608e269c031d8c2164d1786be0124a3594870a26345c26084b51ed1345e70e84a71c2d33aea35948699d333a425e84b9094e3bc42898ee699d33bac25884c31ed2144c7c148378aee15c4613470faece3e22248c5710aee1244664834d1cf912460d080c51c5e15bc2b884371a2e0d1c41b84911c0226546678e1128f2135c1bb88c70b860f3ca2181b30ef629543878ce708ae32f2387c56f0ae21c3c3cd8ceb0d4233a2a3cce11085a10cc1e781ad2e7a170a1c2d4791dd60e1478a5479871a0e6476b4ecfaef63baa700c0c506b25d7a68bcd17106d35760d281ad1c0214aa68bc1a1086e2ed468b87710ed61094b2784e09a2f044c21b8bb506ee0d0c0d080c50ae213843b486d508c2510c1e785c300360d7448c899488c3069c213852a834315dc2b985750ae210dc0d084611ab634e45da8ecf2be12ed626f84dd035a1dc42194a898ae615c42ba8d5b0ee253ca230c46114db15d42b98a890ae615d45368a7d19ae11446854461834253cc21b8761283506862ba84610ae657f421b81a114da1e846ae812d194209dc53e4a898f423574685845714f929b62ba85730aee32946984461886e57f40d08e2f0aee15cc2308373184926963cb941a88c3072ca4b94470ec21d8c3cb84e32e3611820d0d5fd0ae606843d08a5e92330d34bc141a1abfa5df421b812d068e03142b9856f0aea511c52f81a1151229b43269733288610cc48c84511a1626945da49198ade) (ReplayFast.packedGroup 6 0x446216dd2c525ba12cc8b54297a95e0fec1f990e684db09b4a70939107de4422136d3bb223e0f8c9d2426383b2098a118cea11cea0aba105c3230f42193c3bd40778f360b1c3804075aa7219ba003c2811b1e082c02785ab1b123a8c6eb8efd04da3a3c30a86111ae60c7c1898323063a3904b3182450ba6001c01a817b0c4a0784303831100ee01d43f985ed0bd61c84a1d94230c6208c40f5866505b60a5c3ae8aa3171a06e43ea45ab8502220c1368e8f1dfa18447618805101a200440487c3011e0a040298ed50b563b6c3bb83fb1dc2106c6c78d77009e0304033827b070651ba3bbc26d1d1e3bf43088ec310121f2c6cd808f1b1e35dca3345ab84da3a3c77e86111d8620243e5808f1b1e35dc2d5426d84da375c43587770502220e1058d8e90d703046c7409f8072055404f48238ba639347c5477784da375c191831f1d523b6c77e8e411f1600ec31bd1f50ff509b677e8323063e3aa476d8613048201fc7638e412cc6011441187770502081477e85d303be1fdca45831f063a397c31b826d0e421cb4777817d15860bec63248238502390410282411d8e3bf42e981df0fee522c191831f1d523b6c3098823174618da411cefd2cc6011403f8323063e3aa476d877787d651f477746259d1e0a04308820503d9184614082511d1d0fc61a4890b07ea0fc489245a195ba34242a68d028013002473143c381823702004c00906ce3d6a004c159001236c428485cd0c4a15e42bf83a907865884240400982b21734312800907060f0c1b386691eb50d9e3428ae0801318940ac868506ce3b4479f85790afe3e8400484711eb500260048f2487870f2c30488c90ffa34146d843679b6237c41e18fa50bae208c1b38f3f042600ec0f087f3039e15ec2bf83d31ebe18447b7833f0fe20f2c0ac436787863e942eb8df1042601cc19e83670076073c0f087f30f4e1ddc02643c39be2084c06083c31e361ee40ac43c384260d9c01d857d0afe552474183c31e7e3c8c74c82510b410f0e10983c31de6176443594fc878701cc060803b0bb60f0c04e87cb0ff652047d043c387c60f0c1d68f5a86cf15f42bf804f00a20d9a439c4cd2cd521ae1d181588eef0354069877690471a0433f87779d6244dc7b746858eee1d94337467383de4b9496e84b1096a4b14abb916a8cdb035425a867f0919195eb9884748cab011c05246518bb20e84a9a45a180e207b632885a10b3e07b4119465183c2181c3f985a5287608ca31ac5cd04365ae2303cdc703c118160e581248b2b1e8c337456f9cea02d4ba0451d8a72143a248c19d293d118636884dc8867225c44143cf8646195c3bd41a188c6176c2cb859503361e74b458460818b10dc2198491086610dc4d283cf018a15bc2b98577034215d46989573078a15aa1e7c51d034215dc2b98cf50c6a52b41e7456f886e5d0c219451d886e10cc248c463018a52f435b44638f2e276a230c5270ebe1652219c5710aee068461343cf879e19cc77f442986125772212c5bd0d750f3e1fd83f31bb10f16089955c870b050c0e18184869b50fc1b441afabf21cc20d0c1af08c603142ed81a10ec20f1421b8837070a0d342b883cf197a124428994f2879f06bc2318385086e06841e288370ae221cc65e41af83420f1421b8837070a15c40d78e6910d506be0d081af018a1e6c3ca86b2878b15d42b88385034229a46b1879503420e142ba8571078a06bc5348d630f361ad406243c5870a03142ba8571086e176c23183b919b10e160d087970f3a258a1a6d5fd14da10dc0d088372ed906be0d081af0f4a1e5c3ce8385018a1a2c3b086990eb215cc0c887530aea10dc1a68d611942357cba1852d078a0ebc15982b72b6e31821e2c5730aea0bd417e82f915ee501c63b43af8e62208c65641af8ae20e142b9843703421d843b180c50d1215d46ad8429035d0e16062868903421d8c3af87610aea15c421b83c5070a149c74081a5075e0f3c27089191a922be42a88f6d0952129471095731de10f3e1d781a10ebe031434483850a4e06943b085750ae2138468643af834210dc3af80c50d120e14293819b0b2d0e160d080c50e7a1d7c1a683af070a1e6c35b43c5885a1184a2143858aea15c46b18d671a921a246868e950c5e0e1429543af8342031439e879d0d6d0e161e28f8d1ef255cc2548e2a869b0684062868903671d84a7941afa7fa10ca0d0c0c5086e0ebc53981a10d121a140d981af1aba13820d7c0c50d1215bc54481ae836703140d0868914e615bc21b81af084a2ed20d0ca73075e03142b884370342176c23181b310e656ac65e41b3886e0684a2984630a3a0e1453983af0ae2144c5da837310d5068621b8a730a3a0d341d781a10ade15c44e281b2869b0d1c1a2834311e906ce708834d28f2231c2e183cf288606cc336877a8a3b0ebc0d085730ae23532231c0c50bb65d7a1c2c573075e15c41c281a11a9910a61b995f0870b29cc1d781a1018a15c421b83851a9639c41a3868909ae0dcc1bb8ccf08521474a214429818a1944231975e870b29cc1d781a1018a15bc2b88385036610a4213972d138a19546814385879e29cc1d780c50ae210dc1c286050ed21dac343843306e634d41a280c50ae2170c2ed860714e918162b780c514e6181421b8385079e0d141d781a10ae22b7c2e185db0922340a56fc3af0342)))) (q (q (ReplayFast.packedGroup 6 0x4a0c1f792812036013c1e1856724fe5a5c9324567841a258c12888051002399228cc29307de100405c928107f64a0c245927f20360f0e01883c289a3187428c83d88917106cba0436f9ee2312c1ea4293880202e49434139810a107c1ea4107933e38f206cc3050ad902fe28c96c6817302e4b66840307de0a4c05c8a490b5244c48b183950426122a05cc5a905260fec1f78403070602e4951915f252a55dcab985c50b624a9c9528e25253e004495040b98b520a4c1f780b922ba4a6c80f92992ae64a748ee86e70c6902e62d4829306de459c7ea9163017245844399751226102e62d4805100620a4c20191651c0e381419d847d0a263dc4898914d039e01c430a87b92ea65d443d380bf017204e4b35810701b21fb21b7c3830b520d841f784032ae601241b792b9204e4adc95885cf00224aac070835f0b622b0a1b7d573070616a4abb85c50b5e16c4712836f255a479c81492b3257600ec02884cd094e19fc26887f3114d1346a1f887506d6121c206850507a5122e01d8f131f150dbe1c185a906760fbc2f2867906de4ad48f1902510e219fc04597530ace499a1b7c01123d240acba88872802313342f2833b0dce129c33f848b002200341b78847287e210c45f88c1116e13443514679a3c2408c31a92af0dce4aa22d4c29307f60fbc2018679070616a42e389b3075a40748ad928f25124a34abb95730b624a4c8ed86e7043634143fc87f5117e50c4307862f285e129c712928a93670fec20183ef052619e42d485c707064a8c8af92952aee55cc2d892a720424a848ef821b0dce3e2c3fc87f5117e50c4307862f285e129c712929e8cf319e44d9835d2d9a457a4d9d6cd22b519e6b66915c86bb3b9420d835d002a005cb58837c8b534a941d69290891719fc2f285cf099a1b9c245887710ea50c446d8f7681eb035419f803900a20e5426686790b52169c1b7884b0fbe1f1400980f50122019233cc0d500720144266848b13b621fa149c3fb07de100c4d9829300320334012835b06be16bc2ed867908fa29d44388a0b14e613043d84a73a53a3ad495c4a0ba3ca3ad48ee4679852600641af85af06b60e0c01289b307de19e4505887190e24aca505c29300320d6c4d983830cf20eb40668039141613042548a7294172b743d891e68cf30fec8ef92a1253e4a942548a0a85272b841fd86790526477c5a6929e85272b8433c8293070626cc1d68add255a479c5a6c0d50f612b7e2ed86ba95bb00e456e91e325522e8c9464add8072282c8ed91e100a21334b3580d51096276e3ef87c501ea02640324293936603bc047835908ba0d6c14992a923c22b7c956467993b62b8433c89b307de100c56e8a6923ba4a6c56fc3ab1415276e33c89b307f6100c8f292b1169a4aaca8984cb15be3df43fc88bf13b64ada5a6d1e5254623ec56f92b9099a11741d6928e95c319e41f7840315c22b744d9803907f6478c95092a9039e0cfc06a84b5256a117495983ad1a0a2d349464ba3839e341419f80d5169b01443dc87f301261e9a56ed29914d24ac2561d51309962b0c5348add23c92b0e56191dc95c319e44d9803907f60fbc20184c1095229cca8984cb15be29a494a91dd253a11741d6929b15872b0c9444adfa5724a8c8f2845d075a4adc56ed28f15875d44b354a7387f6478494f92af08ba0e0c1d692ad2516341410d8f128cf326cc1fd83ef080616f42d8835f06b2005c5398679098212a453a83ad15ba0f6456192b70a264ab256ed2970d124a72561c5bd07ae0f642068ac30d12144c95c4ac3a3c24a2c544d7511e8129d695192951d6a4a7a539c3fb07de4acc9508871875a4a348f1929907ae5d442068f408cf316c41af801706b216f433c89b307f60fbc2018a73254a0e0c1d692b725364a4475a83d707b20144956840d0a0a03542668871091929ce4d985b106b20e0c1af80170b7a19e41fd83ef0806282c8f291dd23be0f641d6850523b629cc75a91e094e7035424696a710e5282e2e380391a0a086c3fd93ef29c61f0c04c8069001a03d24d9c3fb07de100c524838314163fbc8139021203e0eb4814901d204a179453985db284e005c00c8a6d2046035426689b30cf216f424583d710ee103442183689367100c81385d307de407c536902301aa26cc0c4901894e73fbc2e9902b03ca1b9c3fc87f5117e50c47a386ac9417409c80f8a0b284e006481284a9204629b63448a698a26127a524c35906b616bc813901f002e0d5c75a9022941740ac260902493b7086c01f86e71fba0eac2d395d8938b0b2cb23415f826a0bec0af44258b5e10924dad6f926491ee610d87b8935f26bc5058277169926c69ed866327b926be13982751491269e1288ae492c7094476149378b7a127a385c57d2bcd144618595dc831f0ef4385813b1ea6144444c818f10ca105a214c1c508511a7e26d83808c571a7c315872e8a231634629851092331c7469e814b2b6123d622a94f686630c2c19848838b5a16e435d486b816a5ccca8842c38586203636987008f97145424c4777ac8a2cc2308c611225a43bc1f991108c4b304cb9a8c1e87f30fe41fb90ec8c2318441fa8401279118469b183fb268917b62f683f508024f122f6d35f07f64d022f5d0c10962430a2d5c5b30b7e24dc4d889a1135e26d44d386010d421accb8543f187e60fc2189c4a5097a) (ReplayFast.packedGroup 6 0x32e030815b130224446d8897712ea063c014801d068a1c246a28921014a06dc04c855505f622bc87f87e1077a207c6c695ff12f901860ad8981122236c44bb8975031e0d041a18345068e032c4c38061036e24846e096ab12fa25e44b983bd06964c841b18f1f12f5032e4888975087e00a41a0801d068a2a142b0855b08de2484052897d12f225cc04c83bd06964382030c52d062e36c44bb843f015215dc1a18345068e1c2409d8921013204d417d95f7115e08bc3f087e5103e22543db87d31ea60414065897d1b1a0974295876909ca25ec085896903e25aac49a806112e504ee29683170f4236c44bb843f015215dc1a183471b8225f41de8f530276226444e87d510ca041420a87ab08de25cc26f836312f5056e4888db112ee25d421f85bf0b660d041a18345068e06fc1d9852d130625f469e896d0ea2056c4c387830e12163445588d50b12104435f898512f21acc350872f07ce4cb2457c09902bd1afeb94818e8b130ecc29689111b6225dc4ba843f037e056c4c387830b1a22a41a38345130625f469e896d031e15dc45c85892e5226122c4c3430d7d056e1a38345130625f469e896d062e15ec1d9852d122206fc6d8897712ea10fc0c780a90aee0c8c3ca8f070e2224843bd852b12f2026409a819b034a16244c287892b26056a2c4d7450da225a44bd84e7021654242c44751930625f41d9852d122206fc6d8897712ea10fc0548029003a0d141a388af192e101c6e387510f06105c4c3885f1e0e22a405289790b12129487d4dc7922236c44bb8975087e0ecc29680a9037e22bc64b8407130625f40c78029003a0d141a3858d11561f8c6e389871e0e02944bc90fb094a43f26e3c347068a34f44b6852d02be248446c875f2ac5325e6d88977122202a44ba843f037e0ecc29688af130625f41a08345068e02644908ea711b2261c4bc87050f06163445588d5192e10040609046992f0d141a384050e5e12c49ce48af90ae216c42f88af29fe105a4c1cdb112ee25d41d9852d122206fc21f818f0152260c6e3858d192e22a26e3c77d2ac5325e6d88977077a217c44a84171ea61d5c4b688e5173b08dcb848920930724440df8db112ee25d421f818f005200744c180a4876724440df8db112ee25d421f818f005200741d980a51b1225f44c1d5630a6236c44bb877d0ebe163417888a92a0e25b21d9c341068a24220c7c983122236c44bb863f089602a41a08343068a25d45ce898108ee06fc3c68c97031e261c31785492c06440c9a1808f283e0e2c1d98972831f36c44bb83471e0e3c444be896d0a62063a64bc97500520d0400e8345014a440a5cec59d12ea24444bb898308960d041a1847512e62a144c3862f26e64d0c1c493c4950b25d44888029003a0d145ce8a85124202944be8099192d37062ae8d888e670bec39946bf8d7e1b14af5897a9b6319641a18345016a10d26cdc5bf0b661aea6c7d3cb26a212c49ef492786860d1c78f4925868e13cc27b84e913ce5d944e8459b92ae0d0c6a2859b2ca624aa2cdcd8f12461e840148341003a0d0c1a281cb0b3611b449280a5124e0d2c1b190df264e0fb49904d8f8f424b6a6c4c1432bfd278e2a7853713c535de1cb93269aeb09dc4e44d73816a4ffa6b6c5ad0b7201d26b5d41910c535a60e196289abf42cc90d456f8ade097a6aec2fd2ce1352eb3e967094bb29741388c8e992307243d182c1293d298653082711921339e17c9334974f006400b816d02992d9e6738b66947b535c23d4a1394262e9c1338a3c961b5ccc24f4b0b967a09ac58549ff961a27fa6a2c7a12b012d1e589826b168d34de181955a9a6b108cb6f4d1782925c1a59fc5310a96150c57742e98c3e0ba411f4b0d967e09ac5864d119d8a5a1267dcb1d13f209ac5834ce78cba286413b89fe99631b74b5a4ba399622e8a671c6890d752e8e5fd8ba3146133465928275145132c66588ccb944209d458e4cb184e609dc4fc4a93952609c46584cb78ec2527a51fc273147d32be5328a5d09ea2982649c8632dce324a650d3e1097e4722308c27304e2298a2f6c5ed0dce184250cca3d14322cfa649c63904b931de3ce95a898c308ec1224c5f897e21ca08bc1171001314e344849e9857395c8c792090b8e481a5dfc6af0d62170a5dac3092a052ebe62484551461199e33386692869199e9a0866726bd0b0e3cf82c2974709c45964a099746282209fc1c3027e049a5d1cba304ea09cc5234ba3952209c46574b7594f22e8c5ba4ba990c618e25d1c27119352df613a827716812d36a4492a495c3500cb804add89ea139c5be4ac3a31a12e48c34a75a23e129488b4a738626444c2589120949317d43688380948b094430a8e65001608ca2f6c5ed225217b4522910c942b0fcc50a4a458bda0fcc8754a1587c24cda505ca0b04ce099451f4a0b975209c450a49db80e60272482c9051416276a50cc2751925284e13882651425282e13382651489276e50c8271175d26ce21f8b6c92c7193c0114151977e093207dc15101a203ea067c0cf0a1522de2548c5e90e7176461548718c9a5c0a1abc35b06ae0d62400c6d109c11ee615c8bcc8cf318bc5f742938dba582a05cc0b9080247642e980b90802406c14985a987063eaa035c0c100d5159e7d9966a81eb12a407a4519858a5a6a149c0b908021464921829307f6)) (q (ReplayFast.packedGroup 6 0x10ce219850e88231b2c2084027927a597c492802681970ef406549258ec6560464e81d91f0d009e0138c9c8923076412242a985560aa43b0849092470b3c35b470184061c02490c0810f51247ea9d8dca922f179c2e682090c1511b6aa194512d0611b2487d6cd02490e361c6890f07320e1c82b49118f5255921c6c90f208a0e34824490f872a0e9c1d09322920b12f42539348920312e425b84a3269d14ee29d85530a8e35ba472c2fb17fd22760dd81b9036e290a44cc1bb0a96115404c941e8fd324144fb47e18a561494388856c8f9f30dc17e8ab08f3f2dd45be8a3f1405184650c861116cd1d462ea83528e0307fc8e745bfac3238fc1cb924c8b671e6c37c43458d960d122d5c3a324e116763ce87008a471c4c18295248a3b45a4a98933b07de43ba20ac7090382339a208c345086614721a3ce1f26064be41f29318868b11fcaf24343a09a41741c4908886831934337413b92c619ba030c2bb2b9500ae4338827087a0ef499c95a080530becaa0401d8b56249c00e83430056018401483452e9a271c1a0813b13d10d060308029068a5d344e38343125e00ac00e841113ba14ec1a0413b82760d021a2c345068e13ac03080290b3a25121a3c345068600ac00e89cb020610521a2c9c1068624ac01485bf0b660d141a3891113a207340e58599129a2e143be875f0f2e06e44eb852313b21acc4e782fd0aa61a8480687e88683040c0148341068e0d8e9fa918709524d221a1c34312b200a4099895709ce256a1a1c363068516764e38917039a5aac6ba894c882b250c01485bf0b660d041a384eb2d06279ca9086b286c7250c0148d890b7e16cc1a386b912ae13ac4f389e12a4227acb9b96e28687275c01485bf0b660d041a3893f13822ee44e889912a425aac4ec86b3121d09fe2519182805300a42ce827f132e24944e3427f924e01862ce895909ce13b44c7402980c25aac3f0806104fe249c4ac8029003a1e7c0528dc112020d0c4c5898f124226321a1c343124e248c4ac4343924e256427480610f4209fc3f0808f00520074052818102ee3704ad495dd120226dc48b8437129a0ef40548363037a226420a83a10f9d018601487e1003a02941a18061124e25643f085bf0b660d041a3817d2b321acc4729683131d0d0e4a780610ea2249c4ac87e10b7e16cc0148341003a0d0c1a28347014a05f4acc86b32d0627244e6862f113a0ef448f89b6929f018449389590fc200a400e80a51b82278427589c2928b23944cd84eb131d239627896dc80c31f84014801d014a249c4ac859d0ea21f840a7817d1b82240403084e912422392030c6e11392018448b4921868a0d1c23f83bd113212fc8ce47518fc216fc2d98341068e1d440be9599124226823a8c7510fc1250e27384ef139524fe4e084f513ad24d61d0903a92670b440944929849a091c180823e80c309dc1378061129a374449f492389d2268244cc34106860d141a3889891cb263c491898d2b3209fc472899c92431aecb41491f994a11a4700491189e616744c8490f93aa268c3178b9291cb0d041a384e911ca2662480c9c309d2264a472c62f1b362e4a44ec343068a0d1c9ce84cd26d50c4e18990e5094e43ba3f0c7e10499226699884cd2641219626692ea8fcb0ef4a7747e192ae00ac1a0801d068e1f8475796828fc316fc2d98188835706ac3bd47d594e6439a247c5750ae6123a3e9c1cf0ba6184cb1d947a8f6f35746a546d3ac5a1b4c99983ef21cd1e7e014801d28f91b4e1f386d28ea300a400e80a48b5716ac2ce894e8da7100487e46bf8ba2190e30983e70c6516ae1a18341264901de36980768b371744a124589a09641a41f390848ac352541a9446da38212cc9e8432f8ed21d1a18cc2f5049909fe1a183450c9a11b4216418f85820b7c170832e80c301840c7890f04fe0c642b0891f12c2162413a89328b13243c4b081c50a5a0c34166896704861b1c3c08db112a618fc2bb88412c2e25144ad88b9115253422b0c429123d0c6618c8060866f0a8c0ff43198b7e00ac420831884ff01840c78561121e36c413f80a912a509fe420890f0a5a09fc2df802b06330a444a182df83920b040888cb7055909fe6d882df108209fc09a894485bf0d0c1a385750aee3c7c4dc427f908206dc2cd8dd10b120c643db81990fc220844a2896712020c646d8824f066e1c2417d815f05be3cbc13f895304861dfc3638733297e1d74321880a8b370c640db87d50b13042c082895906860d1c26f4561ad1e01821d9ca7521d9063e4878061031e0c244e283330f3e0c34184895729ae10a46c48db106820d141a385ab08ee0ecc4f193c1267e13961f39392831f00a400e80a5031d10461a283471afd0ece22a843f1379063e1a08345121225420adc30b049904ee09d85530a9a271a09dc9290a8a24ba030c0610c9e063a065d5a52bd22392030cdb112ee24441a28347031e25d421f815b130201844b68d3d12fa0ef409d80cb01322e7209dcdb112ee063c0ad898100c225b44ba8347068a34f44be83bd122210fc0148341003a0d0c05295b305e206b44bc876909ca25ec23f9331271e0d2c237897281970d041a1834521f243c4870846f12e60e1c87e406182b626046d88977031e01840658987122225d421f8a850b3611bc4b98975122200a41a0801d029e0264052959b12f1) (q (ReplayFast.packedGroup 6 0x5cea4a9c0091a211dee0048b0c8ee700246b4401d801200721e7c009079d1db60048a368d0b0024718467780123b122bfc0092e6515f6004972c8af70024a00457980125d12250c0091d55120e00495e0881f0024b1743df801254621edc00912a50f2e004944a86cf002433b40db8012036a0dac0090ef506c600481b4835f1db45bb41a38efe5a220acc1350e1206ba061c00913160df204ec2fd2ae1013660484ef180d002602681b107be068c7768f57242236ac72e80350af615fc2bc81591bda030c0048f3b07aa3e3c037809d2cee0792004c0c30af20d9c004857f0906296c7c9840f0bae1204250415983620f7c0d18eed1b56397401a81cf1da25a346728f3b1f263dac19e85d70cfe3e3c1ed857d0942081c0f081590fe60f2c3f8457d87be3b4479d8dab1eae15e42bf840f0192296a2bcc5791bda3b4479d83e11f1d15e61fd8f8e83473d5c9088dab1cba0d242ec83b106c2128410384811206030c0d18dec87bf06c49088dab1cba0f7c7c782131386240c6f683e71da23cea1efc5790afe26ec0ac8477043634142e6865d07bb1fd4a188db48363351c2bc857f08823d5a0d1c57b0afe0f7466d404d809a068c6e281b107061a1422e8d928363068c6e2857d1b061b840ac94f907be0f2c48b95d91192010c3fe89cf1b25068e0d881a3024a360c2eb86992332369c33f84a70ee61aa447187fd139e364c34289c8939f360c1b380091a0e35ec0f28dbe9393360c6c9804313911dce8cc8da7094e1dca342c3490d090f7e0ac83df29f10136026857d84861dcc2bc857d139b13d42758c3a8ee715e42be8765986213bc616458384260782026c6e1139a06c43b281a30ee6056437c83cb0b060f7c4e795930099273e01a95d8939b0eac0ac47ef8baa1fba4e5c5b90d7127266c994fb1b891a1634281588fff00d410387fe938f084c0344685873e1a124e1c40112052706ba788c8937f12944dec3a110e526e62528872936f00d4027820700d101361b380090af215eca34804d1aca373a3b6cadd17051a1677683ab1b2514d62eb8c7a8a1313e42778cde87bf08541078d8286cf14b43b6876507be1d2c1b343df87be0c3c1b3c3670af215ec23845078a6a153468d44718a66307a1efc3670af63e9c4db436793720d9c1f283eb0d0a14b43b687650af215fc1ef8f0108e20eb47c78f29293a1d1428396311ef50d9e34285790afe0d9c23883de86cf0d9c3428d9f1e6605642bc857d0afe0edc1b095490a12083c113884893773c5c1d68eec932701444c945078af215f42bd8507099a35842a48d5a87bf0f7c1fb83eb1e650f7e7a583df1ec526e62bd857f295a542c4dc8f010806376a4dcc3fd07fe37ea4dbc5790af626dc5788ae30a6e2bea4dbc5790af63d143d98d0293471dc4b2e49a189ea54ca4cec35b06b200542d6837c90d719642bf832310d5266e329897c93331b2caf249978a9255c24c9c4cd01aa13f4444943f10ea5aa2498c18d1a7914ce2998c190a7a3102486c931004e099c4864931932624c2379c6c509e21bca4c9c1d7044d22be0db8555115d26461c390f4931f3dd43f2498d91fe04924c5c05b14dd261e059802c930b06fc99a41458e861a240a295148fd70fcc4814637818200d431b94808003000400680f886db1fac1b649838f0218bcb09460f861e062a083c037020e59aa306c60f0b3e18322f8c03300d110ce2f88b08827f10cc1a2401d803a04fa4c0c01d177d25fe00e8d6c92fb0074b00497b803a297a463c01d118d01d600e807492f30074af64977803a5caa4bac01d2e8d25ce00e95de811b0074046496d803a38424b5c01d1cf525a600e909892cf007484a4961803a5732329c01d0ca5256e00e946092b30074a9c4957803a52624a9c01d2141046600e81188e1b00743864115803a045247fc01d283900b600e802c8b8700742e1402b8a7a00aa41bc469106e3292015c63f0c5e1e04383802b11fe1cba4a8c257048d253e01f894d8d0239fa33ad44d062106ae3b58674835306a40d54905897224123f2c53d0fc91ede19287b6831f07240c743f1886e0fc2453c3e91f391f2e0218eba88831104525469f8bea1a7a348c6910f95082e01d88a6828f15e4105406d828e01b2366c6cd16290d761d6835c929303147094945818a3b8a4a1c0c51b4124fe0628f5c927b03147ac493b818a394249cc0c51bc524be0628f60925703147984927818a3d42492c0c51ec924760628f549237007412780272a8d24562ba95d49067152474447b38aa22dba31dc4c12019111e62594c48827156ca8f4315806a1eca131c113092d009e18a893d04c6009c4928476862b24f448d8315088e249c224892512390c564868915126224f418a89492a8a597a18ac91b122a24f413b81d9124e249449d831505ea091218ac0a9037e075c0ec965f04b61dc431d876b034e06b492f896b2b121e4418a88332ae220bc29688670832105c1b083bb09c614a44e989df0d96042c209492784c6075c0ec94db137d246e013893d122a24e449289e52cbe246c3b182772b0625fa492c1d703b2536a48ac93d03ae0764a6d893d04c624544928447123a11244df492583ae473a48ac02713ca09d448d4447804e24f41318915088e246a48ac027127a098c22f844b1375111e22389148a1f1c2429e83bd2a9d098e05a865904c5) (ReplayFast.packedGroup 6 0x273c2638cde9d2f1e743cb86b6901b1e744064e95981e2f742698aaa84d3091c134824c9d1f18bc6ab4e5d8b7a0f4a534ceb50b7a29a26e2d60706211cb6b7d868b01cf039c0718dc505190cae18e832b06021cb2725d4371c9639726ebc7991bad196e1808ea88c3b196c2be46198c321872744c9f9165a117c595449b8a26126a668ccd118652e6e9a28903244d2e065c08457087a289a5c0ca31087e30a25bbcb812c422dda48bc9170b9a3c32134c2370621099e1338b2d13f209bc583426784d2099c13a8b9a84d328c41348a0c9d07581c148461f8c3e186c5ce4e7f9836289422f8c189c9750dc72584c527d139ee0cf84349ce35b9c1eb83d50e322e726b5cd6b2c49134626884348117022c1244e659ee2213c7544ac589564f4255ecabd15ea0be45624e638ca6098272fc1f712d139769b084c726b1395e73a85f9088d394674d87d69c9b173410a8278830706740c14d9582225b52008c393002103f610980fc992f130464b45078a96141a4c1c53d130525f6b2f897c961f15545874967921a259a4abc90d12ad26863c489a09af7010cb1b47158896562a34fc05b0d3d01b638a806c98f7144c2d783d9004a16c424f43df83ce0f7a008c5c9002103f601a80fc8c571e1c3154ba581d25d525b2c2fb282d2c3e17d95f695cf070c4fd4a1388762d924ffcae71b2a2bc21faca1313fd0a5e14b9355223e0fd49dd4a0b896e282a561cb0f18f62b0a587d35126ae131c8c24623921a188a505c4bd1af5280e5058b41140609ac58745218a42099c1388ba496732ce45b24e41989a2fe417e8ab49c7f29d47f9822123f538de1239607047d337e2578cdf269d38c6818821323dd0ebe3bf83ae9c5f2fc4af18b8c9c3f0e5495f4e19847a0bca709c305047d384607381b096732ce45b5446588ca2cbca474e07a05a100481b4d958aa215546ab45bf84a216fc8044ad9a16e0fbc90a48e591ca2f6a3e7c7cf17e51f965f78bff0fca2fda569cad309de2b624acd69b044d188e4ac862292ff1e544bf866f0c923652702ce051f820f9c7e64e0588020fa48374991aa562644a9f89ce95cf1604b158ae69c0316b4a144dfb95562fb417e8c0e966b1edc59a4ae78b4215142a38ae69be3084c91b470b8e1606d26f6c79b12fd378e327960e811302241ea46958d2a07f2172c2e50d09376e22e925285770aec1214dd78e2206d26e7c76b0e95372e81f931307524c121efc28107bd1f4e19e87d299cf52ac6734dc7a3f2410410d931697674b9c10d91f2967f2cfc7d34b6196c22a6c2a18a9c96c3151c5b041e9969e07a45d94dc5863e06c26e0c49113021d1a6dfc0351c6d36d62978afc9b63016c08983809b570f848804c5d8b5a559a0f4c1e918b9369e1eb91029b43489485a83ef2425367e929866e96a32d4c5a884e716ad262e91882231ff91ee64c5824305761ee26cdc2d1045936564c092529b275cf41004d8d83923d3a36bc6d72b6d362605a96f108f658926c1c4d70369188e31185c29af731ec8e34d75810210d26b6c3e527491bf63b887630df91c5e38b82f29ad325dc37c4d658e3a52e26b0c00907013576aa5820083571d7c0d54d4ba8ea55226a3c00906fd351601280b6923f15f435c85ad0dbd06be48f81ae9a371a540fc4d1187be15ea478c6c711e11d0639d874099c71734a2c498599c626149924d07967a4c045ab4ce782da242259cca9b09a62ce2672c3df03fd338e86f90eb072e3ef266fc4c5139d26464e784c92a551c2e38586d90b8522662a68aac832b065444c4985873e26423aac1bf130a1d5474b4cdbae263f1a65bc1ad033e04aa34bc8c70d2d327623a8e448e831d040da4c978992131c9a84c7b897e130425d935c987710cc1be4bbf977e46247f3838b232d2efe5df83a307123f6a5dfcfd9072e45fa36bc6db0dae170a5dcc793049e009c37a83cf1301187630e81b4973b1bd437b81b4970b063478f4b839ffa48c41d1920296fb0eac1c98fbe96ef52a45174a33844228ca4f2c05b13c91de604180b68ecf1d9c3bc866e96eb405493b83a324d916ae9358b750b56404a5bac3890716405a5b7d11d2da2439a5b3d42d2cb92d0e31c9102866f17dc19b47e18fc215924bcc7930e8d04560ff8979022a06c258ac1a7033e061a586cb4b09de2d0a584c17702d606c256ecc4b08ed2a1606a8d9494f7070c3e84a75842a084c8214a6f886a11da52fc57d0b8528ce2e58a3288b7116c5fc4a5b87be0802525c0df005928fe2ed8ce28e1b1c343a24a37856e090a50dc5df2cb5191e3238f9a8e5b05340d8472b8e5a1cac9e44a1984ce09c45c642e7848e0b9c1264a118bae3e124fbc5d30bae47324edc03b13b527aebb984fa93d3223c27d404d809a090a290ca11147609944fe448389060a3a0d4c5210351013690e804c93cf13b45fa47eb873a084c3f549e589b657ba4f1ca7b1e152786370973509ea15149ef4321864204440d849df8426085484849dd896e13f24ecc7972b7d275e26b85150a2e06d400484208347154c0d1469580b201540d840eb81d61a547b349d58746086c43949d38b9250822f9c5d52ad115be2f9856f1ce9274625081630361273e4e789d12372130c8c149d1895612b48c649cf9436471a043c0870361272612b96f493172c6412182b716390026004898a8867002421949bb8012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xafe15f89588f131e243784e99814626326a2d4c3094235140814a179762285c2758bbc953715fc54d4de9844208547fa4b598f3a35a2539d2ff14e63a62139cb591bd2295c1398a3a9d6b312c7b88d729d632fe413b8c489cff306c512827717dd384605080a31c21397e6058bed04ee288a70fc29d1e55111e2fc805d088d38460e18961131936d624881e70502028c05081c3131a03fc1ed44479cae111cb4f4d8597ba2fb417b8aaa967f2b743f447b3967e36d43d945198a32089a059c42f085a02cc6c24de984ea09c4643495798965d044ab96db04b5363e0f88226858f080416381fc997f089c163857a91cb277c8028221247d0e6ea7987751b1d0e661cd839911ca0e7c1d5904891cb0e649a083a120e91ede3db88e52ce1261e057898698cf21cc99e4c419cd2502465f42b185620b4a60bd201245d2c1e6f48b0696d705cc0924a7394e6129425e83e9273d01b6036828a87330e9c1cc83a5209d05ce0b981670361281e2278451140d2a6ea8e85151b062a6a303c5e70c0d1a4eb0694150d26589a550c24316622cb45918b21165259140154a9b8afe545a482d04125ea0e8c98b4553920a154c2a88b6a920b2a842a78a9a920324044824afd8a9e154429b8afc958b30bc2988c129203240456284c318cd2b164808ac526ad14be6208c170a5e30623d9cb3f0f6651225afc1c316bd363e08984e10e171d8438549059b1e24149ae84a527a936d6a2485370aa22bea580c533189914960a185248a732c0429c8afa93ff4d6441592368b4327fc2d0470b8ed21dc43854c418a8614dc6204d75a82a0a3c086812496bf062ca828df281d303a45af4d4ba00a48fc10791d481cf039c1474c67895a4d1a5d7ce7f18ce2eba683c3e908024eb2634c111003918ce0bc856c86a30d4431946d78b5a16dc2dc8df30dad316ea6f905108063ef2111c217044648da5e8cb1b152a0bdc58e4341868219c2466c8cd2a7a46dc2589188974351dc8da932d072e4d825b7c8c70a551dde3bb824286830d0423943f5809e179c1fa4b5788d6514a4f1cbf917fe2aa45f889e317192d5675993f6856f090c5f982b717a5030e00481b1018602bc0164225801206c4041802c828f08940a340878106021a5a9c243179e0adc5f6468581be1a121bcc37906f616dc75b4b5196de2d447e5839f1f792d461d083ab21d52cd65e88bdf182a305c2088c1e96672cdc5998b53027e2d52519c3a31465116e22d8a20960f107c0d84a13966a0d1a502c4012099273603d8d7491ef412c06090e68d2b316c510444d88a211345024351a91a0d42323c9cd0c8e0ffc20092e88c8f43541fe90d28a43589c85896c6887715b429342318876284a10ec24316462c1c59589f90f12191a0a3c21d03ce0a04b24961f29ce051c6c68cb729ce08c4b2490970ce210dcb0f8b57043a1484ab187950d2a352c84f93250575148673a93250a411a56ac392e120664b141d18d0705ea23dc7084231ac3e592410e81e70502539c0a38d8d196e539c34a9649212e587c3388b57043a08c4ab187951a96087c5cb4695ac3e592410e81e70502539c5a881478f42072c0a3869496a3363465b94e716a2592484b961f0ce22d5c10e8c692ac61e545d08d4b83ce0a042fb95eb14f6506424595b72b5a2e22634cb510a412d5e10e83b9076a11ac73a94190c9e32dcad98d4a843b592484b8d8d29361ee410e8cb7289e36342908b5128fd0fd6a868608843b5924a4d8d8d212e1ee4338846b07060874803867108de592484b81af0ce20ed465b944f2c92363409494e70ece53cc53d80e127ee0fd48659697048d2d465a892c9075640b25a8c39f074240d25a5c6770149273696592c708064322290c52113992c5e3278e5e957b2d5c5a84363957a31a427a836296172cac5988a9509a62c6a0fdc1fb1c3e40b24e6cb0b13f9087696292e3043247c42228873043a5aea16dcb4b04d62c5a10ec3e707fa4b4496f94ad2cf6144c16d4211842208747fd49b39aca15a215dc2bb163d08c63dc823100991d9612189cd0ec910ee21d89b31409234e46981e0888b4b1448191f086c711141b14c758dfe55cc0944b5993fa2cf413b8b588d2b0f7c34a47ab8f4211bc3d54b7b809212825b8c3ab208927964f2843496af2d5c5bd84e916e52d5e27684f316e10aee15d8bec8ecb1d9412144558afa1ae21cec9fd08aa2d5a1cdd6f3073a420c1cd904a873b0ea41ce935293170f9c9d04219ab0e262c10c8c7499673ff41cb920c93d3103423b46ad90761b9c4f446a78d5a168c35347ad8f5a03da63ac217210531ae3a18a3e8bef517ca0c84dd09be17dc92341fb87420e1c817411b846207e473a81fb02365cf2633c45708a628ba564c96d085914ee29d85451b690d8e5648c6b05f632ca13fd3f506c612ec13f471f8dee15f438f4a0b94162b0a55ecc75157a319c64f4e1196ba2cf417c8b36921738441bf43f9acc2303a1f8c90b07e20fe263acabd05fa0bdc63a43f987f24d6c1fd90e888cf10f42334eaf894e130489d4ead9d5a4f5c25491ca9d5b129c26091b695e3129c26091468f671ecc5784eaba45244f425a92349d47175c9f64e9b97de2ab417e8c1e8e3f1c7c5ce4e99a5f612f425392f0959311145644e11a9ba10ca66fc6592e05060e0d2818282f305e40b681b0939f038c70849919322) (ReplayFast.packedGroup 6 0x296452884ef14a93e6e006945895cb174c3ff45f3899217ca3e5c40123511ef61c1845c8e07084c3de448187065702102c5e70f961fd4a1887f32846176410283a315ca1c0c2404f938a2611b27c7c2130ba65afa15ec32705790f762e6821b1a0a0e5c1ee4f7b8b9a0f747c24f778b9a396610d8e5886a300dc1a8406b8f8a01aa7bac0cd020514ee2898f7086a30e8c33185c70a7616941a84f6f8a3208b27b5cf6b21224e9c8294f6b9ed60e841d193e29ed74d841d59356963b2a5417e8b1c9ecb1d843d182b09ec70ed420d83b89ec32f6cb118bf69317262c9ee4f5f930e56727a7c4910bb63d3a7adc68b1d5d2ca679d8c44964708745948b21077a2c8a7a3d52f2885189e313817702fa02840518f4691fb17442674491861e189c051874d02fa124405088fc865f1d841974f4f8c4e028c1af4f078d5e01d2469c5d311a51c362db85af2bb61c32685d18b1e0e461c1f5918093cb15d42b98d0a8fab58441aa443b835a2792189c3130fa90f6600b80a308760f62780d50f1c0a0e541d0932107de437a2cbc5970b321e8423a4dcfa8aa2b9a38ac3bd0e2908d630a8234899f00f426795d296ff2dfc88d4cb3a6864cbc1f5933e89cb0ff42724c678ec6373a5bfcb7f2d024d525bfc3ff07fa447a5aed45f09c23c04b4d4a6d881e29b24ddc1b5053e26ea59bc46d18090396a89951701ca049a29bce4518ce5c4429b93b69533502c1d08b7e93fb2d3c59b8a9913fa2c3c5ae4b7f870e417a5b6cf5b07260eac8314b3b99663d3c8004b1396762db4589966d16fd3d76702821b1abd3d6e9c5839521213d66184824c94b706d41518a5a9eaf445c9a683e927393d561f5933295df14f46a88aee9ea71dacad64f5191664eb27a7c395241d3d2e33190888dbf135c2fa868d0dbd3d1e248898c86cf05941b34f45986630dc3178c129e7f2584a974f3b8ec61dac3a34f3385c2273a6b4c5dd1ad12bc6070967294bf176c37b861f14bd24c68e88ead1262082410d8af1201d3cc6b298ba51e3d3cae219837e9da30e841cf9000811b047c0464e059c0a3b4278bc5d31e2d03b6b7080ec9e534d64331935a9e4b1a8459849798e2625e2786c91f036921362ed884c918f14ac3b588c6939716b44e5408d80960232777cd2b1d69226644c8eef1e19226660f8899183128de51b8bd69adb0ff46b64f239a561462044c51b0111341e68383ef266d28665a78a1926493c6e7fa83ab240d37c6394950e8ceb590433a46a38b921a8a620cc411be13c5e789923d0b9e48fa789c5cd0b92171c9204f0d9576152c62649e793ce2fb2659ccb307560e4c7fb4ea383c22afc75146a38dce1a8a2fec393075641642fe8fbe96c74f349f191bd11f648c250ccb6909e22d8a132ca1904c929be53782429bd337a4ac74f0787fa0f9c8d04ed1a0a2411c1f78fbc970b3a845c24d5d83e2218a564c3731591120e768848297232e4451249b393660c42580c5fd20f111c62388b00988f311c6ae4d338ae215d42bb8d329e031dc412f4195832a23d277ed52f2afd37c66f89088991b15342a58a6693eb27cc4f8854913e925de4c08977079d311eb4e835e8a670f7c10045318bf20ed2238c4710a6614c46234539991a2fe2283c5070a713bce1098221018242e247ec1c31319216e42d88fc9ddf15242aa8ab4918f06d42fd88c699f72fbcab88c189433286467d426593f228841328a0c97232fbc1358b909cc703fc1ed4e31973e09ac5ff4ded842a08847e8477984aa1de26ebc17d16a935be7eb917b043644ca108c2111c6131be3e1800d00d1291617d8c6e9327530cadb96d88a6f150c29b854f1add15062548992841b083452245078a0e1502290c6390a4137064868e6285cb1d7c1724d87863a375a6b0c5bb1bd9339e29689089497076c525411583ae045248fc761123d0db619d836c82d305a467349d1808a2742083c393020d0b963b582e494671e4c6e0453b806e28ca29ccd870a7614e2618d6631589136e26d81b0958b53b41da95651ac114be2978ac518613abe6f9941502221dca734c1832ab9372e329825e87b7079c14083da9a87307c5f782f917bd32360df8a208b43154c2d046e98dd2350c6464d4b8d4228226a1c6eb0dda4f1a4f7c1bf13dd2e1e1da83b908d20e024e7c9cf05152a468529121096a444a498ceaf1a9515062a0893094e3029403e807b07950e961d28dca874f3abc91684a922890e961d283a7208529be60c84ef182910c6537847a885f09843f4442d858a10c428c842c816710c473a80b2885b10b421780552db110fe5388457087e350a538ca91087a29c2229ce6908a52a4e0e59564935f26bc5498b86827f2f6c5fb8bcd027e2fd2776c3ad1d413b968dd93df096a4f2a771d2c3210d3b860f9896894df0eb45374edba49213349254ed59ece16e47d64b8f9446302c1378b8e9da30c7c1454ebb84723aea633cc6724411a9634086a503bd3b1676283ab07424cda5eac6c717a93b1e2bb96329d8b41548368389208d255e62589569a575bc405880b506f52ec63db96f692af255cba085ad298129e623d839888cf119c53c843f1a5524c6690853f1add02de498828c8107020c02b80b697532ea47544bad975a2ec427a8bbc8f5b1eb40344ebb9236096a620c221042a3ffa229cc41280a115c2298a549d6f289460d826f1721)) (q (ReplayFast.packedGroup 6 0xef424341d581fa0f9c0ea92068b53157c5c441d581fa0f84911900101fa0fbc85c80470ef203f48a083ef2172075490783c1875a57020eac3ef21725a3448f923f0b8a0d842d4922b03aa1a045c291e683ab48c491f84c102520acc1ca805106c200cc309833d0d521b945c291e703aa034ca4494330fae538ca1f87f10f4e23842f785e907821aac1b5872312291aa69188b850982479c35480d32d5916a69188395247e13042d4491f87de4fe485c45a981aa00cc2668e5101f1119e2538bba81fb119c8808d0720da03f4b669577070617147d5921881fb119c8808d0720da468c90c85d3274616a422e93af09821ec400680fc8b5316a490c446788ce4cdc1fe93a9266e375c8d193a3097e247c1d0906c923f48644159336922323ec7598c531b46145445d819f0b2611ec239864d1b0610d247dc5910e7a15b23a6c0011b7d119e233874d272922de6df800d14351eb610996be8e9b011cae0835f24320e0c1d685ad0b8a16c42ed93a320da4da49d7805111f64ea425c874d0ffe49543d68eb3290622da3d6c035029e084c3d6474da75e4ea439393a30972468c7e8817b0e9a30da47dc8fb0ef2468a47dd3a3098221f43ff925526d2014402c8eb3116f23ecb5f939b0406544c75081fe90fb053c07b87db0ff2532a233ca15086e1a941fb93a90f46119c8d147a3808e1de60be8fd088cf10dc3528467274519b643e866c8eeb1ff47be446787c2486401f83e1142a5a349d784c10b9e011ca3d87fb29c61b5c9cd95c128ca119c3b7c14f01ed119e48684371d66544c7af867108cd1b5e3fd803f116d1a9635283fb1b551a967ea910c8cb71dc432d45c186462742272c3f309c916ae2e085aa8a830e542a04483864a02aa199c797066510ee3b8848287a31dc421d40af815e0f420a4c1491c31015602a877885cb1dbc17241d783fe16e40eb85ad1b9607e20e0c1c113dd1a5e65f822c86570c2419542bf857e08b2112c1d9044911562ed84548cb71dd448f45bf8bae1a922ddc5bb0dad16ae2dc86968447088c5d94429a15a240c86443338e2258fa18ec9a32d3102ae0558a22843b1e541a041af86663244ade85951bc61934b0f87a32ac637440e4891129da3a4c18e96ab035e10a41dd821c885306bc59185290a2210a42b6431d863a57042ca831d0c921e8cab18929002e0d6a18ec5950c9619340e48911024a36c41998c912b7a378c6e89555063a2b1474985951bc619c43d19563064a19744fc8b1f264a543c5df8a190cb616ac5ef898519ba2cec6158ec5007e09e41f385be8cb7090432d8b5101823812488d5551b1a072408f85950f46558c18e83012e0a38b412343338f460cccaaa83010b2a044c3d1956303925c1464895bd1bc61934aaa831d2aca29c412348bb822619dc48846ef91761bba74ace9518113fae31c824694e309040228a709c5b01140bd8b4a9c2705fc2b64b1d809255aa531cfcb042642e22facb1d1661138665b843486fb138426f85f506f9295e1268e13048d1fae31d8ee4816f3fac8a28a572382473405b918d1c5a1fac10991b11386240c43990ab07ce11b450591a7081f5a4c28985bd0272127c743840e94af470405b918d07423faa05bc0b71fd5190e1d48ff6816f472c8e68663016e03248d88643075a466c1ee91448c87298cae090aa816f472c8e68663200a190c05b8a56a00b472c8e685c704420e0c9f7914494c7472c8e683c32336298c1fd83ef200a46c2531c6630182298c321c65d1fd6473432190ab006203048e586710b8e0f0c8cd8f93231a0d748d383ef08c93e4e200835093ef01441ca87028c874514321918d13ee469c7f5865d1f2527de321918d008e3fac10989f7006a07843fb948b239a1974a4783e12362472c1ee919b075a0d6a7c9d1cb0ce20f741ae919a8c873fac32183a12381190e8e68feb0fd646c432e89f7042600d40f087f72916190c8d38cdd0692240c43983fd238e19bc3ca87a11f26158a803c0430b9a08540f195d72e1940161ae91a69fff086cb524ff78b9a19841fd9445104502de1d591c080db063405b8d3d00d93fce9ba9079072e4f327edd65511b210d43b493fc9fab0fbc9ca4e3187de467a09dc7a102750a067188a3480b3079c140948300aa016458446978daa1a5a6c9d69b1b253f46759810294e3536c6a247678646011453843238ece0c8c18e8bc29d333accb394e11ad7a08fa066c0ef019a0494ab281112a26033494296fb269d2e165c2849c9aeb070cb1e4d37921a38425b1cead16c5096612c8246999b0b3c5d14a5f83861dce48680a11d311a3e0e1890d2a4e3a6473445fb838653b40c3453782520b3c4998ba2863f0c7c220d55d021e070c4868e111a6d0c7e7e8811f063e040448681c301fe05047ea8225092e0b4416487731236346c4c383030d1e3334177884f0ed21dacb0a85fb14be09341da817d2e9a11042398e93157a14da347c2c9059e0b440e18d7528261a3c37c879b0fd13f567e882c91fa93f467e894111fab0c0c3494fd18386040411e8fbd921a25ca349c1410d260baa7d9cd2b2c491bee44186fa9f4f42b41098fba89b7136c0da4fa58076082448b4fa189325474ab24f9dab3204cc35b973527bd2f7e4fc809908522a52241c761053e120a176d59705d92ab65f78aad05ee2f7a52ad57b2cb11c2e38584dc94a3) (q (ReplayFast.packedGroup 6 0x4007910d07ee448c02e911500c731ec1af8017003229a202ec05d214e4474254803f00c6298c55f406381aa177a02ec00f221a0fdc89180012ae644ac024957718f6445402e806302fe431c06b867f1f96447401a84a7019e12342828565134a15aa067c5d310fe03363fe947a80c7174c86e8729223a3f2c2338e33299501762da85b1221a0fdc8918001005f037c3ec8df302fe14844c38eae801f4474000835d21ea3f2c1ca80511f1d000607e83e707de001c87586a503aa174c3098001214e5b341c183ad1f9643d40288fcb0ba6003a000d11d000244ac22e8383075a3f2c87a8051001f298cb5f40019efa130436b87f30ff64454a2094e30f863f2ca198001001e034c8638b890a0a0f34206802f042617c2017c383072a267487a4007819a00bc0ea80fd07ce01740229189000e4d8403192f726a6174ca3d87f72916184cba487290ff222fc3fd94e3098203dc06780fb24fa1a9c0a9867d0cf61b948278ef91dea174c6f4865f0e9a02f445e4063819a00bc0ea85d301fa0f9c02e8045231251ec3fd94e3000e4d848278ef91dea0fac17a82411bd249bc459825326a61304a1980f7019e03443a681b714a9001e07e83e703aa018c02e83e12682033400c802f008a462482780170ba6073c309833d28f61fcc3fd943b1022538c0c7928701a60664079814f000e49bc03c8233100e0c543d3824f25ee494402887432d5e4ca418882c32d35001e2e9947b0ff6538c94387f72916090400392f7250e0b646f480d30d323be477a88fb2aa603cc5e882fb05ee08b416282d10c622f3415982430cbe199436386ee800f37a40038b1b1026089c9a589c918a6368c47d8515036a135c1da891083334a1c16a828729d61a0c937934b18a60904427418f819a00bc0ea85d301fa0f9c02e801928f61fe440e87f32876413c345952d2df60b5414a94eb24de0b8497b818f2592085c15e418f80ba03f41f380cd005e07542e9801928f61fcca1d82d529d649bc14a9423209e3d9c9288207009e07ac1278227031e0992066c0fd07ce017403180cd03323a648c44199819a07542e980fd07ce0174827803528f61fdca4587f303324d841f0934100c608d49a985d3209e00d4a3d87f729161feca7187f3288250fca1d850b01aa084211ad441287e50ec07e83e700ba413c0cc936107c24d0403181d50ba64d4c2548211a69623ec0038613014a3acc037807d00fe368c629829b24de132c28a859304662d2c127811d09b234449949251072a200a066c1d50ba603f41f3805d209e00d4a3d819900c605f40bb918926c2413c3fd94e30ede053c1099353095251649a586890199066607e83e700ba07540cc9189209e084443e80fd07ce01740cc81d500c60f849a09189209e3df43f9943b014a01bc03f926f046a0b543fb948b0ff6538ca2080070ba60a6c2c98b4b26a61b5ca19934b01a64a1c24e968709b23a8214dc6130ada159439085050c620f3432e89e8842313049a941999bae018a02ec0fd07c206649dc80fd07c2018cb468199278e07542e995c127f20e0c2d68dd7235a00fc2609075076e1ffc92c805d050a080c10887011f5a0a545a64285807e2844b348c6f0ff50666b4681d50ba6066484895c107060eb49c5805113be5afa0ccc19905ba07542e980fd0c260f0417f8f7d0fee522c14286ab0c610a1626085d305360a144a786a8850b1c8c39284c11efa1feca7180cf0fe6204401f86eb0dc61a6c14287d2853712042608f7d0ff6538c00087ac850b417c6db8db30d5217a42f7875d05360a12355c1d503320b741e082ff09823df43fd94e30ff222fc3e185d30c5e199432f86ab0a6a19f433d80cf007e000407c80d10d52084c2f88dbf072a02f40638f211e3a22f2354d07b170a40a2266c15101490bfe0ea86d71ef90b761e080630f463f9c0ea806303321e8c8cb804701fa01441ca82dd006a174c309802504261c0c0f080a50ff21fdc0a78181104a522c8bd97490e5209dc17f42dd80c651940ea81990ba61e8c16e818122f6532c39487f9117e119c8db83c52a250b7603193f90b5a51940cc81d50ba61e8c8cb8395008e5a3407e861305ba132c7508213006a078405287f300de007c03f943b287e455c1198803049e08048a542dd872a01440ea85d301fa544c8db8ead0cfe133435487f329910666031804703321de48de419983aa5a349f18f7d0ff61f0cae08383075a420c9be803f1cde38f2031c0fd07d64f6c07e83eb211203f41f583e726b2018cab993e903aa0f849df83ef2246174c24087ff24c20f049c180512d7e080c11193d3094e0662111c04701c20d7c2d685b12a2e3a841ed948303fd066607e83eb07ce4d64031957327d219fc0ea803500a20e5426686a90f76271a031c0fd07ce0fac9ac83ef2246011c8e1835f0bb64fa426080fd07d6075401f80630ba61f5c95b90890332003402780512cd249849c182032962088a0ccc0fd07d607541f791232112018c1f39359008e084c2e9803f0c2607846df87fb29c603dc0a780a500fe49e4469826f1165018e0ea803f01fa0fbc1f591230e521c8c7be87fb29c6033c07c800f001a034406990891efa1fec3e187f328764c5c01f8f951f32090493c88b3046a094c16e82131042018c063819883ab03f41f581d5246d1f5e069868129751aa6a1f887506d6) (ReplayFast.packedGroup 6 0x19ca176c1c32b3215741bd9617020205f4b66837d11660a5c485941108fe543c176813f97de05fc0be855d0a5a1b4c7b88693027d11fe63f8c811916320c63e8c8708fe18bc9e742978256043c4868973196e0a5c2c883791a2e1db214bc399052e31f21bec55d118e0df40b948c781fe04040e1811f0f4e246cb66817d06f6585c2ae88c71c8a2fb2463c1390da62e421bdd617118d05ce0e1890d023e03fc080816702e6261c004837a921744e4a9786e2920f070c1be8906918f157448588c70226138c78f83c50daa5472463c8c717d9244621280870495242e2ae95990386242c64c879d063e1db408780570f4d242e2ae837d822624340e1955d0f4e03fc080816700ae261c061837d0b725472483c11309be138c36a8fa091c3022c21a48c797ea13a45f946fb828e1becb9482009177329461848b38386529243ed3f90769213e1598bb4904b044c0e5841b083e3cc40d848239e96422a410c90900c12076200806090271e04aaf480d953a2dcc5a0809d16f107ae40681eb1fda02da242c485239120460f18ea2901b07ac77280b7095a46ca403cb4713f10c8e19188ba90070c8c48840fd864603f2207c323081d136e19184da8e170c8c38547f1864626ea3f5c3231e551f5e1918a6c8fa70c8c52d47d18646231a1b3c32306cd1eee1918f0c8f630c8c5bd47ad86463cca3d3c32316d51e8e19189ce8f130c8c54d4633864618ca0b9c32302e51dee1918d448ef30c8c583469786461a5a342c3230d091dbe1918b08844b0c8c11240c38646030a22ac32308a91db6191890a82f30c8c0bc461f8646187a30cc3230c311876191861c8ebb0c8c738474186461d023a7c3231a8d1d361918c3a8e4b0c8c672472386462e7238fc3231a351c061918a7a8ddf0c8c4eb411586460452004c323001110ce19184328dd70c8c4a946e586461dea371c3230ed919de19186768aff0c8c2bf457d864615f22bdc3230af5128619184a08d7f0c8c3e84119864604621e5c323079506d619181b483630c8c0d846ab87564dc234dc54d03763c2ca53815e8bbf13142ef40878646021c11f46919df604a233ec2c9101919460f79033025255dc96283a325c118465d08df1136907ceb8c8a2e80c31a440308bee831f005c012818e80c31944355864f188a1844328867d0d5601844868665289e02c479f40618ca21aacab186bf05661aac3d0806118321d3c98040618ca2243433e869b00c207cc35e89610d561e841e28a6e8d7f1944355867d0d22350cb0f82f08ccb005c33246ab8d2239fa303c5cd0c0d1aa618186a5846e091233ec6911cfe184433e86910f2a3a6c3d082b30ce210dc44c8cfa8d37184416880608d23018416586108ccb009475d4611845a01820c7cee112f901865908061183609d45124061835e19f459086650c221b845f78271195e29843ca875f0ca209c4533806113e20bc40c7841514b902762a6809c8cfb558c328467bab0e1112332d5c70ca1197e3d0866e831f063c63246118ca218445b48a6504ea09c469197311929184630897290ca118466e886108ca32e440d78eb686f3106c1bc4643abea3f9a31dd6eb17190bae17587b684cf09940d782668c6306bc16940db864605bc7548ba904aa036c1ed44e589ca4e5c1f293c08bdf0c8c38f86b68a432d7c3ec43f387e60e541c3903887e724d49754153a2f635bc7eb913322fa14848b98153213a0ea632195d71f15054e29091731ade45f43308fd7075244cc01a83f322da5a3405b81e30fea50c40a9860c8a4345f43318d6f226645f429091710c2617bc84e83ef104517be6b78fd722660fcc8b6968d22ee02dc1d586e713821832290cfd722660fcc8b6835d0a410fce7eb83f3226517a648387f287e7084c1f991768bbf130c05b43f386460e848be8651137e270c1fe83e707e645d484e917922e2103c8b945358716416a290c3dd22dd0bb66478c9f0c5e326a065c53f01950bae11b82eb034e0bb228fc007247914161918047169508169a8925d210248bc10293da898f193c97644afadae11ea246c035040e0eac48b4465844e0ac21fbc6c70f110c560a387e885ff522c35f42dd8e6e1cf41ef42d992c6165216ac68b15bd0b0e1d585f0857b17dc72b42a19b0e2ab204fc3ef013d0a6e10789d2850f106ca51409f8c2601cca638b2f013d094e33180c108c908d62d585c284231a4423641eb8fd618ec26384af27a107565618c97141613149ef4199a7324f241f79110827b04f428f893725a5063e1388a3882a71b9c8bb40fd8542346a07dcf5d000103ce2f283930c1503463cf8d4b135d02e6345818880bb003c02e80d108ba417c1c180b9241d0346000800f07f601741ae845d20ea488c1c180b98ba63eaa02ec00f07f6100c00080fb01a2017402480f306ba4efcabb8c7b24464ed49dc867f094e07943f987f910ea22fc93e80b9261103ce000840307f603ec068805d00924e0cabb937d18f6483c9bb84a703ca19fc20193830fe61fe443a88bf24fa4bf405cc17f0fb202e4704945d0a6903461fd800101e6034420180010982054c1ae938326ee144c07e920e82a70fec2018001277e4ed4289922301fb2e243d880d3017103ee9e3835d271503ce9dc835d26f9034625a80d50f620fec00080d106ba483a068c4b501aa1ec4911405da35a0d748cb400fa172)))) (q (q (ReplayFast.packedGroup 6 0xc0c01580872e42157443481430ec21d7c3ce84692b4e149ca6780e5010a0f5c2db816d01fe04047de895b056105b607281ad0c09039604381430aba5c843af85272b4e022c43484690f3a00ac0508309038606c41908701021e0b4c07285b90b7a16c4a518e792aee2e1a043c0a10386021c089816d03620594a76416d82f2021c48685b102da16f41cd416d8386069c04381130daa138c050849502da04040bd8225048d05e604383c5010e02840e1817f2a3a06cc2cc416d878a021e050808702fe54bc04380a102fe04a4043959901165aac050817f047a070c0bc810f02da0c84015830905a61e7437c9253066e10ba043c08b2e8611a4ba6806100565aacacc808715420bb42a7825e85db314415bc2751469097e12195990d6e5cd47ce93eb09d618bc61e4087811600ac05083092d561e7a015c0a106065664a0780872aba0f14499810f1a6e2b9c2ae802b05da304a015c08b281e00ac043955d078a043c69b8ae70aba2564087952f19be098412f81732a923dc41d68f468057070c043808b29da55740878d37078a2b9c2ae890b2b325aac050823d021a24cc1848383056e3ad4057814100960dec7899493048600ac7558a911f562c021bdcb6329250ade045808729da55740878d3715ce1574acc96ab014224cc1e2940f0606070c15b8591044e15eca6e8532856f0c0c18480af1d52285c136408781420c0c0e180ff020205ec15b835f0b5e08b41b3811f1236021c12342ed848630542758b34856f02840e1817f02f6040407f8303045a0d9c48d82471d52208214bc6d30a3a0fbc20084a72661028604596ab049a028c347817d1cc6070c05080ff121a23fc2e0891b039a09ce11387e8847b14dc35b4141921a246c11c814083d3564430241738a622e1a015cead09d61b9c6118c3d182a30e40158c3e815f3e1c123408b8386022c05781732d9a0f14a768dcf0b5a1d3a0b9c1c30116165cba180af083620840b3c1c3121a34dc05080a30012058c4c640af811602bcaae8ae7021e34da095c13f264902be04596530386165c2cc87630ebe5d340e69599121a03fc08096cd0d6e261c21a80af1d0224047b88167025617041b3824a82cf5b34080974d121a044408f88ff056e27343238c12815f040448680ff130e10d40e19139027a02bc0a0c8ff0361022e2ae890701160504220413f953204fa0a0c1c301162434080817f028250444b9823d0d2505060be81c30aba242c17681e9011605041bd811f02e61e9c1c681391e02018209fc13f072a0e4c827413f96e24ca2045c1e905da070c2ae813f064a5664139817d02fe5b34045811f02e61e9c1c683f302723c046a1408b811609ccb66817f02fa04040f482ed027e0c942ae95990386243465b812b282225cc08783990b221db40fd82970df6059c23a4297856e13dc12141678dfa2382045c2732d9a059c0bf817d020207a4176813f064a56640e1890d11061d3c1f98d43052e25cc0458f00852f56640bf817d020203fc0e1811f0f4e246c488427383d20bb40e1855d121604fcacc955d29da0dec1cc827308ea0a5c35b8129064a24cc4418425285217bc3278e9313f2280c13584e916210a5eaae810f1a6e070c2ae890b05da07a4a76837b052e11b4aae839904e611d42c8952f130a0df4088890b121a1e8c4b5866e86fb16bc1e9950f1d8a0fbc609437bab820d6c1ac845d06ae16b43a785fd26ee0e5483d427384e6374c0f481c30aba242cacc82970d6e11b47a2950e864f5584aae42739ba65574087813f064a1574acc879d12661db475a87e883d304fc192832706f60b440f48dd304e507a6193837b2b3207a4aae82d10f3a35d46cf888328523a4c58f41e9ab320c9c18f813f064a0dec1fc82d1180e52f433e8c0505da070c2ae890b01fe04040be817f02ce5b3408f81730f4e246c09c871f1db607a44888a7286f7301c1939599063e1e7460282ed03861574485813f064a053c4868129025604040be817f2d9a043c1fc88ff0eda01bc1bd84a510c90dee98892f106f64362193cc0505da090c2758c0685db070c2ae890b0a5a5664176832702525574088837d063e0b446028b33082211b41ac8e0123a1104644194291d250df619382ed0386157448595992e721adc9e88357166d0c9e176813f038603fc080817d02fe5b34193811f0f4e246c2414327827e0c94acc81c3029e2434a08897300de0c9c18f83f925e6436c98a837b880223f2193d7390d6e2d4c97242edab32070c48682ed02fa059cb6683270e9e16b42db888307322d647b583790da61892193c2ed2d9a05fc09f89b506f60c9c328437bad9a39140be855d0386047c3d38139068b1b4c03042ed8386157448594ed068a4c9414bd55d021e0e642c8855d2b3211043b6413f8aba56640e1837b2c2e04fc09483c52aba53b4159890b02220a5c176834586b20d5c2d6874f1fe50bb6acc855d06f6585c09f83c502520accaae8111052e043c0e1890b07321644176831f0eda4c92176d4ed05da11b45f942ed98ba1d3c992429798fe32046458c8318ae0d1420886cb1102318c473831f2d8a322209fc37b2c2e1574acc81c3020205f4b66837d116650444858297027e31dc72286b708fd04fe0e195990aba0decb0b96cd06fa22cc095810f121650442c882ed0df61adc23f8651027e0ada23fcc7f16a6) (ReplayFast.packedGroup 6 0x1ae03582ed125e033c49e893b123a12e410540cf80d60bb4497891d0b9e033c4a2803d080212f41aa883b111e12f42ba857109fa0e844a140cf819e249c031892b127615dc6f288550ffa1f341f780cf124e00ec7be969109362522067c0cf128a2474253977f10ee222c2ba857106ae0e0c27e40cf807a191a035c429103a17bc06784c3079210a403582ed0cfa5b342088e031c42082e33d88a50ffa082a208c2ed08520f2426180cf00d617bc33e96cd082211f434685fd1efa1fcca1f8f8306ba3c642bb85751b5e01441ca836a8d1b0f2421482ed0ae21c9c201867b114a228c3fe88d11efa39ac71d8f711a120ccc68144119c9e3cf4707867b08223df233ec47d0aea15c429696cd00c617f47078f7d1e8636743fd88910cfa19ce37383ab09f517be06784c3079201ac17685ef1e6a5dfc43f87fd2d9a383c7be8e4e8bdf033c26183c9085201ac176835d0ce615d41ab8f730bde3692339c84b108e1ff443d88a32efe19ec2fe8f7d2d9a385a312cd0d15f2026453f45e98aee15d467f882519e1160e2bb85711a51033e1768e4308520f242618edd00c2033c77384031de2023c29d8246819f00ec067977e898710a41f780608937053c58e43c980d60bb426183c92f1233acb668ef0879310a403582ed0b0619cc2f496cd01c20f2476e8e250c4a126c34695ea879315dc7218de5079221522f4c6730cfa13042bb8e0b00c6380c73e8e0f2d4617a4682467d8aee3bacb6680631cb6387479c85e91ef919ce25e84c91c3a0384200803d0692173c2bb86730b2219f47298f390a265c9c372467d8aee1c843948ecd02fe15ac72d8ce903ca17a479c46738b9e15dc2b985711a2a33a479c8de510aa1f3472996910e4231522c1c583088200f425e8f690c8f100447c4583ad9a0d5c2c184c11ed118d62ba85711a19182e1f784011db917beb358f0e8b070d5c70b44c385da01ac25c84c328d65b3477544299f1a10a46de44838aea15c41c986e713d65a52214c06b08523bfc2c184831e4e17062bb85750ae20e54bae458385da1304b668e2a890710a477f835d1e9236f42148eff00d6120c1d58fa8890701cc17685770ae615d42b883590b8a3ea473686e7043613ec444888f288223141e685a50c1510a603582ed0baa00f47c684bd09063d242c184291e4d160e17684bd0aea15c41c394710ea110a62bb841b1b7a0e84661406b80d6160c77f803d08523c9c7c6838305da12f43a88835287e17022c1c2ed075a3c9c7d48f8d1b7a1b9c31a8e6c80d70e0c17685770aea15c403583ad0bde19cc2a785830dce13ec444888d287e510445096951bca19ec32345838aee15d47908db700a20dac4258847108a1ff445188511bca160c33dc4032eb1153e2bb85750cf6211c33e854f1e4119f62ba85710dce5a5427d975b1e1d19ee2ba857110f6223cbbf84fb0dce3dca339c4a70ce63c3c6d28f730dce18d472a45ef9e2a17bc7c446738aee12e433e86730cf63794428888c8cfb15dc6cb8db71b5e5a5403188451bfa367233dc4b90b9e15dc2ba85710ce6394c35085008ce715dc2ba85830fe650fcbb186479e12018c78c45838b063e646828e608b07018c7a18d051c9d15ee2ba857109f901ae17685cf070615dc2b985750ae201ac77c803d0b0610a4200837b114e3c8441a88391e8650fca4583690b4a283c7cc870f0a2616642348d1480d70e0c176806b007a10a41bd857b1a1e20d2035cd9105da0e0c11085750ae23bac373850100d6224a31bc3ad1df1189620d8ce91cba38922fece4f1cc2018c72a45ef878636a22ecc42f06f517061be8dbc8b3315dc67844298b060e0c17685d5114e00f42bb85730b821d44214883b1f523d0c45184012eb2106c2cc8f988b830bb42bb8573097a5e247c68f390a26100420d8cf488530bb42ea88a7007a15dc2b98751085220ec7c68f3911461004bac841b1f0616662898cf48b070e0c176803d10da3dcc7b4857b897a10a22a7c36b00a236da29ace910c2e3b72293ceeb09330e546c844959ab20daa214c5750ae210a2241c3e92e5e51cc7c0447f87563baa220d7611dcd10bea4a969488530e7c356875088231ff445242ed85da3ed21f9d76901aa38a21e9c3e700c10bb61768e7286f7174478142ed85da37fc1bd8f051b860f4c4e1821b1f5d0f4e6e1837b1e0a0e847c8437d8aee15d4028838b06d50bb6492837b1e0a0df43f99441071a3d346e185d304260bb4796841b00c252b41fe8fa30a263e444df8f7e871b0f9cbba437d9b8600d42e9858286f7370c01a85d306f637fc7d7821b118624947d78577287e3d041e08f2c86f7370c2bb857506f63cb4028837d0fe650fc1b583951f210df6a408dc286f7370c492835d0c6e3d32176c0430aee15d41098051071607843a4836a84bf1264a89855d1d6508f66b68f5526a908964c59350836725942b6416da9e657ac0e5879d2e9a1bbca5e40e581ca432c32396bb02da43248568fbb137a26fc25e84bf219e435c71c909a82db381c0bc80c102da17644e18535259d05e68f5840123ed039633d842901ca03040bc91eb23da47dc02887ca82f3240c0b6d2cb257e174c4fb40e5a05a240c7f840a18286070c08986bf0ef2108c7ed409fa0ce41fc83e8fe11f8a027c81e408b8516555c146408797e62f8417c8c368057070c04580a10612)) (q (ReplayFast.packedGroup 6 0x249c0318a3f125624bc753959907de3452208c52d15cd0336035842f019e108c03584830822125425680cd1c8512b62bb85730ae2331c664855d196a2b3c04c8a4c819b01ac211848308363b7477f803b0ba6182cbba80cd10a91256067806b092a108a208c0cf0822108a24ac4831de212540674411819e104403584831b2218dc24dcd051c85125677f849388060182208c06b09061fcca2084111dba106c247c5770ae615c46138c25144e304404c8aaf0aba3bfc2018ef089070eb4426442380d6108c23ed5731dad10beab9894488470f24217884b0ffa108c77f442f86663642211c3c91b220f24a408e42882315dc6f28efe879355cc035436dad2a0ccc6db40cf80d6033c6e4836d2ae637621a6c59f069a22221b6cdeb06da37bc25b85750ae20f244ee888f107635ec6e643c9879237aa1b6cdeb079237ac2b985751bea172c1b68889111e510443a883b0822379c2528353000a1222208c0cf1b9201ac3448e251bc20e346fc436d9bea0db46ee806b019e37246f589390aee15d42b884fd0a02129437086ed1bce375414186892cca13640908e250a2e1adc6f08df90362156c1f3842319ed0db66bc8deb070e00dc1be884b0f8a38f46e6821b1be9035e34180d7091d0d7e1cf85cb06a50bb61cf85cb2f0e5da214dc5cb073e088ea388352819f24e403580cf1bb211741c183ad1af24fc46fa8dcd1bba082e10d9695133e391a067c0cf097e37aa067c0cf1af103ce217858681ab02fc2c881b4819f033c6ec85750ae237ac1d084fd111e20ec76085d11bf1033e49c806b08ba0eb46bc8ddd0b8237aa035c2ed00d6082c0678dc91b9a37d46bc8d050ff622446f584c106bd033e035820b1b9a35e4035820b1bea086c035820b01aa033c6fa82ed1bf2173cb668deb07060eb43738ddd01e650f4199420b81aa033c17680470416088c1ad8383075a5a8c73e829b0dce13047018e0d006a086c9604223819e035402382ed06b60eb414d82231b6e120c6cb42238b823c8472482232e46341214dc5771f1236a472d8a891e29088e2ba85710dce13fa105c2ed04160a6c1118fa91f12399c253977f10fe1ff4a65422384160a6c176867f0aee15cc2ba85c9044610447c68e5b1e2a073c02885e5072e159c1b684ad0c26124c7c1441188fa129c1d5854e8447035411180ce86bf15d42b8867285370bb406a80cf1b6e36a425384830446365a105c0cf01aa082ca1f96cd07060eb414d97771b6d0a6e06a80cf041650fcb6683ad07060bb41998f2705363c82199c5770aea5d8a14dc5750ae25a5478a8e490dce3474a654223875a5b32105c2ed0aea15c4444820b1ed236947b986e707561402105c8c111121fcc06780d5008e0bb4b66835f07060eb42e2820b0666088ca658fa91e4e1b9c10d80f28447033c06a804706be1714b6683ad07060bb47338e490dce0a6c0798e350406088a199c5750ae2206c6db420b8fe636a4bb78f8881ab0bb406a820b1d9e082c06a978905d9082e06a8333093600dc105882b07420bb42588f8284170bb4730820b1cd90cce06a806b05da15cc2b88dd91dfe3bc439384b91dba0ccc3f9889f0ab2053c49084111c150cce0358dd905da3bfc06a8ef109723b7439385730ae212542ac814f1242382c19988e30eea390a24ac2ed1dfe126c45287fd09290cce176943f019e3bfc06a8ef109723b74393849b0aee15cc2b88e0b09863b5c20d8d291a4e0ccc69744c38aee15d402883710b4e4af224dc49b1b2112e61f58e2289370354176978901aa126c6d744b184163e3224dcdbd05da082c0218d80892b532c721420b8baa0ff43ea975881ab082c72182ed04163bac06a8e0b098215d42b88f7d0ff622446c884fd07563be2220cedd0c260f3212fc08100fe14d206ac0d515e2097a06ac2ed04163bfc77384410cfe5dfc43a88db01aa3b2493e8e4281ab097c10580d51c160bb42208ee72efe21e442882411d22185cb3d8edc81ab0bb410584411dce5dfc43f87df1dd60354a198d9088233df472143559afa38ac707837d07ce000a105c25f019e0bb41058da9006e0d5470e8411092a21b42f98f69106a144ca1f94ad06fa106c78a449587463e221aacda9006e3e341768af11ed212c41aa8493acf63ce21e9c037008235f2105c2ed041636f41e982ed0baa12f4214820b1b2e097c06785770ae23674b3d841b050e16dc6d886051a51082e25e820a885315dc2ba8571070e13f4444888f287e20ec24a441185da3e3470e8f39008213241aa425f80d6097c6ec420b8aea15c410543c9874235e21aac38d28e6554212fc06b1bd601ac17685750ae212f46bc820b9d7e0e84a3840cf85da082c12f80cf1291097e260891c819f01ac49c820b019e0bb412f8af1124d097e253891c84170bb410589272efe21fc3fe893b127e34144a1420b819e01ac49c820b128a011c2bb85730aea15c4031835f06b616d412f8d291a9a35242498f5e84bf082c4a280cf00d624e449f82ed0aee15d412f8d25198234b448e425fa8ca011c1ad883704bd082e06782ed125e01ac49c893b00c20d5449383e71256144cb4985bd2a3a252496c820b12850d562b9977f1bee19b4495967b1291082e1d0891c819f24f4067892f05da1c9c49f893b123a250c37385750ae20eac10d84fb111e222c46288dd285d033e17684b91239) (q (ReplayFast.packedGroup 6 0x4c06785750ae205a409e8085083601ac71c8f1e810b03bc017806b1c72055478f808482ab04f404280bf0112060c2c9859102aa04e4b9384da8307004c06785770ae233dc20080b882ab01ac0448639017e0bcc00980cf0d321d642bb819703221d4c2ae855b017210046788adb18da33f408ec2fb02b902e60678013007a3de475c8f8d1f52035c252956f06bd021609e8013019e15dc2b985751a6234cc6928cf30aba0d2c0c18cc4805f04f400980cf00d615d42b881db28261a2c77d811d010a38e4017801702aa02e420d84691dee05a66868d4908023de42528f8c817302241eb86390b5e02e438d415580d638e42bb857502aa517c662415580d638e42b985750ae2107c20d8ef719ae336428d85930641021609e806b28263bec08e85730aea05540429641030a05a466b4085810a01aa0aac06b027a504c77d8155002e1a2c0d095170dba082c0c5820b060f071c2bb857119ed082e03594130d1604f477d81a12e3a545a0e3c013019e10041ff8f9e834315cc2ba85712c82061420d84690341047608e80131f520e8c6de41559df61a2c3ec8521060e0c7c35b411d80d6004c1a4813d02aa0e0c06784010239068677b8d5a830b15dc2b9857528be34c208ec06b1df6504c0c28085823a005c0428f5b0fb1047634594132a2e1b7408e81a10836138a0d0c47303170f5c74b8618830b15dc2b9964113ca33d40b4c41b1ded05561c194131c7204aca2f8378827b033c009881d125d03360678013007a0e242ec40659e7201947c640918ae615c468a8afb01322a1a009c09100261ef403540918026364423f8ef880cb15dc6f29441119621543fe87cd0ba63e2c4ed8275291d00e62b9857515ee279404c8a7c8027004c77f80131dd6033c00980cd1c1602440d0816902aa06140c5846b038e00e430585730ae201946a68d530abe3a3a032c0cf002603347058091034205a40aa8185038e00e403583330952158c7738743027a2ae201cc14f007215cc2b88d151a0612a477380650a263b720e3c013030a033c0668e0b0ae23bc477584bb1dfe100c681418b830a033c06680131c1615dc2b88cf70ae215dc2b98d391dfe100c3058ef10a263b9c69484a91dd5061606780cd0342004c048816902aa15dc2b9883708de566477f820b1a7633d43178d3e82ab382c0aa8837091d055603585770ae20614576815702aa3bc476487430ad906160308571156a11ac035857102ae055404c8ef11d922a2c3a18557151d05a604881a1019e15d42b881690c4a060e2bb857508d22ba4679809914d505a60488013034215dc2b9857502d2060c234855d1a61060e2b985750ae2356c699855f08d634346b385571ac505a60488013034203347788183031615dc2ba8469038e33cc0b48184841715740a181c70309024606680131c16033c048833b1de2055c1058acc8677024406680131c16033c7758c010ae60cec04c8ad506662b4219dc57314a60ccc5274091819a004c70580cf0ae615c4048802b19c232f46678eeb066712a477385130c163bfa048c0131de2033406785730122071c0c281431976082e2018efe812303342b98571070a3382009c1a1019a01ac2bb85730aea15c42ed8013012214b4199833b041633846648cd9132a26240a1897b12da06141bb8e7a841714b473c806b075a082a19dc0131cf215dc2b98575038e06140a18423075a11a4ac096511a610cce009852d00d60ccc0e38185295611a422e4333802601ac2ed835906ba14b473c806b0417176c0c184df092e5aca0c1c52d0ae615d42b88d5b1a66050c23581851ac629fc0e282771945024606681a1002601ac2ed809108ba509c1d680170036082c0c183bb1e9e0cec19984690aba0f52199c1a1019a01ac34c87590ea615d42b88e691ace0bd4398885b06650cee3858461077d0cce06285750ae23434699840508d618bc6b1418380d615cc2ba857106661d0c75395990306137c6ad433380d615dc2b9857506661acc1df86870e1626b446c842e866715dc2b9857508c20ccc2178562866701ac0a1888316dd082e03594270032314c2af8a3e8123004c0358e210c1e28fc2084065ae5e515cb4840138026108c1d693f300ca35f47068e270416380a032c3ad019e024419d80651e42086c2e68f9b2d7d0196199884b0f8a01442f88ef300c90cee0359427003200541d685711cce392472d85c10a820ccc02884bb1caa212c7308c531b461f1447d85151dda01a4101820f0e4a38d20f2c4bb0b8102461d680908027033c21183ad08c64fcc2418013012336dc6c08d972d2a212c3fe81e51b79004e0098f891cb6082c78a401382aa01ac296977900263c3c6358eca80275de419d85c106660144078884b108a1f14428806501320244b978013039e17f2231c3ad019e120c0ab8e611b5e3c642318f98890735f47068e271c06118e2e68ffe885f11a4698442388ba01aa208cf832ef23db20d0c0cd019e01ac2b98571128a25242088423127a055c2178ad703422b52217c0cf127a055c03585770ae610bc23181a115d5118e067893d02ae01ac2b98575106e068457b442f82ae15c45718403125d108e03585db1292509c22e801900362474bbc89270d12018c6298da312562b242118463147d108e2bb857119ee0fbc4974411923a2524067806b0ae615c4208893d2ef2) (ReplayFast.packedGroup 6 0xc70689490aee15d4662841b1c1e32e41f38e2a800b001470b83d31afa0e840494005800a02141d08db68187016c010804502c605bc061408581de010c0098093012212dc7b6967b1e6a02147bc40918aea15c404840938aea15c4252809281df15d42b88e55094a360401b83a1012713f42b985751112223c43a883b090e168c1a94005873e15d42b880051b4a12946c08091a8e235ea002c39f0b9615d42b880370446004c25284b71bae3db2001c575000a03bc0018f691b4a3dcc083821b1ca9000e017836102560db4a1f883501de004c001891d127e250c07988cf129212dc07096731279000e0178361025603bc08e80910a5a024c07980cd00063e32049c11d012200bc1b083b501de389c2e58092812303bc1e9802f06c204ac1b6943f106a04f42e5835300ca024470e413d9f12389c6db81e51f310476070806b0d12545c1b0801304c657ac3b087690c062bc43a586b681e703bc2bb85750ae20e1c25f84fd069a10a2077c02f1b2200bc0098eeb1df20e4cb4a884510a2097c07794851c16212c3e2805104420b0a077c02f1dd63be41c9806b000a3b9c34483610ae23bc41da8d9103ca382ca8b96531811033e0098e0f081e3882049c093002601ac207835502fa200a066c0131f06103c79c40c581c20f6c3d440a1806a081c0f04093805e149c1c583871b51000e2bb85750ba20f9c1c6800328820dac41a94b6810b0f9c1c694731dd100be03585db27f2004a002c01300d65a3401780051dd500be002801300d6021425184a9005e55cc6eb8ef0810b00142ba8571010a21dc4458093093213f2049c08510ee210c009806b0bb651541c1836c810b001403585770ae615d4bb48489090e00342d38371108e223c2bd8383072a0e4c713884d1b2100be009891300d500162bb85730aea00bc2528387010a12242438005012502162bb857510ee21ec421883b06d20dac2cf8d58805f004c01784b30956387401ccdd71f0500be0178835287e0282017c5730aea033c2448487000a168c1a9838b1b51004e009802f019a031401c80851c3a12ccbb480cf90ee210c050c37d1b51021601c80cd018a033c009803d0aee15cc2ba84a5070e02142448487012700342d1856106d5021600980cd018a0e1c01c84a5019e00f42bb857510ee21ec421883b21520da201cc0cd018a01ac09e80a1010a00e42c98093005e004c70b8f69097e17046d240cd827a028404280390b26164401780130692106c04480bf001210cc45d874c818b01ac09e80a1010a00e42c98093005e033c009803d1c1a3c5478784bf05da3c82049c51302721f5a048c4c51f05019625f84b71c4100e603280390122033a032c061019e024c04c80130802019401783490ae20554715851308b229da049c0390ae227cc06780130ae200e457184010aee2bb4496857515f20194017813d007a0d2419c8093018a11ec0aa83730a2638ac7bc8f2708b20fcc0288dbc818b033c009840107d200e42b8857715da04f423580cd15ad019606280390ae2071c0328ae2818b033c40e801280cb00bc0678e2b02ae3e7a01cc02f0ae615c401c81c7070a345201cc03900ca03bc030802f027a004c1a480cf0ae20fa42008f491c56106c2898f2708b2031466740ef827a004c06785730ae2345467083e9080203367a4841b1e4e03161c38f8c80cb00bc0098349019e01ac2b9857100ca345420081551c563dc474f85632ba21d0c6a68c791da6116425f82d719f1019603280a182aa0182032c55f007204f423583830a5a053c01780cf002600f42bb85750836144c03285d108020dec41a943f099e002c1b58e0d069e3c3a032c02f00260d240358699018a1d6c3ac87530ae238ac793845901e6354c6ab866b29aa1cba01cc02f00260d2406785770ae615c469c803919ee100418385131a52116471540398ae215dc0178013019e33dc1f48e0f1a5212fc79c402f8026033c01780cd00d60194344951702d200e4017813d0aee15c467b8d030142567c07795851d4e06940d3816d086a047426b82a082db1a24a8b87712d9104760d385770ae233dc035843509ae0dcc0d48cbd0f261cfc68f84f71d9903be01c857102d200bc050959f18e2340c077806b0d321d640cb81910ea6348408e806b00ca1a24a8b80e1007215dc2b88cf7135205a40a1816c814301ac03286892a2e038401c85770ae233dc4d481690a2e02842b6816d8e0204044c340a180d61d0c126406582d200e401780ef019e01ac2b886351a0605b405087370a5606942b8857719ee200426f8d1f06e6019465e40a181de00bc01c81690ae2340c0b6857719ee18d409e89ad0ada1c64050416d9a7a15c4638806b0d321d640cb81910ea635fc2928d21023b047457141698ae615c401c802f02aa345206bd42b01ad00e601c802f0aee05546084039807204f4234802f02d200ac0e5806b13b2060c35b86d102d9060e077806b0d321d640cb81910ea615d41418cff1356344c69e8a4502b905a60178154807304f4234802b005e004c067806b2cca00e4bb280cd0ae6340465d8d1900cb13dc0328e5a82ab004c06780cd87d210047a440b98056530a017c02f010b071c030402f827a01ac71c80850836055401780b91e2a03347c440b9819e004c200813d0bd2129478780cd1ee500be0358e39005e02e20aac06b1c72))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1406784650a3239d2061c43700420eb4237805b0122059c04982411dfa0acc28c8e751d2615b42d0880d040a1adc5054093875a02440b3846f048a5a5c0498519046e2594b9887b703660d1c030409380b653b40b383ad01220914b4b961f290611bc0498e930a623eb473a973112ca06ccad6850705d6371a049c167075a02441229697045e587ca41846f08d6008421b80930b720e04061973112ca08dcad6856914262ce2061c5b10b7a16e473a8cb10c61024e0d78437075a11bc02d809102ce05440528093048a5a5cb0f96491d66520c2358021018616b41c094f3093e14a40d9826481873b6462286b481270acc2ee8b290ada3b64017859510190246094805b88d60eb402d81472a920244062964a8123552403d807f2afe08b408d405b8ece05bc0b180090122047c33b40218042011402d846b0126520c0528a4900f601f41e590968127016c235879b004205bc0b180930012425c08f95630dd5016e3cd802100b6425c6eb876702660d0202dc90d0d9e046406194828043016c75980211a6d016e02d815502ae11ac52485b30016220c1e2838082ab016c3cd81550f3619bc235805b149216cc0058883070211bc3cd813d0ed653cc62994ed2b59055e3cd805b02ab1084337405b80b65574a41413d8c320a1a093c12707420e7c8474127a6be0eac828411d9da23c6a08cc7690da21faa08acb7d21ea0e547e540db8156045427684f901b62a0c1358bc4822b04542788bc6822b036c53f826b1781041e01a8b0481e727d464692d7151d03be2728cb281db1a943f440e3846e2f0a067c68b060a0a4400c94270d160c1414880e3004a1d0c1468efb0e7e1ce40ed80cf0af201643f8870d054e02e452b88df024d033e34583050522008414694cf28be2eac06783052cfd033e0678059053e0c1434840cf81da033c05c868b28c61d0c39f8739093a5134182868b052200940108fb10fd604ac4848c0081db517c18294ce81b7328cb778ca6819f1a2c18282910032509a066c3ed080641ba05cc3050d1600e4b8740a387be07f2049c0091491009e12780270ca5000e00188bc8107000c45c407580061fb202cc73f0e7206d201cc039045a0c3c186805918ce033462280930fd1016618786268073124405c87370e7a157c187890d061a09340a880a302fa05ac01c8059010616b42db85b900ea1fa45dc83cf133623fcb0e86d901d9020e02c80b9061e09142488737061a033c04180d792ca2e8a041c30f049a02e418681510146016448688ff0ede00e4749824509221cf415986992b321fa44039649068219c44fc82b105a62d5c21b82db037e16a40418d551dee2c9a067c61f14650166113803981720c3c126817702d6028c122815109221cdc39e890d05ba0164067823b04aa095c5dc8039023206d40f8865a819f07f43e98697004502e605c80cd861e36d412640b9861e319c622830d04e6024e1878c67188a3d3cacc8f1104ba218c130940d162a036c030847716ee3a9c272852f267d02464868960810b440c030406b82560ed4055406588ee2d0a02bc17106cd00e612a8114805f282c56181d50bbe46ea016c54900c1004e11e822480171e6c358890d1e0d00163d4952e800700140018f150016001448e802f000a004c7c48e5b00ae3da40168e1d13aa12ac01c4057800a004c02b8e1d01c2059c9fb4057874600144ea84c5019a024c7c6400b800a01ac77585db001500be0028da8805b12ccbb588ce8017001400180131e2a247402b8eea800b00b4733802d1b6e001400584bf07420242016c005001612fc02085750ae20a6a005c003002601ac005968d1dad002e0178d91005e3be40178e430756086c682802f000a00cc01689450aee15cc3f987fb28821f0c4db80691cee002c2458edd079a184c77f402d805e251400280130aee15cc1c186371b2200cc01685af1dfe390c10d8d050fe61feca2087c300d20a1c0058440805b00bc1c18005128a3644bbc8ee70c6e004c2ba857100ca00b476e841b295a144c77884bb09fa224c3fe849a80cb01ac00297791dce1a242ba857100ca214a016ceff005a01ac00297791dce1a242bb85730aea15c430983cd00160b0c3e08065911e140437086b8805b086c72140058006004c0358005005a25247058e0d0bb6015e1d69454805b0014009802d00ae04841e4825f1c86364475e8855006a085c3fe81dc80af004c0b787a8805b00140168013121a015c032816300122582032c00500261ea402bc01300d601ec03e83210d7e504c141968d04be3b9c06b8ea4805b000c23e806a800b004c03580050d120194a8b8057039602140098045121a038405c802c810b01ec03e86be80af004c0708057010a05bc9fb4057802624340708045000601ec4c3802d0b06015c25b94851e3102160098045010a01f40b180a4810b01ac34486bf2a2d01964a480051afa0e8471580650a5a024c0674065929202140778e2b08d2019471083fd0b3103be0428e2b129200142bb857101de160c25b80cf07ce33da077c0031c1a25242ba857108360dcc70783e71a1902166be83a1000638344a48005002601ac2bb8571010a03bc664841b199e01941e2880281df35f41d08085000638344a480050aee15cc0778cc7198601942c985910ddd03be0018e0d1292106c7078e2b0127166ca39838c810b) (ReplayFast.packedGroup 6 0x9a43648ba2810b011400d8049003216e436d8e830a620aaa032c437008a091c117824d045a087c03282e1010a2ed419883351615021600a8017008a0124116801900ca3a0c2de8059049a040406b8dc480cb019400d822d2b6e59245d1406585be006a02cc1fd12520c5201ec6210109006e01e822d023e006c0e5803d2b8a04040248045044e0614126824704d208dc12a952113b22e9c0d8401b807a012402280e502de089c00d8963188a0b2c08082690309006e0728049008a091c01e8227049a037c0b780911856080c00d8019002e00541658101023e04840328185046e08ec0fa8255062206c40a6816b01d205e43a180591042085c5bf84d709160e0c0f788f7120648c47fe92331f2642da0f7ca29182e4fbc481904a82d7089c0fa816b296a0d120c2d69b00d505ae6c4816a82f3177411a4065808a0124072816f048e040401e82cb175a08dc1138255023e04840d8876500ca03a61da8f1f2bd605ac074820480cb00f4072816f008a0124123824d05961d94030806502f20dcc53c417980920114032837303de11ec10b96af0bd905be07282d10079056e2a2957081cb08b401ec16f002a0114024803d01ca056c1268301048e08bc198821f066a2ed4133886310922c2a0b7c045007a00540fc81ff0b6e0124072815b066a005c0b7956d08f505be6b5816e82b7051c0fc89510b29039601e82cf007a01140ad80491246039474988e5283255b4095973881cb005c01e8045002a006400d8049023e056c49180e50b6e24a40bc9419044a218c0c24225809200f4022815b02f2506400b80150032006c08f892301ca16dc49485b90c620dd4a8983831856324c0308e051abe1ffc7d58cd10bd642fa0c2cb1f0cae0e62072c5dd049a0c04145824703fe3a4c133823b10c6170c072838102f30ed406140e5865a0e6c2d5857f04b20caa01ec049008a006c1268247044a039416981010fd208dc11d8311007a1e4c6b440e5844a1fa410f8045048e09340248237047605e407287b904521bfa0bcc045048e08ec11b824d009250640c281790453006c3dc810106221e4c39c86b112ed061611487b90dfa0612114c049008a05e41234225808a012400a8225028e07fca0c821f1ac21ee40724225808a0934024801b05a6040408f81212e5201ac338897f1a6a0c4417381b081cb0394050417982f20282111c48b025505ae23c816a84335b7c3bd4037806e38547fa8031215d085e1f88060841f187c4c0420b87561b4a103c77f11d21cc2102c7710dbe10d20fdc68b019e1aea08cc4c1075604620f7ca5919da09dc64441778382227456340a1a0664b840bb92e3044208b44fc971503f608b40bb820525c6028492292c5076a0d441f383fd1cea4b4496f80812d2e0dbc28982bc82ef4b8c96a8205077207bc8f881771a0a43443fb948b06ca55d49684205a5c607bc10292d523a647c401a81771a0a43443fd883d299a51549624205a5c6171c0f782070746082c96292d128aa0814868803104a5081e97180a1248a47c410c8d050ff620f41078205258a59d42cd8206840b4b8c0f7945521a20fbc10292d0841f08649718445045a07ea103d2cd09164b42064c05b07690286050820725c50286050820f03ce08ac06489f881434b442f392d504164b8c2e38e9d11921ff405091f084170e5c1d192cd06ba4b12103c1e7040e083c10b820b25a9085e2f3820f1f2e570c1b2420b845219440fd8444840f0f841f392d5258a08a40fdd2e10ca240cc8f88d050fea50c40fd83ad26de4b320fdc1ef28aa4344328820725a20fbc0fd92cd075a08645a74207a0664b84868820586ba0f0c96641fba5c20f0c81940d588d203520bcc06121964334b4b80e51f4e381c109817881cb07ec0724007800e47220edc041007e4eaa05ac0b503b631420f2c1f11e6e55f4a7295370ee208dc13086852b75076e16886ff196e1b343588966816b076c624802b02ae2adc5188c1b016a1964ad98c4b17ce08bc58741db83b6079455b41db8b022ebc16881da83cb0774b8b82d11462257c4ae820503ca19145f342058b022eba0f2cbfb05fa15343c28a311e1622a445580e310be23546258c290152079439886990dfa32dcad941e58eae1c1c20b8c43077624620eec1c90599076e5da8bfb0072314418f8be705f21c240158c490f2228c40df81dd115623540ed87310d321bfa0edc02b03b631220eec02b18921e0c2c681db8a8a30ca0eac03f1b5a01a20e3c3fb001d06ce0518e92835300049f341a1889a0e720cbc7632885064602384cc83171c9c9834185996e09820c1c5692c3e56b20bbc21b075105c609a88f500c105be6d38060807b1bd402c86af0d62194a01bc03d006e010c7dc416d9bda190a0b5cb4300c105a69e087292785059e39b873d0369055e16894bd08ea167449986ff2a9a55cc0aac69f076904ce05a95b2823713bc5a440df81be1a7208cc5c904360a12062c6e7007e2844aec87f90b4e22fc7ee409383ae3a4a048c951004500865b382d10f3619bca16879b2c923584b9480210126520c1638e930df20244ae080c382562c7a049c79b2c92008437c80910f3600ac1a04091876a176c43e405b835e00841d6846b08de016c04881670126090477e961f2c92520c0618c450c965b4c43880c50e8617742b296cb0c4503163ca961f2c92)) (q (ReplayFast.packedGroup 6 0x3114b94865d121a2cf451d896f12e232246458c850522315c58b81f7002a31a4add8ac12b6619146314291852a0ae4a0c80a12dde09f6b2495ea832f397c0cb8b1f181609d451141ed84fa0a7a0adc19701565ca4338813b02b63574239415b832e02acb94813b1812065c055864f188a5ca4b24961f0ce210dc5a9815b05e207b46fd829117da0274569930082b7065c0ad8a228523322c67785092601056e1fc8b5302b6322c6778cd509ea4c020adcb530522334c0ad8c8885231d5460241edab6608dc0d381ad12ae56e20e8c04d0141065eade81972b061e644e295c505962ed41808b8f189608bc2298e94832f560cae289c51ba22e3c22182cb176a1e6418082430efa57ec5558c09032e303c0dd8bcf0b1e22a43638c0318163b1c5ee419789ea30120bec17d031646442609378831712a425380b682fb464c9c084b526e905a61d38eaa82430c144bc411f870601940954117a176086c89440e582d658e206ec0012a4502ce1898297172501e62e3944511a5015e5708b2c809f01e4034804f016655cc02b818b261902ce985957300ad01e6034804f00f21c841db824d2aee05f42d6856d02fa59eca42948300f6506c12f8197070101e6b66806880af1cac0b4404f80d25b340349579009e015c1c1922120e655cc9de803527764ee42e38671287253243fa94310c1218342d286e111a61c84b9a8f4480af015c03c95730226012402a823b0206530ca2f80dd1b261ba408b83ca80f3012402a87d900ae1b8408180dd00f25524072811f0dd20f2c21380b2823f1adc39f845481cb552402a94c319be10ac1e580e480f30edcb6640578092015c11d8055023e048408194c30f62090c1688079100252f41db8abc822f09543b3824680f317e408b94b3058d015e12195730dfd013eabc80690552013c92c805724b5013e02795731e26179c0e8823b00f21b9c0f6921f244a0cfc253867f0522274cad788c5117e1a8c3148060852307b402783ab1ff507b602780790dce123433882272dfe2cb203cc04f2ae64f2402bc6710cc6089c596404fa78a55cc9e39223009e0904886803b1f161fcc43a823b276a129c02b8217254a599c278829120e9015e4a682172549013e911824724e6015c76f9075009e00d40f6807910de4e52154c0690476495c91093b3277641cc572838306ad01c60388c1d1d8509e600a8a4a80d319c433382ad268201a487182ab23fe080c127889b0fee203c154827a80d301a412092ef23fe0ab411b93410cce0aac10193430b8e093c8248035299209e43fa9431055e0e6430442af864a080c2d2811d11a501a603482ad0772255a156c2ad1ede01a2156c0691cea3a4c3338b2c85572cb4110904880d347fc99193430ba6412401a821300a253243fd87c31c8a01a2154c0c120910a9e00a8128854343ac33190ec853f08dc6b2429b83220932148c0350f6a26da144cbe717ca287c08d8be281df2ddca5180ee850b005425042838c7208a623b822884e70c2c5d14261a99e0ac212fc1cb0645097622b806084b350c44024253851e35920b7c09902dd08f690b913f16b648e206bc04f01ad08ee02a8b1c846b0a2438b422b8ce211cc32f8ddb0f42558c0e581af2d9a04941c8822703d1032606483b884532ddc107422586162ca210fc2690fd1085e00a80550fb1083e0778060841300bc592420580aa1ea20ffc0550a6d07e62e993d880d7354403541ef801e44a20eccfe70182429a0e2cddf188901160db8099008906e64b18c44830f01541934143838a050c02a8186830306042a98a9d0aaa2de20c0c18116c206e42a88b7283732d8454f81818a5a548206cc18101b1024e1018092836b0154aae41b180562fe20d2c05515cd05fe02a812882f70154734417980aa17ea0b7c5552a360bf45fe416b84420854801416584862124374411598b604520b1c0550ecd05360108670822b3f24502908a82030c2407fc68f00ab015402bc24502f6091a02ac0ff0202070c02a811502810156133805501fe09341ed822680ab243407f8101045a015c4c3817b044e0154123411d97f60be45f3411582ca058c126410783b2083a07ec1a501f902ce21680b2819f033c6cc40438086041a074c61d0b8503963b8899281bf2d7426f40d78412181a061c11519b502fe5b68ee2812310dc1d24085823a2e0a035cafd15de2bd2032c41b08e6022405f85930b2200243a640458c5e204a01eca3717f5006e0dc81bd13d9005601e801b059200f400d82c5002a0114032810101ae09a200ac03d00360b1401e801500360b043f44015807a011400c8017002a0934123808505d201acb248247036a186c3258963125207f4158406b802e0064022803d049a021400d832d00d6089c7b2406b858a012473a806a810b3a0c2de8e3680cb00f4160801a807b0124116803d043e01941cc8b1e80cb006c032809105520abc0248147043e00f41168085060228f2042c015010a37cc2dc837e8123019401e822d0036024473a909f108251d2048c21f007a08b4042c04901850196116801b002a04440329537055a1d843b480a32ac62e8a032c22d17460114b038049028e0404116801b008a00542dd81fd00b3193c6228268807b0214032803d06620cd4022824d0092384c10b403d808a091c00a8017009208b40428065007a0164126821702fe) (q (ReplayFast.packedGroup 6 0x84c10a8047284e024c84840d181b2090401f80050ece05b408b88e51cde024c1da80c901a1024e74980e500c2520c4378655000201ec110821501260a5414e8d4f1fdd034606c80e5048200fc002876702da045c78b88e529063a4c19b80611cae132c08c856d198204f41d6812d01a104f62c08e6f098237a41dc81db0b220f1c09e86e70001045eb468e6f1bd2032425f96af1ba21e7a06cc005007e045c0c1811903020362006d6ff27f650e48d78035102207543fd800d29c650cc6c5945a8307016c3384043876e11ac23780430769036608c826517460c443d580d88233002c1394117876e00fc3b383b502320c2c08b801903d104661da83b7007e1d9c08c96ab030207a42c9802683030c0405141198caa01f403d886f008615a47a98434822f0904005830b167d010e32a807d10de060c23b403f8ece0904030818100860684437865500f631040d48f13022e2cb40a6957f048600fc9d09275210246ec91793df19520f7492e8e7526f500fe37380b7211a48ec01f81f707ba498c73a9386822f198c41189b1022e48e408c91c48343010c0c0876718820822021c18118821d9cb468c2b0086021491c9237000a198c0648b2c8087010c0f087fb107a06840d591c326b23b049ed41ab83562cb4064800507560e8c9a841ab8cc63ca44d88ec1238906868409089209a3f941cf8c5e830301840c080e507fa0fac6f4886f0002088410a8ff882a70e0c0d08a07087211446e98a00828f392c4ff4117a7d649048498213030103a648680e8811b243404640f5921a23fa05cc661038d028e5968b21166227e454a80451635002e00587952ac600e411394832c3e14cc162822c80171e54ab180392906028c0a3800a81475aac05c400b8072045c14d800b022e1e5405c8b57046214b4b468225008e00e443794831d664fdc09482b300c219c402d80f50486029403e85232ac6023c48682f50e7618c4b2480a31d42365413085b10fa22c4cab88a97168a2c342c54147ac3e06ca08bc0c9017319c410e800b0b2614440108039290602e4ae08eb30f2a558cb0f80a3028e59cc0f440b9843a24344bf813a8017002c6338c44801702e4116800a8173002c3ca81c50e7200e4a419563044e0b14299400b838a00e4a418153061606ac05c800b022d06ae01c948302a6051c02394270389054e3ca81c50e72558c0514117ac920ac2005c021001606ac5e440f58042002c7db40918d421b142758e1a80af045c7e64041a63a010404890430082023c98e80572ae64c4c98f85cf00c20174028839523f603043814057a63a087c0ff81532086010402b835d25fa018c987931301ea01820ffc041040a4c72020d0dd045607fc02090dc84574c7410fc00100c1081624993168123207497b4041a5ee010402bd31d261202448218057040647ec2e9803503c21fec3e185852611015e338805714ea47ea0ffc0ff10dd01061a48061263a00041fe931700820e0c03289b48083018498e83fd262e0004040948502a601042e8840f261e12cc1a9883f0ffa410ca6491fa83f7197411e920483f311cc33841f787560fd2067c5db019d068e85a8fc32212084c0d141df876200120d1c189074242d41a48873120626fc25e84bf29420fc488391111c72428a0c4d109031244440d186e72219068e887804f214606248889579216a28443fd94e32212130428580d3218a03dc0a787f9117e224436b91070d4e1c84393910b093a132c74284fe831342d412690e30bb6013c851910903f6431406981a3095212ec883910b0d120622027d0e32ae6444402790e32af2443c2e79109216a077c3fc88bf08ce08ec88341a3aaf2286a0cbc7090345056e31e880a82430d0cb7283a31aed039e1c786ab20ae0e4c83a40ab876a0012045c081040901b625e8502804f02ac094817f196e1ec200cc027042e54bc0458c75004e0b24486801901ce1cb42de85b10d9a2d642b6401982b6022c00c806d18ea009c10b82cf121a072c23b81f724a607e40cb886f024237120fbc1f712ea0b520fccc75059e006416880ec82b7022c63a802705920b3c145828d0f463a1c366815a811731d401382170592070c18f952f0f4501b663a82c9004e01b418f808a80db009c63a82c900da1b34146828f1d66581a036d4bd00da15a20adcdc5053501b663a82c9004e006416882cf00da21bc10f401982b60064a13879b1b3d056e0138c7505925bec21d85b2804f009cb2e815a83ef1bd437b85db02ce15f421288830b8507462eb81f8832f54bc218415b815631d2013d2530bb65a3463a815b0ed61d8cabb845d284e07fca768017004e28fc2b6856b0a5632943ae40278d9a1d0ca8a80272dea092a0adc76b0ee231d4486864d0c9619240ad85b32d56260451f9427135a005c3ae415b8c9a08ac63a40ab85a23332002c197035e001407f801d832e056c0558245046e08bc3278d85188a38fc4fe40058156065cb94801d02b60014ac881b4800b02ac0cb864f188a065c055864f04d20c4474680052b6500760cb80ab02b624340e8944f29b606b4058822f046e07dc749801d13f907de0558965032d0746055819702b65ca413e81f70252038415d85f703a109f60cb95c7015507de05581972e52056c0fb8291056a028413e8b9704e2294213ed41904f90a460cb82a7162d07de33884370c9e) (ReplayFast.packedGroup 6 0x366c04940eb833e0862073ceb1145d039617d8196816f12d405b40df8056097a06cc19d01f9033e0498a088047008c13340cb85f6056205bc5d7150902be21e80ca805f08440174025870601340158055078a2f0c695847b1f660092042c2d10125013602a81af010a0c9c015808500aa0f14026952f000a07e432680b7015e3c8c095843506ae14ec7f9408585a2021205bc17900aa070c00389fa810300e400ad54d0252043400a810280d3082c702403f83125704034401d913a070400e8176804b110c01f401f84ce007c1178237016e007c1178267046e19c421b8b0a803f091c133801f2afe06b40cf8c4b0a0a03240fc401f84ce312c00f80250706091c32a847701261adc1338c4b109201a4596809304860204792887327f502064248b2d17364f243178b30804b007c1338c4b000a255c23c8e450caa091a00fc267003e02b4332823903ae0a940678267015a08e4abf8c4b002e007c01289690cca254412280810c6608a2067c267015a08e4abf8c4b003e19940128ed50126091423b80cf02c9035e023815101ea06d40c840d188d619c205bce891615024e6e88ba3010b5ca46e8826480f3086c68295d700f100265c380090769003600680850e6e1cf40b3872305461eea042c0071d6600346d1968d0ece079c34c800b011e0acc122806117862e8c0fa8d8f020e524c13f8085175e090c565809317aa1bc447788e711621f9c40a89a1051235c462c4093956a07046aa8ab2810b15442a18ac715fe09dc4f9401d837a27ca006c01d0e26002c00380390322520c75984d5048a024c113800d05de39940d380b70fa61cf43cb8085050502de11384d518ce5b640a2945e81270074003800b016e03b200ec0070072520c759952d003a02dc0498151048a573cb7a823f0e4616dc16981fd0525024e0038039003a520c1628092818b57ccb2640b7800e3032049c151048a3844113401d800e303404980390ece02ac00e82d304c61ac4357952f28323702055c00703210076168803904be024c0038323003a066cae480a518c21b7c055401d8072097c759800b000e53ccaf583230336089c122825718a6059c14195852be6106c1cc801c81571f8414383b907320012052c12b0155024e01c8eb32a5a0b0414981f100162e8a042d443086a0dcc23d4007800e01540ba877280fb105450f403f876e039c002400d9fbe387a003c00d0616002c1208767006a001c01f807d058a0614113407d9896089c0fa83b908ee1e5c0e588ba807f0034185800b000e09040028bc31896255c64e400d801a00fa035c451089e28c201fc007006a029401f9483044e01ac84f806e80d705cc113403f814a001c01a876704820bd4188803f136601ac0a6961f05e604bc0d3957f0d6e19c421b80610406023c159828103e602144cb846b1552279c5db406b844e018475982c500d6024a01fc56d06220b8c0038061006a09047599483007e089c7b3829d046a312c049403f86220b8c75982e5014a00fc0038061006a080c3b382410cba089c2238dbb1ece03ac2de867513220f6428381fb0352342c090807c814b00d43b38241058a0c44052961f2c9202dc0c694f2816f53b417940a59d66090401a825f0ada0c44162800700c2024c6258bc281272ddc23b80ef041e16f412994ac810b11dc239865d0706016c2b68899028e02148c3913f200e4652042c07d247648143f791e480fb3dec99392d9270d01ee8d58d0b1f0a3dec3fb932726ce0bfc9c24065829a04ea01fc03f00ca0c04052808100f6001c01a824129060b1412f8113044e037c6c980eb2afe312c4d98228807f019418080a500f6001c01a824129060b4401f813b00fa096c5e1407d888e05cc037c12b000900fe1628227088e061401f957f15b901ae625818480cb0c44006c2cb0069001e01a82cb006a1954042824f00de21bc03082030ece09049fc968d2b8217141c1800d000e02dc032866300d644f48eb912f0dce08cc12c860c80d701ac8a88fd307c20f748a983c1229d01ae30a823328765b02032cfe9228646948ac81d31a090036b468085049e21bc0308241001a000428f93ed1ea249ea006ceb30ece00d4101806110de195403e8065010a1af40c7876b2d1a4fe42d895c1070601ac29682410ee2024c625834905ea023c15980c5060a0344030808f0566198c334840b10ae21740068895106211dc89a825f2dfa006c3c740d1956e2fec1218a3117ce06f45f440c59d661d9c01a820300c221bc32a807d00ca021435e818f0ed65a349fc85b12b820e0c035856d0ad614ac12f951280d71d14294806b093e06a40f58c331362198c91c91c5018a4faa049d68d0df102165e18065806a053416c800b0caa01f401a961f048201ecabf8eb32906089c1888149046a3d9a01fce4503bd00d60688383006a5704095403580c203440498153007e1d9c0328035000e46b41ae811e806b09043b380d10706255c73a8065006a0eac1cf95c11fb100d67f1913d22aa45248de803504a2035a032c0d107060904049803f01b257041c189571cea018461581db010a0e645ba81e100ca1fcca11858901ca045e00093e081cb0e8c4d3924e81b30e0c4ab8e7500c2120461581db010a0e6409381e100ca00043f983ab073e50eca119011041a4022049c0d107061d9c1208e9302da39bc2b78b3b027e)))) (q (q (ReplayFast.packedGroup 6 0x13e1e18000809300ec008802b012a02b40b183832aee1714024804f1f5648f2027c1cb2d56009cb374049809255cc018838327da4ec4920833d07c601cc0e7821b03320eb49c680511eea5a8201dc095015a00ec027809502c655cc89681cb2d56009cb3781ee809f058c01d809521da004405683830b020374027851d0dce3afca36806c809f02540b1803b00ae357c87680ad0706072c07686b713b259944dc8f568077004404a80ad02c60e0c0e5803b009e14746af80fb00f203b41f386b713b259944dc90fa80f302540b1803b015a0044027851d070600dc6af80ed01ba1adc39082a100f1013e06e83b5220624242c883830b021b9c027850311261ff46828d5e809f03743738699121202cc3c49253048500ee0e580952d56009cab98349015a058c000803b075a013cabb80b907c216c46199105094e1b9c87d843f106e545a01dc001012a004405681cb012a5aac013957302c600ecb3790f68077171cb378e592179004604a80ad02c63814ab9803b1f9e3f047e683e103460eb47df9559002208ec7e2403b839602540b18e052ae602b41c180c5212641bc1f1955920ee400c37383ad007641842f2816b2bb1031606681631c0a0124ab9838307de0fec835907120ca55dc1d695590b5a16c482a8ff90dce00442f2803b1f4a5764833900b04060384a8b8ba512b61afa056c1630da609b41d680ad20d258147e340ad822e058c06290f3015a447a062c117018a4dfc7bb9232818b0fbc9b280ad9eee2b6204ac0a900c2001405681632d9a0252058c00103de06a41f693ac815b001405696cd073102b60158921000a0184b6681cb023e165c5bf811508360e841ca932b264e100c86f40a9839632dc0158284812b01a406e408f906e052c0e5802b15261afc07580ad016209e414f405f8dc25aac6528157019d005602f801517f202545f980c5155200345fd8a210486023c2758bff0d6e2fd4b9a8bef01be0264317912c80bf005402f8bf8802b02545f98a21018a2aa40db800d17f6005431f844b01521e3427a85471d16139c121836104c62fd204ac0c515522fcc04a8bf90a8e00345fd80150c7e288422581b701521e347458361007e103423b83b6812b2fcc0068bfb00be023c5ff86b72e6a19e49f2408f8f2e0054206800d0826023a02fc015081a00340ab8ba2807f2fb45f980c5155228840068bfb002a112c2068bef08ea00fa00ac00d17f6288400a845717dd00560768bf100be02545f882b3002a2fd41b995f31e3e1dc4270812904763d8a00ac243001a2f0c51080c5056600345fd8787002a2fe408d84ef115a22ac4428859174603145548383001a2fec5108d5d179a2664a7483611ae62fbc1dd80990a961024203862d29a6313cb0d813517b502561218bf1001a017c04a8469106e2fd45d18bc31aba218cb128bcd03ce0d84aca8819110e03bca74409597e2017c12180951896218c5f981e7018a2aa429c8bf9134213d4456881711d603e40f88bcd292256541fb8bff17ea1a641b995f31e3e35cc29d952881f300345d140ef906e2fd42758bf280bf2fb4006805f020502560068bfb1956288202fc00d1786313c5ed8bef03960314554800d17f62884022810713b22ffa006c00d0066571c1334033863a04ea006c0ef15522fe407e8bff0f06044c5f6845b1e1622ac3f18a211296251c338854d0a722fbc2578099001a093417a816111ea065404a80330262017c3d787db2cba03e4b9a856d0d6e449a089c0fd025a28840df858101de2aa45f7854b0b1a22ac3f188a9112a217c0688bf10ce200345ff87e5115e2f6c0a5871d04d238bc1dd95ac820f041c0478797194a2fbc5fd8113011e2fb407682430bfe2f0c6258f710001044e5fd808f020e2aa46658797194a041c3cb8bef144202640478bfb04de2e3447681cb01be044c5f9886b121e0eca083c08f17de28845fd8bff018a2aa41378045020d03160d8858101dd023e5f78a2117f62fdc5f8871510c2225c46a808f018a2ffc287898317b60bd40718248818b28845fb8bfb17de2fc438a885f115236e45fc8861112e0ef408c408f94422fdc5fd8bef17e21c5442f88a91b722fe4430889710b20ef422b808f018a2ffc08cd599155214fc7b084d517850316317853d081102be05480ae801b003423d865d025d00360a78bef086e2fe44a3894b144200345c68bc304de002c068805b17fe2fc44f18645131e0eec5ed8bf70086567a006c14f17f22fbc2a58437011e28842638e8d0f5219540918bfb08ee2e8c08c94d110c6313c6ae8241115a079c5ed8bcd102e1a6c5ff812905660034aca832f018a2fd2091c4c7029e3a343d48bf9086e251c4a58a210cba002c5ff864517b608dcad98245033e06b40038122825f252c5108bf9086e251c5fd800b17fe19145ed802108e612bc0998bed00162ffc0a7948304ce08b41138f6f000e0b14100819118ba184208cca210cba09bc23b8c4b171903be077805514bd03be5fc811917da04b429c817b034a14b41878bff0f0630d445588d5025e03bc5f9412f8a5a0bd4398870906062f6a077c17b061e2ffc02a80ef2e6904b6510844908be2fc40688bfa823300940bf410797b6313c5c6410397f2040c2798bf282072fec1c1847b287103f662280ed0c9e008a07ac0ed048500fe1a58099007d03be499809281db) (ReplayFast.packedGroup 6 0x20400189a50ab60254234800700220182003c13901120f2a001c9a52a42156c00180090e82164c092800f00420f447b88129000e091a007c0032a422694094800727e6164c0928111020a55942ad952f0dc600243a0874305ea14b4acc84690d3e003c00c801700460c2c0f4402382d207440be81290566080c1658243002a078400d878b06521fcc416882f2846205c4138061004609ac02982772c6a00ea011ca2d1456289c4f683bd0a19005eb47804c801f2694a908593024a000c004874108d20552004c9a52a42003c00187430ab6164c004830b025254bcab2812529da001c04686e3021a012c0a0846d008d0026a9080190046000ca908129000e006418581e912a2089a001d5990536000c4d295210ab6164c00480212aca3bba004c0ed00122694a9084690ab61e5cacc8747002e2a4c0174017802e0182004c9a52a4253b42c995651396002200bc0630e8e1c145588a29185e02bc610400381da26943cb806b00061174aed89cb0bb611a402d4003934a54842c9806b024a0444ab2855b2a5e1b8ca76812901da1e5cacc832f0e8e3cec382800302d2074400b838301aa0eb40be806f01b2080c036406f82d20744498806d832205a49f981e10ff61f0c71e809f0316421c25a8fe2802f2694a90859300420d641ad85ad002e1d3c268400380c62e54320831b04862f4c5ea8ab1145230b46178787036e029c0858137000501ae07689a52a42156c2c9952f2aca1b8c03589cb08da018c514826f172901ae4d295210b260494087956529da00241bf806e80d31adcb9a93ea80cf00340184001800201aa032c0010145018e0008c3280bb000408e405b800203a201ec0010079016600080b480af000407140518002039a027c001175d01360009492809300045c0404780022ef2021c0011785010600096e8807f000455b403b80022f5a01bc00117cd00d60008a3080670004624403180023142013c00112b90096000895e8043000423a401d8002306a009c0011885003e000841d2e4e156c23b400d84ee28d2002cba30003000404981af00020034133800500b1003600280011eb2061a005c0a902510016002800b00423eda005c00d001e06bc00081e9030e00140058035113215b400985f51c821f3c121869513c209c45ff4013a636371c3bb4005801e058c0078001035e05340c380050192011c01a84cc800b05340d780012a5e061c009800b00020014b2b812b04ce255cad982411761004e327814d0045003e094800d80aa2d52000c22d00020134007800b001a01942b6400d801e19c400095c1000a001c010800b02760b6403081f911320484482841b001a313c1b180128003003c0b18007001619c400082030cba0e0c068846f00b6007444c81910086091461580610c7201ea00ec00f000e03fa006c671001e008416c800b0c761a54135800c801f08b4159801d006e30ac00795630efa2594ae3824f0ce210dc00082030cba0934123823705ea0184012838301a218e47028ce71abe0f740f18e4d0fee1fd4ab8880f286209ec3068609017a031c65685e30bc220bc4148867083231cc0418d40804b003cae3801d004a07e200ec22d003a19c41d68026803b003cb9489652e62571cb248d8f044e09341238255004e0e0c068863900c257ac134814f00aa070c3d6876500620004101865d003a2b647bd8ce301a64a32018c0010406197400e937f1ef648ca013c00f12ca5cc40268268804b0294338800101a2106c002806900c1003e0078f6f014900768528e31237d003e00e800f12c6311416c80d1006609341238639004a14b40d283112b3e141a012c01d0ce208b4159824d05ea003c16c843700660034ab881f2801f01dc007401d863a56f400280332c9206e4116804d004a009c018801d018603040794031a10a124c7e34025ab7a00ccb248025004f036c7b795ea804b08b415995bd00660c6401f926903e5007601982b30ce210dc12682bf05ea00fc98081f2800308b41688000801f3584b94965d24a6089c2ed8c468003003c06880251fd60074030802503de19c400783ad03725aac1c1820301620004aac93ad271200c4060805100e6019c3df87c918aa026a012c671001e00741d6802704590076030800f070608b4101802526be00ec003801d275a0f940d4824500fe48f4a428ca110e500ee030800f01a23fac06e402580c2003c06880010c72091c00ec00f01a218e416c81b9045a001ca5694a30116010485883bf010e392c28988cc801f01840278671086e59240248005045a0acc101800106ba009429696cd08ba018c01d886f001e0a6c17a824723fa59742ca865f003a02fc26e8057018202640ec9001016e41ea02bc05714862a343798a7e80af55c452387c7148100ee026822c804b013c0248001000a08b40d7802510de003c02e84030075013e0308049000219c40028223044d0126030908f000a4f84093845d00925b342424049a47a08b410193ed03a2130450888b70ff6538c07b814f013202ac894403ba1120e549ed4027800e035c1da4011812a058c013803b00220e0c6af8c2b1f55009e008803b00560254b5581cb004e01241fd83ef2ae602b40b183832aee00042e2804f00ae1b9c03c821b0476085c03640799b420eb4905406d87de4fbc04c8af31606129c31785bf252d015e9b683ad0331)) (q (ReplayFast.packedGroup 5 0x7a004c009004214b400783090072050c238400f8a5a22643d9871129b1002600880090046006400b80290202003a014c2750021006600b80112bf6002200bc019002e2f64011d68f0043002400840178032004400b8aa50202002200bc0070022534400c8021128222ac46a87e31152093c0df878d000209dc00a88411ba227145e5824305ea1c2400b815f0e66134ca5f86c30d82202a010c01104ea2c6200cc01100120064010968f002209d4598402180320404008802104ea2a52010c0191082001c008824f001a000400f82751635007ea6888ab11aa1f8c454881f037e1e340af87330052134c797809701a63b0c3ee8808802f207c3c6815f0e123cbc399808305f6005a00cc841000e0044a6888ab11aa1f8c454824f037e0404b4781dd138a090c17a86c7103e003400380110f1a000461b895515622f840af87091e5e1ccc041801789a618aca7a868102b5003600c8011003e005400b800d0d52003401c80ed0486007c00a8007004201f451a40218022007c004400d801a007c00a801104ee27b200fc019001a0044003810113da2a8c0df8841154e3744b47824315765b3c384960905ea591c15982c12dd900661278043001a006408089ec803309bc008401784ee2832006c00d01e9003e00f82de801b001c0dd80110002151cba588b51062003400b80150032003c6564019802e001400b86e100860acc00a801903ca5b0a00cc2770021005eb47800d802e018400a80070022003435082fd1065005e0a7856d000e13d437085470022018400c80170c5e01a200bc203002d00660088019056e2cc200cc6e10d6e2784003400f84ee003a00bc0110002001c5988c1f146a02644e282f506022a045f5400f801e0bdc50f4011809e004400a8007002e00c400c8027004a00d41808309006e191401f4019800e004400a8017006227140138025006a099c42080370c8a040401f401780225a3c00a4011806a001c1928791002200c401c803f001e01040b88036801f0c140074011864a004401f801705ea003c02e4011864a00140218011004e009401a8007013a1914159803d006e015ca724017864a00440038055038600b4ab882b32b1a00f2008c32501260164021400f80ae0912003c0070566014400783311899003e028800f156a30640198a2f04de01145cc884117c9003e4278007800e003c1658050801f00cc51782751655001e02881c9294a001c3b280a0801309dc00a4007800e374400a4007806609dc51740018002090c21b94bd009d000612e80011456013c0018a35144a18bc51486e12e6a13acb214001809e09745128001009220dc5114003aa42) (q (ReplayFast.packedGroup 4 0x1c00280152e7e000c35b82430002535c19a82f5039a14b40048025004e00c43bf973506120c0401f8037036e571416083170e1204d407280cb16ca099c01d815d11aa030405d8097049e03c403a9093021201c2004c0070056001c0028015000209d4a6b80032b8a0c040324005800209dc00e800104ee0c94002804300b2001ca07803d0006019c3c281bd001200fc17e8329105e1f9c4168817048600ec363816f115e064c09b8037053207b40094001800202140058007014200344798a2a801b28a400380012e7e1e74274805f1445002e00382b3001500060038003146a000401589ed0aaa2892000c001001a0b040084001801a001ca6b8243002e27e450e82b90d8e00d4300800f000e00343d28003146a00041808a23143e1c24514973509ee081a00bc00d059600460068335000d003e0069725000d000601a8007000628d43c08001194a2894513862f0c7e19ac46b87351451003600a8243000e000c51a800913da1a5400d8a292e6a001400682c50566287404883af11e228ac383870909ee28b450f808f1445003612180150036001c0018a35000a1a54a0796c311e6024451540098056001e003800d1451001e0048043002209bc00480072d1e2e7a003c00904ce04044e283010012001c0068011000209bc5518b8b0a9a) (ReplayFast.packedGroup 0 0x900c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33905 : (runProg 6 (evenMask 217) (s33905,get4 s33905 0) p33905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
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
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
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
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 51] [30] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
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
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h68 h72 h76 h82 h86 h88 h90 h102 h106 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33905 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R (R (R Z6761 u68 68) u82 82) u116 116),(R u1 Z3 1)⟩,⟨Z969,(R Z4776 u72 72),(R Z7251 u82 82),Z969⟩,⟨Z1943,(R (R (R Z5542 u26 26) u90 90) u102 102),Z1943,Z1943⟩,⟨Z2665,(R Z6102 u82 82),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z227 65),Z3716,(R (R Z6874 u68 68) u108 108),(R u65 Z227 65)⟩,⟨Z1251,(R Z4891 u72 72),Z7589,Z1251⟩,⟨Z2095,Z5711,Z2095,Z2095⟩,⟨(R u49 Z2921 49),(R Z6276 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z496 76),Z3879,(R Z7013 u116 116),(R u76 Z496 76)⟩,⟨(R u86 Z1528 86),Z5189,Z7708,(R u86 Z1528 86)⟩,⟨(R Z2267 u12 12),(R (R Z5797 u102 102) u106 106),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6564 u118 118),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z717,Z4540,Z7129,Z717⟩,⟨Z1817,Z5307,(R Z7790 u108 108),Z1817⟩,⟨Z2454,(R (R Z5963 u68 68) u82 82),Z2454,Z2454⟩,⟨(R u63 Z3266 63),Z6672,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3595,(R Z6811 u68 68),(R u65 Z25 65)⟩,⟨(R u24 Z989 24),(R (R (R Z4815 u26 26) u72 72) u90 90),(R (R Z7273 u82 82) u108 108),(R u24 Z989 24)⟩,⟨Z2009,(R (R (R Z5559 u26 26) u90 90) u106 106),Z2009,Z2009⟩,⟨(R u113 Z2745 113),Z6155,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3745,Z6893,(R u86 Z281 86)⟩,⟨Z1375,Z5072,(R Z7613 u108 108),Z1375⟩,⟨Z2135,Z5738,Z2135,Z2135⟩,⟨Z2977,Z6346,Z2977,Z2977⟩⟩,⟨⟨(R u76 Z603 76),Z4148,(R Z7030 u108 108),(R u76 Z603 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5226 u26 26) u90 90) u102 102),Z7733,(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2340,(R Z5813 u102 102),Z2340,Z2340⟩,⟨Z3177,(R Z6591 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4596 u102 102) u106 106),Z7148,(R u79 Z745 79)⟩,⟨Z1833,Z5441,(R Z7808 u108 108),Z1833⟩,⟨(R u49 Z2510 49),(R Z6003 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3298 127),(R Z6696 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R Z6835 u68 68),(R u1 Z44 1)⟩,⟨(R u86 Z1110 86),(R Z4853 u72 72),(R (R Z7292 u82 82) u118 118),(R u86 Z1110 86)⟩,⟨Z2035,(R (R Z5577 u26 26) u90 90),Z2035,Z2035⟩,⟨(R u63 Z2815 63),(R Z6194 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u24 Z365 24),Z3793,Z6926,(R u24 Z365 24)⟩,⟨(R u76 Z1426 76),Z5138,Z7644,(R u76 Z1426 76)⟩,⟨Z2152,(R Z5759 u102 102),Z2152,Z2152⟩,⟨(R u63 Z3019 63),Z6472,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4371 u26 26) u90 90),(R (R Z7050 u82 82) u116 116),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5261 u106 106),(R Z7751 u116 116),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2358,Z5834,Z2358,Z2358⟩,⟨Z3219,(R Z6618 u116 116),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z768 15),(R Z4652 u106 106),(R Z7166 u108 108),(R u15 Z768 15)⟩,⟨Z1875,Z5495,(R Z7828 u118 118),Z1875⟩,⟨(R u113 Z2538 113),(R Z6026 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3355,(R Z6723 u68 68),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z160,Z3682,(R (R Z6854 u68 68) u118 118),Z160⟩,⟨(R Z1180 u88 88),(R (R Z4872 u72 72) u102 102),(R Z7392 u116 116),(R Z1180 u88 88)⟩,⟨Z2051,Z5638,Z2051,Z2051⟩,⟨Z2871,(R Z6219 u82 82),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z441 65),Z3848,Z6993,(R u65 Z441 65)⟩,⟨Z1478,(R Z5160 u102 102),(R (R Z7679 u108 108) u116 116),Z1478⟩,⟨(R Z2238 u108 108),Z5779,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3071,Z6542,Z3071,Z3071⟩⟩,⟨⟨Z697,(R (R Z4412 u26 26) u90 90),Z7101,Z697⟩,⟨Z1765,(R (R Z5278 u102 102) u106 106),(R Z7767 u116 116),Z1765⟩,⟨Z2390,Z5856,Z2390,Z2390⟩,⟨(R u127 Z3249 127),(R Z6647 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z887 u22 22),Z4704,(R Z7221 u82 82),(R Z887 u22 22)⟩,⟨Z1927,(R (R (R Z5525 u26 26) u90 90) u106 106),(R (R (R Z7846 u108 108) u116 116) u118 118),Z1927⟩,⟨(R u49 Z2595 49),Z6071,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3451,(R Z6742 u68 68),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3524,(R Z6769 u68 68),(R u1 Z7 1)⟩,⟨Z974,(R Z4782 u72 72),(R (R Z7255 u82 82) u118 118),Z974⟩,⟨Z1948,(R (R Z5547 u26 26) u90 90),Z1948,Z1948⟩,⟨Z2670,Z6130,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z238 65),Z3725,(R (R Z6878 u68 68) u116 116),(R u65 Z238 65)⟩,⟨Z1274,(R Z4895 u72 72),Z7597,Z1274⟩,⟨Z2105,Z5715,Z2105,Z2105⟩,⟨(R u113 Z2946 113),(R Z6288 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z529 15),Z3885,(R Z7017 u108 108),(R u15 Z529 15)⟩,⟨(R u86 Z1540 86),Z5211,(R Z7715 u116 116),(R u86 Z1540 86)⟩,⟨Z2303,(R (R Z5801 u102 102) u106 106),Z2303,Z2303⟩,⟨(R u63 Z3128 63),Z6571,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z721,(R Z4554 u102 102),(R Z7134 u116 116),Z721⟩,⟨Z1821,(R (R Z5418 u26 26) u90 90),(R (R Z7794 u116 116) u118 118),Z1821⟩,⟨Z2476,(R Z5970 u68 68),Z2476,Z2476⟩,⟨(R u63 Z3270 63),(R (R Z6679 u108 108) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3614,(R (R Z6815 u68 68) u116 116),(R u65 Z30 65)⟩,⟨(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R (R (R Z4819 u26 26) u72 72) u90 90) u106 106),(R (R Z7278 u82 82) u108 108),(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨Z2019,(R (R Z5563 u26 26) u90 90),Z2019,Z2019⟩,⟨Z2761,(R Z6160 u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u15 Z309 15),Z3758,(R Z6899 u118 118),(R u15 Z309 15)⟩,⟨Z1388,(R (R Z5104 u26 26) u90 90),(R Z7618 u108 108),Z1388⟩,⟨Z2140,Z5747,Z2140,Z2140⟩,⟨(R Z2989 u26 26),Z6426,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z4164 u106 106),(R (R Z7034 u116 116) u118 118),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1629,(R (R Z5230 u26 26) u90 90),(R Z7738 u116 116),Z1629⟩,⟨Z2345,(R Z5819 u106 106),Z2345,Z2345⟩,⟨Z3195,(R Z6596 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z749 79),(R Z4606 u102 102),(R Z7153 u108 108),(R u79 Z749 79)⟩,⟨Z1837,(R Z5457 u106 106),(R Z7812 u116 116),Z1837⟩,⟨(R u49 Z2522 49),(R (R Z6011 u68 68) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3318,(R (R Z6703 u116 116) u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,(R Z6841 u68 68),(R u65 Z70 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z4858 u72 72),Z7344,(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2039,(R (R Z5581 u26 26) u90 90),Z2039,Z2039⟩,⟨(R u127 Z2834 127),(R Z6199 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u24 Z372 24),Z3800,Z6972,(R u24 Z372 24)⟩,⟨(R u76 Z1430 76),Z5146,(R Z7649 u116 116),(R u76 Z1430 76)⟩,⟨Z2156,Z5764,Z2156,Z2156⟩,⟨(R u63 Z3036 63),Z6495,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4378 u26 26) u90 90),(R Z7063 u108 108),(R u79 Z658 79)⟩,⟨Z1712,Z5265,Z7755,Z1712⟩,⟨Z2362,(R Z5839 u106 106),Z2362,Z2362⟩,⟨Z3226,(R Z6623 u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4664 u106 106),(R (R Z7170 u116 116) u118 118),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1894,Z5506,(R Z7832 u118 118),Z1894⟩,⟨(R u49 Z2543 49),Z6031,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3375,(R Z6727 u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3689,(R (R Z6858 u68 68) u108 108),(R Z165 u12 12)⟩,⟨(R u24 Z1189 24),(R (R Z4876 u72 72) u106 106),(R Z7429 u108 108),(R u24 Z1189 24)⟩,⟨Z2061,Z5659,Z2061,Z2061⟩,⟨(R u24 Z2878 24),(R (R Z6224 u82 82) u116 116),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z450 65),Z3859,Z6997,(R u65 Z450 65)⟩,⟨Z1482,Z5166,(R Z7683 u118 118),Z1482⟩,⟨Z2244,Z5784,Z2244,Z2244⟩,⟨Z3086,Z6548,Z3086,Z3086⟩⟩,⟨⟨Z705,Z4428,Z7106,Z705⟩,⟨Z1786,(R Z5283 u102 102),(R Z7773 u116 116),Z1786⟩,⟨(R Z2398 u102 102),Z5860,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3253 127),(R Z6655 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z922,Z4720,(R Z7226 u82 82),Z922⟩,⟨Z1931,(R (R Z5530 u26 26) u90 90),(R Z7850 u116 116),Z1931⟩,⟨(R u49 Z2606 49),Z6080,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3458,(R (R Z6746 u68 68) u118 118),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3553,(R Z6783 u68 68),(R u1 Z15 1)⟩,⟨(R u24 Z981 24),(R Z4803 u72 72),(R Z7264 u82 82),(R u24 Z981 24)⟩,⟨Z1989,(R (R (R Z5551 u26 26) u90 90) u102 102),Z1989,Z1989⟩,⟨Z2700,Z6140,Z2700,Z2700⟩⟩,⟨⟨Z249,Z3730,(R (R Z6882 u68 68) u116 116),Z249⟩,⟨(R Z1286 u90 90),(R Z4901 u72 72),(R Z7602 u116 116),(R Z1286 u90 90)⟩,⟨Z2121,(R Z5721 u102 102),Z2121,Z2121⟩,⟨(R u113 Z2955 113),Z6311,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4008 u72 72),Z7021,(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1549 u90 90),Z5216,(R Z7721 u118 118),(R Z1549 u90 90)⟩,⟨Z2319,(R Z5805 u102 102),Z2319,Z2319⟩,⟨(R u127 Z3153 127),Z6580,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4568,Z7139,(R u15 Z730 15)⟩,⟨Z1825,(R (R (R Z5422 u26 26) u90 90) u102 102),(R Z7798 u108 108),Z1825⟩,⟨Z2494,(R Z5991 u68 68),Z2494,Z2494⟩,⟨(R u63 Z3274 63),(R Z6687 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R Z6822 u68 68),(R u1 Z36 1)⟩,⟨(R Z1045 u22 22),(R (R (R Z4823 u26 26) u72 72) u90 90),(R (R (R Z7284 u82 82) u108 108) u116 116),(R Z1045 u22 22)⟩,⟨Z2027,(R (R (R Z5568 u26 26) u90 90) u106 106),Z2027,Z2027⟩,⟨(R Z2775 u22 22),Z6168,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z343 79),Z3762,(R Z6908 u82 82),(R u79 Z343 79)⟩,⟨Z1393,(R (R (R Z5108 u26 26) u90 90) u106 106),(R Z7623 u108 108),Z1393⟩,⟨Z2144,Z5751,Z2144,Z2144⟩,⟨Z3002,Z6436,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4198 u26 26) u90 90),(R Z7040 u82 82),(R u15 Z619 15)⟩,⟨(R Z1654 u88 88),(R (R Z5234 u26 26) u90 90),Z7742,(R Z1654 u88 88)⟩,⟨Z2350,Z5823,Z2350,Z2350⟩,⟨Z3200,Z6603,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z753 79),(R Z4616 u102 102),Z7157,(R u79 Z753 79)⟩,⟨(R (R Z1866 u68 68) u108 108),Z5462,(R Z7817 u118 118),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2527 113),(R Z6016 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3324,(R Z6708 u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3665,(R (R Z6846 u68 68) u118 118),(R u1 Z92 1)⟩,⟨(R u24 Z1130 24),(R Z4862 u72 72),(R Z7359 u116 116),(R u24 Z1130 24)⟩,⟨Z2043,(R (R Z5585 u26 26) u90 90),Z2043,Z2043⟩,⟨(R u127 Z2846 127),(R Z6207 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3814,(R Z6977 u108 108),(R u1 Z411 1)⟩,⟨(R u76 Z1440 76),(R Z5150 u106 106),(R Z7662 u108 108),(R u76 Z1440 76)⟩,⟨Z2198,(R Z5771 u106 106),Z2198,Z2198⟩,⟨(R u127 Z3050 127),(R Z6524 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z677,(R (R (R Z4388 u26 26) u90 90) u102 102),Z7074,Z677⟩,⟨Z1735,(R Z5270 u106 106),(R Z7759 u108 108),Z1735⟩,⟨Z2366,(R Z5846 u106 106),Z2366,Z2366⟩,⟨(R u63 Z3234 63),Z6631,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4680,(R (R Z7183 u82 82) u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1912,(R (R (R Z5512 u26 26) u90 90) u102 102),(R Z7836 u108 108),Z1912⟩,⟨(R u49 Z2547 49),Z6040,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3393,(R (R Z6731 u68 68) u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3694,(R Z6862 u68 68),(R u1 Z200 1)⟩,⟨(R u24 Z1199 24),(R Z4881 u72 72),(R Z7458 u116 116),(R u24 Z1199 24)⟩,⟨(R Z2077 u102 102),(R Z5676 u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z6230 u82 82),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z466,Z3864,Z7001,Z466⟩,⟨Z1497,(R Z5174 u106 106),Z7691,Z1497⟩,⟨Z2250,(R (R Z5789 u102 102) u106 106),Z2250,Z2250⟩,⟨Z3094,Z6555,Z3094,Z3094⟩⟩,⟨⟨Z709,Z4515,Z7120,Z709⟩,⟨Z1791,(R Z5292 u106 106),(R Z7779 u116 116),Z1791⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5914,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),(R Z6662 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z948,(R (R Z4759 u72 72) u102 102),(R (R Z7233 u82 82) u108 108),Z948⟩,⟨Z1935,(R (R Z5534 u26 26) u90 90),Z1935,Z1935⟩,⟨(R u113 Z2632 113),Z6088,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3467,(R (R Z6752 u68 68) u82 82),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R Z6807 u68 68),(R u65 Z21 65)⟩,⟨Z985,(R Z4810 u72 72),(R (R Z7269 u82 82) u116 116),Z985⟩,⟨Z2002,(R (R (R Z5555 u26 26) u90 90) u102 102),Z2002,Z2002⟩,⟨(R u113 Z2738 113),Z6148,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z262,Z3738,Z6888,Z262⟩,⟨Z1364,Z5063,(R Z7607 u108 108),Z1364⟩,⟨(R Z2130 u106 106),(R Z5732 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2965,Z6336,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z555 79),(R Z4030 u72 72),Z7026,(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5222 u26 26) u90 90),(R Z7728 u118 118),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2329,(R Z5809 u102 102),Z2329,Z2329⟩,⟨(R u127 Z3164 127),Z6587,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4580,(R Z7143 u118 118),(R u15 Z741 15)⟩,⟨Z1829,(R (R Z5427 u26 26) u90 90),Z7802,Z1829⟩,⟨(R Z2503 u108 108),(R Z5996 u68 68),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3294 127),(R Z6691 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R Z6829 u68 68),(R u1 Z40 1)⟩,⟨(R u86 Z1052 86),(R (R Z4840 u72 72) u102 102),(R (R Z7288 u82 82) u118 118),(R u86 Z1052 86)⟩,⟨Z2031,(R (R Z5572 u26 26) u90 90),Z2031,Z2031⟩,⟨(R Z2779 u22 22),(R Z6174 u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z354,Z3767,(R (R Z6914 u82 82) u116 116),Z354⟩,⟨Z1403,(R (R Z5113 u26 26) u90 90),Z7629,Z1403⟩,⟨Z2148,(R Z5755 u102 102),Z2148,Z2148⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6443 u118 118),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z630 15),Z4238,(R Z7046 u82 82),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5249 u102 102),(R Z7746 u118 118),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2354,Z5828,Z2354,Z2354⟩,⟨Z3210,(R Z6611 u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z761 15),Z4628,Z7162,(R u15 Z761 15)⟩,⟨(R (R (R Z1870 u68 68) u108 108) u116 116),(R Z5473 u102 102),(R (R Z7824 u108 108) u116 116),(R (R (R Z1870 u68 68) u108 108) u116 116)⟩,⟨(R u113 Z2531 113),(R (R Z6020 u68 68) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3328,(R (R Z6714 u68 68) u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,(R Z6850 u68 68),(R u65 Z128 65)⟩,⟨Z1171,(R Z4866 u72 72),(R Z7380 u116 116),Z1171⟩,⟨Z2047,Z5604,Z2047,Z2047⟩,⟨(R u127 Z2852 127),(R (R Z6214 u82 82) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z429,Z3830,Z6986,Z429⟩,⟨Z1454,Z5155,(R Z7671 u118 118),Z1454⟩,⟨Z2230,Z5775,Z2230,Z2230⟩,⟨(R u127 Z3061 127),Z6536,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z690,(R (R Z4400 u26 26) u90 90),(R Z7080 u118 118),Z690⟩,⟨(R (R Z1759 u102 102) u106 106),Z5274,(R Z7763 u116 116),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2371,(R Z5852 u106 106),Z2371,Z2371⟩,⟨(R u63 Z3239 63),Z6639,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4692,(R Z7217 u82 82),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1922 u102 102),(R (R Z5520 u26 26) u90 90),(R Z7842 u118 118),(R Z1922 u102 102)⟩,⟨(R u49 Z2551 49),Z6063,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3413,(R Z6738 u68 68),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3701,(R (R Z6869 u68 68) u108 108),(R u1 Z213 1)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R (R Z4886 u72 72) u106 106),(R Z7483 u116 116),(R u24 (R Z1204 u22 22) 24)⟩,⟨(R Z2081 u72 72),Z5698,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨Z2912,Z6256,Z2912,Z2912⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3874,Z7009,(R (R Z483 u12 12) u26 26)⟩,⟨Z1504,Z5179,(R Z7695 u118 118),Z1504⟩,⟨Z2259,(R Z5793 u102 102),Z2259,Z2259⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6559 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z713,(R Z4528 u106 106),Z7124,Z713⟩,⟨Z1812,(R Z5297 u106 106),Z7786,Z1812⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5955 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3261 127),(R Z6667 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z964,(R (R (R Z4770 u26 26) u72 72) u90 90),(R Z7244 u82 82),Z964⟩,⟨Z1939,(R (R Z5538 u26 26) u90 90),Z1939,Z1939⟩,⟨(R u113 Z2636 113),(R Z6095 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3493,(R (R Z6756 u68 68) u82 82),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,(R (R (R Z6762 u68 68) u82 82) u118 118),(R u1 Z4 1)⟩,⟨Z970,(R (R Z4777 u72 72) u106 106),(R (R Z7252 u82 82) u108 108),Z970⟩,⟨Z1944,(R (R Z5543 u26 26) u90 90),Z1944,Z1944⟩,⟨Z2666,(R Z6103 u82 82),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z232 65),Z3718,(R (R (R Z6875 u68 68) u108 108) u116 116),(R u65 Z232 65)⟩,⟨Z1254,(R Z4892 u72 72),Z7590,Z1254⟩,⟨Z2096,Z5712,Z2096,Z2096⟩,⟨(R u49 Z2932 49),Z6280,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3880,(R Z7014 u118 118),(R (R Z510 u90 90) u106 106)⟩,⟨(R u86 Z1534 86),Z5190,(R Z7710 u118 118),(R u86 Z1534 86)⟩,⟨(R Z2268 u12 12),(R (R Z5798 u102 102) u106 106),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6566,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z718,Z4544,Z7131,Z718⟩,⟨Z1818,Z5308,(R Z7791 u116 116),Z1818⟩,⟨Z2465,(R (R Z5964 u68 68) u82 82),Z2465,Z2465⟩,⟨(R u63 Z3267 63),(R Z6675 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,(R Z6812 u68 68),(R u65 Z27 65)⟩,⟨Z990,(R (R (R Z4816 u26 26) u72 72) u90 90),(R (R Z7275 u82 82) u116 116),Z990⟩,⟨Z2010,(R (R Z5560 u26 26) u90 90),Z2010,Z2010⟩,⟨(R Z2750 u118 118),Z6156,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u86 Z290 86),Z3746,Z6894,(R u86 Z290 86)⟩,⟨Z1376,(R (R Z5088 u26 26) u90 90),Z7614,Z1376⟩,⟨Z2137,Z5739,Z2137,Z2137⟩,⟨Z2986,Z6410,Z2986,Z2986⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4152,(R Z7031 u116 116),(R u76 (R Z612 u68 68) 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5227 u26 26) u90 90),Z7734,(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2342,(R Z5814 u102 102),Z2342,Z2342⟩,⟨Z3182,(R Z6592 u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z746 79),(R Z4600 u102 102),(R Z7149 u116 116),(R u79 Z746 79)⟩,⟨Z1834,(R Z5445 u102 102),(R (R Z7809 u108 108) u116 116),Z1834⟩,⟨(R u49 Z2511 49),(R Z6006 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3299 127),Z6699,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R (R Z6836 u68 68) u116 116),(R u1 Z45 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4855 u72 72),Z7322,(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2036,(R (R Z5578 u26 26) u90 90),Z2036,Z2036⟩,⟨(R u63 Z2823 63),(R Z6195 u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z366,Z3794,Z6931,Z366⟩,⟨Z1427,(R Z5139 u102 102),Z7645,Z1427⟩,⟨Z2153,(R Z5761 u106 106),Z2153,Z2153⟩,⟨(R u63 Z3023 63),(R Z6476 u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4372 u26 26) u90 90),(R (R Z7051 u82 82) u118 118),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5262,(R Z7752 u118 118),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2359,Z5835,Z2359,Z2359⟩,⟨Z3222,(R Z6619 u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4656 u106 106),(R Z7167 u116 116),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1885,Z5496,Z7829,Z1885⟩,⟨(R u113 Z2540 113),(R Z6027 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3357,(R Z6724 u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3683,(R Z6855 u68 68),(R Z162 u12 12)⟩,⟨Z1181,(R (R Z4873 u72 72) u102 102),Z7394,Z1181⟩,⟨Z2052,Z5653,Z2052,Z2052⟩,⟨(R u24 Z2872 24),(R Z6220 u82 82),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z446 65),Z3849,Z6994,(R u65 Z446 65)⟩,⟨Z1479,(R Z5161 u102 102),(R (R Z7680 u108 108) u118 118),Z1479⟩,⟨(R Z2240 u108 108),Z5780,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3074,Z6543,Z3074,Z3074⟩⟩,⟨⟨Z702,(R (R Z4413 u26 26) u90 90),(R Z7102 u108 108),Z702⟩,⟨Z1770,(R Z5279 u102 102),(R Z7768 u118 118),Z1770⟩,⟨(R (R Z2395 u102 102) u106 106),Z5857,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3250 127),(R Z6648 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z888 u26 26),Z4708,(R (R Z7222 u82 82) u108 108),(R Z888 u26 26)⟩,⟨Z1928,(R (R Z5526 u26 26) u90 90),(R (R Z7847 u108 108) u116 116),Z1928⟩,⟨(R u49 Z2596 49),Z6075,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3452,(R (R Z6743 u68 68) u108 108),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3525,(R Z6771 u68 68),(R u1 Z8 1)⟩,⟨(R u24 Z976 24),(R Z4783 u72 72),(R Z7257 u82 82),(R u24 Z976 24)⟩,⟨Z1950,(R (R Z5548 u26 26) u90 90),Z1950,Z1950⟩,⟨Z2671,Z6131,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z239 65),Z3726,(R (R Z6879 u68 68) u118 118),(R u65 Z239 65)⟩,⟨(R Z1282 u90 90),(R Z4898 u72 72),Z7599,(R Z1282 u90 90)⟩,⟨Z2107,Z5716,Z2107,Z2107⟩,⟨(R u113 Z2947 113),Z6292,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3886,Z7018,(R u15 Z531 15)⟩,⟨(R u86 Z1541 86),Z5212,(R Z7716 u118 118),(R u86 Z1541 86)⟩,⟨Z2304,(R Z5802 u102 102),Z2304,Z2304⟩,⟨(R u63 Z3140 63),Z6572,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z722,(R Z4556 u102 102),(R Z7135 u118 118),Z722⟩,⟨Z1822,(R (R Z5419 u26 26) u90 90),(R Z7795 u116 116),Z1822⟩,⟨Z2477,(R Z5978 u68 68),Z2477,Z2477⟩,⟨(R u63 Z3271 63),(R (R Z6680 u108 108) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,(R Z6817 u68 68),(R u65 Z32 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z4820 u26 26) u72 72) u90 90),(R (R Z7280 u82 82) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2022,(R (R Z5564 u26 26) u90 90),Z2022,Z2022⟩,⟨Z2764,(R Z6163 u118 118),Z2764,Z2764⟩⟩,⟨⟨(R u15 Z320 15),Z3759,Z6900,(R u15 Z320 15)⟩,⟨Z1389,(R (R Z5105 u26 26) u90 90),Z7619,Z1389⟩,⟨Z2141,Z5748,Z2141,Z2141⟩,⟨(R Z2990 u26 26),Z6428,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z4168,(R Z7035 u116 116),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1644,(R (R Z5231 u26 26) u90 90),(R Z7739 u118 118),Z1644⟩,⟨Z2347,(R Z5820 u106 106),Z2347,Z2347⟩,⟨Z3196,Z6598,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z750 79),(R Z4610 u102 102),Z7154,(R u79 Z750 79)⟩,⟨Z1838,Z5458,(R Z7813 u118 118),Z1838⟩,⟨(R u49 Z2524 49),(R (R Z6012 u68 68) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R (R Z6704 u116 116) u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3651,(R (R Z6843 u68 68) u108 108),(R (R Z87 u68 68) u82 82)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R Z4859 u72 72) u102 102),Z7347,(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2040,(R (R Z5582 u26 26) u90 90),Z2040,Z2040⟩,⟨(R u127 Z2837 127),(R Z6200 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z375,Z3810,Z6974,Z375⟩,⟨(R u76 Z1437 76),Z5147,(R Z7650 u118 118),(R u76 Z1437 76)⟩,⟨Z2189,Z5766,Z2189,Z2189⟩,⟨(R u63 Z3037 63),Z6499,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4379 u26 26) u90 90),(R Z7065 u116 116),(R u79 Z660 79)⟩,⟨Z1723,Z5266,(R Z7756 u116 116),Z1723⟩,⟨Z2363,(R Z5840 u106 106),Z2363,Z2363⟩,⟨(R Z3227 u118 118),(R Z6624 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4668 u106 106),(R Z7171 u116 116),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1896,(R (R Z5509 u26 26) u90 90),(R Z7833 u108 108),Z1896⟩,⟨(R u49 Z2544 49),(R Z6034 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3378,(R (R Z6728 u68 68) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3690,(R Z6859 u68 68),(R Z166 u12 12)⟩,⟨(R u24 Z1190 24),(R Z4877 u72 72),Z7444,(R u24 Z1190 24)⟩,⟨Z2062,Z5661,Z2062,Z2062⟩,⟨Z2880,(R (R Z6226 u82 82) u118 118),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z452 65),Z3860,(R Z6998 u116 116),(R u65 Z452 65)⟩,⟨Z1494,Z5167,Z7688,Z1494⟩,⟨Z2245,Z5785,Z2245,Z2245⟩,⟨Z3087,(R Z6551 u108 108),Z3087,Z3087⟩⟩,⟨⟨Z706,Z4458,(R Z7113 u108 108),Z706⟩,⟨Z1787,(R Z5284 u102 102),(R Z7774 u118 118),Z1787⟩,⟨(R (R Z2399 u102 102) u106 106),Z5861,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3254 127),(R Z6656 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z938,Z4732,(R Z7228 u82 82),Z938⟩,⟨Z1932,(R (R Z5531 u26 26) u90 90),(R Z7851 u118 118),Z1932⟩,⟨(R u49 Z2607 49),(R Z6083 u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3460,(R Z6747 u68 68),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3559,(R Z6784 u68 68),(R u1 Z18 1)⟩,⟨(R u24 Z982 24),(R (R Z4804 u72 72) u102 102),(R Z7265 u82 82),(R u24 Z982 24)⟩,⟨Z1990,(R (R (R (R Z5552 u26 26) u90 90) u102 102) u106 106),Z1990,Z1990⟩,⟨(R u49 Z2706 49),Z6143,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z251,Z3732,(R (R Z6883 u68 68) u118 118),Z251⟩,⟨Z1287,(R Z4902 u72 72),Z7604,Z1287⟩,⟨Z2122,(R Z5722 u102 102),Z2122,Z2122⟩,⟨(R u113 Z2956 113),Z6314,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4014 u72 72) u102 102),(R Z7022 u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1553,Z5218,(R (R Z7724 u108 108) u116 116),Z1553⟩,⟨Z2326,(R Z5806 u102 102),Z2326,Z2326⟩,⟨(R u127 Z3154 127),(R Z6582 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4572,(R Z7140 u108 108),(R u15 Z731 15)⟩,⟨Z1826,(R (R Z5423 u26 26) u90 90),Z7799,Z1826⟩,⟨Z2495,(R Z5992 u68 68),Z2495,Z2495⟩,⟨(R u127 Z3291 127),(R Z6688 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R (R Z6824 u68 68) u108 108),(R u1 Z37 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z4824 u26 26) u72 72) u90 90),(R (R (R Z7285 u82 82) u108 108) u118 118),(R Z1046 u22 22)⟩,⟨Z2028,(R (R (R Z5569 u26 26) u90 90) u106 106),Z2028,Z2028⟩,⟨(R Z2776 u22 22),(R Z6170 u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z344 79),Z3763,(R Z6909 u82 82),(R u79 Z344 79)⟩,⟨Z1394,(R (R Z5109 u26 26) u90 90),(R (R Z7624 u108 108) u116 116),Z1394⟩,⟨Z2145,Z5752,Z2145,Z2145⟩,⟨(R Z3012 u106 106),(R Z6438 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4200 u26 26) u90 90),(R Z7042 u82 82),(R u15 Z620 15)⟩,⟨(R Z1656 u88 88),Z5237,(R Z7743 u108 108),(R Z1656 u88 88)⟩,⟨Z2351,Z5824,Z2351,Z2351⟩,⟨Z3201,Z6604,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z754 79),(R Z4619 u102 102),(R Z7158 u108 108),(R u79 Z754 79)⟩,⟨(R (R Z1867 u68 68) u116 116),(R Z5464 u102 102),(R Z7818 u108 108),(R (R Z1867 u68 68) u116 116)⟩,⟨(R u113 Z2528 113),(R (R Z6017 u68 68) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3325,(R Z6710 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3666,(R Z6847 u68 68),(R u1 Z104 1)⟩,⟨(R u24 Z1132 24),(R Z4863 u72 72),(R Z7367 u116 116),(R u24 Z1132 24)⟩,⟨Z2044,(R (R Z5586 u26 26) u90 90),Z2044,Z2044⟩,⟨(R u127 Z2847 127),(R Z6210 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3817,Z6978,(R u1 Z414 1)⟩,⟨(R Z1442 u90 90),Z5151,(R Z7665 u118 118),(R Z1442 u90 90)⟩,⟨Z2212,(R Z5772 u106 106),Z2212,Z2212⟩,⟨(R u127 Z3051 127),(R Z6527 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z683,(R (R Z4392 u26 26) u90 90),Z7075,Z683⟩,⟨Z1736,Z5271,(R (R Z7760 u108 108) u116 116),Z1736⟩,⟨Z2367,(R Z5847 u106 106),Z2367,Z2367⟩,⟨(R u63 Z3235 63),Z6632,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4682,(R (R Z7185 u82 82) u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1918 u102 102),(R (R (R Z5514 u26 26) u90 90) u106 106),(R Z7837 u116 116),(R Z1918 u102 102)⟩,⟨(R u49 Z2548 49),Z6052,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3395,(R Z6733 u68 68),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3696,(R (R Z6864 u68 68) u108 108),(R u1 Z201 1)⟩,⟨(R u24 Z1200 24),(R Z4882 u72 72),(R Z7471 u116 116),(R u24 Z1200 24)⟩,⟨(R (R Z2078 u72 72) u102 102),Z5683,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6231 u82 82),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3866,(R Z7004 u108 108),(R (R Z480 u12 12) u26 26)⟩,⟨Z1499,(R Z5176 u106 106),(R Z7692 u108 108),Z1499⟩,⟨Z2253,(R Z5790 u102 102),Z2253,Z2253⟩,⟨Z3096,Z6556,Z3096,Z3096⟩⟩,⟨⟨Z710,Z4516,Z7121,Z710⟩,⟨Z1796,(R Z5294 u106 106),(R Z7780 u118 118),Z1796⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5915,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3258 127),(R Z6663 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z949,(R Z4764 u72 72),(R Z7234 u82 82),Z949⟩,⟨Z1936,(R (R (R Z5535 u26 26) u90 90) u106 106),Z1936,Z1936⟩,⟨(R u113 Z2633 113),(R Z6090 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3488,(R (R Z6753 u68 68) u82 82),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R Z6808 u68 68),(R u65 Z22 65)⟩,⟨Z986,(R Z4811 u72 72),(R (R Z7270 u82 82) u118 118),Z986⟩,⟨Z2004,(R (R (R Z5556 u26 26) u90 90) u102 102),Z2004,Z2004⟩,⟨(R u113 Z2739 113),(R Z6150 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3739,Z6889,(R Z268 u22 22)⟩,⟨Z1366,(R Z5064 u102 102),(R Z7609 u116 116),Z1366⟩,⟨(R Z2131 u106 106),(R Z5735 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2966,(R Z6340 u116 116),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z556 79),(R Z4034 u72 72),(R Z7027 u108 108),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5223 u26 26) u90 90),Z7729,(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2330,(R Z5810 u102 102),Z2330,Z2330⟩,⟨(R u127 Z3165 127),Z6588,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4584,Z7144,(R u79 Z742 79)⟩,⟨Z1830,(R (R Z5428 u26 26) u90 90),(R Z7805 u116 116),Z1830⟩,⟨Z2504,(R Z5998 u68 68),Z2504,Z2504⟩,⟨(R u127 Z3295 127),(R Z6692 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R Z6830 u68 68),(R u1 Z41 1)⟩,⟨(R u86 Z1053 86),(R Z4849 u72 72),(R Z7289 u82 82),(R u86 Z1053 86)⟩,⟨Z2032,(R (R Z5573 u26 26) u90 90),Z2032,Z2032⟩,⟨Z2806,(R Z6175 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u24 Z356 24),Z3771,(R (R Z6915 u82 82) u118 118),(R u24 Z356 24)⟩,⟨Z1412,(R (R Z5114 u26 26) u90 90),(R Z7631 u116 116),Z1412⟩,⟨Z2149,(R Z5756 u102 102),Z2149,Z2149⟩,⟨(R (R Z3016 u90 90) u106 106),Z6446,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z634 15),Z4242,(R Z7047 u82 82),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5254,Z7747,(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2355,Z5829,Z2355,Z2355⟩,⟨Z3213,(R Z6612 u108 108),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z762 15),Z4634,(R Z7163 u108 108),(R u15 Z762 15)⟩,⟨Z1871,Z5486,(R (R Z7825 u108 108) u118 118),Z1871⟩,⟨(R u113 Z2533 113),(R (R Z6022 u68 68) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3351,(R Z6719 u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3675,(R (R Z6851 u68 68) u108 108),(R u65 Z129 65)⟩,⟨(R Z1176 u88 88),(R (R Z4868 u72 72) u102 102),(R Z7381 u118 118),(R Z1176 u88 88)⟩,⟨Z2048,Z5606,Z2048,Z2048⟩,⟨Z2855,(R (R Z6215 u82 82) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z434 65),Z3842,(R Z6987 u108 108),(R u65 Z434 65)⟩,⟨Z1465,(R Z5157 u102 102),Z7672,Z1465⟩,⟨Z2235,Z5776,Z2235,Z2235⟩,⟨(R u127 Z3062 127),Z6538,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z693,(R (R Z4408 u26 26) u90 90),Z7098,Z693⟩,⟨(R (R Z1760 u102 102) u106 106),Z5275,(R Z7764 u118 118),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2377,Z5853,Z2377,Z2377⟩,⟨(R u63 Z3244 63),Z6640,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4694,(R Z7218 u82 82),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,(R (R Z5521 u26 26) u90 90),(R (R Z7843 u108 108) u116 116),Z1923⟩,⟨(R u113 Z2575 113),Z6064,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3417,(R Z6739 u68 68),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3703,(R (R Z6871 u68 68) u116 116),(R u65 Z221 65)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R Z4887 u72 72) u106 106),(R (R Z7486 u116 116) u118 118),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R (R Z2082 u72 72) u102 102),Z5707,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u49 Z2914 49),Z6264,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z484 u26 26),Z3875,Z7010,(R Z484 u26 26)⟩,⟨Z1510,Z5183,Z7696,Z1510⟩,⟨Z2263,(R Z5794 u102 102),Z2263,Z2263⟩,⟨(R Z3119 u116 116),(R Z6560 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z714,Z4532,(R Z7125 u116 116),Z714⟩,⟨Z1813,Z5299,(R Z7787 u108 108),Z1813⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5956 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),(R Z6668 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z965,(R Z4773 u72 72),(R (R Z7245 u82 82) u116 116),Z965⟩,⟨Z1940,(R (R Z5539 u26 26) u90 90),Z1940,Z1940⟩,⟨(R Z2645 u116 116),(R Z6096 u118 118),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3495,(R (R Z6757 u68 68) u82 82),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,(R (R Z6763 u68 68) u82 82),(R u1 Z5 1)⟩,⟨(R u24 Z971 24),(R Z4780 u72 72),(R Z7253 u82 82),(R u24 Z971 24)⟩,⟨Z1945,(R (R (R Z5544 u26 26) u90 90) u106 106),Z1945,Z1945⟩,⟨Z2668,Z6117,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z233 65),Z3719,(R (R (R Z6876 u68 68) u108 108) u118 118),(R u65 Z233 65)⟩,⟨(R Z1259 u26 26),(R Z4893 u72 72),Z7591,(R Z1259 u26 26)⟩,⟨Z2102,Z5713,Z2102,Z2102⟩,⟨(R u113 Z2940 113),(R Z6282 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z512,Z3881,Z7015,Z512⟩,⟨(R u86 Z1535 86),Z5192,(R Z7713 u108 108),(R u86 Z1535 86)⟩,⟨Z2295,(R (R Z5799 u102 102) u106 106),Z2295,Z2295⟩,⟨Z3124,Z6567,Z3124,Z3124⟩⟩,⟨⟨Z719,Z4548,(R Z7132 u108 108),Z719⟩,⟨Z1819,Z5310,(R Z7792 u118 118),Z1819⟩,⟨Z2466,(R Z5966 u68 68),Z2466,Z2466⟩,⟨(R u63 Z3268 63),(R Z6676 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3602,(R (R Z6813 u68 68) u108 108),(R u65 Z28 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R (R Z4817 u26 26) u72 72) u90 90) u102 102),(R (R Z7276 u82 82) u118 118),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2015,(R (R Z5561 u26 26) u90 90),Z2015,Z2015⟩,⟨Z2755,(R Z6158 u116 116),Z2755,Z2755⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3749,(R Z6896 u108 108),(R (R Z295 u72 72) u102 102)⟩,⟨Z1381,(R (R Z5102 u26 26) u90 90),(R Z7615 u116 116),Z1381⟩,⟨Z2138,Z5740,Z2138,Z2138⟩,⟨(R Z2987 u26 26),Z6411,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z4156 u102 102),(R Z7032 u118 118),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1606,(R (R (R Z5228 u26 26) u90 90) u106 106),(R Z7736 u108 108),Z1606⟩,⟨Z2343,(R Z5817 u106 106),Z2343,Z2343⟩,⟨Z3188,(R Z6594 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z747 79),(R Z4602 u102 102),(R Z7150 u118 118),(R u79 Z747 79)⟩,⟨Z1835,Z5454,(R (R Z7810 u108 108) u118 118),Z1835⟩,⟨(R u49 Z2514 49),(R Z6007 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3300 127),Z6700,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,(R Z6839 u68 68),(R u65 Z66 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z4856 u72 72),(R Z7338 u108 108),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2037,(R (R Z5579 u26 26) u90 90),Z2037,Z2037⟩,⟨(R u63 Z2824 63),(R Z6196 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u24 Z369 24),Z3797,Z6964,(R u24 Z369 24)⟩,⟨(R u76 Z1428 76),(R Z5141 u106 106),(R Z7647 u108 108),(R u76 Z1428 76)⟩,⟨Z2154,Z5762,Z2154,Z2154⟩,⟨(R u63 Z3024 63),(R Z6488 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4376 u26 26) u90 90),(R Z7052 u82 82),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5263,Z7753,(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2360,Z5836,Z2360,Z2360⟩,⟨(R Z3224 u118 118),(R Z6620 u116 116),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4658 u106 106),(R Z7168 u118 118),(R u79 Z787 79)⟩,⟨Z1892,Z5497,(R (R Z7830 u116 116) u118 118),Z1892⟩,⟨Z2541,(R Z6028 u68 68),Z2541,Z2541⟩,⟨Z3359,(R Z6725 u68 68),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3684,(R Z6856 u68 68),(R Z163 u12 12)⟩,⟨(R u24 Z1187 24),(R (R Z4874 u72 72) u102 102),Z7413,(R u24 Z1187 24)⟩,⟨Z2053,(R Z5654 u102 102),Z2053,Z2053⟩,⟨(R u24 Z2874 24),(R (R Z6222 u82 82) u116 116),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u65 Z447 65),Z3854,Z6995,(R u65 Z447 65)⟩,⟨Z1480,(R Z5163 u102 102),(R Z7681 u108 108),Z1480⟩,⟨Z2241,Z5781,Z2241,Z2241⟩,⟨Z3083,Z6546,Z3083,Z3083⟩⟩,⟨⟨Z703,(R (R Z4415 u26 26) u90 90),Z7103,Z703⟩,⟨Z1774,(R Z5281 u102 102),(R Z7771 u108 108),Z1774⟩,⟨(R (R Z2396 u102 102) u106 106),Z5858,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3251 127),Z6651,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z4710,(R Z7223 u82 82),(R (R Z889 u22 22) u26 26)⟩,⟨Z1929,(R (R Z5528 u26 26) u90 90),(R (R Z7848 u108 108) u118 118),Z1929⟩,⟨(R u49 Z2597 49),Z6078,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3455,(R Z6744 u68 68),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3546,(R (R Z6776 u68 68) u116 116),(R u1 Z9 1)⟩,⟨(R u24 Z977 24),(R (R (R Z4799 u26 26) u72 72) u90 90),(R (R Z7260 u82 82) u108 108),(R u24 Z977 24)⟩,⟨Z1977,(R (R Z5549 u26 26) u90 90),Z1977,Z1977⟩,⟨Z2672,Z6135,Z2672,Z2672⟩⟩,⟨⟨Z244,Z3727,(R Z6880 u68 68),Z244⟩,⟨(R Z1283 u90 90),(R Z4899 u72 72),(R Z7600 u108 108),(R Z1283 u90 90)⟩,⟨Z2108,(R Z5717 u102 102),Z2108,Z2108⟩,⟨(R u113 Z2952 113),Z6298,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z3994 u26 26) u72 72) u90 90),(R Z7019 u116 116),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1542,(R Z5213 u102 102),Z7717,Z1542⟩,⟨Z2317,(R Z5803 u102 102),Z2317,Z2317⟩,⟨(R u127 Z3151 127),Z6578,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z723,Z4560,Z7136,Z723⟩,⟨Z1823,(R (R Z5420 u26 26) u90 90),(R Z7796 u118 118),Z1823⟩,⟨Z2478,(R Z5980 u68 68),Z2478,Z2478⟩,⟨(R u63 Z3272 63),(R (R Z6683 u108 108) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,(R Z6819 u68 68),(R u65 Z34 65)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R Z4821 u26 26) u72 72) u90 90),(R Z7282 u82 82),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2024,(R (R (R Z5566 u26 26) u90 90) u106 106),Z2024,Z2024⟩,⟨Z2765,Z6166,Z2765,Z2765⟩⟩,⟨⟨(R u79 Z340 79),Z3760,(R Z6905 u82 82),(R u79 Z340 79)⟩,⟨Z1390,(R (R (R Z5106 u26 26) u90 90) u102 102),(R Z7620 u116 116),Z1390⟩,⟨Z2142,Z5749,Z2142,Z2142⟩,⟨(R Z2991 u26 26),(R Z6431 u108 108),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z4173,(R Z7036 u118 118),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1645,(R (R Z5232 u26 26) u90 90),Z7740,Z1645⟩,⟨Z2348,(R Z5821 u106 106),Z2348,Z2348⟩,⟨Z3197,Z6599,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z751 79),(R Z4611 u102 102),(R Z7155 u116 116),(R u79 Z751 79)⟩,⟨Z1845,Z5460,(R (R Z7815 u116 116) u118 118),Z1845⟩,⟨(R u113 Z2525 113),(R Z6014 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3322,(R Z6706 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,Z3661,(R Z6844 u68 68),Z88⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z4860 u72 72),Z7353,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2041,(R (R Z5583 u26 26) u90 90),Z2041,Z2041⟩,⟨(R u127 Z2840 127),(R Z6202 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z406,Z3811,Z6975,Z406⟩,⟨Z1438,(R Z5148 u102 102),(R Z7655 u108 108),Z1438⟩,⟨Z2191,(R Z5768 u106 106),Z2191,Z2191⟩,⟨(R u127 Z3045 127),(R Z6515 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z669,(R (R Z4380 u26 26) u90 90),Z7069,Z669⟩,⟨Z1733,Z5267,(R Z7757 u118 118),Z1733⟩,⟨Z2364,(R Z5843 u106 106),Z2364,Z2364⟩,⟨(R Z3228 u118 118),Z6627,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4672 u106 106),(R Z7172 u118 118),(R u79 Z794 79)⟩,⟨Z1897,(R (R Z5510 u26 26) u90 90),(R (R Z7834 u108 108) u116 116),Z1897⟩,⟨(R u49 Z2545 49),(R Z6035 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3380,(R (R Z6729 u68 68) u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3691,(R (R Z6860 u68 68) u116 116),(R Z167 u12 12)⟩,⟨(R u24 Z1191 24),(R Z4878 u72 72),(R Z7448 u108 108),(R u24 Z1191 24)⟩,⟨Z2064,(R Z5672 u102 102),Z2064,Z2064⟩,⟨(R (R Z2906 u116 116) u118 118),(R (R Z6227 u82 82) u118 118),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨Z455,Z3861,(R Z6999 u118 118),Z455⟩,⟨Z1495,Z5168,Z7689,Z1495⟩,⟨Z2247,Z5786,Z2247,Z2247⟩,⟨Z3091,(R Z6552 u108 108),Z3091,Z3091⟩⟩,⟨⟨Z707,Z4472,Z7118,Z707⟩,⟨Z1788,Z5288,Z7775,Z1788⟩,⟨(R (R Z2400 u102 102) u106 106),Z5864,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3255 127),Z6659,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z940,(R (R (R Z4754 u26 26) u72 72) u90 90),(R Z7229 u82 82),Z940⟩,⟨Z1933,(R (R Z5532 u26 26) u90 90),(R (R Z7852 u116 116) u118 118),Z1933⟩,⟨(R u49 Z2609 49),(R Z6084 u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3462,(R (R Z6748 u68 68) u82 82),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R (R Z6788 u68 68) u108 108),(R u65 Z19 65)⟩,⟨(R u24 Z983 24),(R (R Z4806 u72 72) u106 106),(R (R Z7267 u82 82) u108 108),(R u24 Z983 24)⟩,⟨Z1999,(R (R (R Z5553 u26 26) u90 90) u102 102),Z1999,Z1999⟩,⟨(R u49 Z2707 49),Z6146,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z256,Z3733,(R Z6884 u82 82),Z256⟩,⟨Z1341,(R (R Z5059 u26 26) u90 90),Z7605,Z1341⟩,⟨Z2125,(R Z5723 u102 102),Z2125,Z2125⟩,⟨(R u113 Z2958 113),Z6318,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4018 u72 72),(R Z7024 u116 116),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5219,(R (R Z7725 u108 108) u118 118),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2327,(R Z5807 u102 102),Z2327,Z2327⟩,⟨(R u127 Z3162 127),(R Z6583 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4574,Z7141,(R u15 Z732 15)⟩,⟨Z1827,(R (R (R Z5424 u26 26) u90 90) u106 106),(R Z7800 u116 116),Z1827⟩,⟨(R Z2501 u108 108),(R Z5994 u68 68),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3292 127),(R Z6689 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R (R Z6826 u68 68) u116 116),(R u1 Z38 1)⟩,⟨(R Z1048 u22 22),(R (R (R Z4825 u26 26) u72 72) u90 90),(R (R Z7286 u82 82) u108 108),(R Z1048 u22 22)⟩,⟨Z2029,(R (R (R Z5570 u26 26) u90 90) u106 106),Z2029,Z2029⟩,⟨(R Z2777 u22 22),(R Z6171 u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u79 Z346 79),Z3764,(R Z6910 u82 82),(R u79 Z346 79)⟩,⟨Z1399,(R (R Z5111 u26 26) u90 90),(R Z7626 u108 108),Z1399⟩,⟨Z2146,(R Z5753 u102 102),Z2146,Z2146⟩,⟨(R Z3013 u90 90),(R Z6440 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z621 15),Z4212,(R Z7044 u82 82),(R u15 Z621 15)⟩,⟨(R Z1657 u88 88),Z5247,Z7744,(R Z1657 u88 88)⟩,⟨Z2352,Z5826,Z2352,Z2352⟩,⟨Z3203,Z6607,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z757 79),(R Z4620 u102 102),Z7159,(R u79 Z757 79)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),Z5468,(R Z7820 u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R u113 Z2529 113),(R (R Z6018 u68 68) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3326,(R Z6711 u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3670,(R Z6848 u68 68),(R u65 Z126 65)⟩,⟨Z1167,(R Z4864 u72 72),(R Z7374 u116 116),Z1167⟩,⟨Z2045,(R Z5589 u102 102),Z2045,Z2045⟩,⟨(R u127 Z2849 127),(R Z6211 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3823,(R Z6980 u118 118),(R u1 Z415 1)⟩,⟨Z1447,Z5152,(R Z7668 u108 108),Z1447⟩,⟨Z2214,(R Z5773 u106 106),Z2214,Z2214⟩,⟨(R u127 Z3056 127),Z6534,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z688,(R (R (R Z4395 u26 26) u90 90) u106 106),(R Z7077 u108 108),Z688⟩,⟨Z1737,Z5272,(R (R Z7761 u108 108) u118 118),Z1737⟩,⟨Z2368,(R Z5848 u106 106),Z2368,Z2368⟩,⟨(R u63 Z3237 63),(R Z6635 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4684,(R Z7187 u82 82),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1919 u102 102),(R (R Z5515 u26 26) u90 90),Z7839,(R Z1919 u102 102)⟩,⟨(R u49 Z2549 49),Z6055,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3403,(R Z6735 u68 68),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3697,(R (R Z6866 u68 68) u116 116),(R u1 Z206 1)⟩,⟨(R u24 Z1201 24),(R (R Z4883 u72 72) u106 106),(R Z7479 u108 108),(R u24 Z1201 24)⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z5692 u106 106),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6232 u82 82),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R Z481 u12 12),Z3868,(R Z7006 u116 116),(R Z481 u12 12)⟩,⟨Z1500,(R Z5177 u106 106),Z7693,Z1500⟩,⟨Z2254,(R Z5791 u102 102),Z2254,Z2254⟩,⟨Z3101,(R Z6557 u116 116),Z3101,Z3101⟩⟩,⟨⟨Z711,(R Z4520 u102 102),Z7122,Z711⟩,⟨Z1799,(R Z5295 u106 106),(R Z7782 u108 108),Z1799⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5947 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),(R Z6664 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z950,(R Z4767 u72 72),(R (R Z7235 u82 82) u116 116),Z950⟩,⟨Z1937,(R (R Z5536 u26 26) u90 90),Z1937,Z1937⟩,⟨(R u113 Z2634 113),(R Z6091 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3489,(R (R Z6754 u68 68) u82 82),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,(R Z6809 u68 68),(R u65 Z23 65)⟩,⟨(R u24 Z987 24),(R (R (R Z4813 u26 26) u72 72) u90 90),(R Z7271 u82 82),(R u24 Z987 24)⟩,⟨Z2006,(R (R (R Z5557 u26 26) u90 90) u102 102),Z2006,Z2006⟩,⟨(R u113 Z2743 113),(R Z6151 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3741,Z6890,(R Z270 u22 22)⟩,⟨Z1369,(R Z5066 u106 106),Z7611,Z1369⟩,⟨(R Z2133 u106 106),(R Z5736 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2968,(R Z6342 u118 118),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z557 79),(R Z4038 u72 72),(R (R Z7028 u108 108) u116 116),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5224 u26 26) u90 90),(R (R Z7730 u116 116) u118 118),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2338,(R Z5811 u102 102),Z2338,Z2338⟩,⟨(R u127 Z3166 127),(R Z6589 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4588,Z7146,(R u79 Z743 79)⟩,⟨Z1831,(R (R Z5429 u26 26) u90 90),(R Z7806 u118 118),Z1831⟩,⟨(R Z2505 u108 108),(R Z5999 u68 68),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3296 127),(R Z6694 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R Z6833 u68 68),(R u1 Z42 1)⟩,⟨(R u86 Z1057 86),(R (R Z4850 u72 72) u102 102),(R (R (R Z7290 u82 82) u116 116) u118 118),(R u86 Z1057 86)⟩,⟨Z2033,(R (R Z5574 u26 26) u90 90),Z2033,Z2033⟩,⟨(R u63 Z2811 63),(R Z6182 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u24 Z359 24),Z3773,(R Z6916 u82 82),(R u24 Z359 24)⟩,⟨(R (R Z1415 u12 12) u26 26),(R Z5131 u106 106),(R Z7638 u108 108),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2150,(R Z5757 u102 102),Z2150,Z2150⟩,⟨(R (R Z3017 u90 90) u106 106),Z6455,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4314 u26 26) u90 90),(R (R Z7048 u82 82) u108 108),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5258,(R Z7749 u108 108),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2356,Z5830,Z2356,Z2356⟩,⟨Z3215,Z6615,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z766 15),Z4636,(R (R Z7164 u108 108) u116 116),(R u15 Z766 15)⟩,⟨Z1873,(R Z5491 u106 106),(R Z7826 u108 108),Z1873⟩,⟨(R u113 Z2534 113),(R (R Z6023 u68 68) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3352,(R Z6721 u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3679,(R Z6852 u68 68),(R u65 Z130 65)⟩,⟨(R Z1177 u88 88),(R (R (R Z4869 u72 72) u102 102) u106 106),(R Z7388 u108 108),(R Z1177 u88 88)⟩,⟨Z2049,(R Z5608 u102 102),Z2049,Z2049⟩,⟨Z2859,(R (R Z6216 u82 82) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z437 65),Z3843,(R Z6989 u116 116),(R u65 Z437 65)⟩,⟨Z1470,(R (R Z5158 u102 102) u106 106),(R Z7673 u108 108),Z1470⟩,⟨(R Z2236 u108 108),Z5777,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3063 127),Z6539,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z694,(R (R Z4409 u26 26) u90 90),Z7099,Z694⟩,⟨(R Z1761 u102 102),Z5276,Z7765,(R Z1761 u102 102)⟩,⟨Z2378,Z5854,Z2378,Z2378⟩,⟨(R u63 Z3247 63),(R Z6643 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z4696,(R Z7219 u82 82),(R (R Z885 u22 22) u26 26)⟩,⟨Z1925,(R (R Z5522 u26 26) u90 90),(R (R Z7844 u108 108) u118 118),Z1925⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),Z6067,(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3418,(R Z6740 u68 68),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3704,(R (R Z6872 u68 68) u118 118),(R u65 Z225 65)⟩,⟨Z1235,(R Z4889 u72 72),(R Z7573 u108 108),Z1235⟩,⟨Z2083,(R Z5708 u102 102),Z2083,Z2083⟩,⟨(R u49 Z2917 49),Z6272,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z3877,(R Z7011 u108 108),(R (R Z485 u12 12) u26 26)⟩,⟨Z1516,Z5186,(R Z7702 u116 116),Z1516⟩,⟨(R Z2264 u12 12),(R Z5795 u102 102),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3120 u108 108),(R Z6562 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z715,Z4536,(R Z7126 u118 118),Z715⟩,⟨Z1814,Z5301,(R (R Z7788 u108 108) u116 116),Z1814⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5959 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,Z6670,Z3264,Z3264⟩⟩,⟨⟨Z966,(R Z4774 u72 72),(R Z7249 u82 82),Z966⟩,⟨Z1941,(R (R Z5540 u26 26) u90 90),Z1941,Z1941⟩,⟨Z2653,Z6098,Z2653,Z2653⟩,⟨Z3496,(R (R (R Z6759 u68 68) u82 82) u108 108),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3522,(R Z6767 u68 68),(R u1 Z6 1)⟩,⟨Z973,(R Z4781 u72 72),(R (R Z7254 u82 82) u116 116),Z973⟩,⟨Z1946,(R (R Z5545 u26 26) u90 90),Z1946,Z1946⟩,⟨Z2669,Z6119,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z237 65),Z3722,(R (R Z6877 u68 68) u108 108),(R u65 Z237 65)⟩,⟨(R Z1260 u26 26),(R Z4894 u72 72),(R Z7594 u116 116),(R Z1260 u26 26)⟩,⟨Z2104,Z5714,Z2104,Z2104⟩,⟨(R u113 Z2943 113),(R Z6284 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3883,Z7016,(R u15 Z525 15)⟩,⟨Z1536,(R (R Z5208 u26 26) u90 90),Z7714,Z1536⟩,⟨Z2300,(R (R Z5800 u102 102) u106 106),Z2300,Z2300⟩,⟨(R u63 Z3127 63),Z6568,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z720,Z4552,Z7133,Z720⟩,⟨Z1820,Z5311,Z7793,Z1820⟩,⟨Z2467,(R Z5968 u68 68),Z2467,Z2467⟩,⟨(R u63 Z3269 63),(R (R Z6678 u108 108) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R Z6814 u68 68),(R u65 Z29 65)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R Z4818 u26 26) u72 72) u90 90),(R Z7277 u82 82),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2016,(R (R Z5562 u26 26) u90 90),Z2016,Z2016⟩,⟨Z2756,(R Z6159 u116 116),Z2756,Z2756⟩⟩,⟨⟨(R u15 Z308 15),Z3756,(R Z6898 u116 116),(R u15 Z308 15)⟩,⟨Z1382,(R (R Z5103 u26 26) u90 90),Z7617,Z1382⟩,⟨Z2139,Z5741,Z2139,Z2139⟩,⟨(R Z2988 u26 26),Z6414,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4160,Z7033,(R (R u76 Z614 76) u108 108)⟩,⟨(R u24 Z1617 24),(R (R Z5229 u26 26) u90 90),Z7737,(R u24 Z1617 24)⟩,⟨Z2344,(R Z5818 u106 106),Z2344,Z2344⟩,⟨Z3194,(R Z6595 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z748 79),(R Z4604 u102 102),Z7151,(R u79 Z748 79)⟩,⟨Z1836,(R Z5455 u102 102),(R Z7811 u108 108),Z1836⟩,⟨(R u49 Z2515 49),(R Z6008 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,(R (R Z6702 u116 116) u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,(R Z6840 u68 68),(R u65 Z68 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z4857 u72 72),(R Z7340 u116 116),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2038,(R (R Z5580 u26 26) u90 90),Z2038,Z2038⟩,⟨(R u63 Z2826 63),(R Z6198 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u24 Z370 24),Z3799,(R Z6968 u116 116),(R u24 Z370 24)⟩,⟨Z1429,Z5144,Z7648,Z1429⟩,⟨Z2155,Z5763,Z2155,Z2155⟩,⟨(R u63 Z3025 63),Z6494,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4377 u26 26) u90 90),Z7062,(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5264,(R Z7754 u108 108),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2361,(R Z5838 u106 106),Z2361,Z2361⟩,⟨(R Z3225 u118 118),(R Z6622 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4660 u106 106),Z7169,(R u79 Z788 79)⟩,⟨Z1893,Z5504,(R Z7831 u116 116),Z1893⟩,⟨(R u49 Z2542 49),Z6030,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3372,(R (R Z6726 u68 68) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z164,Z3686,(R Z6857 u68 68),Z164⟩,⟨(R u24 Z1188 24),(R (R Z4875 u72 72) u102 102),(R Z7418 u108 108),(R u24 Z1188 24)⟩,⟨Z2055,(R Z5656 u106 106),Z2055,Z2055⟩,⟨(R u24 Z2875 24),(R (R Z6223 u82 82) u116 116),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z449 65),Z3858,(R Z6996 u108 108),(R u65 Z449 65)⟩,⟨Z1481,(R Z5164 u102 102),(R Z7682 u116 116),Z1481⟩,⟨Z2243,Z5783,Z2243,Z2243⟩,⟨Z3085,Z6547,Z3085,Z3085⟩⟩,⟨⟨Z704,(R (R Z4420 u26 26) u90 90),(R Z7104 u116 116),Z704⟩,⟨Z1783,(R Z5282 u102 102),Z7772,Z1783⟩,⟨(R Z2397 u106 106),Z5859,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3252 127),(R Z6654 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z917,Z4716,(R (R Z7224 u82 82) u116 116),Z917⟩,⟨Z1930,(R (R Z5529 u26 26) u90 90),(R (R Z7849 u116 116) u118 118),Z1930⟩,⟨(R u49 Z2598 49),Z6079,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3456,(R (R Z6745 u68 68) u116 116),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3547,(R Z6778 u68 68),(R u1 Z12 1)⟩,⟨Z980,(R Z4802 u72 72),(R (R Z7262 u82 82) u116 116),Z980⟩,⟨Z1978,(R (R Z5550 u26 26) u90 90),Z1978,Z1978⟩,⟨Z2673,Z6139,Z2673,Z2673⟩⟩,⟨⟨Z247,Z3729,(R (R (R Z6881 u68 68) u116 116) u118 118),Z247⟩,⟨(R Z1285 u90 90),(R Z4900 u72 72),Z7601,(R Z1285 u90 90)⟩,⟨Z2109,(R (R Z5718 u102 102) u106 106),Z2109,Z2109⟩,⟨(R u113 Z2953 113),Z6310,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z3996 u26 26) u72 72) u90 90),(R Z7020 u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u86 Z1546 86),(R Z5215 u106 106),(R Z7720 u116 116),(R u86 Z1546 86)⟩,⟨Z2318,(R Z5804 u102 102),Z2318,Z2318⟩,⟨(R u127 Z3152 127),Z6579,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4564 u106 106),Z7137,(R u15 Z728 15)⟩,⟨Z1824,(R (R Z5421 u26 26) u90 90),Z7797,Z1824⟩,⟨Z2479,(R Z5990 u68 68),Z2479,Z2479⟩,⟨(R u63 Z3273 63),(R (R Z6684 u108 108) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z35,Z3618,(R Z6820 u68 68),Z35⟩,⟨Z1023,(R (R (R Z4822 u26 26) u72 72) u90 90),(R (R Z7283 u82 82) u108 108),Z1023⟩,⟨Z2025,(R (R (R Z5567 u26 26) u90 90) u106 106),Z2025,Z2025⟩,⟨Z2767,Z6167,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z341 79),Z3761,(R Z6907 u82 82),(R u79 Z341 79)⟩,⟨Z1392,(R (R Z5107 u26 26) u90 90),Z7622,Z1392⟩,⟨Z2143,Z5750,Z2143,Z2143⟩,⟨Z2992,(R Z6432 u108 108),Z2992,Z2992⟩⟩,⟨⟨Z618,Z4176,(R Z7038 u82 82),Z618⟩,⟨(R Z1653 u88 88),(R (R Z5233 u26 26) u90 90),Z7741,(R Z1653 u88 88)⟩,⟨Z2349,(R Z5822 u106 106),Z2349,Z2349⟩,⟨Z3198,Z6600,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z752 79),(R Z4612 u102 102),(R Z7156 u118 118),(R u79 Z752 79)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5461,(R Z7816 u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u113 Z2526 113),(R Z6015 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3323,(R Z6707 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3663,(R (R Z6845 u68 68) u116 116),(R u1 Z91 1)⟩,⟨Z1129,(R (R Z4861 u72 72) u106 106),(R Z7357 u108 108),Z1129⟩,⟨Z2042,(R (R Z5584 u26 26) u90 90),Z2042,Z2042⟩,⟨(R u127 Z2841 127),(R Z6203 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3813,Z6976,(R u1 Z408 1)⟩,⟨(R u76 Z1439 76),Z5149,(R Z7658 u118 118),(R u76 Z1439 76)⟩,⟨Z2197,(R Z5770 u106 106),Z2197,Z2197⟩,⟨(R u127 Z3049 127),(R Z6523 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z671,(R (R Z4384 u26 26) u90 90),Z7073,Z671⟩,⟨Z1734,(R Z5268 u102 102),Z7758,Z1734⟩,⟨Z2365,(R Z5845 u106 106),Z2365,Z2365⟩,⟨(R Z3229 u118 118),Z6628,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4676,(R Z7181 u82 82),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1911,(R (R Z5511 u26 26) u90 90),(R (R Z7835 u108 108) u118 118),Z1911⟩,⟨(R u49 Z2546 49),(R Z6036 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3392,(R Z6730 u68 68),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z194,Z3692,(R (R Z6861 u68 68) u118 118),Z194⟩,⟨(R u24 Z1192 24),(R Z4879 u72 72),(R Z7450 u116 116),(R u24 Z1192 24)⟩,⟨Z2073,(R Z5674 u102 102),Z2073,Z2073⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z6228 u82 82) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z459,Z3863,Z7000,Z459⟩,⟨Z1496,(R Z5173 u106 106),Z7690,Z1496⟩,⟨Z2248,Z5788,Z2248,Z2248⟩,⟨Z3093,Z6554,Z3093,Z3093⟩⟩,⟨⟨Z708,Z4513,Z7119,Z708⟩,⟨Z1789,Z5289,(R Z7777 u108 108),Z1789⟩,⟨Z2401,Z5865,Z2401,Z2401⟩,⟨(R u127 Z3256 127),Z6660,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z941,(R Z4757 u72 72),(R Z7231 u82 82),Z941⟩,⟨Z1934,(R (R (R Z5533 u26 26) u90 90) u102 102),Z1934,Z1934⟩,⟨(R u49 Z2610 49),Z6087,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,(R (R Z6751 u68 68) u82 82),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R (R Z6790 u68 68) u116 116),(R u65 Z20 65)⟩,⟨Z984,(R Z4807 u72 72),(R Z7268 u82 82),Z984⟩,⟨Z2001,(R (R (R Z5554 u26 26) u90 90) u102 102),Z2001,Z2001⟩,⟨(R u49 Z2719 49),Z6147,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z258,Z3735,Z6886,Z258⟩,⟨Z1355,Z5062,Z7606,Z1355⟩,⟨Z2128,Z5730,Z2128,Z2128⟩,⟨Z2961,Z6326,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4024 u72 72) u106 106),(R Z7025 u118 118),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5220,(R Z7727 u116 116),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2328,(R Z5808 u102 102),Z2328,Z2328⟩,⟨(R u127 Z3163 127),(R Z6584 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4576,(R Z7142 u116 116),(R u15 Z734 15)⟩,⟨Z1828,(R (R Z5425 u26 26) u90 90),(R Z7801 u118 118),Z1828⟩,⟨(R Z2502 u108 108),(R Z5995 u68 68),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3293 127),(R Z6690 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R (R Z6827 u68 68) u118 118),(R u1 Z39 1)⟩,⟨(R u86 Z1051 86),(R Z4836 u72 72),(R (R Z7287 u82 82) u116 116),(R u86 Z1051 86)⟩,⟨Z2030,(R (R (R Z5571 u26 26) u90 90) u106 106),Z2030,Z2030⟩,⟨(R Z2778 u22 22),(R Z6172 u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R Z349 u72 72),Z3765,(R (R Z6912 u82 82) u108 108),(R Z349 u72 72)⟩,⟨Z1401,(R (R Z5112 u26 26) u90 90),(R Z7627 u116 116),Z1401⟩,⟨Z2147,(R (R Z5754 u102 102) u106 106),Z2147,Z2147⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6442 u118 118),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4220 u102 102),(R Z7045 u82 82),(R u15 Z622 15)⟩,⟨Z1659,Z5248,(R Z7745 u116 116),Z1659⟩,⟨Z2353,Z5827,Z2353,Z2353⟩,⟨Z3209,Z6608,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z760 15),(R Z4624 u106 106),(R Z7160 u116 116),(R u15 Z760 15)⟩,⟨(R (R (R Z1869 u68 68) u108 108) u116 116),Z5471,(R Z7823 u108 108),(R (R (R Z1869 u68 68) u108 108) u116 116)⟩,⟨(R u113 Z2530 113),(R (R Z6019 u68 68) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3327,(R Z6713 u68 68),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3671,(R Z6849 u68 68),(R u65 Z127 65)⟩,⟨Z1168,(R Z4865 u72 72),(R Z7378 u108 108),Z1168⟩,⟨Z2046,Z5598,Z2046,Z2046⟩,⟨(R u127 Z2850 127),(R Z6212 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3827,Z6981,(R u1 Z426 1)⟩,⟨Z1452,Z5153,(R Z7670 u116 116),Z1452⟩,⟨Z2229,Z5774,Z2229,Z2229⟩,⟨(R u127 Z3057 127),Z6535,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z689,(R (R (R Z4396 u26 26) u90 90) u106 106),(R Z7079 u116 116),Z689⟩,⟨Z1754,Z5273,(R Z7762 u108 108),Z1754⟩,⟨Z2369,(R Z5849 u106 106),Z2369,Z2369⟩,⟨(R u63 Z3238 63),(R Z6636 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4688,(R Z7194 u82 82),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1920 u102 102),(R (R Z5518 u26 26) u90 90),(R Z7841 u116 116),(R Z1920 u102 102)⟩,⟨(R u49 Z2550 49),Z6062,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3412,(R Z6737 u68 68),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3699,(R (R Z6867 u68 68) u118 118),(R u1 Z211 1)⟩,⟨(R u24 Z1202 24),(R (R Z4885 u72 72) u106 106),(R (R Z7480 u108 108) u116 116),(R u24 Z1202 24)⟩,⟨(R (R Z2080 u72 72) u102 102),Z5693,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z6255,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3873,Z7008,(R (R Z482 u12 12) u26 26)⟩,⟨Z1503,Z5178,(R Z7694 u116 116),Z1503⟩,⟨Z2256,(R Z5792 u102 102),Z2256,Z2256⟩,⟨Z3110,(R Z6558 u116 116),Z3110,Z3110⟩⟩,⟨⟨Z712,Z4524,(R Z7123 u108 108),Z712⟩,⟨Z1808,(R Z5296 u106 106),(R Z7784 u116 116),Z1808⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5954 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),(R Z6666 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z960,(R Z4769 u72 72),(R (R Z7236 u82 82) u118 118),Z960⟩,⟨Z1938,(R (R Z5537 u26 26) u90 90),Z1938,Z1938⟩,⟨(R u113 Z2635 113),(R Z6092 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3491,(R (R Z6755 u68 68) u82 82),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R Z6810 u68 68),(R u65 Z24 65)⟩,⟨(R u24 Z988 24),(R (R (R Z4814 u26 26) u72 72) u90 90),(R Z7272 u82 82),(R u24 Z988 24)⟩,⟨Z2007,(R (R (R Z5558 u26 26) u90 90) u102 102),Z2007,Z2007⟩,⟨(R u113 Z2744 113),(R Z6152 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3742,Z6892,(R Z272 u22 22)⟩,⟨Z1371,Z5069,Z7612,Z1371⟩,⟨(R Z2134 u106 106),(R Z5737 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2976,(R Z6343 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4136 u26 26) u90 90),(R (R Z7029 u108 108) u118 118),(R u76 Z594 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5225 u26 26) u90 90),(R Z7731 u116 116),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2339,(R Z5812 u102 102),Z2339,Z2339⟩,⟨Z3175,(R Z6590 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4593 u102 102) u106 106),(R Z7147 u108 108),(R u79 Z744 79)⟩,⟨Z1832,(R (R Z5430 u26 26) u90 90),Z7807,Z1832⟩,⟨(R u49 Z2509 49),(R Z6000 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3297 127),(R Z6695 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R (R Z6834 u68 68) u108 108),(R u1 Z43 1)⟩,⟨Z1075,(R (R Z4852 u72 72) u106 106),(R (R Z7291 u82 82) u116 116),Z1075⟩,⟨Z2034,(R (R Z5576 u26 26) u90 90),Z2034,Z2034⟩,⟨(R u63 Z2814 63),(R Z6184 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z364,Z3774,Z6922,Z364⟩,⟨Z1425,Z5136,Z7643,Z1425⟩,⟨Z2151,(R Z5758 u102 102),Z2151,Z2151⟩,⟨Z3018,Z6468,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z646 79),Z4364,(R Z7049 u82 82),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5259 u102 102),Z7750,(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2357,Z5831,Z2357,Z2357⟩,⟨Z3216,Z6616,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z767 15),Z4638,(R (R Z7165 u108 108) u118 118),(R u15 Z767 15)⟩,⟨Z1874,(R Z5492 u106 106),(R Z7827 u116 116),Z1874⟩,⟨(R u113 Z2537 113),(R (R Z6024 u68 68) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3353,(R Z6722 u68 68),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z148,Z3680,(R (R Z6853 u68 68) u116 116),Z148⟩,⟨(R Z1179 u88 88),(R (R Z4871 u72 72) u102 102),(R (R Z7389 u108 108) u116 116),(R Z1179 u88 88)⟩,⟨Z2050,Z5615,Z2050,Z2050⟩,⟨(R u24 Z2863 24),(R Z6218 u82 82),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u65 Z440 65),Z3847,Z6992,(R u65 Z440 65)⟩,⟨Z1471,(R Z5159 u102 102),(R Z7678 u108 108),Z1471⟩,⟨(R Z2237 u108 108),Z5778,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3068,Z6540,Z3068,Z3068⟩⟩,⟨⟨Z695,(R (R Z4411 u26 26) u90 90),Z7100,Z695⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5277 u102 102),(R (R Z7766 u116 116) u118 118),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2384,Z5855,Z2384,Z2384⟩,⟨(R u127 Z3248 127),(R Z6644 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z4698,(R Z7220 u82 82),(R (R Z886 u22 22) u26 26)⟩,⟨Z1926,(R (R (R Z5523 u26 26) u90 90) u102 102),(R Z7845 u108 108),Z1926⟩,⟨Z2594,Z6068,Z2594,Z2594⟩,⟨Z3420,(R Z6741 u68 68),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3706,(R Z6873 u68 68),(R u65 Z226 65)⟩,⟨Z1248,(R Z4890 u72 72),Z7588,Z1248⟩,⟨Z2084,(R Z5710 u106 106),Z2084,Z2084⟩,⟨(R u49 Z2920 49),(R Z6274 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z486 76),Z3878,Z7012,(R u76 Z486 76)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5187,(R Z7707 u108 108),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2265 u12 12),(R (R Z5796 u102 102) u106 106),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6563 u118 118),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z716,Z4538,Z7128,Z716⟩,⟨Z1815,Z5303,(R (R Z7789 u108 108) u118 118),Z1815⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5962 u68 68) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3265 63),Z6671,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z967,(R (R Z4775 u72 72) u102 102),(R Z7250 u82 82),Z967⟩,⟨Z1942,(R (R Z5541 u26 26) u90 90),Z1942,Z1942⟩,⟨Z2664,Z6099,Z2664,Z2664⟩,⟨Z3498,(R (R Z6760 u68 68) u82 82),Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33905 ok33905)
