import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s33790 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391845) (lf 8117306070738196004896) (lf 57349)) (node (lf 125905692565637) (lf 9297942725255005323292) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197744817) (lf 9371981927318366765128) (lf 141300197744817) (lf 141300197744817)) (node (lf 1648379043718676526) (lf 792710503452491788) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 148437157003279) (lf 131951865233436) (lf 11006754852) (lf 148437157003279)) (node (lf 102266259734699) (lf 8486313008707584557086) (lf 102266259734699) (lf 102266259734699)) (node (lf 1777753) (lf 972854491231969292) (lf 1777753) (lf 1777753)) (node (lf 16443547829) (lf 120955675049996) (lf 16443547829) (lf 16443547829))) (node (node (lf 119307280490633) (lf 105565599039546) (lf 990888681219342384) (lf 119307280490633)) (node (lf 11216124835161333678124) (lf 7379481350381815316524) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 53332690001951) (lf 15570108467) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023808609) (lf 14496235534) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 52229017165839) (lf 8412471985918548705304) (lf 1153040260453482584) (lf 52229017165839)) (node (lf 12416524441) (lf 9372026949020989390894) (lf 12416524441) (lf 12416524441)) (node (lf 1908841) (lf 693629115714191368) (lf 1908841) (lf 1908841)) (node (lf 3162395) (lf 8560262109091584475156) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1409359877) (lf 3342703) (lf 8707655924293503942688) (lf 1409359877)) (node (lf 11745419427) (lf 8855337961075482624028) (lf 11745419427) (lf 11745419427)) (node (lf 1646665) (lf 8486529217773582450784) (lf 1646665) (lf 1646665)) (node (lf 13577380161132323209264) (lf 666609716973174796) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 83418980840616371454885892) (lf 94569274638376) (lf 1062939679395774500) (lf 83418980840616371454885892)) (node (lf 3288702989) (lf 8486276985408123666472) (lf 3288702989) (lf 3288702989)) (node (lf 66526426865689) (lf 129754385448974) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643749955258445145505848) (lf 990868890144440332) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1270046982634954770) (lf 131954281152576) (lf 14764703814) (lf 1270046982634954770)) (node (lf 1080969475564880040) (lf 8265006130714777223212) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 53332555800609) (lf 1112516666074136668) (lf 53332555800609) (lf 53332555800609)) (node (lf 141304359002361) (lf 127550731649038) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 53328528793625) (lf 9150593950447406153752) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362559517) (lf 9371981916323250487348) (lf 4362559517) (lf 4362559517)) (node (lf 57731139051561) (lf 7969732104954111623176) (lf 57731139051561) (lf 57731139051561)) (node (lf 3424553) (lf 90170288537626) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 8560262115688654241824) (lf 11208302727)) (node (lf 97318121824421) (lf 8486511165991677591580) (lf 97318121824421) (lf 97318121824421)) (node (lf 16175079625) (lf 9372063007504822370404) (lf 16175079625) (lf 16175079625)) (node (lf 2056437) (lf 87970325725196) (lf 2056437) (lf 2056437))) (node (node (lf 7822230220957885309074) (lf 105564659515436) (lf 972870983906541610) (lf 7822230220957885309074)) (node (lf 130303739076749) (lf 8265006128515753967656) (lf 130303739076749) (lf 130303739076749)) (node (lf 136903762043033) (lf 16577200160) (lf 136903762043033) (lf 136903762043033)) (node (lf 2072701) (lf 990873288056143886) (lf 2072701) (lf 2072701))) (node (node (lf 1946378253) (lf 123159664394326) (lf 140752253354076) (lf 1946378253)) (node (lf 1098977826827436180) (lf 9298167914032467279916) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1859683) (lf 6272523563778688778248) (lf 1859683) (lf 1859683)) (node (lf 9482770506747171700928) (lf 738671707447132180) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 123708011454617) (lf 6862945485923151052828) (lf 123708011454617) (lf 123708011454617)) (node (lf 11658630516849915559964) (lf 9150485886046581620800) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 136905372803301) (lf 8707655911099364409352) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424567) (lf 8707655920994969059354) (lf 3424567) (lf 3424567)))) (node (node (node (lf 756688309476966532) (lf 125354526933016) (lf 7969759141945038684196) (lf 756688309476966532)) (node (lf 8560081976655523119240) (lf 9298275991627431346204) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 121510599237781) (lf 1062947927477813256) (lf 121510599237781) (lf 121510599237781)) (node (lf 8389599349) (lf 7969759128750899150860) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253401) (lf 117659421818926) (lf 93465871106090) (lf 1253401)) (node (lf 855780697969082534) (lf 8412724196293774934056) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 68725987057749) (lf 1044933531249999914) (lf 68725987057749) (lf 68725987057749)) (node (lf 2089087) (lf 1044923081459761166) (lf 2089087) (lf 2089087))) (node (node (lf 121506572230805) (lf 136354877866086) (lf 1062970465587003462) (lf 121506572230805)) (node (lf 9076653869361316282518) (lf 9371756733043346669614) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 134706081079461) (lf 990866690986328072) (lf 134706081079461) (lf 134706081079461)) (node (lf 3244301) (lf 8707655917696434176020) (lf 3244301) (lf 3244301))) (node (node (lf 55528894341157) (lf 7822194192156302082076) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114341567) (lf 8855392028460266979400) (lf 17114341567) (lf 17114341567)) (node (lf 68726792429613) (lf 8707836055084459556872) (lf 68726792429613) (lf 68726792429613)) (node (lf 3473749) (lf 972862189290061850) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286727) (lf 3424615) (lf 9445471644047699640352) (lf 286727)) (node (lf 8412490009117514285188) (lf 7084387479601361141788) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197695649) (lf 9150548947436481200212) (lf 141300197695649) (lf 141300197695649)) (node (lf 1974385) (lf 990868890009583628) (lf 1974385) (lf 1974385))) (node (node (lf 1812127763) (lf 94568603549726) (lf 90166262284324) (lf 1812127763)) (node (lf 26941055131685) (lf 8486403080700132130846) (lf 26941055131685) (lf 26941055131685)) (node (lf 48934106603545) (lf 135799082041356) (lf 48934106603545) (lf 48934106603545)) (node (lf 974951) (lf 9396142092) (lf 974951) (lf 974951))) (node (node (lf 119309428007049) (lf 125356808634426) (lf 8560262124484747264048) (lf 119309428007049)) (node (lf 106114751783085) (lf 9150368781461153497132) (lf 106114751783085) (lf 106114751783085)) (node (lf 1576312652513853470) (lf 15839158380) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 70927023611969) (lf 15838576654) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 52228882882575) (lf 8412526029114077249560) (lf 8707908158857985982556) (lf 52228882882575)) (node (lf 4228341787) (lf 8855274923874838855732) (lf 4228341787) (lf 4228341787)) (node (lf 57731273498665) (lf 9445426594857286320136) (lf 57731273498665) (lf 57731273498665)) (node (lf 3293467) (lf 8560280123490093989908) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 120957017227296) (lf 2483200005)) (node (lf 15503515783) (lf 7896161312436369653788) (lf 15503515783) (lf 15503515783)) (node (lf 57730333745161) (lf 9298194964217533874272) (lf 57730333745161) (lf 57730333745161)) (node (lf 17248952557) (lf 5903651734897633214476) (lf 17248952557) (lf 17248952557))) (node (node (lf 117108257235091) (lf 105564391079976) (lf 8117360119431282688042) (lf 117108257235091)) (node (lf 7315234853) (lf 8264925063722461151272) (lf 7315234853) (lf 7315234853)) (node (lf 66526426767385) (lf 1153057304226037780) (lf 66526426767385) (lf 66526426767385)) (node (lf 9445854497302812360888) (lf 1044912086343991308) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 86871888846994) (lf 116561655005256) (lf 901190) (lf 86871888846994)) (node (lf 1482931) (lf 7896107278036934131756) (lf 1482931) (lf 1482931)) (node (lf 12987084341976316444704) (lf 127555362209896) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 141304358969569) (lf 8707556838504631844884) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 10625612834976808796184) (lf 6641539521041959993372) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8389091381) (lf 8265006138411358617658) (lf 8389091381) (lf 8389091381)) (node (lf 66527500509225) (lf 9445471630853560107016) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244331) (lf 8707601877799440515098) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740061028098481635332) (lf 3441023) (lf 8560280130087163756576) (lf 9740061028098481635332)) (node (lf 128104447402121) (lf 9371954881531346681884) (lf 128104447402121) (lf 128104447402121)) (node (lf 14295916691) (lf 9372063014101892137072) (lf 14295916691) (lf 14295916691)) (node (lf 2056439) (lf 8560009903114404757516) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 123156845821996) (lf 93465870909482) (lf 1237015)) (node (lf 1062944631225090188) (lf 8265042157312772997160) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307448473) (lf 12013830180) (lf 119311307448473) (lf 119311307448473)) (node (lf 114852675792889672658419804) (lf 1153002877057400846) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129505521685) (lf 125359358771296) (lf 17180917854) (lf 51129505521685)) (node (lf 1515687) (lf 9298185928430976794668) (lf 1515687) (lf 1515687)) (node (lf 15504007331) (lf 7969624018563054534664) (lf 15504007331) (lf 15504007331)) (node (lf 3219847) (lf 8707601874500905631764) (lf 3219847) (lf 3219847))) (node (node (lf 1008911880453062808) (lf 8264898035527627112476) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4362592315) (lf 8265105220901695832128) (lf 4362592315) (lf 4362592315)) (node (lf 128108474212521) (lf 9127575560) (lf 128108474212521) (lf 128108474212521)) (node (lf 3277117) (lf 120956614574106) (lf 3277117) (lf 3277117)))) (node (node (node (lf 900812294652502148) (lf 86871887822876) (lf 96768029491236) (lf 900812294652502148)) (node (lf 1400875) (lf 7084306415907579953182) (lf 1400875) (lf 1400875)) (node (lf 1098997070630109332) (lf 98415686041612) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8389566565) (lf 8707628891700623392780) (lf 8389566565) (lf 8389566565))) (node (node (lf 48929945329673) (lf 136351119769646) (lf 1062942977930657834) (lf 48929945329673)) (node (lf 104465350082726) (lf 9371954888128416448552) (lf 104465350082726) (lf 104465350082726)) (node (lf 6241820701) (lf 98417700093994) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711701987074490430) (lf 90164651393038) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 121506840682637) (lf 138554572243056) (lf 129749754937414) (lf 121506840682637)) (node (lf 8120639541) (lf 8486403089496225153070) (lf 8120639541) (lf 8120639541)) (node (lf 1099005867797004452) (lf 5682263782215928414216) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3211535) (lf 120956211920916) (lf 3211535) (lf 3211535))) (node (node (lf 88255274414894044026257412) (lf 8855211860285916020764) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 9150548940839411433544) (lf 12819226783) (lf 12819226783)) (node (lf 139104396091565) (lf 8707854069482969071624) (lf 139104396091565) (lf 139104396091565)) (node (lf 3277145) (lf 8707854079378573721626) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 8560054950105794822176) (lf 1204357)) (node (lf 1368103) (lf 8412553052910864777244) (lf 1368103) (lf 1368103)) (node (lf 1153027620231119008) (lf 9298194957620464107604) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 70926084202601) (lf 1152998479010840588) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10403111059) (lf 116558836432926) (lf 8707836070477622345764) (lf 10403111059)) (node (lf 3020251173) (lf 8855473070163815612446) (lf 3020251173) (lf 3020251173)) (node (lf 66526426882121) (lf 1112518859728715788) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023655) (lf 76972122750988) (lf 2023655) (lf 2023655))) (node (node (lf 7969822186296669536392) (lf 138550948364346) (lf 8560280138883256778800) (lf 7969822186296669536392)) (node (lf 132504104607919) (lf 7822230229749414133804) (lf 132504104607919) (lf 132504104607919)) (node (lf 1843297) (lf 17181335680) (lf 1843297) (lf 1843297)) (node (lf 70926889525345) (lf 129749620408334) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 87971601793174) (lf 9150485864056349065240) (lf 9445795936206219739228) (lf 87971601793174)) (node (lf 138001528610971) (lf 8855337974269622157364) (lf 138001528610971) (lf 138001528610971)) (node (lf 66527500755017) (lf 720650711867850760) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277089) (lf 1062930883302752276) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10738319392) (lf 10000375941)) (node (lf 31339370061861) (lf 8855392004271011168284) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107668906121) (lf 9298276029010826690656) (lf 128107668906121) (lf 128107668906121)) (node (lf 141303419314353) (lf 8117261023746805940236) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 99516339658901) (lf 126455112319016) (lf 11409080362) (lf 99516339658901)) (node (lf 97318390292621) (lf 9150368779262130241576) (lf 97318390292621) (lf 97318390292621)) (node (lf 103972048137830297584074776) (lf 1112507865551798298) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056315) (lf 9445777877827245113356) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 131954818023496) (lf 127557845188696) (lf 1286173)) (node (lf 1482805) (lf 8855337969871575646252) (lf 1482805) (lf 1482805)) (node (lf 17248821469) (lf 135805524623468) (lf 17248821469) (lf 17248821469)) (node (lf 141304224751841) (lf 720657308937617428) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 10625756967207516225560) (lf 7895918118056491204636) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4362510381) (lf 8486529196882861523002) (lf 4362510381) (lf 4362510381)) (node (lf 108807751488355205353373736) (lf 765686709752250376) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522863) (lf 8560054946807259938842) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9740205152083657170950) (lf 3309953) (lf 1044923081460269088) (lf 9740205152083657170950)) (node (lf 101716168319113) (lf 9298185919634883772444) (lf 101716168319113) (lf 101716168319113)) (node (lf 51133264076821) (lf 1112473779482869768) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056419) (lf 738667309400621068) (lf 2056419) (lf 2056419))) (node (node (lf 10671562903) (lf 136350985551916) (lf 972870985383084074) (lf 10671562903)) (node (lf 61026184060971) (lf 9150485872852442087464) (lf 61026184060971) (lf 61026184060971)) (node (lf 136904298930329) (lf 98417297309732) (lf 136904298930329) (lf 136904298930329)) (node (lf 141304224719069) (lf 972862187813158926) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1946329101) (lf 138553498501216) (lf 15838593132) (lf 1946329101)) (node (lf 1466535) (lf 9150666019036560490540) (lf 1466535) (lf 1466535)) (node (lf 13134604257418583777378) (lf 9445363544462503018504) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3383707) (lf 93468420816916) (lf 3383707) (lf 3383707))) (node (node (lf 11476967587) (lf 9150341751067296202780) (lf 11476967587) (lf 11476967587)) (node (lf 4228341807) (lf 9298167925027583557696) (lf 4228341807) (lf 4228341807)) (node (lf 9150666052579048063144) (lf 140746616209416) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3547567) (lf 10335666202) (lf 3547567) (lf 3547567)))) (node (node (node (lf 94568470126724) (lf 102265050841116) (lf 792723700679311396) (lf 94568470126724)) (node (lf 1342104577880981547) (lf 7895981169550786134046) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 52232775721031) (lf 806234502648332300) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980582645) (lf 7969786150348663422988) (lf 16980582645) (lf 16980582645))) (node (node (lf 84122774184073) (lf 105565196386356) (lf 118759067680816) (lf 84122774184073)) (node (lf 35737416622121) (lf 8855473075661373751336) (lf 35737416622121) (lf 35737416622121)) (node (lf 139103322218653) (lf 1466438) (lf 139103322218653) (lf 139103322218653)) (node (lf 140754603131070) (lf 11408850958) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 990879889489084556) (lf 139654889193596) (lf 9445723876413158424664) (lf 990879889489084556)) (node (lf 8120639513) (lf 9371900848231422787630) (lf 8120639513) (lf 8120639513)) (node (lf 61029942616135) (lf 666607516339306504) (lf 61029942616135) (lf 61029942616135)) (node (lf 3326223) (lf 9933013012) (lf 3326223) (lf 3326223))) (node (node (lf 125906229436579) (lf 6641611578635998052380) (lf 125906229436579) (lf 125906229436579)) (node (lf 1581121) (lf 9298167929425630068808) (lf 1581121) (lf 1581121)) (node (lf 138554573168812) (lf 1062924286098653192) (lf 138554573168812) (lf 138554573168812)) (node (lf 3244383) (lf 1062934181703303194) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1335443) (lf 3211631) (lf 792721500045443104) (lf 1335443)) (node (lf 11342766243) (lf 9371783744745506291740) (lf 11342766243) (lf 11342766243)) (node (lf 1468229559387750471) (lf 9372081013107238862932) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 62129722695729) (lf 81373255860236) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 29138736029715) (lf 131951999451166) (lf 990882085357715492) (lf 29138736029715)) (node (lf 7315234859) (lf 7084324435803647606824) (lf 7315234859) (lf 7315234859)) (node (lf 66526963769429) (lf 98417296834574) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445950943320) (lf 972854491634925580) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 32437673631771) (lf 117660629778496) (lf 1062946276331208752) (lf 32437673631771)) (node (lf 132504104607913) (lf 7084387488397454164012) (lf 132504104607913) (lf 132504104607913)) (node (lf 70925010329689) (lf 129754385449030) (lf 70925010329689) (lf 70925010329689)) (node (lf 70926621089857) (lf 1062968266563715086) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 104464276209814) (lf 8855392002071987912728) (lf 1153051255569743966) (lf 104464276209814)) (node (lf 1126004372998078618) (lf 8486511179185817124916) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 62129454227529) (lf 9445453616455050592264) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260709) (lf 8117288053041151606810) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1006706695) (lf 3539321) (lf 1044923081460072480) (lf 1006706695)) (node (lf 57727649128457) (lf 8265105201110486532124) (lf 57727649128457) (lf 57727649128457)) (node (lf 892941) (lf 9150621013826612281444) (lf 892941) (lf 892941)) (node (lf 1007733) (lf 693631315811188748) (lf 1007733) (lf 1007733))) (node (node (lf 117110136316053) (lf 139649252048936) (lf 127554758180906) (lf 117110136316053)) (node (lf 130303739125901) (lf 9371756729744811786280) (lf 130303739125901) (lf 130303739125901)) (node (lf 136904298930391) (lf 806234503990509600) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114833147) (lf 765693303332175886) (lf 17114833147) (lf 17114833147))) (node (node (lf 51129505521691) (lf 117661971955796) (lf 14764720220) (lf 51129505521691)) (node (lf 134702322458773) (lf 9371909854331165917228) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272225) (lf 5460866824533992112136) (lf 15101272225) (lf 15101272225)) (node (lf 141303956250817) (lf 8707583860102396117012) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 123705863954585) (lf 9297870667660967264284) (lf 123705863954585) (lf 123705863954585)) (node (lf 8389140525) (lf 9298239979323086733370) (lf 8389140525) (lf 8389140525)) (node (lf 132506789404841) (lf 9445498652451324379144) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309873) (lf 96767358402586) (lf 3309873) (lf 3309873)))) (node (node (node (lf 110512261111943) (lf 95667712540696) (lf 8707908125872637149216) (lf 110512261111943)) (node (lf 128104984289417) (lf 9298194926834138529820) (lf 128104984289417) (lf 128104984289417)) (node (lf 121510599237843) (lf 16577003528) (lf 121510599237843) (lf 121510599237843)) (node (lf 1859763) (lf 8707601870102859120652) (lf 1859763) (lf 1859763))) (node (node (lf 14429642899) (lf 102266258800686) (lf 990885383892598826) (lf 14429642899)) (node (lf 91277957943850287122137102) (lf 9150539916047970631720) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9150593986187843240088) (lf 806241101731463210) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 1153060609606975708) (lf 10737680398) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 88521223397525) (lf 136354743648356) (lf 1044953867785797702) (lf 88521223397525)) (node (lf 2023615) (lf 7896017207143898185774) (lf 2023615) (lf 2023615)) (node (lf 128108474425509) (lf 765686706262360072) (lf 128108474425509) (lf 128108474425509)) (node (lf 3293449) (lf 765693307895758868) (lf 3293449) (lf 3293449))) (node (node (lf 8338730055520019054755) (lf 6641602571436743295004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8523341855) (lf 9372026958916594040896) (lf 8523341855) (lf 8523341855)) (node (lf 9150666052578913616040) (lf 74774173237256) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3260743) (lf 8117540254620284813338) (lf 3260743) (lf 3260743)))) (node (node (node (lf 94568470126724) (lf 117658213859356) (lf 120957285662756) (lf 94568470126724)) (node (lf 102815948431523) (lf 7822203200455068467230) (lf 102815948431523) (lf 102815948431523)) (node (lf 1108004270019068054) (lf 1112485874379390988) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980549861) (lf 8707655913298387664908) (lf 16980549861) (lf 16980549861))) (node (node (lf 88520954912905) (lf 131953475846196) (lf 129754184122416) (lf 88520954912905)) (node (lf 62126769446953) (lf 9372026945722454507560) (lf 62126769446953) (lf 62126769446953)) (node (lf 138553499295900) (lf 14765416540) (lf 138553499295900) (lf 138553499295900)) (node (lf 70927023841393) (lf 1153014971685486606) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 18144022454287) (lf 7895909108658213191704) (lf 8707908156658962727000) (lf 18144022454287)) (node (lf 16711622837) (lf 9150611976940543574062) (lf 16711622837) (lf 16711622837)) (node (lf 1108013067185963174) (lf 6493947543058389352456) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3277077) (lf 81370169262100) (lf 3277077) (lf 3277077))) (node (node (lf 125906229469349) (lf 7895990175650529263644) (lf 125906229469349) (lf 125906229469349)) (node (lf 8657575969) (lf 9150611991234194735176) (lf 8657575969) (lf 8657575969)) (node (lf 62129856897071) (lf 1062924286232985608) (lf 62129856897071) (lf 62129856897071)) (node (lf 3342687) (lf 1062934181837635610) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 738678306127511584) (lf 155653)) (node (lf 125906229436549) (lf 6862999529118679597084) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744801) (lf 9150666034429723279432) (lf 141300197744801) (lf 141300197744801)) (node (lf 1648386740367253550) (lf 9395355660) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 1215997190170861574) (lf 136349911810076) (lf 140748495257636) (lf 1215997190170861574)) (node (lf 102266125508770) (lf 9371783745845017919518) (lf 102266125508770) (lf 102266125508770)) (node (lf 53332287348821) (lf 972854493312647180) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443416757) (lf 9396011020) (lf 16443416757) (lf 16443416757))) (node (node (lf 101715631349897) (lf 109963645616186) (lf 1062946276331012144) (lf 101715631349897)) (node (lf 11216124835161333678120) (lf 8264925065921484406828) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 69825498701855) (lf 15570722920) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023808577) (lf 14764703758) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 17044242358287) (lf 6641602569237720039448) (lf 1044956066809102428) (lf 17044242358287)) (node (lf 16711622825) (lf 9298276001523035996206) (lf 16711622825) (lf 16711622825)) (node (lf 62129454243941) (lf 8559982879317617229832) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195163) (lf 8707836061681529323540) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483101701) (lf 3375473) (lf 792721502729797664) (lf 2483101701)) (node (lf 15503515811) (lf 9150485866255372320796) (lf 15503515811) (lf 15503515811)) (node (lf 57730333745223) (lf 8855464099248444571744) (lf 57730333745223) (lf 57730333745223)) (node (lf 141303419347177) (lf 8559955859918876213260) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 83418980840616371656237060) (lf 95668786282536) (lf 9445795905419894161444) (lf 83418980840616371656237060)) (node (lf 7315267629) (lf 8855211866882985787432) (lf 7315267629) (lf 7315267629)) (node (lf 66526963769417) (lf 12013387790) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956185305) (lf 8560280119092047478796) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1270046982769172498) (lf 136352327729216) (lf 770118) (lf 1270046982769172498)) (node (lf 1080969475564863656) (lf 8412580083304722071596) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 70925010313249) (lf 135805256138846) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304359002337) (lf 1153049056546455566) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 35736342732825) (lf 8855464059666025971736) (lf 35736342732825) (lf 35736342732825)) (node (lf 8389140539) (lf 9298239976024551850036) (lf 8389140539) (lf 8389140539)) (node (lf 66528037642313) (lf 8117306057544056471560) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457321) (lf 738675005982015514) (lf 3457321) (lf 3457321)))) (node (node (node (lf 91269532549255) (lf 3359103) (lf 8707836068278599090208) (lf 91269532549255)) (node (lf 92919941079177) (lf 8855446047466539712540) (lf 92919941079177) (lf 92919941079177)) (node (lf 16107962568) (lf 9372081021903331885156) (lf 16107962568) (lf 16107962568)) (node (lf 2007267) (lf 720652910891106316) (lf 2007267) (lf 2007267))) (node (node (lf 7822230218758660702340) (lf 109962706092076) (lf 990885382684459050) (lf 7822230218758660702340)) (node (lf 792728653582860428) (lf 8855301938875533361192) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709622493385) (lf 1112510064977739808) (lf 123709622493385) (lf 123709622493385)) (node (lf 8658067565) (lf 81370168852494) (lf 8658067565) (lf 8658067565))) (node (node (lf 6241361947) (lf 131955757547606) (lf 15570108510) (lf 6241361947)) (node (lf 93696104730989123072213014) (lf 9371954890327439704108) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6913040483) (lf 6493884492663606050824) (lf 6913040483) (lf 6913040483)) (node (lf 9482770506746634698944) (lf 7969732111551181389844) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 1008894837821505688) (lf 7084306414808068325404) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 11658900732827557789724) (lf 8855392024062220468288) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 132506789388457) (lf 9127378952) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522871) (lf 792718204194914330) (lf 3522871) (lf 3522871)))) (node (node (node (lf 900803497552822404) (lf 131951596797976) (lf 765702102915039268) (lf 900803497552822404)) (node (lf 8560118005452542083208) (lf 9372062967922403770396) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 134705007206549) (lf 1112518859460280328) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131109) (lf 8117333081340843999244) (lf 8121131109) (lf 8121131109))) (node (node (lf 18143619768329) (lf 123156980039726) (lf 8707908131370195288106) (lf 18143619768329)) (node (lf 96768768688294) (lf 8855446054063609479208) (lf 96768768688294) (lf 96768768688294)) (node (lf 53332555767837) (lf 1112516662718693418) (lf 53332555767837) (lf 53332555767837)) (node (lf 70927023726687) (lf 1062937480237678606) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 121506572230797) (lf 138553901154406) (lf 1153042459476590662) (lf 121506572230797)) (node (lf 1515577) (lf 8486367060699206123566) (lf 1515577) (lf 1515577)) (node (lf 1099008067021611234) (lf 74773099036680) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3260685) (lf 792714905660030996) (lf 3260685) (lf 3260685))) (node (node (lf 88253503491431971867082756) (lf 8264916049926136627228) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325103) (lf 9150539933640156676168) (lf 12819325103) (lf 12819325103)) (node (lf 13429788193594314358828) (lf 972852293685411848) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3408215) (lf 9445705827929788448794) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 286739) (lf 3539303) (lf 93469226123296) (lf 286739)) (node (lf 8412526037914533249156) (lf 7379535384781250838556) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197630113) (lf 8855446078252865290324) (lf 141300197630113) (lf 141300197630113)) (node (lf 62129856946281) (lf 76972122292236) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10134659219) (lf 95668115193886) (lf 1062939679261245476) (lf 10134659219)) (node (lf 3288703019) (lf 8486511167091189219358) (lf 3288703019) (lf 3288703019)) (node (lf 53332287348809) (lf 1044933529236733964) (lf 53332287348809) (lf 53332287348809)) (node (lf 974935) (lf 140746884644876) (lf 974935) (lf 974935))) (node (node (lf 6789122479188201341064) (lf 126456320278586) (lf 8707836077074692112432) (lf 6789122479188201341064)) (node (lf 132503030849709) (lf 9371729710346070769708) (lf 132503030849709) (lf 132503030849709)) (node (lf 1576329145255452702) (lf 16577822828) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 70926889590897) (lf 901134) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 88521357615255) (lf 7896107267041817853976) (lf 1044956067211837532) (lf 88521357615255)) (node (lf 3959775259) (lf 7379562419573154644020) (lf 3959775259) (lf 3959775259)) (node (lf 66528037642343) (lf 6272613635771236352008) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326235) (lf 8707854076080038838292) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 10738188320) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 8265096193911231774748) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 9150666047623862812768) (lf 15638143177) (lf 15638143177)) (node (lf 141303419347121) (lf 84671790792716) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 99516339626131) (lf 109962437656616) (lf 792726999214194730) (lf 99516339626131)) (node (lf 59926403915789) (lf 8412499016312405999656) (lf 59926403915789) (lf 59926403915789)) (node (lf 103972048137830297584173128) (lf 1112482576783982618) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 9445854497302812229816) (lf 1062926485121908748) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102265185861787) (lf 123158724870216) (lf 17180917830) (lf 102265185861787)) (node (lf 1532083) (lf 8265042159511796252716) (lf 1532083) (lf 1532083)) (node (lf 15101305049) (lf 1153049059969204328) (lf 15101305049) (lf 15101305049)) (node (lf 141304358969537) (lf 6051252713483388846100) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 10625756950164884652056) (lf 6862900449926877265948) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 3959791645) (lf 8486403096093294919738) (lf 3959791645) (lf 3959791645)) (node (lf 108807751488355205487820872) (lf 6494019600652427411464) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3260715) (lf 6494019610548032061466) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9740205143286557491204) (lf 3473791) (lf 8707854082677108604960) (lf 9740205143286557491204)) (node (lf 101716705222821) (lf 8486529180390187106332) (lf 101716705222821) (lf 101716705222821)) (node (lf 14430134419) (lf 806221308240166920) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 9445453618654073847820) (lf 2023651) (lf 2023651))) (node (node (lf 2080579607) (lf 125355869110316) (lf 8117540263416377835562) (lf 2080579607)) (node (lf 1062946280693858444) (lf 8412616109902717845544) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 136903762026649) (lf 16577232932) (lf 136903762026649) (lf 136903762026649)) (node (lf 141304224768237) (lf 738675003700232206) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 2214830093) (lf 126458870415456) (lf 129757942218856) (lf 2214830093)) (node (lf 1515671) (lf 9371972904725949218860) (lf 1515671) (lf 1515671)) (node (lf 126459139874978) (lf 8117197971152999383048) (lf 126459139874978) (lf 126459139874978)) (node (lf 3227907) (lf 738671710131486740) (lf 3227907) (lf 3227907))) (node (node (lf 1335331) (lf 8412471988117571960860) (lf 1335331) (lf 1335331)) (node (lf 4362592303) (lf 9150548936441364922432) (lf 4362592303) (lf 4362592303)) (node (lf 136905372803241) (lf 127552476479496) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326269) (lf 10335535130) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1155085) (lf 92369446043676) (lf 792723699068698660) (lf 1155085)) (node (lf 32438747504683) (lf 8855193846986918133790) (lf 32438747504683) (lf 32438747504683)) (node (lf 1098999269653364884) (lf 806229005090111500) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389566549) (lf 765688909849247756) (lf 8389566549) (lf 8389566549))) (node (node (lf 48930482233353) (lf 138550143057966) (lf 9445795908718429044778) (lf 48930482233353)) (node (lf 1450033) (lf 8486529186987256873000) (lf 1450033) (lf 1450033)) (node (lf 68725718556701) (lf 12013928496) (lf 68725718556701) (lf 68725718556701)) (node (lf 140754603163894) (lf 90166262005774) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 121506572181645) (lf 139654083887216) (lf 990910671586295896) (lf 121506572181645)) (node (lf 8120705081) (lf 9150485876150976970798) (lf 8120705081) (lf 8120705081)) (node (lf 1099008066820260004) (lf 6051198663690790535176) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244303) (lf 9932881940) (lf 3244303) (lf 3244303))) (node (node (lf 88255274414894044227608580) (lf 9150359765465805717532) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325167) (lf 8412724213885960978504) (lf 17114325167) (lf 17114325167)) (node (lf 139104127590573) (lf 990866692194926600) (lf 139104127590573) (lf 139104127590573)) (node (lf 3195229) (lf 990876587799576602) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 8707628902695739670560) (lf 1335429)) (node (lf 3154452519) (lf 8855274910680699322396) (lf 3154452519) (lf 3154452519)) (node (lf 1153027620231053472) (lf 9150666041026793046100) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 62129856913457) (lf 5682263784414951669772) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161240211) (lf 117658348077086) (lf 972867686848200740) (lf 14161240211)) (node (lf 24741897609229) (lf 6420241649148895789096) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106505241) (lf 98415686828044) (lf 48934106505241) (lf 48934106505241)) (node (lf 2023639) (lf 1044912086343794700) (lf 2023639) (lf 2023639))) (node (node (lf 7969822190145161576584) (lf 139650460008506) (lf 8707854091473201627184) (lf 7969822190145161576584)) (node (lf 106114751766697) (lf 8264952087519248678956) (lf 106114751766697) (lf 106114751766697)) (node (lf 53332690051161) (lf 17181892736) (lf 53332690051161) (lf 53332690051161)) (node (lf 70926889525313) (lf 990910671452045326) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 855771900802187414) (lf 7896161310237346398232) (lf 1153042459476738140) (lf 855771900802187414)) (node (lf 138001260044443) (lf 9298113875234985246772) (lf 138001260044443) (lf 138001260044443)) (node (lf 66527500754985) (lf 8560009900915381501960) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326241) (lf 6493974574551758274586) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 140748226822176) (lf 11074117765)) (node (lf 26940786647049) (lf 9150539909450900865052) (lf 26940786647049) (lf 26940786647049)) (node (lf 127557845983368) (lf 9372063005305799114848) (lf 127557845983368) (lf 127557845983368)) (node (lf 16175145137) (lf 693631314737446924) (lf 16175145137) (lf 16175145137))) (node (node (lf 117108525703317) (lf 131952670539816) (lf 118758665027626) (lf 117108525703317)) (node (lf 130304007577771) (lf 9297942731852075089960) (lf 130304007577771) (lf 130304007577771)) (node (lf 136903762043093) (lf 1112510064575086618) (lf 136903762043093) (lf 136903762043093)) (node (lf 8523849851) (lf 693635708220506126) (lf 8523849851) (lf 8523849851))) (node (node (lf 18143888236565) (lf 136352864600136) (lf 129756868477016) (lf 18143888236565)) (node (lf 3557072917) (lf 9150485875051465343020) (lf 3557072917) (lf 3557072917)) (node (lf 15101304993) (lf 1153051258992459884) (lf 15101304993) (lf 15101304993)) (node (lf 141304224751809) (lf 7969714097152671875092) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 10625756967207516209176) (lf 8264852999531353325596) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362510365) (lf 9150611983537613340730) (lf 4362510365) (lf 4362510365)) (node (lf 136904835916005) (lf 8560054936911655288840) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178801) (lf 8707628899397204787226) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740205152083657170948) (lf 86871619387416) (lf 1062937480238186528) (lf 9740205152083657170948)) (node (lf 128104447385737) (lf 9371972895929856196636) (lf 128104447385737) (lf 128104447385737)) (node (lf 12544200349672429731860) (lf 806234502379896840) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2056403) (lf 7969732107153134878732) (lf 2056403) (lf 2056403))) (node (node (lf 10268893319) (lf 138550008840236) (lf 9445705836725881471018) (lf 10268893319)) (node (lf 61026184060943) (lf 7896161319033439420456) (lf 61026184060943) (lf 61026184060943)) (node (lf 136903761928345) (lf 1062947929356861476) (lf 136903761928345) (lf 136903761928345)) (node (lf 141304224653533) (lf 1062934181702746126) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51129237020685) (lf 139653010145376) (lf 140753327095916) (lf 51129237020685)) (node (lf 1466519) (lf 9372026947921477763116) (lf 1466519) (lf 1466519)) (node (lf 107598678076773038304280612) (lf 666607512983814152) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178761) (lf 765693305211404308) (lf 3178761) (lf 3178761))) (node (node (lf 15235063971) (lf 9297915703657241051164) (lf 15235063971) (lf 15235063971)) (node (lf 8523341883) (lf 9371954901322555981888) (lf 8523341883) (lf 8523341883)) (node (lf 8855486620552901755048) (lf 972852292208869384) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162439) (lf 140747824168986) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10470137988) (lf 105563585773596) (lf 8707655926492527198244) (lf 10470137988)) (node (lf 1342104577746755618) (lf 8264916051025648255006) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 103367511432038939215151126) (lf 806237801183264780) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114405) (lf 8117360102938608271372) (lf 16712114405) (lf 16712114405))) (node (node (lf 88520954929289) (lf 109963242962996) (lf 120958090969136) (lf 88520954929289)) (node (lf 62125695688745) (lf 9150620980841263448104) (lf 62125695688745) (lf 62125695688745)) (node (lf 139103053717661) (lf 2023494) (lf 139103053717661) (lf 139103053717661)) (node (lf 140204511772862) (lf 93464796938254) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 990878240020267148) (lf 6420169582758764707864) (lf 1044953867785846872) (lf 990878240020267148)) (node (lf 12953526453) (lf 8855401021365870575662) (lf 12953526453) (lf 12953526453)) (node (lf 108203214782563847118798886) (lf 7969660047360073564168) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178773) (lf 140747421515796) (lf 3178773) (lf 3178773))) (node (node (lf 99517413531813) (lf 6862972507520915324956) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362543153) (lf 9371954905720602493000) (lf 4362543153) (lf 4362543153)) (node (lf 138554371768492) (lf 74774173433864) (lf 138554371768492) (lf 138554371768492)) (node (lf 3277151) (lf 84669778083866) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 89070240841860) (lf 3244399) (lf 7969786161343779700768) (lf 89070240841860)) (node (lf 11745435815) (lf 8855301932278463594524) (lf 11745435815) (lf 11745435815)) (node (lf 1468220762355195910) (lf 8486511197877514797142) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 70926084186161) (lf 666609715362562060) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 83417800140907063963435012) (lf 136350046027806) (lf 9445723847825856102436) (lf 83417800140907063963435012)) (node (lf 3288703013) (lf 7379472340983537303592) (lf 3288703013) (lf 3288703013)) (node (lf 53332287332377) (lf 98417699536910) (lf 53332287332377) (lf 53332287332377)) (node (lf 113643749955258445950943288) (lf 8560262104693537964044) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10404224882845128286226) (lf 123158187999296) (lf 1044931877956026416) (lf 10404224882845128286226)) (node (lf 864788446912544936) (lf 8855274919476792344620) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 53332690018337) (lf 135804182315096) (lf 53332690018337) (lf 53332690018337)) (node (lf 70926620958785) (lf 1044956066809085966) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1318945) (lf 9150539907251877609496) (lf 1062977062791118952) (lf 1318945)) (node (lf 1126002723126591642) (lf 9298167918430513791028) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 62129454227497) (lf 6493992579054663139336) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309861) (lf 720660609083113498) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 1062937480237989920) (lf 4764803079)) (node (lf 89464347826477860678582308) (lf 9150548916650155622428) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1843401) (lf 9150666049822886068324) (lf 1843401) (lf 1843401)) (node (lf 958563) (lf 9445426597056309575692) (lf 958563) (lf 958563))) (node (node (lf 117110136348821) (lf 95669054717996) (lf 129753781469226) (lf 117110136348821)) (node (lf 97318390243469) (lf 7379535391378320605224) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709622509721) (lf 10737836064) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980598971) (lf 9932275726) (lf 16980598971) (lf 16980598971))) (node (node (lf 15944730714125) (lf 123159530176596) (lf 127558113624156) (lf 15944730714125)) (node (lf 828761849185206420) (lf 8486511174787770613804) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 141302345441441) (lf 5682227753418909384712) (lf 141302345441441) (lf 141302345441441)) (node (lf 141303956119745) (lf 720657311621971988) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 106113677893785) (lf 9371657643955939688476) (lf 106113677893785) (lf 106113677893785)) (node (lf 3557138461) (lf 9298276008120105762874) (lf 3557138461) (lf 3557138461)) (node (lf 136904835915977) (lf 96766150443016) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391797) (lf 7969786158045244817434) (lf 3391797) (lf 3391797)))) (node (node (node (lf 92919001325701) (lf 98966247473176) (lf 1062937480372518944) (lf 92919001325701)) (node (lf 128105521160329) (lf 9150666010240467468316) (lf 128105521160329) (lf 128105521160329)) (node (lf 119311307530389) (lf 135798813605896) (lf 119311307530389) (lf 119311307530389)) (node (lf 1728691) (lf 6494019602851450667020) (lf 1728691) (lf 1728691))) (node (node (lf 10671546503) (lf 105564793733166) (lf 9445723851124390985770) (lf 10671546503)) (node (lf 97318524510375) (lf 8265105207707556298792) (lf 97318524510375) (lf 97318524510375)) (node (lf 9150593986187843141784) (lf 12013879338) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1153060609606910172) (lf 87965628104718) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 88521223397517) (lf 138553766936676) (lf 1062968266563715142) (lf 88521223397517)) (node (lf 1368215) (lf 8264952088618760306734) (lf 1368215) (lf 1368215)) (node (lf 130307497681061) (lf 9126920200) (lf 130307497681061) (lf 130307497681061)) (node (lf 3326217) (lf 96766955749396) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 6862963500321660567580) (lf 1351717) (lf 1351717)) (node (lf 12953575611) (lf 9372062987713613070400) (lf 12953575611) (lf 12953575611)) (node (lf 1941613) (lf 8117540244724680163336) (lf 1941613) (lf 1941613)) (node (lf 3293511) (lf 972862188216320026) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1215997190170861574) (lf 123155772080156) (lf 11006623780) (lf 1215997190170861574)) (node (lf 102816082649251) (lf 8264925058224903012382) (lf 102816082649251) (lf 102816082649251)) (node (lf 1108004270019068054) (lf 12013633548) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980549845) (lf 792710507613519884) (lf 16980549845) (lf 16980549845))) (node (node (lf 101715631349909) (lf 136351522422836) (lf 11812061232) (lf 101715631349909)) (node (lf 11215908654132681343016) (lf 9298275998224501112872) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 138553297895580) (lf 16577691740) (lf 138553297895580) (lf 138553297895580)) (node (lf 70927023841377) (lf 11811553294) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 52229017165851) (lf 8264843990133075312664) (lf 1044953868188581976) (lf 52229017165851)) (node (lf 12953526441) (lf 8855473078959908634670) (lf 12953526441) (lf 12953526441)) (node (lf 1108013067185963174) (lf 84671522357256) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3293461) (lf 1062930883168223252) (lf 3293461) (lf 3293461))) (node (node (lf 125905424130181) (lf 8264925057125391384604) (lf 125905424130181) (lf 125905424130181)) (node (lf 70922862469153) (lf 8855473093253559795784) (lf 70922862469153) (lf 70922862469153)) (node (lf 69826572574767) (lf 9445795890026731372552) (lf 69826572574767) (lf 69826572574767)) (node (lf 3375457) (lf 6272631663363885400096) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 286725) (lf 3359079) (lf 8707601881097975398432) (lf 286725)) (node (lf 6641602578041397330052) (lf 7084360458003596869660) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115288670369) (lf 9372026963314640552008) (lf 106115288670369) (lf 106115288670369)) (node (lf 13503584177088541540398) (lf 76970511679500) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1204243) (lf 138548935098396) (lf 972867685371658276) (lf 1204243)) (node (lf 102266259726498) (lf 8265006123018195828766) (lf 102266259726498) (lf 102266259726498)) (node (lf 48934106603593) (lf 1112507864612274188) (lf 48934106603593) (lf 48934106603593)) (node (lf 991351) (lf 127552744914956) (lf 991351) (lf 991351))) (node (node (lf 119307817394313) (lf 116560715481146) (lf 8117540266714912718896) (lf 119307817394313)) (node (lf 11216124835161333661736) (lf 8412499018511429255212) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 69825364418591) (lf 15570231400) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023743073) (lf 770062) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 52228882915351) (lf 7822194189957278826520) (lf 1062970465587019868) (lf 52228882915351)) (node (lf 16711622809) (lf 7084387492795500675124) (lf 16711622809) (lf 16711622809)) (node (lf 66527500755045) (lf 8707556831907562078216) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244315) (lf 972858890755178516) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409392645) (lf 3441009) (lf 10737991712) (lf 1409392645)) (node (lf 11745419399) (lf 9298059818845317169180) (lf 11745419399) (lf 11745419399)) (node (lf 48933166964745) (lf 9150612004428334268512) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177961) (lf 666609718046916620) (lf 16175177961) (lf 16175177961))) (node (node (lf 86321931657363) (lf 98967321215016) (lf 96768432144426) (lf 86321931657363)) (node (lf 59926672416781) (lf 9371720700947792756776) (lf 59926672416781) (lf 59926672416781)) (node (lf 53332287234073) (lf 140749501890574) (lf 53332287234073) (lf 53332287234073)) (node (lf 141303956054201) (lf 990868891218182156) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 102815008792731) (lf 138551351017536) (lf 15570108486) (lf 102815008792731)) (node (lf 434227) (lf 8855301941074556616748) (lf 434227) (lf 434227)) (node (lf 70925010280481) (lf 1062977067421630568) (lf 70925010280481) (lf 70925010280481)) (node (lf 141304359002305) (lf 84672327663636) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 53328528777241) (lf 9150666008041444212760) (lf 53328528777241) (lf 53328528777241)) (node (lf 3959857197) (lf 9372026952319524274228) (lf 3959857197) (lf 3959857197)) (node (lf 66528037642281) (lf 738665111987978248) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162411) (lf 7969732114849716273178) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3383707) (lf 972865487824945184) (lf 1122313)) (node (lf 97318121824393) (lf 9150593952646429409308) (lf 97318121824393) (lf 97318121824393)) (node (lf 5839167571) (lf 9150666050922397696102) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 7969714092754625363980) (lf 2007251) (lf 2007251))) (node (node (lf 7822230220957683957892) (lf 116559775957036) (lf 1044928579018211370) (lf 7822230220957683957892)) (node (lf 1062946280693907620) (lf 9150449844055423057960) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 136904298930389) (lf 806237802793877540) (lf 136904298930389) (lf 136904298930389)) (node (lf 8658067549) (lf 1044916484389896206) (lf 8658067549) (lf 8658067549))) (node (node (lf 18143888187405) (lf 138552827412566) (lf 15838576734) (lf 18143888187405)) (node (lf 1515699) (lf 8486529189186280128556) (lf 1515699) (lf 1515699)) (node (lf 15504023779) (lf 76974940848136) (lf 15504023779) (lf 15504023779)) (node (lf 9482770504547611443392) (lf 8117306064141126238228) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 1008911880453079196) (lf 7379454319987958022172) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 11658900736126092673052) (lf 9298113881832055013440) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 136904835899593) (lf 118756383326216) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359035) (lf 10335338522) (lf 3359035) (lf 3359035)))) (node (node (node (lf 900812293645844612) (lf 138548666662936) (lf 8560054952304818077732) (lf 900812293645844612)) (node (lf 8560118009301034123400) (lf 9372080982320913285148) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1098999269854716114) (lf 98415418392584) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 8121131093) (lf 765688908775505932) (lf 8121131093) (lf 8121131093))) (node (node (lf 18143619751945) (lf 126455514972206) (lf 1044928579421143082) (lf 18143619751945)) (node (lf 104465417232554) (lf 9150593959243499175976) (lf 104465417232554) (lf 104465417232554)) (node (lf 8389402717) (lf 1062947929759514666) (lf 8389402717) (lf 8389402717)) (node (lf 115457138711704186634747966) (lf 765702099425329166) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 88521223348365) (lf 139653412798566) (lf 129749620604998) (lf 88521223348365)) (node (lf 4362543157) (lf 7822320302841473335342) (lf 4362543157) (lf 4362543157)) (node (lf 9003074085041039229092) (lf 1044909887320080392) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293453) (lf 9932685332) (lf 3293453) (lf 3293453))) (node (node (lf 88255274414894044227608610) (lf 8412490002516081475612) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819325087) (lf 8265105225299742343240) (lf 12819325087) (lf 12819325087)) (node (lf 139104396091621) (lf 990866691121184776) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424599) (lf 990876586725834778) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1161947396767268868) (lf 3211625) (lf 8117333092335960277024) (lf 1161947396767268868)) (node (lf 8412526040113556504708) (lf 7822257242551085383708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194036617376) (lf 9150593983432754987092) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 70926084202605) (lf 1044912086343335948) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10403094675) (lf 102265185058846) (lf 8117540260117842952228) (lf 10403094675)) (node (lf 26941055131661) (lf 8855446048566051340318) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526963769431) (lf 1112516660705427468) (lf 66526963769431) (lf 66526963769431)) (node (lf 2040055) (lf 972854491232124940) (lf 2040055) (lf 2040055))) (node (node (lf 7969714099905612644488) (lf 131953878499386) (lf 972874283917967408) (lf 7969714099905612644488)) (node (lf 106114751783081) (lf 6862999537914772619308) (lf 106114751783081) (lf 106114751783081)) (node (lf 12913288357932668993566) (lf 901171) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 70926889590881) (lf 17180917774) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 105014166282395) (lf 8265042148516679974936) (lf 9445777921807710224476) (lf 105014166282395)) (node (lf 94905178124557991190806554) (lf 8265006135112823734324) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 62129454243913) (lf 6493974564656153624584) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178785) (lf 1044916484390502420) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10000343173) (lf 3375481) (lf 127554087092256) (lf 10000343173)) (node (lf 1384489) (lf 8412670146501176623132) (lf 1384489) (lf 1384489)) (node (lf 14564270217) (lf 9298240000213807661152) (lf 14564270217) (lf 14564270217)) (node (lf 16175177905) (lf 693631313126834188) (lf 16175177905) (lf 16175177905))) (node (node (lf 117110136283283) (lf 123156577386536) (lf 8560081977201117233194) (lf 117110136283283)) (node (lf 7315234829) (lf 8486285992607378423848) (lf 7315234829) (lf 7315234829)) (node (lf 103971162662587912732344344) (lf 1112485875318915098) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9187586568371679461560) (lf 76973196689420) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 102265051635858) (lf 125357748158536) (lf 120960775323736) (lf 102265051635858)) (node (lf 1466531) (lf 8412616112101741101100) (lf 1466531) (lf 1466531)) (node (lf 141302345474265) (lf 1153057309863182440) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304358904001) (lf 6493974571253223391252) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 87046201075363972919820312) (lf 7084261378811794538524) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 8389091373) (lf 8486511182484352008250) (lf 8389091373) (lf 8389091373)) (node (lf 108807456308923179341512744) (lf 93467615510536) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309867) (lf 93468823470106) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740205152082650513412) (lf 3506559) (lf 990879886334459936) (lf 9740205152082650513412)) (node (lf 97318121808009) (lf 8855464061865049227292) (lf 97318121808009) (lf 97318121808009)) (node (lf 117661972979858) (lf 98415417606152) (lf 117661972979858) (lf 117661972979858)) (node (lf 2023635) (lf 6272631652368769122316) (lf 2023635) (lf 2023635))) (node (node (lf 5838725143) (lf 126455380754476) (lf 8560262121186212380714) (lf 5838725143)) (node (lf 1433647) (lf 8486403086197690269736) (lf 1433647) (lf 1433647)) (node (lf 136904298930377) (lf 98417297113124) (lf 136904298930377) (lf 136904298930377)) (node (lf 141304224768221) (lf 765696601867108366) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 51129505521677) (lf 131956428636256) (lf 15570157672) (lf 51129505521677)) (node (lf 2023609) (lf 9150620983040286703660) (lf 2023609) (lf 2023609)) (node (lf 1876069) (lf 630578720930889736) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 9445471637450629873684) (lf 3318163) (lf 3318163))) (node (node (lf 2885984291) (lf 8486258964412544385052) (lf 2885984291) (lf 2885984291)) (node (lf 4362592287) (lf 8855446067257749012544) (lf 4362592287) (lf 4362592287)) (node (lf 136904835670185) (lf 129751499767816) (lf 136904835670185) (lf 136904835670185)) (node (lf 3350935) (lf 127553684439066) (lf 3350935) (lf 3350935)))) (node (node (node (lf 3020136461) (lf 94568469331996) (lf 7969786163542802956324) (lf 3020136461)) (node (lf 10994520702001000833058) (lf 6420241643651337650206) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1098999269854716052) (lf 1112473779751305228) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 7852564565) (lf 9445498654650347634700) (lf 7852564565) (lf 7852564565))) (node (node (lf 84628054252196339615170568) (lf 139649654702126) (lf 1153014971686043690) (lf 84628054252196339615170568)) (node (lf 26941189365801) (lf 8855464068462118993960) (lf 26941189365801) (lf 26941189365801)) (node (lf 12839492374438441811996) (lf 16577331248) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1153061709118619838) (lf 1062939679260966926) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 720662262378037388) (lf 138555109113976) (lf 8707854113463434182744) (lf 720662262378037388)) (node (lf 3825541145) (lf 8265096203806836424750) (lf 3825541145) (lf 3825541145)) (node (lf 1099008067021611172) (lf 6493920521460625080328) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3260687) (lf 127553281785876) (lf 3260687) (lf 3260687))) (node (node (lf 99517145063587) (lf 9297933718055750565916) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325151) (lf 8855446071655795523656) (lf 17114325151) (lf 17114325151)) (node (lf 138554573168868) (lf 9445723832432693313544) (lf 138554573168868) (lf 138554573168868)) (node (lf 3162463) (lf 9445723842328297963546) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 765699904965525536) (lf 1204359)) (node (lf 6912548903) (lf 9150422815860589019164) (lf 6912548903) (lf 6912548903)) (node (lf 1153027619828400288) (lf 9298239993616737894484) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 70926084202545) (lf 5903624713299868942348) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7748434236364146507923) (lf 123155906297886) (lf 990882084283973668) (lf 7748434236364146507923)) (node (lf 59926403964965) (lf 6641602578033813061672) (lf 59926403964965) (lf 59926403964965)) (node (lf 66526426882073) (lf 1153019920293822476) (lf 66526426882073) (lf 66526426882073)) (node (lf 2039929) (lf 1152998479011299340) (lf 2039929) (lf 2039929))) (node (node (lf 7969822190145161560200) (lf 109964048269376) (lf 990888682427482160) (lf 7969822190145161560200)) (node (lf 132503030833321) (lf 8486313016404165951532) (lf 132503030833321) (lf 132503030833321)) (node (lf 70925010329693) (lf 135804450734150) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889394241) (lf 118753564753934) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 104464343359642) (lf 8265096191712208519192) (lf 1153049056546455646) (lf 104464343359642)) (node (lf 855786745484361882) (lf 8855401024664405458996) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 57731273269289) (lf 8707583853505326350344) (lf 57731273269289) (lf 57731273269289)) (node (lf 3195173) (lf 87971265249306) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3473785) (lf 990879885126320160) (lf 11074183301)) (node (lf 57727649128485) (lf 9298113862040845713436) (lf 57727649128485) (lf 57727649128485)) (node (lf 893021) (lf 9372081019704308629600) (lf 893021) (lf 893021)) (node (lf 17248952497) (lf 8559982881516640485388) (lf 17248952497) (lf 17248952497))) (node (node (lf 99516071190661) (lf 136350717116456) (lf 120957688315946) (lf 99516071190661)) (node (lf 95119232770189) (lf 9371729708147047514152) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311441764505) (lf 135800021565466) (lf 119311441764505) (lf 119311441764505)) (node (lf 8389615675) (lf 720657306387382286) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143888236557) (lf 138551887888456) (lf 14496415832) (lf 18143888236557)) (node (lf 93091568007182266614972436) (lf 8486457131592242069548) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 141302345474209) (lf 140749501890670) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224686273) (lf 8117288049742616723476) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 106113677910173) (lf 8412426952121298173980) (lf 106113677910173) (lf 106113677910173)) (node (lf 8389140533) (lf 9298185936127558189114) (lf 8389140533) (lf 8389140533)) (node (lf 128108608659657) (lf 8707628889501600137224) (lf 128108608659657) (lf 128108608659657)) (node (lf 3211569) (lf 765696606430642202) (lf 3211569) (lf 3211569)))) (node (node (node (lf 92919001325703) (lf 92369177608216) (lf 87968312967200) (lf 92919001325703)) (node (lf 101716705222793) (lf 8855473069064303984668) (lf 101716705222793) (lf 101716705222793)) (node (lf 102762974726248130400632852) (lf 806237800914829320) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056371) (lf 8117306059743079727116) (lf 2056371) (lf 2056371))) (node (node (lf 14429659287) (lf 139649520484396) (lf 8560280135584721895466) (lf 14429659287)) (node (lf 61026049810447) (lf 8265096200508301541416) (lf 61026049810447) (lf 61026049810447)) (node (lf 9150593986187843240136) (lf 98417297440804) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 139104664527069) (lf 738678302235164686) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6241361941) (lf 126459138850916) (lf 17180917870) (lf 6241361941)) (node (lf 1564839) (lf 9298276000423524368428) (lf 1564839) (lf 1564839)) (node (lf 13134604255219359170596) (lf 720650709317566472) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3211529) (lf 7969759133148945661972) (lf 3211529) (lf 3211529))) (node (node (lf 11476983971) (lf 9371702679952213475356) (lf 11476983971) (lf 11476983971)) (node (lf 4228243487) (lf 9298185939426093072448) (lf 4228243487) (lf 4228243487)) (node (lf 9150634525732254580904) (lf 990866690986786824) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211591) (lf 1044919782925189146) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11543879812) (lf 109961632350236) (lf 11006427172) (lf 11543879812)) (node (lf 1342104577880973346) (lf 9371720695450234617886) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 119311441748119) (lf 1112482575844458508) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114389) (lf 792710506539778060) (lf 16712114389) (lf 16712114389))) (node (node (lf 119307817394327) (lf 125356405981236) (lf 11811930160) (lf 119307817394327)) (node (lf 62126769446959) (lf 9298194933431208296488) (lf 62126769446959) (lf 62126769446959)) (node (lf 138553499295956) (lf 14496981080) (lf 138553499295956) (lf 138553499295956)) (node (lf 2105473) (lf 1044928579017981966) (lf 2105473) (lf 2105473))) (node (node (lf 990879889489035404) (lf 6641530511643681980440) (lf 1062968266563764312) (lf 990879889489035404)) (node (lf 12416622761) (lf 8855446057362144362542) (lf 12416622761) (lf 12416622761)) (node (lf 108203214782563847118569510) (lf 8707529810309797806088) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3195157) (lf 972858889278636052) (lf 3195157) (lf 3195157))) (node (node (lf 125905692598437) (lf 7084333436405832597532) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362477601) (lf 8486529204579442917448) (lf 4362477601) (lf 4362477601)) (node (lf 1135039063399366828) (lf 8707908112678497615880) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3293535) (lf 8707908122574102265882) (lf 3293535) (lf 3293535))))) (node (node (node (node (lf 1089541) (lf 3285391) (lf 8117360113933724549152) (lf 1089541)) (node (lf 11342766215) (lf 8412616103305648078876) (lf 11342766215) (lf 11342766215)) (node (lf 1468229558448218118) (lf 9150593984532266614870) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 70926084153393) (lf 7969660049559096819724) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 83418980732527781374738436) (lf 138549069316126) (lf 1062939679261442084) (lf 83418980732527781374738436)) (node (lf 26941055082509) (lf 8264916056523206393896) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426865737) (lf 1466382) (lf 66526426865737) (lf 66526426865737)) (node (lf 113643749955258445950812216) (lf 972854492708667404) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1270031589472165906) (lf 125357211287616) (lf 1062946276465541168) (lf 1270031589472165906)) (node (lf 1080961229026328744) (lf 9150422824656682041388) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 70925010329633) (lf 1112516665805701208) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926084087873) (lf 129749620604942) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 53328528793629) (lf 8265105198911463276568) (lf 1153049056546504808) (lf 53328528793629)) (node (lf 4362559541) (lf 9371954894725486215220) (lf 4362559541) (lf 4362559541)) (node (lf 66527500738633) (lf 90169080578056) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326245) (lf 8560009910810986151962) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764852231) (lf 3219847) (lf 8117540257918819696672) (lf 4764852231)) (node (lf 89464347826477860678582280) (lf 9371909845535072895004) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1974473) (lf 9372026978707803340900) (lf 1974473) (lf 1974473)) (node (lf 958547) (lf 6272613637970259607564) (lf 958547) (lf 958547))) (node (node (lf 6641530511650192507012) (lf 98967589650476) (lf 11409408042) (lf 6641530511650192507012)) (node (lf 130304007577765) (lf 9297996775047603634216) (lf 130304007577765) (lf 130304007577765)) (node (lf 136903762043081) (lf 12013797408) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114816699) (lf 81368558239758) (lf 17114816699) (lf 17114816699))) (node (node (lf 1946378261) (lf 131955623329876) (lf 129757136912476) (lf 1946378261)) (node (lf 1098979476296319140) (lf 8855446056262632734764) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 17248821409) (lf 5903588682303826657288) (lf 17248821409) (lf 17248821409)) (node (lf 141303419248833) (lf 9445453623052120358932) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 123705863938201) (lf 6346436651858344083484) (lf 123705863938201) (lf 123705863938201)) (node (lf 8389042221) (lf 7896107289032050409536) (lf 8389042221) (lf 8389042221)) (node (lf 136904835915945) (lf 7969786148149640167432) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473717) (lf 8117360110635189665818) (lf 3473717) (lf 3473717)))) (node (node (node (lf 110511187370117) (lf 116558433779736) (lf 93469494558756) (lf 110511187370117)) (node (lf 6789194545579406164104) (lf 9298239962830412316700) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 121510330785941) (lf 1044933528968298504) (lf 121510330785941) (lf 121510330785941)) (node (lf 9224480056518695862450) (lf 93467883945996) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429708439) (lf 109962840309806) (lf 1044928579018407978) (lf 14429708439)) (node (lf 105015240155307) (lf 8412679160297501147176) (lf 105015240155307) (lf 105015240155307)) (node (lf 9150593986187708924056) (lf 1112507866625540138) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 1139548161054703836) (lf 972865486348091406) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 121506840682651) (lf 139653278580836) (lf 118754638495814) (lf 121506840682651)) (node (lf 2023591) (lf 8412526041208705155118) (lf 2023591) (lf 2023591)) (node (lf 134706081112293) (lf 74771488423944) (lf 134706081112293) (lf 134706081112293)) (node (lf 3178765) (lf 7969786154746709934100) (lf 3178765) (lf 3178765))) (node (node (lf 55528357437477) (lf 7084324429206577840156) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575599) (lf 7896161336625625464904) (lf 12953575599) (lf 12953575599)) (node (lf 68727060930661) (lf 972852292611670024) (lf 68727060930661) (lf 68727060930661)) (node (lf 3342663) (lf 8560262112390119358490) (lf 3342663) (lf 3342663)))) (node (node (node (lf 148436083138566) (lf 125354795368476) (lf 127554355527716) (lf 148436083138566)) (node (lf 837765199746654370) (lf 8855220868584682405918) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 135254427492502) (lf 16577036300) (lf 135254427492502) (lf 135254427492502)) (node (lf 16980549813) (lf 9395814412) (lf 16980549813) (lf 16980549813))) (node (node (lf 119307817394325) (lf 138550545711156) (lf 140749300564016) (lf 119307817394325)) (node (lf 91882494649641645491191848) (lf 9372080988917983051816) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1135030266232471708) (lf 1466462) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70927023841345) (lf 1044931877552914446) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 18144022421519) (lf 9150287705672744402968) (lf 1062968266698096728) (lf 18144022421519)) (node (lf 12953526425) (lf 9150620984139798331438) (lf 12953526425) (lf 12953526425)) (node (lf 135255501365414) (lf 7969687068957837836296) (lf 135255501365414) (lf 135255501365414)) (node (lf 3375385) (lf 8117540251321749930004) (lf 3375385) (lf 3375385))) (node (node (lf 99517413499013) (lf 8855220867485170778140) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268019740704) (lf 9150620998433449492552) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 69826438291503) (lf 666609712007069708) (lf 69826438291503) (lf 69826438291503)) (node (lf 3490145) (lf 6493992592248802672672) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155655) (lf 3408231) (lf 738678307201253408) (lf 155655)) (node (lf 8412526040113757855906) (lf 7896017197248293535772) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197695665) (lf 8265105231896812109908) (lf 141300197695665) (lf 141300197695665)) (node (lf 1648386740300070958) (lf 972854491231666188) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1812111379) (lf 139648446742556) (lf 990882084149575716) (lf 1812111379)) (node (lf 1417261) (lf 8855301933377975222302) (lf 1417261) (lf 1417261)) (node (lf 66526426882133) (lf 1112510063635562508) (lf 66526426882133) (lf 66526426882133)) (node (lf 1040503) (lf 129751768203276) (lf 1040503) (lf 1040503))) (node (node (lf 119309428072601) (lf 123157785346106) (lf 972874282844225584) (lf 119309428072601)) (node (lf 97318524526761) (lf 8486285994806401679404) (lf 97318524526761) (lf 97318524526761)) (node (lf 1576329145255452758) (lf 16577790056) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 70927023743041) (lf 15570108430) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 52228882915343) (lf 7822230218754297856024) (lf 1153042459476607068) (lf 52228882915343)) (node (lf 1531963) (lf 8264979113515059462196) (lf 1531963) (lf 1531963)) (node (lf 57731273498697) (lf 693629116787933192) (lf 57731273498697) (lf 57731273498697)) (node (lf 3277083) (lf 990873288190951444) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 118757993938976) (lf 2483134469)) (node (lf 15503581351) (lf 9371846795140289593372) (lf 15503581351) (lf 15503581351)) (node (lf 57729259986953) (lf 8855473106447699329120) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057856689) (lf 9445399575458545303564) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 99516071190675) (lf 102265856147496) (lf 7969786166841337839658) (lf 99516071190675)) (node (lf 3020201997) (lf 7379481348182792060968) (lf 3020201997) (lf 3020201997)) (node (lf 66526963769369) (lf 12013699092) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445854497302812360920) (lf 9445723834631716569100) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 837756402579759250) (lf 139650862661696) (lf 15838576710) (lf 837756402579759250)) (node (lf 483379) (lf 9298023798844391161900) (lf 483379) (lf 483379)) (node (lf 12987084341976450695200) (lf 1112518865902731368) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304358969585) (lf 8117261028144852451348) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 53330676293657) (lf 6346391615862070296604) (lf 53330676293657) (lf 53330676293657)) (node (lf 3959857181) (lf 9372062981116543303732) (lf 3959857181) (lf 3959857181)) (node (lf 62129453998121) (lf 738665113061720072) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195179) (lf 738675007592628250) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40134926082057) (lf 3408255) (lf 990879885260718112) (lf 40134926082057)) (node (lf 128104984289447) (lf 9298167905236374257692) (lf 128104984289447) (lf 128104984289447)) (node (lf 14430150867) (lf 9372026979807314968678) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 8117288045344570212364) (lf 2007219) (lf 2007219))) (node (node (lf 7822230220957885309060) (lf 117659287601196) (lf 1062942977796128810) (lf 7822230220957885309060)) (node (lf 1062946280693907596) (lf 9371810772940340330536) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 136903762026697) (lf 806241101328810020) (lf 136903762026697) (lf 136903762026697)) (node (lf 8389501021) (lf 1062930883167813646) (lf 8389501021) (lf 8389501021))) (node (node (lf 2214830101) (lf 139652339056726) (lf 901214) (lf 2214830101)) (node (lf 1564857) (lf 9150611975841031946284) (lf 1564857) (lf 1564857)) (node (lf 15369789603) (lf 630578719320277000) (lf 15369789603) (lf 15369789603)) (node (lf 9482761497348356702400) (lf 738671709057744916) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1008911880453079192) (lf 7822176177757792567324) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1564735) (lf 9371900858127027437632) (lf 1564735) (lf 1564735)) (node (lf 136904835899561) (lf 120955406614536) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244349) (lf 118757591285786) (lf 3244349) (lf 3244349)))) (node (node (node (lf 900812294652502150) (lf 139648178307096) (lf 8707628904894762926116) (lf 900812294652502150)) (node (lf 8560118009301034107016) (lf 6420223629252828135454) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 990910679573217428) (lf 1153019920025387016) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8121131061) (lf 8560054939110678544396) (lf 8121131061) (lf 8121131061))) (node (node (lf 48930482233365) (lf 131953073193006) (lf 9445777894319919530026) (lf 48930482233365)) (node (lf 104465417232550) (lf 9298167911833444024360) (lf 104465417232550) (lf 104465417232550)) (node (lf 68725987057693) (lf 1112518861741981738) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138711704186634616894) (lf 11006148622) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 121506840682645) (lf 136355548954736) (lf 7382745158) (lf 121506840682645)) (node (lf 3825639465) (lf 8412616113201252728878) (lf 3825639465) (lf 3825639465)) (node (lf 1062977070778040484) (lf 74774172778504) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3162383) (lf 118757188632596) (lf 3162383) (lf 3162383))) (node (node (lf 88255274378863047984037892) (lf 8486276978811053899804) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 8486466154184659615816) (lf 17114325179) (lf 17114325179)) (node (lf 132507057823917) (lf 8560280116893024223240) (lf 132507057823917) (lf 132507057823917)) (node (lf 3490135) (lf 8560280126788628873242) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 765699903891783712) (lf 1106053)) (node (lf 8412526040113757855876) (lf 8264979100320919928860) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1153027620231119024) (lf 8855473099850629562452) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 62129856946225) (lf 76973196034060) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14161191059) (lf 105563719991326) (lf 972867685774458916) (lf 14161191059)) (node (lf 59926672416811) (lf 9371954882630858309662) (lf 59926672416811) (lf 59926672416811)) (node (lf 53332287348761) (lf 1062947927746248716) (lf 53332287348761) (lf 53332287348761)) (node (lf 2089207) (lf 990868890010042380) (lf 2089207) (lf 2089207))) (node (node (lf 7969822190145161576596) (lf 136351925076026) (lf 990888681353740336) (lf 7969822190145161576596)) (node (lf 132503030849705) (lf 7084360466799689891884) (lf 132503030849705) (lf 132503030849705)) (node (lf 1576329145188270110) (lf 1466478) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 70926889590849) (lf 120952453644302) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 855771900802187414) (lf 8855337958876459368472) (lf 1062970465721352284) (lf 855771900802187414)) (node (lf 105015911211163) (lf 8855301945472603127860) (lf 105015911211163) (lf 105015911211163)) (node (lf 62129454243881) (lf 87970057289736) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211553) (lf 81371243200532) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074084997) (lf 3408249) (lf 129753110380576) (lf 11074084997)) (node (lf 26940786663461) (lf 8486457122796149047324) (lf 26940786663461) (lf 26940786663461)) (node (lf 15638012041) (lf 9372026976508780085344) (lf 15638012041) (lf 15638012041)) (node (lf 17248952553) (lf 7969687071156861091852) (lf 17248952553) (lf 17248952553))) (node (node (lf 86321931657349) (lf 125355600674856) (lf 8707655929791062081578) (lf 86321931657349)) (node (lf 97318390292645) (lf 8855220874082240544808) (lf 97318390292645) (lf 97318390292645)) (node (lf 103972048106303450790821912) (lf 12013748250) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 9445854497302006923448) (lf 1152998479011495948) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 102265185853586) (lf 126457259802696) (lf 14496284760) (lf 102265185853586)) (node (lf 1466515) (lf 8486403088396713525292) (lf 1466515) (lf 1466515)) (node (lf 123709890961569) (lf 129754385465452) (lf 123709890961569) (lf 123709890961569)) (node (lf 141304224751857) (lf 87970862596116) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 10625756967207516225564) (lf 7822131141761518780444) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8389091357) (lf 9298167921729048674362) (lf 8389091357) (lf 8389091357)) (node (lf 108807751488355205487591464) (lf 8117333079141820743688) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326251) (lf 765696603746287642) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79791760605869319544422404) (lf 3178881) (lf 9445723845626832846880) (lf 79791760605869319544422404)) (node (lf 128104984289445) (lf 9150611967044938924060) (lf 128104984289445) (lf 128104984289445)) (node (lf 1744981) (lf 806229004821676040) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 90169349013516) (lf 2023603) (lf 2023603))) (node (node (lf 10268893331) (lf 131952938975276) (lf 8707836073776157229098) (lf 10268893331)) (node (lf 26941189349391) (lf 8855337967672552390696) (lf 26941189349391) (lf 26941189349391)) (node (lf 123709622395033) (lf 990890335318802468) (lf 123709622395033) (lf 123709622395033)) (node (lf 139105067180253) (lf 10334978062) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6241394717) (lf 136354475212896) (lf 140753058660456) (lf 6241394717)) (node (lf 1564851) (lf 9298194935630231552044) (lf 1564851) (lf 1564851)) (node (lf 59930430971941) (lf 630578722004631560) (lf 59930430971941) (lf 59930430971941)) (node (lf 3547567) (lf 6494019607249497178132) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 8855193845887406506012) (lf 11208532131) (lf 11208532131)) (node (lf 8523358271) (lf 9150593972437638709312) (lf 8523358271) (lf 8523358271)) (node (lf 9150666052579048063176) (lf 9127706632) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522881) (lf 129752707727386) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1206988891270258692) (lf 95667980976156) (lf 8117360116132747804708) (lf 1206988891270258692)) (node (lf 1342097980676988962) (lf 6641602572536254922782) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 1761367) (lf 1112477078286237708) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 96766418878476) (lf 7852564533) (lf 7852564533))) (node (node (lf 84628054252200188107210760) (lf 102266661453876) (lf 11811733552) (lf 84628054252200188107210760)) (node (lf 62125695688749) (lf 9150611973642008690728) (lf 62125695688749) (lf 62125695688749)) (node (lf 139103322218709) (lf 1044933531652653104) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153061709118619838) (lf 1153011673150554126) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 990879889489084564) (lf 139654620758136) (lf 990910672660037720) (lf 990879889489084564)) (node (lf 8120639529) (lf 9298113871936450363438) (lf 8120639529) (lf 8120639529)) (node (lf 1892455) (lf 81372987424776) (lf 1892455) (lf 1892455)) (node (lf 3293455) (lf 129752305074196) (lf 3293455) (lf 3293455))) (node (node (lf 99517413499043) (lf 9371720694350722990108) (lf 99517413499043) (lf 99517413499043)) (node (lf 9371810785588751483038) (lf 9150593976835685220424) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131957302001836) (lf 1044909887320735752) (lf 131957302001836) (lf 131957302001836)) (node (lf 3211615) (lf 1044919782925385754) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1335431) (lf 3162479) (lf 96767761055776) (lf 1335431)) (node (lf 6912598055) (lf 9297996768450533867548) (lf 6912598055) (lf 6912598055)) (node (lf 56630687899719) (lf 9372026969911710318676) (lf 56630687899719) (lf 56630687899719)) (node (lf 70926084186217) (lf 6493920523659648335884) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1220629) (lf 125354929586206) (lf 8707854084876131860516) (lf 1220629)) (node (lf 3020251149) (lf 6862963506918730334248) (lf 3020251149) (lf 3020251149)) (node (lf 53332287332425) (lf 1153057303689166860) (lf 53332287332425) (lf 53332287332425)) (node (lf 70926621024345) (lf 8117540246923703418892) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1269787) (lf 116561118134336) (lf 1044931877553291312) (lf 1269787)) (node (lf 132504104607917) (lf 9297969755648862617644) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332690051105) (lf 127555362160710) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926621089889) (lf 1044953867785797646) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 104464343359638) (lf 8412670144302153367576) (lf 129749754937438) (lf 104464343359638)) (node (lf 1126004372998078634) (lf 9371909858729212428340) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66528037642341) (lf 720650714552205320) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227941) (lf 7969714100451206758426) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3506553) (lf 87967239028768) (lf 1105927)) (node (lf 57727112224777) (lf 9371900838335818137628) (lf 57727112224777) (lf 57727112224777)) (node (lf 761869) (lf 8855473108646722584676) (lf 761869) (lf 761869)) (node (lf 1153054011597586608) (lf 8707556834106585333772) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 117108257235077) (lf 138549740404776) (lf 11409276970) (lf 117108257235077)) (node (lf 130303739125925) (lf 8412526037910170271784) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709622509769) (lf 1112516661644951578) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523833403) (lf 738671705165299726) (lf 8523833403) (lf 8523833403))) (node (node (lf 2214830107) (lf 139651399532616) (lf 140751984918616) (lf 2214830107)) (node (lf 101716973625493) (lf 8265105209906579554348) (lf 101716973625493) (lf 101716973625493)) (node (lf 17248821465) (lf 630578715562180616) (lf 17248821465) (lf 17248821465)) (node (lf 141304224555201) (lf 8560009907512451268628) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 106113677910169) (lf 9150296715071022415900) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362444829) (lf 9298194943326812946490) (lf 4362444829) (lf 4362444829)) (node (lf 136905372803303) (lf 765686710825992200) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244337) (lf 9445498662346929029146) (lf 3244337) (lf 3244337)))) (node (node (node (lf 110511187370119) (lf 94568200896536) (lf 1153009474127773728) (lf 110511187370119)) (node (lf 128105521225897) (lf 9150620974244193681436) (lf 128105521225897) (lf 128105521225897)) (node (lf 12544308438262711230484) (lf 12013600776) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1859795) (lf 738667311011233804) (lf 1859795) (lf 1859795))) (node (node (lf 10671546515) (lf 98967723868206) (lf 8707854088174666743850) (lf 10671546515)) (node (lf 61026049777679) (lf 8412670153098246389800) (lf 61026049777679) (lf 61026049777679)) (node (lf 8265118743802991411352) (lf 1153019921904435236) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 1153060609606975724) (lf 765699900402040846) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6241361933) (lf 131956697071716) (lf 990910671452045382) (lf 6241361933)) (node (lf 1564823) (lf 9372062976718496792620) (lf 1564823) (lf 1564823)) (node (lf 130307766132963) (lf 738665108095483912) (lf 130307766132963) (lf 130307766132963)) (node (lf 3227913) (lf 8707628896098669903892) (lf 3227913) (lf 3227913))) (node (node (lf 15235113123) (lf 6420241642551826022428) (lf 15235113123) (lf 15235113123)) (node (lf 8523341871) (lf 9150666030031676768320) (lf 8523341871) (lf 8523341871)) (node (lf 9150666052579047833768) (lf 1062924286098456584) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3227975) (lf 1062934181703106586) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11544002701) (lf 116558702215196) (lf 118758262374436) (lf 11544002701)) (node (lf 102816082665643) (lf 7084333437505344225310) (lf 102816082665643) (lf 102816082665643)) (node (lf 135254427492562) (lf 806241099718197260) (lf 135254427492562) (lf 135254427492562)) (node (lf 16712114357) (lf 8560081960708442816524) (lf 16712114357) (lf 16712114357))) (node (node (lf 119307280507017) (lf 126455917625396) (lf 127555160834096) (lf 119307280507017)) (node (lf 35737416605737) (lf 9150666016837537234984) (lf 35737416605737) (lf 35737416605737)) (node (lf 123160135106716) (lf 16577658968) (lf 123160135106716) (lf 123160135106716)) (node (lf 70927023841401) (lf 1062942977795899406) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1302559) (lf 7084252369413516525592) (lf 118754638544984) (lf 1302559)) (node (lf 12416622745) (lf 8486529190285791756334) (lf 12416622745) (lf 12416622745)) (node (lf 135255501365474) (lf 666607519023661064) (lf 135255501365474) (lf 135255501365474)) (node (lf 3227925) (lf 990873288056553492) (lf 3227925) (lf 3227925))) (node (node (lf 99517145063557) (lf 7822203199355556839452) (lf 99517145063557) (lf 99517145063557)) (node (lf 8657575985) (lf 8855464086054305038408) (lf 8657575985) (lf 8657575985)) (node (lf 69826572574823) (lf 1044909887723470856) (lf 69826572574823) (lf 69826572574823)) (node (lf 3318163) (lf 9445777885523826507802) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 872488965) (lf 3309935) (lf 8560081971703559094304) (lf 872488965)) (node (lf 15503532199) (lf 8486403079600620503068) (lf 15503532199) (lf 15503532199)) (node (lf 1468229559387742214) (lf 9371954913417183887446) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 111225898279995991999184944) (lf 8117234002149041668108) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 83418980840616371656237074) (lf 139648580960286) (lf 1153011673151029284) (lf 83418980840616371656237074)) (node (lf 59926672416805) (lf 8412490009113151242280) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933972287513) (lf 127555362160654) (lf 48933972287513) (lf 48933972287513)) (node (lf 113643491687329514818043960) (lf 9445705820233207054348) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1270046982769180699) (lf 126456722931776) (lf 14496235590) (lf 1270046982769180699)) (node (lf 1080969475564880044) (lf 9297996777246626889772) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 70925010313305) (lf 135804450750556) (lf 70925010313305) (lf 70925010313305)) (node (lf 116061638510497148122693696) (lf 7382745102) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 35736342749209) (lf 9150548914451132366872) (lf 1153051255569760364) (lf 35736342749209)) (node (lf 4362559533) (lf 9298185932829023305780) (lf 4362559533) (lf 4362559533)) (node (lf 66527500738601) (lf 738665110377365512) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375401) (lf 8707583863400931000346) (lf 3375401) (lf 3375401)))) (node (node (node (lf 10134560903) (lf 3391869) (lf 972865486751203360) (lf 10134560903)) (node (lf 89464347826477860678565896) (lf 8412724189696705167388) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1974497) (lf 9298276031209849946212) (lf 1974497) (lf 1974497)) (node (lf 2023669) (lf 6493974566855176880140) (lf 2023669) (lf 2023669))) (node (node (lf 7822122132367603810436) (lf 102266124582956) (lf 140748897910826) (lf 7822122132367603810436)) (node (lf 130304007577741) (lf 9371783751342576058408) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311441666201) (lf 10738393120) (lf 119311441666201) (lf 119311441666201)) (node (lf 139654890217658) (lf 972858889278226446) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 51129237069845) (lf 138552693194836) (lf 14764851292) (lf 51129237069845)) (node (lf 1098979476296319124) (lf 9150593961442522431532) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1153045214430691488) (lf 6051162634893771505672) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 9482770506747171700960) (lf 90169885884436) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 123708011454621) (lf 6420223628153316507676) (lf 123708011454621) (lf 123708011454621)) (node (lf 8388976669) (lf 8265042170506912530496) (lf 8388976669) (lf 8388976669)) (node (lf 128108608430249) (lf 8117360100739585015816) (lf 128108608430249) (lf 128108608430249)) (node (lf 3359031) (lf 792718203121172506) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110512261243017) (lf 123155503644696) (lf 765702101304426532) (lf 110512261243017)) (node (lf 8560118009301034123428) (lf 9372026939125384740892) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 134705007239381) (lf 1112516660436992008) (lf 134705007239381) (lf 134705007239381)) (node (lf 2007157) (lf 765688907164893196) (lf 2007157) (lf 2007157))) (node (node (lf 14429642887) (lf 116559910174766) (lf 1062942977796325418) (lf 14429642887)) (node (lf 855780697969082534) (lf 9150548923247225389096) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 1810525) (lf 135801095307306) (lf 1810525) (lf 1810525)) (node (lf 1153060609204256988) (lf 990879885126008846) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 86322065875085) (lf 131956831289446) (lf 120952588042310) (lf 86322065875085)) (node (lf 2023575) (lf 8855247898978539700270) (lf 2023575) (lf 2023575)) (node (lf 130307766132901) (lf 972852292208410632) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195149) (lf 8117360107336654782484) (lf 3195149) (lf 3195149))) (node (node (lf 55528894308389) (lf 7379472334386467536924) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575583) (lf 8265096218100487585864) (lf 12953575583) (lf 12953575583)) (node (lf 62129722662957) (lf 8560262102494514708488) (lf 62129722662957) (lf 62129722662957)) (node (lf 3391829) (lf 8707836064980064206874) (lf 3391829) (lf 3391829)))) (node (node (node (lf 148437156880390) (lf 126454307012636) (lf 129753378816036) (lf 148437156880390)) (node (lf 95669055742114) (lf 8264952079822667284510) (lf 95669055742114) (lf 95669055742114)) (node (lf 135254360342678) (lf 135799081844748) (lf 135254360342678) (lf 135254360342678)) (node (lf 16443547861) (lf 118756651761676) (lf 16443547861) (lf 16443547861))) (node (node (lf 101715094446217) (lf 139650057355316) (lf 972874282441424944) (lf 101715094446217)) (node (lf 11216124826914795126824) (lf 7084333445201925619756) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 69825498701911) (lf 2023518) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023808625) (lf 573454) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 52229017165847) (lf 7822176175558769311768) (lf 9445795934007196483672) (lf 52229017165847)) (node (lf 16711688377) (lf 9371981913024715604014) (lf 16711688377) (lf 16711688377)) (node (lf 135255434215590) (lf 8117261021547782684680) (lf 135255434215590) (lf 135255434215590)) (node (lf 3473689) (lf 972858889681436692) (lf 3473689) (lf 3473689))) (node (node (lf 125906229502117) (lf 9150368772665060474908) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691323553) (lf 9298194951023394340936) (lf 106115691323553) (lf 106115691323553)) (node (lf 1648386740367253606) (lf 765688905285615628) (lf 1648386740367253606) (lf 1648386740367253606)) (node (lf 3514795) (lf 90170691190816) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p33790 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48a2911c5c724451fce40e87f284f3006413c812ca5cb0abc91452e386c203ec19b80bca47308143409238a5c31b8c62452df8d2e259a40fc7f7103d4b763718602a5b710143cf5283806a08223cfc03f00820d821b6d28300960db43cf52d9804203a402552d782d24b5601580728eb71f343ad406984b2019e033800f00d14b4e01d9282a58f03ac29081b2841f00ec9634207841e004c10352d184b60d82967c7ad0f111f0e1a187d10f854a6e3a1929b0e894b3635184dc8f0720f43c152cb86f61032964c5d90bae15142bf475f907a1d7a963c0eb084a012a8d9c32b23652bf6021801a95f72bec75081431c652bee0a081571fc92b9e57d8ae70e022bf2962c02d00c14afe1ef92bf032d0e6619583e5073138a6714814b026e053c7184e29a58a055c0a18e28a58b391c0a08f98a587249c48d870112454b061958398a57f0d2c206447b8d2611ea17ec23505f94af63c881a8a5770fd418052b983a20a0a404c83310114ade0e281c306fa103a95ac4470cb94ace11c91dca56300c40af808d01894abe00b8208a55b1cf44f4477581d601423abc83d0ee9014e415875700a3014c0008050a5570d5c20652a9860a1d5c41587b6a42f034490b477790561dda3f2c8330fc91e060d4878110761e32953c02b00c91e4e3e68792a54b0fd40d752a3810e026a950c16709ed4a7e0eb8284a53b00bc081825100d14a6e33886dc80f300cc15a8078a5331aec1cb529783a2081294ac409038d4a4e07c8062a5230ad490947c9903a1f223c8c81d0f211e963d2883b0f651fae41e87eaa51f1a8c3a2528d8c8e1b72945c67b0dad4a260468128a50f05a4039528586a219642bc5283803e01323c3c81d0f0d4a062a790768813100c2048360a4ff0cbc196801a8f731fdc3dc527d802201e223cc0d908f11efe34783e70f7d1bbe34786ee872b1aec36b433d86560cfc19e8395006a07bc93dc08d003549e635986870df217ec3725277865202c41bb833ea4df0cac937527580fa49ce02587678ece20ec3a9527186960d1c0cc526f87ca0e52936c3e1081d490e41587568d5f1a343574843a486210a409c83d1025476634691d8a4d70e148ec472789b6135c39392698cea499e2e59262a4cb0d2c1a3818e908b211442152638d1a0e0c3545261830e047292fc1bf082549763eb882b0ed5496e03e80070239496608080628f8b21143e25257830e3e5292ac3570215494e2ab865ca4631a34918525188b21972927c21b05d1493634683830ce2172c354524b8b9648d2807c679201d473e1bd83e10632103a3cfc23b0686473c3cf524982aa38c2923c68f0d721baa922c82f0fbf21043ef5243908a20b291ec36f0d0a48f23d1c8290f4520c64198830a48319e436c523f8cfa48e21a0c329068148f611e869f24771e8c4148834a4730ca41b9833ea01f179436b419588c203120c8c19106ae06523e7cf9b0716403a3a7c74f0f9d48de29584f6a46b1a3433b83790d511eee42087ba8f7f1af437747518ea21efc1a147a190661e82402c84510091df61a191cf0ef948ce113857ca46319c435448279052209a3bfc65506c103be1b6823d01de1e8c414877ea45f0ca419e46ed88723732172c6b90dd90b8e171835505c948b629780fd2457059c0e4522983a209fa913c1cf04551de640e87788dbf0cac1cb864906c10cee194833a8db71b7c32086da87370cac35d839aa44b1a4c06a844708f1488e3468673240d2b6633c86dd0ca21592563c32b072915b633d86dc8acf1a3456c44158d22088c2a48578822b159c321856c821b04541a5810c882710541a38412958b2b1c5608701158948861a3835504c5487e33f8562a43b0e04132521b822604440b2c165243102ce0599219806201ca90bc37d036e044a407c40708020d823a6c74d101d48561609213806601d2908c355081d483e018816b00e548361bf86aea4171a341c186ae88db0dec1c081c688cf119c322846ca4131904329846484cf087c2be426184c20d24133520787061ab2572d2071336267c24189a095bf0e143574ad9870a1ab256acad315be2b942418ad895a72b4c56d848715a92b4e246849915a5481e4c9899d090e26524c9c48d0932264a902c227240715142bc52018ce61a9a8ffc2ff0ebe20f43da51dd884e47723d3c83b0f491d263a487a704dd47f615d8074a3f705e48fcc03d00f947de21b9170a3eb008c11b804c8f5b1d343d651f386f609728f8c0f901791e6e3fb879aa3df46dc13751ed907a1e9a8f5c03900fd47a601e91e785a601fa8f2c07f236f46dc3d351e3802647861588074a3bf18942f751dd807601328edc2d104dd476633886aaa3af004c8eac2b900e9474e00b801323a3096403247d390761f4a8e7c8450f7d47361ee82e8a397093403251c98f4a20ec3ae51c7807a01fa8e2c25300c9470e15e85eea3831d748dfc83b0ecd46f60798360a37720ec3c0407b80f646e63c191b7907a1da23cbc82b0f2d1ff63ff87fc815f111423940a5814a02bc00d51b58d22087c1b051b387ce1af41cc51b186fa06ec08751af844e15fa8d6d1ad188a166c57951ad8b06162457b51ab8b06161c60151a9843e15e28d3c47708fe035426e457b843e16fc2bd4c21a34e30842c58c22a34f165c2c28c26a34b035423c51a384ae091c1b051a18a8615ca34cc6850d31) (ReplayFast.packedGroup 6 0x6c93f822106c150861c284c10225507e1eb86e4a83b0b44138541b82d213daa0cc7450e8619c4903541787b64b02a0ac1bf0821504e35986e4a82319f435d92c107360d1c1f192e7245d1a7624c869c873304941cc540fa81e2b4456685851595503ea07859f0b262fd2a07cbfd0b122fe2a06c571281716b43a687daa8131aec141540787da1bcaa02c52d27dd47f601991fca8071e8c3de53cfa79e4a22a00c3e50f994ffe0ae84f6a7fb00c40b58070a70b00849c253fb82be4a229fcc16926f503d608380f506c14c2e9858752a7ef1a342e853f5849e0af419153658da64d929f9c40b06454fc63ce8814a7df1b4c27a53ed839a079a9f5c2ff01024fa68df87b2a7cf060404053d9859e46fc3d391e700124f629f2c13124314bde14792f6a7bb1a049ee53e38d764b023f1c4250fc502ae00d80ab04194f86116831ca7bf1dc49c753dd83fe48ba9d7c0eb275d4f6e1698080a7b30a3c13753d786d21a6a9eac2d5238d4f4e3b4878302394f460438472a79f0f9409653cd85aa479497453cb82ee20fa9e4c16300e54f1e15f8074a78b0b5498153c38302145c9cb53c185aa073414a91ef238d4efe01d8021084e4a1498a9384a77b0b5497491b7238d4eee30093b9903e1dba9dbc02100724e143a991bf27214ed628d8471267f1e0c99f53b382f220fa9d8d39301014ebe01c9398a75b1f5c3c252d181ba11f2124c24925a103de08480f706c14eae09a817b0a121fbc3f887830fae0474003841aa7530ddc19f53a783a20adc10453a582c24be6046812c8fc7083c01d847125f11af60f8801a88e705ec08e44558a5a13d2222c44508e611543ef87e287cf0f9c35e8396a74705e4984811ca74303fc3cf539f802e082a9cec2d526ae4e6e8db8080a733060428d9397a71e4e560d593938f221db241ec16110794e460bc807ca71f060403e538d811a00b42308101017d4e2e0e882af0411118e36a846309f5075e0eb854aa6934d2432e538981d64e1e01c804aa70b0394025538384fe0a0c10d938187c60b9a9bfc2cf00fd02660e6828903c60264006537d858200cc038537b857e01da9bcc7770f094dde36991d8a6eb19dc1bc86aaa6e711c420c537186f6097a9b7c2db04fd4db60c38080a6d707b400d5369817a1a0c05f53678d760e629b2c53509f110662b88418a5c31a5c9705363817a02fc341922ea6c31a041a0413b810e04ec930535f83ae15a29aec2050412158419f535b8c564d6636985f0a6af0a4c97453558f720bfa9a9c47108354ba60e692e8a6a316744e8534f872604b29a6d2f326971d9c0245349811e11329a3c01904114a0e941833e818f49748e340c1818e00440605345856609fa403c5610ab64d122a9c8070fee154a9a2c4f909ee1b3c9285343a486012a9a0c18700f91dee3d6877aa67f1fbc28451ffa3fe01ba99ec00908394cee40e8060a6731b4c2f651c980de47248ed5311859e4cac3b4875f23da4c4403753378eba01ba99ac6a30a761d1a999d1c100dd4cc63a38745265f1ae4379532d87ce1af437952538aba494a995c2cf238d4ca616a91eaa64b4c942f853278a9a17ba992c627264946f608191bca64b15a42f9532385ba0d82990c627263f157c2f7531d8d760ffc20592c102ba1b6298dc3e325814c6628493178fe61f6298ac7d30ea54c4e01982bb00e14c46002826ea61f14ec966530d810e04fc08e40d781ae036c00d530ba37e01f2984c7870eda01f2983c08702394c160c6812d072e1f34329864109f213ec2978468a60747bc0415301802a018a97fc1cd04dd4bf62a785aca5f709fc14081cb070e00343c28120a5f31d4c3e9841aa5ef0b3c8f2883aa5eb1e7c03052f38072479a978c53b09b54bbe20581c6a5db056494452eb84b20c82974c2d504dd4b8e0ac883ca5b703cc40e52c5806a4b8a94cc08702414a162b8841ca35710748d3c6012343207c3ed4993805e0934030485187fe4b6a420c0f9258920fe01c807c907b023405f483b859e09c2419c18724c2001c03e482b85a6180a414c26f0012020a40ec24504aa0d8240bd1bf00fd0db600f836c8fff1a4c8d346e7894e264a345c689234115d634485748ae71a242b9438d864e0e32239c68b08e502be34580ae8d3b1a1434e46a18d0a1a8234dc6850d351a7e342869e8d0f1a1c37346e98d0e1ba2372c6870dc91f462c291aa866b0c9419a47cd86564a623d8c7d10f610d0e41983428f971f343e547af8f9a1eba3cec7cd0f391e2e3e6878a8ee31f343b84795907a1e523f3c7ff0fcd200e41488029003210441f47f7908220023f6c7f710a11fa640e87e8801b20ac00647d790561f5a3e0c83b102d1d2e41d87ec86871f041a1400d8e96003293cc15b00e549ae346926aa4670f5c93c4479889611e2172c68f05c9480e3489232a39f1a44901472d8e5a473a56fc68d15bd48063469200a41b1a3490652078d1a481a902c6912409099e34882668dd71a3c37546f38d1e1bca1cbc32b072d1ab634686ac8d531a3435446a78d1a1a9a378c68f0de1025619780948d571a34355433f86520cfa8d7c691235d15fe348857e8aef1a442bb51a98d2246a22bcc6910af115f6348857c83b30cb40ec457b8d2615ea8d2c693234911de349847688ff1a4c23f447d8d2611f2926c64f25094896397924c896b12d491252e7856e)) (q (ReplayFast.packedGroup 6 0x394a6f54e3a7d20bfaa70c6e329a5537e0d494dda72620faa6dc03300e507862b882d103c153661ad825ca60f04cc98354d786ee0cea3a4c1cd05fe1d243da54d5839a0a4c300882104dd534e8d3807ea9a30e2c13954cf807a4a12a66c03100e9532e22888dea993040403354c789a22b7aa62d0bb052e3a1aa60c1791f9d040e0818dcd22a218d48a986332296182489384270ae210743ed881f296e17faa5cc709178152de3719144a55f003c95751a78ede207c30149d98fb6207c2ff41e1a34e1072081c43d020618cc8a59151118e07844ec9203125e452c5fec5a9116127660f0806713b242ec081830b295e3a1c319914b22a2231c31a8bfd22660424901892f12c2452c91a86a90ce6081c83f8293154216845a24bfd80ce452c8a888c709022b7ca5b920317f952dea5c914a93b3040c319914b22a2231c31a915303c2342468582dd05b63c244ec806701ee2b7c899869712c222d44999205296d276616694c12295040e319914b22a2231c0f086091e1227647438103087a019aa61c02f27155306893803d08424a14a5dc7dd0ee201fa4ecc02b23c247f4a5790bb20fe0a1c16a92e911e71804410c7af1041231e2b8912682073c248a88633229618d40f094bb020610b408488dd11560b5485d88c71266167c2c9892d125e045401782af13b20192463c8ab246a1aa44798673125a231c0ef907e8207454c8a5913315be1a5c081902f0a4a52fe499924b8882253a081d14b22a644cc34b8adf020644f421e8533249552ee21b913d2976454c8a58105021214ac81791450a3a52fc4a785a9115952fe35484d10ce625242d088aca97b15142bb54bba29644cca5cc423224d52de2d089588207137c8a9914b01f2040c0828f6f22661abc23381530a3e1a5c2288c0d037a28caa5ac7f90ee201f2a59c4371d0d52c698a804ea4972fbc28c9144919b05e408f41e186320c5411686330c6a452c8a99151224e099c2b8891f119a52c46e6824d20fe04544aa81e111ee492c4b0871b0b3a252c220892ea963477400e801f00ea3a1aa57c02b00e952b69c7851d0dc606043b687f30a15477601d842723ba4c5494254ab8f121eb413954a98716050c09054a782c64b529d8c179276206ba0c5c091031604a2a52c3750675528e0a792a4a943090c0e78204a93f0934191549d8ac2156c32e549b86d20cd2a4cc1812615525e01591e0a92b14e408281c6a5730adc95c549387ea0c129efd42d007a4f7c3ee441b884a00ec2389319083552460a5806e883b00ec20e548f83a209f2a46c55f0be918f607081c888af024c226445388ae18f422940af819a02ba978c6a325e1522e0b184f6a9130e2c58c54878c6617623ffc7ff09a9521611d869fa4761a7aa01c23b28060cd24bac33312e9520e07281b2a903051c7b7547f86fa1042a3ec357068e044aa3dc03b26a551e64418877090e21e292ac37d24aa1042a3bc883093221eaa3ac3e5072d51ce00c820aa8e303940d4539fa73e0182a37c0e710b951b60439260a8d7061c41f545b82a20a9c0374b8582d201da587c4d124d527761f686f086e33b9c784854f1e0d02de342837101960d0a054c0b70152006a4ecc02f002e01048e78208876f120423d8ae487670edc1dd83ab17090e9e1d983a113b20e744ee43a187660e841d38b0e95a3516c568858b159951a615e85f0a61700e4985804c9cd32cc4596859716650656194832f03290ece4ed8b0d07662c6272cc29705420ab48574e4d855a2c9e14c8e5a894b129473c4b1f962e2c7c5938e59052239a2593c297054e419a58fcb1705520a641568e4c962f51a45938b17073a2c7aa34d46916320ea4587546987460ed458654679eb604f47dc5465884a4492067c0d3019e006aa31c79f0035312e21c8c4aa4e700e4939807ea89322bc2d289569933326401c8c52a37708d457650738a9e3a12419d1bb237e20ca5f4d0f5030e3bea5f2c235066607aa4d0c3331d7526769b694450ed2000c4c8c75f00dd2636a248f6f010e3f3a4c5c039007a351a06cc0d90035231e0e8802f0415129e21c8fce894b0a841539072892b2324463848d11a1123e25284a7091e26342468990891f12542478bee894f12945f2898b094e2fa2252c9a1094a2674251899e894b12a42528c1c9343122c248849313411fee42287faa8c300f4041543f9156516c4984acfa87e2b3a9ebc66727ad517e4188824a8bb164c52a545b8b4a163c5fe54598b1a168c2d38af2a8af00e40265455827a272aa29c43918f5514601a80bca8933f3c7b7914528923c22100c2010229513e2a78cc8a89b021ca22544b810e512609e9444a88f0c049f491c6a88b4db4a21d1b924c12b9657286e70913510c24784891819510e604849b18391b9e25086e7092a301aa20c4391a1150fea1f94410b4e16645775441a87e2bdc2d08c3aa87f168c2d4859d15d92b3e567943f17ee167c601543f8b3616945fc4acf959e2b442cb8acaa87b10e48a5543b8056018aa1cc03d083950de06d80d100c550d601593c6a80304b4a008128a8671b8c2855431802201caa17c15d025150b6238933b807a106a07dc0fb080a0722045c0f9005a0ffc20293630f3e022c99d5305a60a04a2a15c03b083550a60728133010e02743b991bf2765509e3318698a84b089c2bc523d808e16a4254923ca847) (ReplayFast.packedGroup 6 0x317e12694c298bb317c62e8360932721444c956298a6613e293ac03924e94b1604692c4ac4f0abc1415625885655aab11c0f900d1588629992a0ac3f1a34347874485af00e43ae8761237e490c03e807f05ae012ab0ec1c901a20712b0dc6352c2d586633a84cb0acd585e29e8442ac2b10bc22156138ed61f5ca16522b81f248aab08c6a30bb10db62ec85d70a8a15aa16bc0cb07aa0b5c1b6560f844a508a928c45f24a1583609a817b2b6d582e31796098a6e110ab03c6a30c5e1762966c537259954be295952eac0b146cade5603870e4e9229dc6a30a761d12b00c52f08c213f2affc16709f957f611c91dcabf714741fd81b0abf304d423955f790861b92afac10108c21372287c6e10a1d57ce1b98360a38b00bc8e255f181d204fc04e55ef8716507294ac53b252957b61c589daabd7074414255e9859609faaf3c72505c9579605c833f0cfa13f2af1c3dd081d578634684daa54704dc07283332545571630795c4abbf1e0c239478182f61e049e855dd828e0272aedc44708f5576639e84128367039c0d955d7924225acaeac3e10de1574e09b95d187165652ae7c1d30a9557361c5811eab970fd4ae255c985a2546aae3c4610a5a13daae2c2d105160c0297cc15f25f1154e2a185530ae51d0636e8740866f03fc19b40918122006aae1c329065a082aad4c5712b515706194832d0c8e19642b1820aab7f0944121836084eb0e1c13a55bd88e21422addc0d106c10cde19b9450a5770a8c95d551b8516546aad8c02f04a256c240ac13725491f2e3e58814ab5b002c05046d1ab5a14b436686d124a2522a958c461256156e60688091025156de1fd851d035d56d615a8074ab67058c27d41b3828e06caad8c337040956be14581370716507496795948a1305ec284551b87ea0e2c180951b0f6556b60b195ab8a5a13e2ad4c2d10c01569e1ef840cab4b052c0d755a38a4656861fc81ae8d7b080c35e559f840e48fc191534780224d1aacec24b066e081a4aac95512ae162c4ac4d69828205446b4559b880a095c1915599856617baacbd04902a63cdaa46c627291956560bd811eab270cbc195812cab231f34096558f85064c6c13f558d811a04baac5c681245d562632086510ad1561e47b85f711fd4fde34893f6ab0b0c7418f837b04c5560e14192b926bd56062b8957f8c221b8c623557d8dc62352aacc61129531b8c4b543c3852e0f0a5f2c02917c94e8e09c93a2a7370b549cd43b3851652a21d0c3b3074120ae307882aa3a310bc8e848cd82722332a96c70b2a59519600f9490a8b310a4a325429804250a2568d45915a11b9e07086e6a7eb189c9fa541586e6505234ec6650d394c8615e9320aa6f0adcaac51d3885e474a241c3df2a6d02be24180ae8d17160c34554a1805e5282a8bc3d32a2d526e333949aa8430354a104b0f8e622c3aabdc67d24ed11e63498478aaf325bc493870f12e14a0e9418206a71b05849c6557781a2065aabac15d09f155ce1ee82e6aae3183c300556f84a6019a3a5c74b0a1555b628a9432aad714e422155698d02158a971c02d01f24b8aa91c02f2a45548621780690c660964a908442aacf06341ff81c4aacb11c4a8455638c5217c2ab0c16125114b6eab0806325b60192ab0c041007e46f440e8066aabf001c3c787570139557628d84710a114a4e0169292aab703e44c951cb805e472aaacc02f04a607442af8208aaaf1aac32186732aab15fc2e9555381ce06aaaa8c2d32889553e15c8070aa9b1e5c3d4554b814e006a9fdc039271d4ac69fe816b006202349fd92b1025a02fc27d867d07ca1f341bb82b5245d4f4609993d0aa9319d435353e1859a4f82aa3c2b100ed52d60c08517296955163a991bf26fd550e2238476aa83109c942553f853a01baa9ec1cd27894e5e0c09396aa770b4ca835539810e541aa9bc1b728fd54d613b83e30f994ea60468126815f140405740b98d0602e49d4468b842e17e4345553386de1a6a350c36f0b4a1a82a98c3e905d152de1e994b6aa5f118427a42c98bd20b22a96c6610b4a1a6aa95c3732a5319f491755278e660dfc8ec5525816205b2a91c24d041154860e08322aa3f0fac37846b38d661a1a9d8c139276154762af85ecaa371e9c1384801900220ba9cdd39b25d154661ad82e8aa2f1adc343551583023f6aa89c437225952de35b85030d0d1df633b877ca6230f7c208437986f20cfa3bec3790d591d8e1bc8677245d03b63be80ec878705041c5806f07861f243b147a18f4208ea78ad3111dba05ec78a5311830e05e481f526d851a4c42395c37f0e5649b292cc46109ad231e01692588207040c87c8609087e45447849145224e0b4c8f4803d0ede1dac40f87d7296e18bc8a588c70c0a107c27f88e32406252aa5bcf09224e00f408190f922a20b4ca5b5511844e0b9aa87d1e9007a4974942550d95be482c03354b5a96a1422a85c7710ff1542628c8940aa0f061c93091b928c152a61c594a9259e5072a82c0812a074fa4180550187ee1b1438f54ff85423a1aa7ec29b257553ee97490baa9f307348ed54f784722282a5bd1530c1252dca6954ed81d253b2a41c52307f6520a044c08901960472a7ac437227953ce09a8fcea9e3073413954ef82be4862a76c42900a153ae97982d329c553a60ad94e7a86204a2a72c033250d537e09e817907ea))) (q (q (ReplayFast.packedGroup 6 0x538ea71807e99d30b3c674937eaaa7146caa954a98c2a52a2b81c14927855c060c09274adff109401d947b262b4c5496c56fd830e4c348dc91f893bb1474371889513ba254ab7dc4610a56058427b5317a6a64c5caae56f987ea5412b7bc15b25a9580691681672dc654acb0056f585a60c02b79c7b906010b5e3ae91bf25e60b5a08dc2d5071602048dc811aade3183ca8256ef8c1e4aeab76c01f00dd4c6623893192675170639c85c10d5148262d293d697b70dfc339873b0d5528262db86a70d5e190c1a4857894070a84153906888cb119c04683370c9a1194017879f08ce0234904801b025a07441cb464d8c7e1932232c65b0c8e11921d3ca5f14b61c0452143a1874e0e845048a03073e2812504c3b1074a282238ed6ed0e3a2f3c3838c328e3b1c1438e8bdaaddb1c6438b86ff17a55bae37b8924add30d6c1a48110ab2f5ba4acb8e48add35ba475181451f115ba60a4814d1c455b9e7b7845122655b960a09591854201ba3d7c1630a5e4a1c03b84f92ace004415895908f1722cc45482f5114504863c587af02415b8e0b380fd2dc3118406051f1805a47c2b6fc2bd049e157c1034cef99de0a3467056dd82ba564a586c38b16195b6e2c585a511611e968ed82d10f4a0bfa651c92f0bee24da64dcca305a20b4c64d4d178de61cfa666cd17046a3332674d3e905f5328e65182cf19d15b661508351069e0d141a9828b18e95b5e01e9302adab0ad4b69c32d06560a0ab68d3e925755b3e196832b2d9d2e261da83a317115b3e15c8282ad9b0aecb4556cb839a07a601481e8ad930af4b4556c782ee5632b62c32d06560acc141568b849a5a2ab61c1632b255b06267810e975f133c0894ba9810e4e8a5c3c32b06522ea45c38baf073a2e6a5c3c32b06520e8c1da8b8697530cac1948b8d17520ea45e856bf849e0af42af948d040e176436a8378ad7b0aa472756bb82923a02401c267297a1054104455590061552b5cc5712a8218444ecc6e313b15676a46855f0bb256749bb56b7839a0a44137400d839a0032b37c0932cdd57961bb95e4ad6b18ac99c56b3859a172418e554180765502b44c17b2d124f423e5c14706660aa436187caad6311c4a3d86e329e31f643f98506801b021c1c5800d0f5253c2b57c29129a15aae01196aaad5b008c74296ab846e4772b17c96b13ba2262a05d02d083b15c43058427046e153ca05841ca963109c01d823729624a123e5d62f0f96178ab54c4351d015a9e1b7823aad4b10d47b4533d886a41e240dc6011032206c8f687d7267a09ba983c783260d5a8e21c9126ad431d342d755d1887245429dad3d102f64ed2a55c43522a11436238850c902304dc1c594ab2ba11e762d6879d1021306e28d847118355a7e27885f08bd317a427c569d812a195c2bb5699a29610d489d537388465a6297fc42326e523ce47992fead37166c0f1569988e2557498b8418ad2f16642d393ecad2b4bfc2b888f2ad27153c54f56918ca61b5ab47c029028e0ccc04d40d581aa11f294cc13d0716073414894ab25315a36153829720b907a619981e8accb009c0128f3e8a13146c28447f18ae2182c300450988e205ec28481370fde1fc43c187d72cca0472b18c2992c6131b6967811a98d731b4635836098eb31d46398360ad1700bcb1f56898f061fbc28556878ef21e62b42d4d700cd5a0e09b8e48953f2d1454f8593168d34c606893629a5f34bc6988360ad034a2c27b86530c8211a2832c2a7052e4192b3fc40b0a6a0722793c14102ae3c9ab3ecce50526334ab3dd58b2a5217d2b3cc461280959de1cb812e8eff19243bf528b89ee4a2c27c437d86fa043ab3ac45d011e02fab39c14102ae3fa29c2c039270959c62648468a473093401781d12472317a517c9c7145e164c519566f88b21132125c24b04820d82b36c86b0b1221fab35c7d70f5159a627886e3110d563e295958ea90f0d6c1a4810e961f189c2f68b0f290d599e313831d15d217c42ab8b0f235e175a9a4c2bd269159960039352acc7024c2345661a84608941b0559f8856110a9a4c627049e157cacf948c922b0d249a448c391860c5c48a565f8a56110aac7c42d08855026a04958eacbb05e4ae6526ba4d6549c0e45349868e0ba2231c46309f61b3c9a441218242002c13954d1839a5342b2dd3a52ac20f94b2b56598ec61372b2bd5990f9a17b2b2ac471183f14643718c1e932715bc2eb408b81f2264c045565387b60c82aabc4432c8214c4aab92c8aca30754142564f8c5a5662b26c461246d50ce07892f4834b06740d29274a7c34f848f5464d8c9a1192574c6270bdd2b8e0c3943295832b8c57487071581518e157824d005e58fc62f81d1040a56c434085630c961944ac7827f011a0b74a3153a1805a01949d08066ac970e14268810eac9358fc18e832307ba203ca3f5647a6ea1aac339820aac8b0abc16e831ca99310c4a645643a36e09c2b20c6910d1a175ab08c4312c2158fe194832d040958f631a9608ac7710b4a645639a38e17e4a1c5637944a177450e5635a3b21aac33a84faac1710acb0556338a22110aaf9c3292be54e1e3ad9386ac630e2c139800b023558be36183f907894b0e37092c30e061c244a747418c7e19243478740ac5b0cac1968284ac57102c31a831ea58b0564962548586de521245ec3331179530e00b801300c5) (ReplayFast.packedGroup 6 0x1694a2f92088167084ca7781650322110c175832707a203244a6889912d652dc4248831016e1a7443180b3127903261e883270426169406486b7031317ec071c6e501a71884065c827109503262d28685113e23fc904882d106a1d443d180c90196033411e8867128e011425f8112808f00c40398075241e0bac0b2804712da034c31989690312038c37a86ff0e321c5c4b8892512a20f841848313282a51fc47588b711fa21941098667247a24d4215853e83130dac1b78925062622da071c0d30c6625a42c0804712da1a14018807329de01d48f082eb02ca08ec4168835104e1884071892506120c4c47588b702fa085c2fd82131222258c4b8832707a20f843a880c90326227406686f32bba2512071c2eb01a616043198969006201cc023896d047620d4413862110721d3c3d1882d0d0a01d48f0818912c617e42fb88eb12e20c1c1f388b712220854193839d07921d4411e88fd07fa038cb9a418985d6034c2c0863312d200c4039804712da08ec41a88270c4220e43a794ef00ea47848fe818911d60c1c0be8911073a0f2447e83fd016221940cf81a683130fc44b482cd0bf60c844b8824704ae0f9c2bf89110c860e74b9440d3808e25b40188075278e47f417580d3087a25a40c488b7060e0c4c475892506d61c6411f85972e5d08fe4b4821704ce258a11dc69b27ae199447e80bb127d085e10b85f90c42209440488310ae618ec34d418980624784a7780d3087a08b40be891102ca4f1c023896d12d216949078189202243747d8817b034f5cac44e418987163f9c21a8ff483073fdc1c590e682fb2b1c1f1965281df088c2a481d881a7011c4b6803129de01d40b289352e6625a42218191113a034c45b80ef042208542be896281df00c403a8073008e25b449a973312d2110ca7781650322227406988b7278e47f4175972c81a7168c17583070626099c475892512c60f541b58719042e17e48ce8d0d0a6e03ba023c03100ea4f1c8fe876311fa034c49a804702fa22dc18a8307022a25a4475895b0b32099c4b185f9229905f649a972f0b42077c83e404781a624d48fe876311fa0c9401894ef00ea483c8f082eb02ca025c2c0863312d2110c0c8889d02fa256c2e385b3116e258c1b38215030623ac1848925079a011c29f86f50e5225c42fb80ef8d1218842ba8825082e0d0c4a280c908f9011e24084d110ca011c065819f01dd060e4b482cd0bf20c845ed963b09a212e44328945008e105c6ec417d8322227431989690b020c9417581a7116e0c1c18985bd11d624944b183cb06ca1a2410b85f90d16202c3d887c305b2060c0be81891f35069e337836703be0cd43de87a3047e08ec02280470422084c43288eb09a251f417440d3a3fa1d8c47e82eb012e034c2e286af0cde256a069d1fd006201cc03a91e1278e0bac0b280d3116e0c54183831312d223ac49281a712c617e408a895b0b061a2c40288230c420fe481641a78706087c131842d2352190c90340d38ec623f4a01811512b6166c0ef89690c6a0c5c22080d3124a254443281a71ffd500e3b188fd2e6241f2357c5810b9a17142dd88b712b6258c1b381df042a500a069c38509a61abc355842f0c86044c1ad80d303b20292b9bc6350c661abab9ac0b110c95cce0188075061623ac0398315116e084c31993c723fa0bac49a972d8b5241f4b9688fd2e63077cb97c11512b55cb605d80b1127e2194332923cae5753bc0b28190ae5348bc47e425d86aa0d1c12e41e18c260782b93c8130bc51f8e00f87e2ae4b0f7c207533f88e24cfa8dcc13b237251aa99fd33f2619266e4cc897f0b4a266a04ec087027a0272b91c6252c4903de0338065008203da224c449025915d6310857510122092a2fd45f0c415776328865308fe0d6c2bf437586ea54a22dcc5b904cd4cbe2cb942696870ca41ba836096730fac99745678982159a59bc6c30d8a45b2539c0e52bb91c1e381870715ed29c65388b3714e614145a14a71967229c427f8a74967314042818b38ad435a843ed5721846608e483e570d8e065c32966c42b2599581e21596068dcf06d4ad344898dce1222a7cc28929f117061bf85c0a79f02349e7562783a2589aa46c2bd291954b61b7952c815700d405549d9aa8215c44ec52598a564962b8fc2d52a715c7697982d327755c6e3a68758827f021c09f9444ae331dac11c8052a8f71094a3d57178846543aa58c02329614c1e16a9506a6030394b8052bd804608cc02651a1a81217ca0f3c29f03cd1e9630987a498330c84020803f101d305e1c392b8982b0744a044c13a60e1da25e3d2bd0ed92f16217862f2c2d12a65f089990952304a5e1c011260123064608bc3178e1c4c60c4bc38df21c1c5e248c1982a2f0c37e8c168c3b233c46082f91141186e30d914b22a6187487c461b8c3643dc30b90fc8c37186c30c914ea0e7471c92e933a983b533c8d087f097d3144c0c3931897c72fa47dc4485892e121424e8c1c97bf41cc7274bdd97be2f8c5ee84a318112f8e245848d17c53036008801500c9301e00b801300c92f7e6038bdf09223032b8ac2ad02055c4e74084511c315c461ee83e9038d5c3e17183e305055c3637b870117a15c2e223847eae1339f401e8e02ae0f040c1518e6e965b2d145968591168d5c16082842d00ce14e4221830f04360b9c1ee83e92929)) (q (ReplayFast.packedGroup 6 0x505a1f5c377067e042c340952287cf073c0e886de87af1af4ac5421d86ee0ca41b0881d2dd2086610e821907ab02d4aa54365843a0d921e9c02108a257c21e8c6a30bad0f3e0c38513267d0f360c093992abe554a1e5c03929690f260c0953c875310949ef42178a36085a1b5c6a7240219c42f6436983024f6a1b3c1f306e90d9610c801a86c7487c32b8468868715142b44335a5a211e409743258bf61bfc1eb869b10861ba2183ca2d093a293a16cc6232c21095e23885190955091e10d82e6847b3c547cb95151da107ae1bf963483cb008c02441ad83d600140f240bb8a9e44ea023c16500624f1c8f0920f00ea53bc03982870262011c11e80bb0d8e091c12b90b500ea0a1c0d64257a3fa41e20d6c1ad2271091e02380bb0d8e483ca778fc8817700c49e391e1241e53bc0398131008e059403a8287047a47f405d4245a8c246dc13641adaba61e243d694d081771b04143819101763ecc86390d720ce43a486f8ef70d8a145c0bd90eb0c6a06b4a30876d0fe656f428590cf0dc214dc3a1830914f506b631a82470006002c0bd8ce719ca0b3412287ef0ff21e0c3ca87930ee256549d983a3075236d40d681e301c208b460c8060848b05ec122424782f611cca8387830fde0916ade850b219e17ec29b8a8c817702ec00581cd1f524284776908b260e427205dc0bb048a20440bc8f1c848b3fc40c08ed2817709147eb8ff901763b4a122c38b102242748cb8f1d023e4b3c974423da3fa08f48028f9f20260734829905b1dc640ec01e823f85aa061c981423da3fa1b1c80690011f3207341c5904704e61eac3c3811f030e3b7a11dc2d51839085e0bd84232b7a4c5c3f780072bbd077e1a583570821069e85c838b1f99067e940913080b3016481641939f2a0e2c80541898866110a08dd4190641038e2c78aee81a706040bc8fee81770b54b6b40b3816602ec576858515e102ee2cf8593186d02ce2d2858b0b2e2baa02cd02f0a9e3ffa023d4ef006201d490791e1278e47f402386db073618d4059805901a6259c48687630175034e17580e30dba046c18380d281c719c410b823a81a71b6c32880d301c61ae4358865103120f241e588d883131bd40c48193073a244a0c4c1a7031223a40cf88e4834f25bc4b2819f8b7a46a2071c58115b246a40718583073a242a071c39d1211034e35c86b106ea1b6c37a88d701a623fc1e5941f01c621242c0880904ce2b6447b868b11e9046e1f886db0c6a1bd4175832103be08ec36e8651034e0f2408d8763114a067c8d7858f11ed046e08d88fa847719c433e88fa83bf077c36e8671042f0e7448741df8db60e740d3c6b90d62194437a88a712260f3c8d7890b0b1e064e2fb80e280b302cc1f8920f00624f1c36d86350dea4784a77839b23fa0bac04b80590642064c0d3839d114e482441787bb2936077c48486790dba19442b541a78736064c1b581a707920f3c47789130cfa1ae436e41a78db61bd408d88a50b4a067c36e865f0c861a6c41a88270c422ce48d79586833f194435886b911fe038c8d785f711ed064e486839d11f2046e48a952880b302cc9078031278e1b6c31a91e129de0e6c8fe837500b2243405dc39d11f101668fe83750166483c01893c723c253bc1cd80590b02165c56c8909073a23d202cd1fd06ea00c403a830701660dac90793c70db618d437a91e129de0e6c175805901761c8c22185bf02360e7446b821711ed046e46c8217121502ee1b580bb01a60e7448985fb11b1034e46b85fb11fd02ee3108825104620c4422869b27ae18e446b941f11fd01668fe837501660fc49078031278e1b6c31a86950e820dac37a94ef23c20bac56c80590e8a02ec310882510621a6c9eb866311e902ee133920f00624f1c36d853700ea0c1c05983f123c253bc1cd81650876064465183ef016e02ec078803f00c502ee12a8245103a1dfc94640b7a26251646e5405986d61a541f886db0dea01cc09887230d72110c2b686dd0c8a197c32193310d360d5c1aa83c7244220d441c847f03b20164216805f104e1d3c572801b0c420ff478b90cd1fba45cc0428181023502ce9078031278e1b6c31a86f523c253bc1cd807523fa0bac059830706260dd446d8921120223c405b892306d202ec9eb8217106a247c41386210bf6249c39184430b7e099a05dc5810b2e2b6448e40b787a2248436d86f50e421cc449384430d6e17ec2e680e315b2099c48e8583123d02ce9078031278e1b6c31a91e129de0e6c03a91fd016e02cc1b1836f06ce54a447d873311e102de36d86f505d622a445988a70e4a0c2439988b9114622d41e986b70bf6038c2c0859715b222ba059d20f00624f1c36d86350dea4784a77839b00e647f41758165016624844808321016e248c2d280bb105a2114069872301df0fac99840d392421bd4493874507a61adc29b80e30bee247c0779517019224642828191111d032623c801b01be11f205dc5a524121a6c47886650176245a05bc9210db61bd43908731124e246c94d8651032246bc447891f296e163c2fb80d28167483c01893c70db618d437a91e129de0e6c03a91fd02ca1c9418487372a561ccc20381910166259c44d896f11d2253c2fd85031e3e3fcc0bc9054816753bc0b2819101662364473888b11c6235c47694b710864822059c2eb0166244c48688ef0bf6) (q (ReplayFast.packedGroup 6 0x19bc18e83c103fe512437448398dd219bc1888823104a169441ac59312bd2096b6d88b290470f7434882272be5202e2c789608e9f50fc5688c450b2a2bda374c015121e1d3c374880b11a1063e096818e903b0f7c1ff93a91c51204651189d10b2a295a405c74f0756220a3bfc1c1175d1ba633783c10a9207bc0ff8317149e2b3c05986e9078200545d9923f075e30fa3a7c3c124ee1a044ac469b837602c4085466f8a92093433781ed048207dc3a7466f8a9207e418c83c106ee0ca41ff91b512a90f062a4801501720ddc194854d07820c64186831303da090413e880b03820ffc0db81bb081646d45a1877f0dde1a4c31f833f01fa19bc2c285971842303c5488c470932140c68d466fa752588436c866f0d360efc1d58bba90170f042a481ed048207dc126874e900b23441d5890e8e9f0ddc08580a715f91abe058817487831d3c2a68549078207bc18b80b30d5e1ba61ea80e300ae010a357c6e906ee043c3a7842d02150f0637485490782004c01a83ea878315342a4874f0dd20f042208209039e02cc3489648878315242a68209039e4d1c37480150782120c35780b100ea1f46097816c8d5f15349a3820901724c4c09386af0b0210523e6c1030f8f0a6472e466f8b7e452485b866f1f951abe27b8e292cd919be1c5868887831ba42a68549002a02e4194880f0d2218fc05992770e6a4c4c27e83c10cde1aba3a7c74f0e811f0e3dd87bd1c26050c70f47bd827a49223ddc1511e4d1c8e1bb8329067e044431f91bd039e548a374c54d0e461ba23d1c7a30f6327044e983ad13791e8e57d8a71077e0eac55e479393d60eb450a474f8b42167445a47419266167c4554729938a167c51147238a920c5c95783ff0b021c8c07e80f907aa10cc0e795f30d221b7e36f940e8e47152418b92af06220ffc2c08377067e18fc32195f30e4315dc91346e9837606dc1ff854d0a9200541bb80b30d2257cc11381cf04520c740fe80e3003604ac330c33f0c8a02522ccc1511ed115261bb922f0c86535c058952b0ec6562c2c080150cc215242cc85790cde18845d883ab1495188631089588dbf1b7c2c385a10b3a2bca36fc6df0b22165457746df95d616a461c459986ee48bc32187632b16160418c82632352017c2cc86df0dd230dc2d18c388dd316442c68c3a8dbf2fe45fa858b17ed16663e8892f0b321674622454986ee48bc32187632b1616042a483190626098c02f8e6923522cb43e8859d16991526a6b80b106ee48bc321952b0ec6562c2c0857901660c5c2a48a9e8d5f27ac2c289e68cc3535c05a80b106ee562c3b180a7002a54ac1b280e301660c5c330866f0a931a6c2c2859f0a911a6e5aa89eb075e2c72344ca0f142a1c0450c466f8cde0eb41df89c10b3e2852337c66f0756274c2cf8a608cdf2edc2c48abc8cc302cc18b8a9f0b660efc1d58bb48c73310461f86fb184918862c988ae8b8f38a42d9ca5114220eb44f240e38446160a059c0b3235a30ec0718c38802b0f6c1bb8015245e18fc3208397282e535c2d995f303aa02c42e381b72511171e1bb832902261e7c1ea45b387b60ddc00a922f0c82505ca6b80b101fa065c944458384520f522b6c4371d09139e27584e712750f9eb53866107cd154e33485dd0bfa154a2a4c9cd15420efc57a44ab8b1216845fd4407880e12ac2c785a717e912ae2038acb0b1a2baa203c5830b36166456643e7a4761a62192c36f064900561ed801506ee1034203819707cd101e1bb927701621904340810b18be0e5a1f3c37707b60f9c1cb8ac70c824a2419f43e7880e0ddc1ed8015081a0f9c157936e880f0ddc1ed95f30efe18fca0b833f24ee4a221fec2ad0d8e27b21e0c3c118de053c64343c182ae052c661401586ee0f6c1f381c1036e06ec25583c1080e00541fe85bf0a9257cc3bf8c8900f20e5a2a4c0b9038206dc2d981bb07b64a24a0b8ac70d7601e475085490ada14fa2a4ca4707aa1b1c11292e71d550ff60db84ab03760ddc1ed85490efe0ff22a4c407078202e40e081b7095616cc07e81bb06ee0f6c1f39289282e2b1c35d862100f20adc2a48e091d2e3a3c7508e31030e11c444945498286152471b45bd884a2fa21e0c0b9038206dc25585b3037601ac2de83c125122bea1e0c4ab017207040db80fd01f216cc2de838707e2038419885c7086e0f048af8de522d61f1c212803b003e4d0a2e3c377017207040db81bb095603f42d985bd0b8e0f6c1f3828725122b1c310c27f0bf308941ea45c787b657cc349868d1a3e346c0ab94788b7b02e40e081b7095616cc0dd837707b60f9c20380150b7e055c0a085bd2be64a2465945bd8b7e0ce41ed83d5044a16f42e38a71077e254444e850312e1171e1ed9289158e0adc21c9672802b46cc00a83d4880f12ac0dd81b7080d16fe2df85c71472141452445c78a06140451e45bf936626c427f89ba8b7b1f3435d92e70db916ceab095ff0d76505a2bac53f10f615b627088768a931b1c29fc885127e138c4a844ab836e0f6c1bb833f0c7e57cc3208397095609dc0e081bb055e4adc0f994170d02190c29f9227002b0054094453f8a7e0444b0385768a7f2f142bb44ab87b60ddc19f8641072e18fcaf9868109564d1c10d922889730a8ca7f44ab836e06ec1bb833f0c8204a4a0b447393c627b427089e0880f11fc32983fda512) (ReplayFast.packedGroup 6 0xdbc332869e8b1b1ce491a44638e4257cc3498ce31a46323414b8a7087fb07fc31f86770d02118c2c680b5062e02c40388339014e0c6418883c1002a0ff440e95f3025a1b2407185d48d9307fc31f868108c6163419c83c1002a02c405a8317062201c425d83fd90da0ff4313828120ca3a122c6c31906220c5c1e0801506ee0ca4a6b87d107d64c4ca479347024e1f0c4368549269222943e644638d0218fc0ff8319062e00541bb832908c6535c3e895e5255e07048e5810a88c71a0433e81ff062e00540588339241e17cc1df886d07fb040c15696bc83ff0f0400a80b908c6197c33e86770d0207fca6b809701620ff426f93a509fa0704907858d0d92296c5108a3114ba127422987df105e1a6437a86f728fe0f8452f46c98d920c4c4368871075a2212400c9e1141a0eb451a46c989be025c364886b10ee220c442952d093a491422946c9938a288c5058a252c6e54b438586b510021b222c6c4fd038220e42ec8313077f0efc48883ab11a50efe1df83af117d0ff6231868103fe535c05a80b10cee19f431f8015065216342ec8313234617d403883e1080220741fe458d83fe535c0589219078215b62b6913a83ff118c34086770c7e0f0400a837706520ce42c681ff0fa24c4c22181c111f507f60fe801a91f7042cacb824d181a317c0c78127034d16361e0801506ee0ca40ff87d12bca4c4c0e0810b049a303462f818f025216323e8c1bb2362042c126802f01ee30348e583df255e0aec3e8446388c6070422141ff849e17642eb81ff117114164a989410a0a22520cec19d10cb39043dec1411f291d3e157948e88c702e493b874f06ee118c91b811288c7118c1bb833f0e9e00549d280a724ee48bc1e080b92626063c3de94630b1b20e40d3cfcd205a3c1c0d3858c8f7b0ddc0808865049a1ef42eb88b990460c72432c6ab2a4e1cec27e47bd849a590419481ff2742176420086aa88c70ddc19f80150e9e49dc91780b906520af423187bd022520e641c96831c6920e60a0814b1f3912ee7e681411d09118e2f7855b2b8e51fc1ac88070976118a3dec377245e4ae415e824d063a472c1ee822505d11d3e1bb922f0e9e51fc1ee87bd107222e443248f78abe1762432c01524ee51fc1bb833f245e4c4c40e810126ea1ef41f083c110ca0ff48a781ff0bb1219636d88f690731d3c3de947f07ba0ddc917883910ca17640ff831c87cf23ec1d68a1513e60f9c4e048fb937a275c4f583e784260f9a1fec6db07fa23de47786c50d8644f2477ca5d14c21bfc53243fd8db645048a983fd1d151be61d388ef0e221be452448ef94c21c5c52348a5852e0ab485d4865802a49dc3a7947f06ee0cfc1f083dd0f7a219440e8113090648bca1084d10b7e229445cc2bd0639229636d9139205645243628523148d21961bb9277262648ba41cc37724ee48bc98983770d521ef4a3f83e1002a0cfc93b8483275248bc1e0881d10722194b2281a690cb284c50a86ff143120e68c684371d611ef6a3f83dd002a0ddc19f927709064ea491783c10626093c989948f103a15223ddca211416288c51386ff03051d3e93b8377245e0f0419484010e9e093c3dd824a8e9f0ddc93b922f07821d3cb2087bb9a4210d421b8d2726fa32323a7c3770652100419f93a106ee5824089458d82f226aa2a4d0b91d0a069c14b89da8783005405c8377065216042a483c10d1a1df433b923509a6134419f92770802102c40787390e6613f4053824b262616340968e288b1b163451089c50b1e038c50f458d8b1a273c071859514a916362d3858d01c62732374ca2514160eb44ef466f8e9e50fc56885910b522bc22a2c5450cde27342c589ce8cdf1694a2e454593a2296c2c78a56831f0f7c0c743c190ca18b41e04473a2e2434c74f829708e50f0605c886507821a0493b87bb0f7a22e427b86e90a8a120c2a4931306ee0cfc00a8839062e19bc19488f70e421b6c47d88a5103a23bcaf985930d262b4a47dd3a90db623ec47e80fd097e38a42df91871d5e0ff48cc48fda2fe45c474f8fe302860ff247dc8fb166e2b9c2c98a59169e0eac5db48fba75203f425f8e290f46164c43f48f78b020d741aa922728fe1e7c07e843291df23bc24c8b35077e3042477cc29075e2eb2452ca2f093229042c989c88a8b1a041bb833f0b021a442a283ff01c657ca2a2c545114a51fa45cc63510c922ce45985910b522732452c3550af11ef62a483c10d0249dc1bb833f03e2005443283170dd219bc2c087bd0a8a0f5411485788f7b1ef42c88bfc8f7b1ef445283ab116727142c98a1e914b2eac2c98aba8f7b2a6c2c98b2e8f7710fc432462180ae1dfa1e0c0150a92219418b86e90cde0f0431080b50162082448485810f76272c2c9841514951eee18b83ab11951c8634783e12be5188643283170a9219bc9a392af002a1ba41e08377067e48fc32083eb0c42472c08581c107fe06ec2059313024e579443e87210f761bbc44c47bb8f761ef471348998e021c34621472195c216a45f543eb86ee0cfc31f8329090606dc40781cf07d518861bb833f0c8618fc43283170a9219bc95788390b020ca4310810b02220ffc39080f48c430ddc19f863f10ca0c5c2a4866f268e0f042c08015005e548c0e795f307fe043c267841500ea1f4409386212bca38a452548678e1a461a432c8390a92))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc34a81db014e1a3c3ef83eb03fe0f04175801501720ddc194824b06720c2418683d507ae07bc0e785730e4216fc1e18297055a2ba486f43c39c663994644838b101e1a24757430d8622208c35e85d086130254088819d019a0ce4267830906190ce60e883d486130f741848095014e02d434787df07820ddc23183dd06ba508a186c0b905d60f040ff868f03b602bc00a819d07d61f7c04a80cd0222092c25f84cf0e9e0f540f781cf0ae61c842df8ea9052e4372088c68f0fbe0fac0ff83c1002a0444125c30d0626093c3a78548822302bc34a81db0d1e07fc1e082eb0172044432492ae843b4fdc6914111812a033408080fd033a12fc26780af0d2a029c05a868f0fbe0fac0ff801506ee0cc49ee811107ba0c44112947f2c921c8439f86c1031e589c2df8c5b191232d466f801f0785044605c83c103fe1a3c0ed80af0d2a0bac34f40cd815e1a540ed8095014e02d434781ff033a0f0417580b906ee03340f893dd03f2006c31080570226485c1ff869f014e02d41888225043a1c8434985bf1a350336057869503b6025405a868f0fbe0fac0ff819d07820bac00a80b906ee0ca41258111067203341ee869e8ae726f44f085d513ad03361ba938b2be6033465895ed19b90ce60f683d48223015c957811307fe0442125c695014e02d41bb8313062e07bc125801b00ae044c19c83ff2be50ce607185d1086502be04a8339016a06741bb8329015e1114346877d0b8a173435585bb0816203c08981cf06ea015c115c3090455111634781ff1105092e9fb8d1c8223093c68e824a819b4e2c1ba95f3190a0a5c66e40af812a1a3c3ef81ff033a0f0400a80b906ee133c25f80fd09a6291451d8a33142a04443908a6309fe02bc31d866d0cd6293c53093dd03f227ac4e880cd28fe57cc37a87350d22545c52d8a57109217dc10a88090ae503365278a451476298c27f8a1507ba1d3c4ff826b21ba39942af88a4815f1a3c0ff819d09a6133c52284bf147604443908a6309fe005450a80b9146603f404b83eb0d360f7c1ee89b70e9e033405787cf088a1f9c291884d2a2d1a6e0ff80150d1e06742698a1502221c8453184cf148a12fc51d84ff017228cc07e80a728fe1bd4a8b88490fca02bc0c789b6822307fc00a868f033a134c50a80b9146612fc51d84cf148a03f4053809706aa51fc37a818f136e033405785010fce2134a8b8a630e4a298433584e10889025634781ff07820bac00a80b906ee0ca4a6b833f247e076c31f865f0cee0254085811107fe120407a824b04221f4434d87238f26298234dd4850f6102561f58377067e191404a8681033a1a3ca6b81ff0782005402e805718be1a6c1ff81050e4607bc00d469b821e063c21881a68d1f0fac0dd80b10d1e05b21f5c3eb0fbe02c4347d1fd29ad17061bb869a87d700541f580a7016204b21f5c19d01720ddc91f85c1021e133c1f584f502e90fae1bb85c1021e0674085805f090202e419f86810cee535c0ff83c1002a1f441f5868e8fa3076c175864986121a7a2e0c015077f06dc0dd812a83ff06741e0801506ee0ca409883bf03fe21d432485c129ae0cfc1f587d12b2e18fc34083ff04961a3a2e0c875026200549d493a5036e1702324c3bf0262192243ac3bf0262192443a421d86ee57cc10e960f063921d61e081ff0975207609895e50f8507fe31981fe8f7b052c3de47d186ee57940e096c08d1f4ea4093934729ad19269898071016a535a1bac1cf041107fe1ba8131033a00541bb87d10d02562c0f885c50abe0cfc40e86490d1e07fc43a86dd0e7e120c9d49313111322240ab8cfa91130d741ac8c87028631aa43ac37706ea1f44ac581f10d020cfc40e81ff0c92029c2af8131033a02e427e86d708161af402b842b022520761ba83770fa2562c0f88681067e0efc18e83dd0bf257ca1bac3bf0262067400a80b906ee0ca4127837504b2535c917877f016a18fc27e8071103a468a3e8c3bf033a0ddc19493f70fa2174433b876309a64a0c9ba81cf101d1f4645c83bf826202e41df81c10fbe13dc1bb93dd002a0f0418b83bf07fe06dc20587d106261f0c07e937510ea22240a18c87111a3a8a444c3771c6a2224635488dabe6222607185d090eb10dc1df8015036e1f44417c1411f911f46098812a877f04c405c83bf0fa21f7c402c4fb1c511f7e989921929ad1f4609880b909f61706098819d07820ddc2e094d70216043c98984312b2d17060988015014e04b21dfc131002a48fc053812d02620ddca94931303de0efc05c83fd89ee38a21dfd23f03ff06741bb862107a906761e082eb002a02e41bb81ff062e0c4418c83fd245e0cfc93b81db077e06740e0840b01fa4dd43e886c9100a1f7c24c84a312510efe0ed831906220c5c17583f10202472c95785c10fa21b241df88050e6a403c32991a51112127424889388d9321d443b849d1105067600a81ff062e0c441bb83fd245e523c93b931303b60cfc18c83c105d602e408984810d9218c4241947f27520f843e8942109a2067443688710b7e42dc135886e833b1f7c0ce882e9113230c1d58902905f22241d5888c8fbf23241d589068fa31a7c3e887df100a175446283ab12091f7e46c83ab11751f4645083ab114d1f3610994848d9302e42c6869f077e20e439a848327511a7e435887710de220c2eac2132d4e) (ReplayFast.packedGroup 6 0x104c22a91b089070bb43e64463843a483c241436786de1a7210ec1dd033a0f7c1e3818f0e42005405c837708c619f4abd952903b64df436d86dd0dea1cdc39987350d620d9c2d0821d0b2e26bc4fb8a37146628c44e394b704260dbc17985a50f4221222d0ca4913f628ac5228a43139219942fd95f70b4a54ca2cbc4632af60ddca94937d0db61cd43998737033a07741ef818f0e42165a1b3d57b06ee54a4019836700e108764d58a19043a285450985030d0e2124418932f0d4228440fc89c08b2f0ddca94957b006601c49ee836711061994192c86f110e0ff4440886b10fa165c192446383ba1c8404a80b908c6104c0e081bb0b42170643b848126ea51da2d0c413037602e443b8413037607042d0888526ea21ec2ddc4e10ae645c22d0c0fd090515ce38686fb14c512ee89686c72265118e194819d06b2102425d812b08c648622a4ca471372140c5324505939628742d38a4c89cf22cc40844e390fa220c2cf886a899f133c2d09350899f293c2d489ca897704ac194819d06b210242318483a9b6535a231c0b102dd04ae0ce83df002a02e41bb812b037655ec05885c1021e535c017848309ea1abc25d842d08c512fe14582cf14da2c2c2818b028907025409585c106ee02c40dd810f29ae49dc340802f0cee104cabd873d099e14b42f686af090612ee0f9807489071764567969888c730340974445838257621fec87b10d2140c44343eb948a283c52483c18d32210ca8b43398e522872095c015033a0f7c09541dd833a0f7c00a8131025602e404a81dd0382104c39b8339033a0f04098852d25aa51f219cc13110090776098819d07be005405c81dd06724ea41f583fc87830f0481481371f910fae9f283388783053c0a18f94867307740ce83df002a535c1bb810b005e04c40398131025620720eec131033a0f7c00a81dd061b04ac09895e529ae536c3e142df8262139c29f422b9ebe054473941dd802a1c840ce83df0806077407e9375017208aa125c131122224fc29f896d023212647ec422b81fa04c49d4822b24322bea115c1ff234a191432986d90456241c1d78950845708ac2818913075e25c2115c8911136227c24c84e30e0245c20ffc505034e227c27f889283bb04c405c84f683b33a640a08fda834f14042818946833b063c00a83772be618fc91795eb06ee025420695f30c7e0cfc07c80fd002a06dc0dd93a90382103c39080b9033a18fc19f922f0d1a1a4c0d38cb1196a31446558cad051629c49ee81f315aa08e465b862f27ed069e0a0814303b2069c349920f09fa1b4c6488c79058e0a8c53841d99912483c68f419d8d1a1a4c0ec418f812a005405c837707ba1034af981c1036e06ec31f833f016a03f40c78017033a0b7a0ecc5bf1a3632d466f838b0439069e90c8888833b0f74af9863f067e4ea4917868d2bc6208c39095b5033a222427e94090e6a4f740f985d1016612ea0cec68d0d2616fca3c8d1a831f0ddc04a83dd2be618fc19f922f06720b7a066c3dd044a57ca057c377014e198204ac19d019a11040ec80cd06320c4418b8377015e48bc32f863f012a02e4ac5952b0ec61a3c3ef83eb03fe06741e082eb002a0ca40c781dd0496203a0c7c1d906ee02bc917863f012a029c34783eb03fe0f0400a8329061a102c407818f0456069a186c1d9019a0c4418b80950d1e0fac0ff83c1002a120c18680f90502069a200c5bf22850c360ec80cd062e0ddc057922f0c7e1a3c3ef83eb03fe0f0400a811307fe57cc125c22b0a910766066831906220c5c1bb80af245e197ca9587632b16025434787df07d607fc0ce83c105d6005405c863103b21dfc18681dd89fa120c24084bf01fa51fc1f085c710021e8c0ee84010496283a0eeca6113da28040ee87cc880316fc3c984e110cd0c3634780af2a5602e41bb819d002a07fc04a80cd062e0c4431881d90efe13f4313922f0c821d8c3ef83eb02260ffc37783090e460c3438683c38e022992186c801093223f2184ca0f148e092e1d689e283b30ddc9178643014e02d402b80f928fe0d5400d828103b1044637b8a48819b0ddc057922f0c7e0254ac58763014e1a3c1f581ff033a0f0400a8329019a102c40781110226017c02b818f0456069c2e8822307a908ae16d965082230ddc057922f019a1004320952b0ec606742678d16819b0254057952b0ec61a3c0ff819d0906033426784bf01fa51fc1f086f904950336057952b0ec61a3c0ff819d07820334115811106120ffca3e842f229d0c260ff868f015e1d8ca9580cd045604442418377245e1914a3f81c108f6092e2df914884570ddc057922f0c820f84377411191de1c2c37b8a5e819b02bc3b18444815f07fc34780af090203349ba822b0222220a115c68f03fe02e443b4111815e126408881ff0d1e21ea10eca0d142a12645074111815e1204066937506ee07fc3478095033a07043bf862100be0f54220821c819b0ddc0ff868f012a02bc24080a7016a0674205811300be015c06681110e7a006c10ec0b5017207bc0e796490d2651e2088c095015e0ddc0ff868f033a1204205811300ae0ce400a80a7031e017c20087df07820ca41ea83d703de073c390880f0d2616fc231863104390336194868d0efa171440785bb039e08ac1ba40af812a029c3478015019a03f40c78111012a03340ce84bf099e)) (q (ReplayFast.packedGroup 6 0x70405c84fd02264ea407e824a8227005404a837700aa0d5420681b70376070418641119f7a4ea409394310455016e05c893f00ae005405c805a8197140c1ec86b280b70ebc482405786ee025402a8355081a06ec05c887706ee025402a8355081a06ec0e080cb0d82016c02b840f0dea066c2e3887b1106138424c869901c720dc3fe85288197016c02b809500aa00541bb8355081a06dc20781bb038202e4442872510f605fc183405b80ae0ddc04a805506aa103c20681bb04220d7433b87630e561ce4399833f03b6073c02d83d5019a585c2418885110221bc443887d0aa621fa02dc1cf0b05015e1bb809500aa0d54206858100ae19dc3be80fd067d015e02b8377012a01541aa840d0376138a02bc58106ee025402a8355081a06ec340958b03e20cfc07e877d00ae0f54114843d09cd015e2c0877d01c6151202ac095002a02e41bb8721031e06741ef81dd0256087423180570b02015433b8763246a1df42b3858d067e1cec39984d3020213f4132805b27ba1ba43d185a708e627a202dc58104ca016c2bc929f03a64a0c2f682c680b7141420384ab139d015602b812b015e0254065858106ee097c90e805b00aa4daa065c0570256087423181dd09c6032c21e80570b0204ac10e846303ba473c27340cb80ae04ac10e846303ba0ddc06581132b15032e0ee812b043a118c02b8acf0a8a16041bb80cb067e190c2bc40cb8196015c2c08721012a0ddc0888621082a0f52088c73f082603e407e81888197025402b83772a5248fc065858103da487402a83d48197063c0ce81dd02560874231805706ee54a404a81110196044c10983df0e420c9444141138b0207e48e7854481970254088923f00ae04ac10e846303ba02e439a84130196179427b86da819716041bb80f904ca133c21e833880af0ddc04a80570cfa48fc08980cb042704ac10e846303ba02e40bfc8770cca220a089c7330785032e04a80570222032c095821d08c607740ce83df0e42005405c887b07fa21c417688768223070439b841281970774095821d08c6220a02bc0b9002a1c840ce83df03ba04ac10e846306ee032c9ee817f00ae044450889b514a628b45278a3f0a06171c1e0411180ae05fc095821d08c607740ce83df0e42005405c830902261a24177857302222912089c0b903ba04ac10e846300ae0c2410981128613198c3368a32842702e400a8721033a0f7c0ee812b043a118c0bf805704260c1e43883fd10ee220c176c3c1110d084e2408a2b0cda0ff41f5411380ae0054390818f033a0774095821d019605fc04a811305da084c07c82cb082618a439f42ef94ca0bbc51a42ed8256087423180b902fe13f40ee819d06ee043c20185c105d90bbe2a48a4707822982176d1f71d3d044e095821d08c602e427e81dd033a0ddc089840305da15d48b8421381f2084c20942ed8256087423180b903ba06741bb811308061702109c73f03de118c1ef81852286188c0f9c285058d061606a85be80af05fc1bb80cb0256087423181dd033a0f7c1ac8721012a0ca433b8763067e07bc1e184090e72061408983d500ae110a0c2c6a3098210020bfc0cb0256087423181dd033a0f7c0c78721012a00540e0844508261bd439d886f06ee02e41e393dd05da061450889b514a628b45268a4f2466171c424817f1062272c34c81f3060e097402f8a1c830b0bbc440417f8d6a0c9c342821306de54cc41687c5108a1d44359941302fe06147c982d107190bbe1bb80b9078e4f7417680b9110e177433485fb2466211c424884b0fee202441888270d16187c179888310ee509c24385510a8221e4435887f0af61b22176ca1714ca280451a8a5114ba298435b866d0bf61b944248831284e54cc240849d13a6044c02f8a24819704ac10e846303ba06741ef818f0e42025400a82ed0a9a168417783090382111420985f50dea032c50b89ed14ba09ac2ef90af291e1292065c0cb0bc239e4252948f1cb1032e4f789e90bf648cc2ee80cb0c3d0c2605c88010cda168427e830907ce13847398fbd0976269c4f789db0a060e2c1e090a913d6523c3b144bb852e0a0485443e7942e29942a489ed078209ac5308763291e42aa177c015031e0774095821d08c602542d080b910020f9c14582a105de11cc22284fd061212ec27088848783126438083c089770a04731447394ba0eb450943e783ba04ac10e846310d90f0e20980fd0d550bb6095821d08c607740ce818f0e42005405c83770b662004340958b067e523c17681c1080657fc07e830926ea1c8c24c85bb078611ca176c01506ee562c340833f03f207c405c81dd025608742318801033a0f7c390809508260bb439d84fd06120f9c25d86a3098216fc7548437230512ee05c84fd06ee562c3be855f09762212241c4d30b8a1df21f3c481092e1df42e286e885db025420981db017200540ee812b043a118c400819d07be0f1c0c7872106ee171c176848102260f543918057093a1ba2176c6f50b42165c1768a6113a6120c4f642ed8dea0f9c17689a713de26f428182f3255a278a176c3ad05da27022d0c9f314020eb44eb45978b2e16844f983ad1401171e332866b14c116862cb85a1142a0eb453045a18d32120c41689c113aa2114a8b459793da27bc4f586b310861a62231c1bb2a49087604a80b9043a118c0dd957b0162) (q (ReplayFast.packedGroup 6 0x1b7c22092c303ba25942c4895c8423322c1558d24839f0764319862d033a0a1c196832b039e334c64781f1061e09f414b8ce4839f07643168633033a0a1c196832b039e07c4187827d05320ab463941f18cb2191c1948563040d073e0ec81cf033907668fe8cc903b20aa40ce41d98c5a040a0e7c2ad055231c20cecd0f033a196432a8647069e0d1413186330c5a18d492686ef0d52073cb458565020634441098b4516962d1c2fe8703160a0c4459141cf833a18cc92683450c8e18d4354834f0caa1bbc3168d0f06160c5c0e78ca11a66349468c857103e20b5467282b103b107c65b18b7f0e062df20e7c19d0c8e18d431686550dae067431686330c8e19640f88565062a0c5c92683450c6a1aa41a786550dde073ca2786df08822e1c1088d10839f0cac1948d2b0d86084c0e741f1833a0c5413186330c6a18b4b66802f0456153421c81f0860f4d5c8db932883e30d1432386a9069e1954377924d1a1e06741a8832d06a60cac6348c8b192a07c4b1f830f063209f463a82d515fe2c2c3818b0883e3343c64a834f0caa1bbc0ce86090c8e0d441a2835306160c5415786d718ea0b5436181f11706164c5594263833a18b40819453033a18cc0ce86590caa191c1a8834f068a493462b8d030c5a18d48fe85631a121bbc3548d1104c63324b4986df046e0c5c22086d7158a2b9c37e870f0e2a30ca135c01f2bf9092e371851d151d084ea278d028423226431c419d833a33aa0f8c60116fe2df440c86f72e4d06761a8834f05ce1954323834506a60c941838581193a0c9c0f8819d1a5e18a437786a9067234d20cec1f104220c94183819d193a0c9c1a8834f05ce33c42c08647068a15c45568b07046a084c31485e70d522ddc2cf8b7c842716040f68cd283e318241088325060e067464e83270b020d441a782e70bb6084ca29802b049607c4ae08ccc849715c447242138bb616041a8834f05ce092c109802b2b81092e2ed85810cb2191c2b28cd5046a153c555419d864a0c1c2c0821106a20d3c17386550c8e0d140ce836519423134314962d04721bbc3548ca504d62ad41258ab108821c045544365864a0c1c1088351069e0b9c1b282392c5a09ac4514365833a0c94183858106a20d3c17386550c8e0d146328c6105a618a437786a918ce0ce61258441061b238c474870111d9067619283070c1206741868c4b047200e40ff8212833b0c9418385810bb608441a8834f05ce196432383390ac6067219cc5810c1206dc64e83390a9e335464c81fe867332742ed85810c8e19642b281b715560c9e1698d0e864b0d4432c857e860f08443048351069e0d141a98307064a18bc3148d29193e317469282d325e600e4a7187690ede06dc40987b9060210e4645819d2daa153467085e307464bda192cc9d069e0d4417383252c5a326a192c30718ae08441a8834f05ce18246818625064a0c0417f82331a1e4bcc3b4876f1026207c1938cd719a60fec21a882b1972333c384853311c50c9e193882b1a221bf42f1854d033a514a193c3f71a650c9601c88170f650c1e1a8834f05ce0cb41958d03050a0c1a186c43918d10c26323834509a21aaa183ccf104d60d3c217835105ce196c1a988dd11ca105c23f88e085df53e43d6876f23d10bb6a298c8e85bf15c4678426b993633aa125c24b04d62c045b585e70b0a2d9a135c5870b222c242f38b7884972da45838b7d0bce16745bb42119a1e1824675822d193a0844678422b805e570a10ec3f706010866194832f23e1084e21c8c92842300f40ffc2d329c507de2a788ae83e700f4a7141f1a9c600dc93f41ed805e57020eec8b51162161445741d9a882323a0e7cbd5173e0e745da41b7ae420d441a7834506a6317411a8c52833b00ccae1418fa38e0fdca81417f8c66567a095c62d0be1049e41288b4823320d44b341138226274451185a714b5044e08989c50b46273a089c5a90b4a2882088cf6f1d0e051481740e39c9a0a3c1528e5c81731bdc46a40af815e3904b5d8e1880af00bc02b40b5a37e1dca057c1571ed2051481440a783aa0a0a04ac6e314e9016e55f826b1569015e121837480ab147c2898eae802b015402b821929ae07dc00a80af06c9005600a809506ee01541aa83bf0819015e1bb809500aa0d5420681bb036e0704207801500ae016ca94923f0e4a02d405393a901fa02e40718fbf02860504887920f1ce902e61aa840d01fa06dc0dd81cf081e1cd43998725038202e4071811101fa4ea406a83ab2432076457d84950da607ca071c0d503fd02e6112801a80b7015c1bb809500aa0d54207801500b619dc3b1872b0e720cfc07180b90226073c2fc4113875e0446453890d05e6236205cc377012a01541aa840d039e06ec0e080b909fa0d7400a83af07aa033416f8913121a23642fd911481c70ddc04a805506aa103400a81b70376070405c84fd00ae2444071853f0221038e1bb809500aa0d5402d8677067e1d8c0e7840f0e72038c45b41118222046444e40e3814e02d402a835d12d2006c17980cd11d5016e00a805b0226244400a890f00ae00544538377012a01541aa840d03820054483809506ee01541aa840f081a066c27586f50932038c1b3411380ae0ebc1bb809500aa0d5420681c112a20ddc04a805506aa10340db889d00ae005404a837700aa0d5420681b70376) (ReplayFast.packedGroup 6 0x19c29c80dd08da110c0e38319099e18a4207405b820a14e421684c300ce0374236844300b6133c3cf8063005e50ec0e3831929865c142ed95e90bb614e42168443020a019c06e84cf0b7210b408285391786110c06e81c70386019c23683190986016c3cf929301be018c017943b298605cc396840f158e2f1439a87390d7e13d408a84db088e117c2a5865c81bf50bcb3b840f0ca6190439c846b09b9037629c842d0886016c082806709865c1406e84d70706136c26585cb0cea1cbc39c86292c360cfc0fa825f06aa037a0fac0dd058e10b408280670a720e0c22184db0b96132cb0d833f0e7207242dc872f09ae19d4393805b2986130cadf84c5031a1afc0fa854b0cba116422d84ea83eb10b429c9705020a530c221805b00ce03741c184db0b96132cb0d833f098656fc2628285058e1ce4314872f03f207d4a578b171cb20a8c593433f86b60cfca1b42c78a7210b4221810500ce037426586290205037e0e494c300ce56fc3cf922f287657a416580df163d037606e82c70c8a11fa163c539085a110c270862909c60b1a19fc02f04bd0b1e29c842d0886138431480dd2c36134435284b30e5e1ce422a8103058e0594b5442c7820a14e40e4842d0886016ca61806709865c1419f84eb024a06340ad82852b7e0b1c58f44eb826213ac21a8fc889d713ac21a912089d710d489c90f31ed244fc78184e7810e54ea271c43902051346216853901ba041426844e181ba14e42168443020a019c93384d1ae161372267c53908860d541a7835906ae4a54265847f0c8a111c93384dc8997135c93484da898b0f6c1f2949489871a4caf0430984360c22260cc2b185a1c3c5e644bb8a6a18c43a344b1885e12ae312844284af1a5c12b44a5a62a550224ac6970a3212c2243c6970a32492a241c6530c8211a427d447386960d1c0cb438387020e0c26d44638ae252f4622444584ba4b2a1bcc28906f1105e11980230651102628e8ae2816302c4a6b440787be065a201c3f705360c02200c25929910f4e04383d287fb18ccb1243eb82c255849e7819687cf0acc9ad43d9853e0f1e1198324878750242f843c182be08421dfd46b030e021c9e943af8f06047a1d5c613047253aa1c6c2d30dc618121bfc57106f30b444794375857209fa1b7c57106cf0b4440d43658ece01fa19cc62326b10cb615c94ae865300e4a2b876723cd0c9e1668284864b183ca75431190d6220417c8872861f0dfc35442ab86fe1cec155430987d256ea176c4c72a910b7e33a838509961aaa156c67706f1037e092926e81b3037c06c40cf819e0052155c675098a1aaa131d2470be1084e145941c842300c4aa7420d8b021bd430886e3248e301462385910b2a31249318af883e314640f84185830a3424675805b0cb21954323865b0652083463d804723fa329c664856b0666084467c846b0dba1b1c5c98b9f08a2084cb128cf4842333ac1068c7b008e061402d86550c8e196c299816908864a2c27b96712cfd0836a20818584c631ec67e8655069e0d4c19482ab194e08346578141055a33e429996e302ce0844379819903090ab6131843718f50aae1318c7b19fa07b462b820d195e46e464e420d84c631ecb6e820c84c733acb628cdb008e47f415f937b194e33240ad8263195d09f6199898684230d3c1a9832b0a664e940b3821084c70cac194829106662c32115c2bf0bdd08460cc81c283db33ac02d8351069e193c108968b049a07b4157842f25920ba413e4211842231ec6758c9d1a1e016c1a8834f0c9e33241158d092d8a336c1748263085e0964964827d8886019c190873b0611098e9ab87a90fae1e5c14982d5004e340c6788571299e5a5ca6a422b9a1e016c32c86470bb615ac11582131a06493430582df186d08ae32c86470ad633ac02d865906a210bc12c9554842333ac64e8d0f00b619643238351069e0ca4b6694350056011c2b58cc91a1247842bf8ca719b60ba419982d516ba084c21782590ba507b667596c9049a07b2106c43719f107c621296b083bb53740d541d9898e130c3a341cf8ae247744b085a512bd06de238899e833b1b8cb44405b839e33ac02d819d050e0764b6981b70512189467041b783b206dc02d862520f907660db819d03b20a7c66441d9836e067414d8cd2836f067414381b72da64854312805b039e06746778c8a836f06740db82a5020506de0db81d9033a0a1c196832903e2170c0ee820c83e30674143832d065208140eec03305d907660e7819d050e0d441a2826503e106de0ce8287005e58fc129805b039e067414396d319de52bc645405b833a016c15081cf19d5016e2c0819d050e0d441a7834506a6076402d81b703ba5b4c63a41dd833a073c1438351068a52bc13281f1199106de0ee81cf033a0a1c1a88345051e31dc0db8cc683bb073c0ce828706a20d146698c8f036f07c4a57826480b707640db805b033a0a1cb698cc5242a31ca0dbc1cf18ee4854663405b83b231ec2c083450c520d3c32a86ef039e067414396d306a20b8419594af04ca485466a8cd7036e016c3718cd083b3067414396d3039e067414d829119b1073e0ce8287065a0cac31681d9039e07746478295050631ca0eec19d0c6618b40ec81cf0422191c32c81db0aca0d1431a86a9069e1954377924d050e0cb419582ab2cfa34cc13e830f0622)))) (q (q (ReplayFast.packedGroup 6 0x5b0c368451f829e568a282c29b17c910461b983db082113be2778151027a38aa277cf2502823862275c67d07291386b528f6e81c7038c87c90bb051a3a1a26bd0171f7204cc7ad44d5886a43e2268d7152e0d133ea6288a50f8d0fb635f925285db10dc73742e587da0b9206ec2ed099e037416a90a4899f3bc41688efa899b43cc85a82cf1e05132e1fb83f9202d13169f48302897f0d2490844bd9cde12de21b90f28967280c737829b1c9d11ee8a690b905aa3c1a236c571235511ae21b90b488b710dc81444558f0647b4b18440fa7be3aba1d3d1bf0fa658e21a9c75f28c90d3e00f9272869b1a0c1a0432f82764eb4a1641fd83de07f217bc03f08f50b865958b29091a2cca10ac6452d2101f601e818100fa07ee9c992a4839f0af40954173849a019a049c32f01265272085c1cf0bca157c10a810b069e0bdc3658173005e004421985370e8a587c26382e0839f042c1a682f7005e00cc00e855b0abe179439985771d1235140e78e7c821710dc08580351ed2042c17b8151005e371c1a6803503f600cc2f585e506a643cc19193f30e6605d4441886b0b4a22021a9c23905422282186c55f1d090bde019855f05ee3a1417b810b0abe0d1217bc2f706a6042c0b9855f0bca52f418683a7077710dc89c43a7ab020e8621b913e870710dc6e343538bca157c17b817300663a0ca5e8e892b0239f217bc0331d16042c21b9140842b17940fd834d05ee042c01a8033042a1cc429e8175015e044a10ac215069a00bc2ad855f0cf217942bb8353084e37446e4820d1b9d0d4e89186790aee44ac1069128869f00cc63d42158bca07ec1a6855b0abe15dc10a434d821600cc2af856c868b10dc89d432b886e38620dac733061d042e0da810b05ef179422142eda1f603747854215925e22ac2c78930836b13bc278810b0da605cc01781fb0066004c008855f0bd617942958533297a480433780b7042a04a40da92d108990856a04839b10721eea0dac4f10d9e17acac99401025a04a4a4e922907c60d7c0cb41838d1a1352085c5e50bd6157c019802f006a080c08586cf0da607ec0088433036a060c277852f096e1134a4e834d06b20d74208832305cd060e2af802f0ab606d4a1284330902060c00885e50cf217ac01980350406042c17684210d9e1b4c0b981fb0026076c10a949d24a2113423782f7061b44ac89191252ab244a217bc2cd05ee0c343ee8771065647ac6e48dd12b02373a195cf051e1a5604785430d883250ac99d8d6685ef0b348398f06842b0d341ac835d05d20b9c141832308224c7410a4265991231fc2b8957f192d085663e8215195234b40a88544842b085417b83a7077623e210ac21504ca1c1438b8ba70776298a132c2650dfe253a132cb9d0776292210ac30d16762a7459f8b13042a163c3339484836b17942f581fb063a4b9c3698203005e00442af8433036a13c4297940108260e6c1d041b58abe00bc0c186d30bca17ac0fd831d21fa00cc9738011006a080c08582ed02e609940da82f711920c36382871716ad0bde5a88b530e022cf2132d2e71c02396c73d82d5061906d614b90a4830700442f286790bd6157c019802f006a080c08582ed0da605cc0fd82eb03060bdc973940109e20574209826503690bde17b855f005e060c21982eb0022179433c85eb006600d4101810b05da108436786d302e607ec00e855b05ce0d741a4949d24a2103cb3784b727fe09941958e4b1aa23abc7088eb104725262195c2a10c390bde2af802f030610cc17580110bca19e42f58033006a080c08582ed0d9e1b4c0b981fb0ab60d64a4e92512cde12dc9ff841304ca06d41f1958305c506d61958d5108aa3ac20c1c2eb002217942f5855f006600bc01a820302160bb421086d302e607ec009801d0ab650240da839b06aa0d1c0c184132bc60f7c219852f0af20bda176c6cf0da6157c2f2868d05da0dac170d49d097a11320dac6cf258217ac009940905d617942af8033005e00d4101810b08421b4c0b981fb003a156c0c18413081e0d341a484330a5e15e41708807036a0bde1958345069e0bdc1458e671cbe073c735434f9a9a12fc6a043459a6e38346ff8e0503c2383a195c2a105ef233c45082f31175060e2f58013281217942af8033005e080c369817303f6060a132c71d04ca0cac17b8bd7179a1c045ec432b96a22c9438d8b3c84cb1c741c18ac483070e84278818305420a2c7358e6d1cce350430983f704722b0a0c1c2651ba20cac0c18239152a0e7454c432b96362a5c17c8b1884cb1c741fb8b2482171b4c1958345069e5b4c918810b06a60bac13296d9081e319c62a8c4f07ee52221a9c34f068a0cac0c2841102da0e82085c3450cb60d4cac996dd086613cc278810b08fe136222ac2390f1505ce10185eb0d7200d40198011248e501c99686d30e4a04bc0b983a087070fc457c87070e121a9c2668ac084cb485463d8351008a0bac1a282652da6336c681828d29ed0e062b482bd0ac50deea3d8425270e1f72184c38106110dde0c28cbc86c70fc430482f90f150cfe33f836284a309440178067180e0ddc1024091807e024218cc5b529790c4e0929366858f0dec189840c84bf4994ad341f98c5217ba0fac03b01d2013a082c6d30c5651a206fc43521e5037616782d32179016e02d8539085a110c0818105085a) (ReplayFast.packedGroup 6 0xbc649082f111cd1f7e15b85f08fa315c45bd479fa5ce091e2b282468e831bc437583470c821aa237fc6ff0b76259c380896a8dff254c4a786ff12991b7630995a88d4f056c36e45b3856e1a9a2d4c5810b650dbeb9085a8851f0a3c1b7437f85120dfa225c01108951c2e900870a83eb10940fa47198ab6573a1b7c60f06dd0dfe309837e8977102c25d41f5804207d21c6c61507191be60de806685e70bcc46d40d781ae06622c5c9311266162c4974251805e0194128879e84871be4a284015805e0d6c1a482432942005497a40b991a202e44694713886e4482225c44b01b11c4649b87112e1a52e2388cbf317e21bdc5f740d981b211fa385d2352416081a382c7051e0a40ac0bc8fca8e0b1cf476c817b1d9d03ce0798015294246f22ddc7170e0a25ba2d2c90712360e8c4a8437d8b0a0df217ac2f51436273c17889fc85eb169417a82f3138516964df82f913e9130626085a518621c645e845a58e261c443858bce8b3f55e42dd96eb12450ef60e1972503910ee63a0892c876b167c2d2859b12b10e765c48ba3073a2ee21d8c3b507722e6c1d88bd087730ef41dc8b8c876b2c4c5a083b51641187e145861e8f9f039401c970280e300c40af80708f9b05444c847c790664cda3e2c18102961d42091c123000e020a3ddc22d00911dfe09c81790a2e1dfa3c6c78f0f1a1e0c8df925a8eff20cc3c6881486c31dfc1b047b1805a49ea3d1c3f52b491e861a4840c8c730604a8245638a42158a19bc16701f200bc046818b279e0cdc31c47939b9211c46e24647839a0a4419980290c8d1e060ae930488cb50042f6418da5c60564976818d08c91dfe01694328d3b0ae434e815b00ed1dce27d847d140d1d4628e95a08e9f18844198003266d13ee1a086830daa13ea04cc02301311d26209888e8e7b060492b4731807a1cc239dc14124d91ce60a5926c849309249d04735811a05649b1409984664dfcaa2876b01320122398d61326811cb6012814526664e3a395c42327bd1b26364937e8e53109496947278a2e01f22c7c58f28711c96b7f8e0a82e34de498641198232169440540c582e20312391c2a104390c260e281c906120c7a390c4310d4614b4afa431b855e0c6a38ec17702f255847e7471b8d121c5606e88da8e1b34e4a3d8e208e0f50042f94703856e17ba37ec5f307c61b54173824706924a0a37dd2e71cb9015e15b92e72572015c9c046f9802251ca379c01128011bbe06b81968dd3021c31046e581fa118498746dda50e004403b82b10f5e04a40969401031a120c1cb46d1a37e037403f46c98ede0b3cb7946c780820b9a35fc0e500425c0235ec47f25e11ae60e683330522078a1b3c57106cd1ade8fd8179182519762b8865c8d6b4d543ac400d805200f400646b39b3a153c6e646b18b924fca357c02b02de01ca318c63127e51a9e0e883c28c4300f431046a582f20e2c09b811e8d4305ac018954f1b591a7e15c91d723411a7615c91d7078503360c592c4802f005c01f80cd04091a6e0a783f5258d09d60e582748d33191422f87fe8d270d045034691889e09e2347c7572d1d1a2e16a951a83670fd40d9468987ea0fe487e468780520032342c2d129f21a0641092dc84f300a414d827883d3002c0f4467f8d8a254213cc14704f119de92e91f88ceb47a4337c2d32da10e9e1d387528cd70ccc22880e7013d19a615c85ee8ccf47a4169876f0f7253f21e2c29b06661b141e24665856617c232ec03d0cb9198e14f87488cc30e1c1c593a51f29197e21883d08637150418d465b857a157c32d465d85aa46aa32dd48d268e50021b3c28b06cd196600b95b08cab03c497a4653849a0af431395370abe4fd418e80572399084e2a882132c063e52327c29125d11926a5296848c8f5a6cb65463f8c821944992463b85aa5a5231cd5bf25e91886a2193408c3f0b3c136461dab561b3492884f684db0e2c0c3936d0ed21e0c8f6826d024517f61a087630162117c26e45f9a6561da48f682cf2d6d09b6005826c8bc34c2408f427398da09ca2efc23525f9177690a902e8bb3188c99c45d58eee027a1dfc13d077d174e14896ca8b8313742e084da81e303c400a45cb86ae11fa2e3d105008e3a5a2e1c5c314d229dc1798a868b87170c53382f514d5170e17882f914f9170633f92b4867b05ac06893fc84f30cccad681e881a3023401892f902524f3c0cb847301a2035c06d9369017a09e419e44a3a1e243cc2288f5a891717042518bcf09162f2a251c4a309222f222e0cbc1177e12345de45bb8dfa1c0c4b645b983022772051c60f2e39027e0518003013d16d62398d31032d08a61118229003516ce3379205159d167e4ab859f12cd16a66fb82351b4d168e21c90f88b435c8488b8239046e41c22cbc27f24524d7a2c9d13f086e3a222c8d4f920151626238858883071a4c0c1458d84ee0b8a2c4c03d296916161a592aa8b07410c0728f828af717349034579886a37d22bac2a3205d15ce31786250db515b635d85668ad741f484985712109159e1ed83968acb0b8c1f192b884bb086c12e82e68ac7060498c4553804229ca045c2190115154614595ee83c3109c0f040cb8df6032a0dac6710369152e1f095e685af007c16b40998f2e0262006c2910019152631396be8a8b59049644541855e48e229fc023254514d609987808a53)) (q (ReplayFast.packedGroup 6 0x247621186971d2214644a7431b9cfe16ac017824d05d614cc18d82bd123e18ac74188030ae23a2c28c894a863716ac73e8e87107208ec166831b1cb916ae74285ab121f24f473e48d39d2a108c74f45ab85d614cc2d5862d123e110c48e8e4f299e23e472e45ab9cfe04541758e7d1d0e2f7c30585ab12ae243c74542ff83fe0bfc00488d30f69251e38589458c224b82100c03304020dc44c088b729ae2ada446c03304c2004410086b31556272c2c6812d027a35ea2d8c32310ea0c7a027d1fd1ed241e4781912d1b8e45040148237085203a401c86110d2e013c2d88755227a47b49bd93c70c5a0afc0ad8013111924fe2a788aa896b3cbc76c8fff1156402a24cc2610c123d6c77d90f71b7643c48348103007203a42a782370b622b844c0848d09322b7425a8ad6927b108c73f49398a66062249ac5331263483c7378c7d0117059c0454929805e1e3e97381d1056e1e3a493c2d318392496316822b057e17c433c961b0db1248e96b8b8502d214cc21985e98bd2110a490c62d2d3e110a48fce7d21de4fe4812491d9d0618b41f3964f05663a2c18c82632b01246696b84331231246e89090f320520036b7b91fd292e3da47818fc920f2003485a491982d214ccb0d96808b6308dc2a7804f2e3616c248bc4270846352208dc6350235244e11d90a88b5716ac96b94971db2402c11d902c8b57380c74294cf047615c434b87db1cba1d342d5854d18be2f7a488c2d51071243e31a901725ae39ba486d05f2b923e8a045c08b2455242e0b380f92456070c1ff8198921342c4a8d8fc4920f0b3497380dc920b42cc878951b1f8d240e40f887692034b9c80548ff9136402a315c62b27e5235e32488d68dcf11cc37348fd850e4d6a184c40b27e6587c18448fba5323e5247cd66b0c9d23ce3d2901691df38bc3438e608d333e5430f90128a5b14b434c48dd832e558240dc2a91035234e3ca81e691a3039c3a048c98562232a461d0c51186572a462d2bb11874f643d948bf82c613e245cd129007a3c2a45bc9a11dcd22d61ab95188cd75c44174449b8c8e5a1c335431b849a0c6a04dc087027a126c04d48b39cda22ac71348b182f24faa457d0ff22b243043d290849157193caa685d2914f08b418147a5846a1e92452c78d2945105620a936f239d0f961f28d4c8be7074415b85f30daa4a0a3d2c1cd05121e92449c2391125228616982cf21d1213642682d3059e439244fc89f01d603a479d489f9f0a0394822489d9e0642d489c861f1f91226e2a88f948f1f091c2b2878f26b9224e0108328907b420c297c6e30ffd03f614d8e5481af058ca7340bf8a5e059c916846101fa580401a80bf038620f400c83df01ad18fe9dc807e87cb34e469d889328990ebeab08d3a872f058c98982bf24fa04a4a00812d07ca18fc1cb4273871605e41d7876927220024003827291330ac45c248939ad234ec09e8d388de7058c9e486f309f11d460a38750912305ac03c477ba2360b5485640a1810e00a4199813d24c21e143bb80a1093e026a22acf2f1ea23c9409b8179272211543b4453f8a7e1decb57488d9f920f0cb5790b4911305e49ca93b2910f008c0108f3e8237102c08d4885a0ee0c1c8594883ad1a1cb243fd38b2ad24a5a278c4f1280121f639e883e90f3051c9cb447988f204a243bc2d525b9209e48a96608b07160c075882690eb48849274873866617562ea87a890370ccc40d4871857e4f1c03b803102dd21b6784937d1dcd1bee14a93cc8c470acc1404431859a0b5437d440d8c4e093c47b82ad2dbd0fa617383e9025d0b6635184310c460b642a285eb06920d54206874683f7053c28b81fa8ceb183c33a43db87b60f7cac641fb830207ec1b4449b8936028219ac277066921ae0438869a85a4eb493045058a9e1412433c02f2b7e0182091c1870245213677a82d11e41212e1998151013511b6169803d08d9212616782d31cd50bce179936c908f0b4c16790c8908b2b7c9ba920b24024e7a400c0dd1001210e16782d321b10fce97385652a2108c61f9823105f520e62118c1c8767021c1d9459982ee4bb20abc1570b3120be0ab882e8f3f1e7c9d34837810e04f4aa843e187c2345a41ac7dd0ee251822e5d331088e172a419c2a10e9d20c680d8dbd01ca3d72416c4272855209607288248c3b14b430e482581d63d9a1e3d0751dfe0f1c894481b9036178a377c1511ec91376ab0803502c24f3c37740d989ba036426d473f826651121f0c74707c21cfa06cc44701b1186630c882490570a6c0ff482781d23ce23c7c34905cd079e11a854f03cd03369e780cc8a6b039429a41b3836600944c8878e87a726443ea417182e20f4a35ac2390d6a53b2331c2cf0cc520962a791ba9047503497f47678ece4b62090d47b071604843ee46bd828e25d2083c34b020e1af2410c7690eae1e5413c444b8032112a40ed1430a9e41ea40dd3f10359205e84483331ef11d060f4968e89831bd461795d5248e1d0426048158dc6575a408c18127f64e4c3a8480f92d6547c473480b82ee558438248098e120c02402c29b046653aa400c2e311cd1ffe169803929a51a0616a86810c9d1ff635d92408fef30bcaea8bcc8fcf00e4343423f839a0a4411f47e585aa4d5c41086028f174cb4a8f828086c7061c571950b01050bcea858ae285e31e2c178836305e5) (q (ReplayFast.packedGroup 6 0x13c10cce7f038b35142128e7c83770b4c16a8e5a834f34fc2128e50809f39fc2108533088618cc5e281a71c9e094c017956f253a301c07c80d52c8e013a0d3c4211d0614cc2218633178a10840d3816701f2019c12d83bc834f5a040ae8e19014238aa027c4210375012e006804f034e05a4299816500e6536c5c28011009618949fc936505721e0427b96290cf617ac93584690cae0c0c0e2821903910c0e25f857f23e61742025cb85050e05a4a6d8165075e012c6ad8efb1dce08cc1e38ec71e3a3c441818f18878f08cc75d8f05078e3c04181c30328f5012e5c2828702d201cc00e94db02ca14cc25282d3095e00e497984170ed6490c02580e1038607240bb83f12a0a183c84885ab1e9112be25282d302d20ebc5c280730022536c0b285331b3a12bc06b812d117e522c968858d0d7619ec1a086d70c5e12ec6ba8df11bc2375c238833316b112ee169860f16e61e4c6e144af9b8637146e48d7b285a061c41a44a582d20ebc5c294db058a05940b494db20d22e1403980110a66126406b812d117e522c1c992d1265a163433d83410dae18bc87890f51eb643bc1998471172a2d642fd8b96893343c41efd0f51eb63ee4a33886b21dd0ebe0b2853302d21a9c1d7968086030fdc30a8300875f05a4205967f038a0866b0e92712435069e701800d0432013c1d781a71cfe3a0c737831b1cf9069e73f81672c42550c2278e7d0c6658a42998e8308e250b44a087d90fba1fa43b8848b107e0a640d343af9a92351c6a6942d0fb21f743f4877107be350c169946102ee061c1d743df9a92351c0b38d4d08e214cc3199621089e550cb1483df0917102cb3f86cd038a0384a0384af0d2a1d121efc5331aa20cfe14c8c1e8637584c8f44219809e08647018d451cfe0c6c70d8e170e1a4974979431b9cfa5bfc74143038fba1d6c0fa42e58c2a4b7214cc5332c520b942a581c4843314cc027863305324d247018e7f1a8a0864181409d810e04f419f809c8533013c14c8e071bfa34dc3928e048533351401c85330c66110c14c8e4f07720c6c74f8e1d1d1a3a64371833307be38bc0ae95672aea13ec378926b174a2e7438b8ba687bf18cc08b8087027a23bca83964f05665aca18dc63305320c6c72743b98bb21b4c2e284ba867f4de4930431b8a66386473e8e83043238ac199847102ba062cab3936509f611f43788e8b0dc62e5a14cc533053239fc181ce191cfa3a0c71580e908e250b40ae956727fe1f64b40844f0fd2102c257869526610a6673f8219822e386473e8e8309de21aa064c2d505320e2cb21807e809f10bc299804f02ce00b407c922b2c5255bc5e1952b0179013e96b8e7f085e14cc22186250c662f1496b804f04a600bcab7929d180e0324b2381bbad0206ec24580519d160fdc737404f8a66110c1658e8b1d06134428c8b2a801b0144814805122760144006804f1b8e10a48964213884e371a027c00d00a23a040b296f7009e084c78d8f891fce20dc8c14213a242108c896404f80a2246a006c051001a3a0489d8165009e084c6ea8f771e1e224c88042138426543c7608f13094a3582109cf5f220a12946df404f82ca10ccb0d804e8403184496f400d80a244ec1008051001a448402882132a1e3c0a109c05121e500360b291fd292e50d40068f771e1e421c861893f22c100360b2800c84033a04028c0511c82084c100902d1b1e10a48134201a5aa529c90781311f2a080481c8ee11e6e1ba48284201a41e529c7ca820104320c0c76d84231db90c0e169830308463ccca25903e86073cc4a2590368433406c211901884270c0c720821920723b848208d9306363cdc9fe8047203e4bcc20b876920fa47b415a821320210c6eb7f90508433390418d804704310c6e1818e41067e0c6c8fe8fff204a5aac6c7433f9db63b7475a84a51aa90c6e18d8d911e62224c80c431baa1e406c6c684a51e590c0e8168e410402086680b90252a1e3b62100d20f23fa525ca1a80b780b212d2028c53300a2059496b816929b6086413082010842110c27b84f9124602dc19f867b0c6e11a439786570aee1b7a100c16929b64b5c100907d06063c1c20b8dca8607086487b420184320c0c309816929b64b5c1308b85050e4a1c009816506360eac11c8f011d761ad407482cd01ba0dd4100431b9ade356c6ce82d3046a1e9444682b91b590c0e10c9287003a05a4a6d92d702ca14cc4918433022a1264221421982ca4fe448c405186363a141dc805111a610840b38533245603e410c929300ce070c020803f18fa4dc41ef95be80a31d9c70182d30c2619640b385331a8a4bcc11c876f0ed61ee4921830300a20fc431e4767877239ba32cc1670a6648ac07c821907e2070c0bb83df126a380c30980f9005a0b4ca8793db2a0a31fc3b782870f720c0c116823510824bd432c8e50877314cc17583b91d0a24c446943b99cfe3a143b381670a6603ec49c86352e6e10cc1dc8933125e1a5c2b88e948ecf0bac49a45ab80721d9c97944c18a321b8c260431b9d0a0c6c4878e030b5639c4a878e8c8b5739f4b8b8e6e86370c6c74285ab11a7245c6a384291d19129601d84a48b5714cc219961b088624ac1dc892f0ae23a3474885191d290ee6a5e826714120ee218dce031d0a16ac126853306361084b0d91cb2a1a234c020857d123a3a342b88bfd12c1) (ReplayFast.packedGroup 6 0x184cb8b890c846302c4a5794a7241e0a1c118838922f2442433a9158871341dc87882d303fe184c8ad83f5288d08c611890f7229619d4892423185fe0e2416981ff0c2608d4b8b823087130bfc1c487d50c7a43ba1c4d0f90f2a1d5c2a7857f1eb50bfe83482f9ae2e41d2139c429276d08c64588fd6833f06041b493932aa502c6058943508661292058c19f1e023c1c0588ee7022a0dc40cd8047021a356c07582371302529445b898881634b549078f0106e2045445b8231016223d2118cebb01ce21820cfc231008e045413c827320ee0bfc8bc82f9033e0aa446442ff8336011c08691330a9e3714412886084e709e40cd8047021a09cc17f4279808e058c9e480d700ee0044158812d28020f22139c115008e118c139914b0336124c14382790072115485c86871f9909ce1398dcd01d6008c20742738c16153c1c482731ade039c45587cb134618d46dc4463822a0ac48f0801d08c6452c249cdcb01d6120e154885688c70e246e680eb081f10a4a6092748713153c15488ca85ff011c17f838902c64f2406b86f3002213c409683c9890651d21c4d07d1b3a10a47d093b71e7d0bfe83e82b123c201dc00e81631b3a03ac214927502f23e8217ccddf1f02433429f8fdc84f3360c07f8db284e703ac11b8863062a2152118d497046242cc8989133223e0a5483b4231805601d4143920f2792525c118827320fa42e489293c1229509ce139827901fe3f3a13cc83920ea24fc7b24273a17620e4858423185aa11ec82e8f511f5a42c431e80e7010e1a3c3ea40b3906a18f2044ce81001a02cc044421984c6251a059ce031cfe02cc73e821927be3a0a076c77d24464a5a059ce03033602cc076842f0462157c312825311ee09cc737953705c618940cd8e830302170c23993770bd909ce31284130e6617b2118c5d104610946b688368846302cc73740ed9c0603b473f422f85a647a49dc87f081db0f24059c02f049a06bc076862d057a0c8c18e880326b64834aea82cd045e16a421082310166381470595811c2108c67468e992b023a7a117c2bd049a18b418e832307ba0bac0f68c8d061a0054b2782e8816702cc1178e91128a3a52117c03d299e1f743b8808303023abc308869708c503b670181af01da39fa0d7c24d005e10bc31991d12ade01041c240ed835603b40178635108a06bc7498e911d2a146c34b94be835f18d40178845035e17549ef8ea8835f0bac0f6824d005e066c157887f252e192c32886eb2c4e4b9427583e3082209442cf8421081e3a520d5ce7d08463a12076c1a701da3a120d3c2eb03da093401782af03a221fc94b8323063a192c1b980cf07ba4bd2076c5d51cf90226006808901d903fe09b827281db380c73f80ed0432351407580232e023a0a076c1a70bf63942044c00d01fe380c17f86b51cde0b4c21780450356320c6408e531d1a3a648e381810ed21dbc3b687570f061e543dc879107ea0a6ca7e823105f618541178e9f0a621b4c2ec854d09ea13e4227813104f206a470e81611c5e5654044838901d906ae28686151d16189429886d30bb213d427c954302623a0c0c083690a361db43c881af03560fc417c874724462b6c2498ac88a1b393c16986250a1a199c7488e9507f62052286c6250a621b4c19c82870a1a3a440c096f88a1b471ca23876d07e21fcc3a186e11d06060428d850c8d6b39bc2e8ce870cea39f217fce0307923a6c7388e530c2608d4746803d105507fe11a8613053e0bfc00081fe87930f2473e42ff846a0b4c309829f05fd0f2673797171d0903fe701800d079200b42e8842f0c6609648e88067008203fcaab45d19cfa174473f46958c5a00b4159964f0cca562436a85972b060b7413d92c10122237232cc2912a79174674285d11d0517ee9ef8e56879300340cd83c9085e18cc12c8067290e0e162a283852aad0f2673e8e7f0bf60f2431682b32c9e199436a8597059a471c3b587d71d0a18f621194ce8bf739fc74281151c9e3a1c211854f0c1624b421e8956852b182c14a863a8bab108c72e823b1d0d0f2600683c91cf917460c09372879300f47278e5d1d060a441e445c583024f121b0c03925e603ac011823326950b6e0e882af2b624b9416e82db06c116360a383330baa193a2bfc2a911a115d621492f301d65c62029c0530ed513ee3a5884e89cf108c181d4cf24ba4f52006c04b20520034025830309f63c0c2738033252249e444e90f289cf44b483c84e721e6152e8908dc7084a105a273c16525aa5bdc09884e72dee2f1489c9121007a43cc7e4854b2281139e8828f7d22ae45ac2738fd88a970b4c28c836289f700340258303225a13446e381651ed24484b7f913889a318cc96a842f04b21be422144cb885e588a181ce81009700340258302897f40cc30a82d31b1e40cc97984cb0aea540a25dcfff1b1e0f6481743039c820c0c76c84bf204e12bc25d44bfa41e4b54a5381311f2a409480b8f2f09ce40aa1d7c3af204912ee90783c7a02e3cbc2d58d8e860739041e3804f060512be81284251b1d129615f892100ed013e3198443008e00ac12c91d1009e019a1e3c42f06050ebe797886b20550c0e8129027008e3cbc81596ff1b1d096e221804f808200fcb258544809700340258421009e05a42998165088618bc3129680809f012c210800d0a66380c255800d0096)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc49e581c28c97192c01c92d90eaa1d7c2bf90752dfe41ea325c4811b92370c6ce832f08e205441998d7b02ba062caba93ff08fa19ec34944c58a66110a0f4c1e9098917ee04d848109be012c2fd8f2f085e14cc221862509c517ee24084df0096026c2fd864b1ffe405c812859fa3d2167c3b443358902137c02582a105a6189422185110a6240ac812903305e611c430a8f95119e250c47383351001192e217853308861894333864a8cfb43d4b2a90ee8ccf0a9c16586491179192e21785330886189417f45fb813612042e8c2590ba1175615983c28ba310bc319806708860e1429994868b875c8419445ad8566593ca5e9361162916a68fa87550b3f1d7c2bfc02728b515d621c8df4898b009c42541898a6618b40c442ff887241fa04dc48109be012c04d821505fe1156816901708935c5c81242ff85fe43dc14e8027224a0ebe8f48f6d07131f343b442ff804e0a9c17f82d30c265c5c11a86ef23fd0bfe2d190ef09023d6c0a8833304be43d40ae818b08e21dca10ac2ff20f904ee24084df07a6012a04dc09b0712120426f804b042a0ebc81682a702760544797413b804e40ac09d9024875f12040ae85330c5a58a49ff95670daa115423442158902137c02583d3090202860ae85332c524ffc33d846908920854996840b0c6a59fcb0c874481370e2424084df0096026c7ca81411e5e40ac05083ae87a710e4817409b8a66131431684430842026c8928f6d1f9a0cbc8a1409b854e026c2778f251eca1d3c7b5409b82a2009c153809b1f963f1409dc3d325fd026e19982a7004e15d48919299027642c43c2964f05661ddc04d457586660a9c013803d0c7a0cbc34387d5216e1d5cb2782b30137026c9b08b12898b50f4262853f88723dba262c15108723f3c8938087084621a48a243898902137c0258fff098a0e22286d05d122241d2262c48102ba14ccb1493ff2ace10e433d907f08d218b422ac657089215a4b2b43898a6610e483f862d088610847d08f3f20ea0cbc83d423d801a02240cd836508aa08f419e827920ee058c20784c505a60e24278c23325e61dbc3dc84eb87ea0a6c17d4389898a066c1c48d72898b066c08688310d7a3d7211ec455047a41dc24982d327fa0a1c262823325e61dbc3dc83f505f5124e02390f0847b066c086823d0322214c7b380e5028e35f46e986e91bb91156029819b005610bc96a94af294e013c9078131050e08f40c8845505a6222c17191d504e511569078f5d220e43fc3748fba8713051c19983f5140a124c4f84365801a02240cd836108aa0cf413c819b021a0e241b280eb092e13ac7ad436584f2066c0868389033604340b1840f06ca35ba275c163081e0d921c4c38920d23cfc24cc5ab084a41d21c4c38902c6366c6b582d31b36066c1fa814712ee25cc249d57307ba1e8222ac36108aa124c24c802301d6125c27580471f7113ae0758179026e49d49d784d7884a448a24cc36108aa124c24c84c585a64ff41438d7b02f20fd49cd95050d42183c6e64499808e36ea249c0471b3a03ac24990688793066c7dc84d7079111560cd810d08a9125e011803904664d321e4c0eb276e0f24a14449384623e8222ac19b03221154231c0eb0e0a214a22acd6f01ce214c0c081791b01103e1a0867d0d0656ca1e4c49711110e2607580e71ad50d9607386bc86c3014c0cd842f25aa52bca53804f241e0a1c1b086250572110c171853124be1a2412f82d311b50d8612f827385a6066c382898d0c1e5be212fcfb9093241a47ad80a121e907ce0cd81791116097c46d405380a607cc78081f31e0e07cc8fe921525223bec7848ef11dfe108c14741f386ca47f40f982731bbe442497983f50ed21dbc3c187b906c23f740b1807926fa4334ae2917886c3537c3528f8111224332139cdcb21ee4bcc07583f50ede1ee41188fcd02c601e49be90b92b8a452a118c3f502f204dc11841f3a3fa0d940f98dc521e24bcc11c82d30c260fd426241f3a3fa07cc0b1807926fa03741b086130aea37344628dac83e747f40f9937d026205ac13985751af635bc0bc83f501ce08c20f9d1fd03e64ff414382b501ba03fc30985751af6546c6d640ff9f7203fc85241f3a3fa07cc139c2731eb507ce16986130aea35ec0f98dcc84e736ec1398fb886cb47f4a53921525220d9487b914b0c1e19d4461436586ca0b4c30989050c260b4cb8b890886cb43c406e8361a1f220e48774231978e4f6a0f9c2a302f25be2058c03906ca4e12029c0b100a63c1c78081f304c23b9c77d8235241e066c086885501d6039c6a941f39e0e00aca57920f050e3c047738efb1dfe108c1bf81f306e2475477841f38ae208d430985ad101a1e5445b81ac80a702c40f9805320fa08c46ef9109007208cc1ec802325e645e43b4876b23da490ca7c8049219a039415c93fd1f0108c687b83611b95014e029823120ee43c411a87a51b8a42cc01c802325e60ae43b593fd248620940244231a0ee43c40ff913280a708c41c4971700a6370a1c4cdbb2d5643ba118d0691b3a014e075972125e610a402941f3816200ac11894af294e475414381f320fa43dc1c4876923d24f6c0bc8fd4871347b4a7c90b883e70e241e490f105a6184c11a81f3115d0f261e482d30c265c5c11a87a527d605e47d743c9a1de18f43ea91ed0c9e42921c4d07720d2) (ReplayFast.packedGroup 6 0x122a2e1c4350141122e8e891d30c664a7402096470a89028605085c1227a040c87c85332c2a122a050c4810336003402a85c1228a44f40818d0b224e06bc2998443011610840508f6f065e3f3a2e0c19b090210e400645b99eca20e47b645adae42228a110c22105d116660358575886a00322a5d0f9214a43bc11d90f68a1f108c41145078dea16e2068c15f01a1026eb62809a897b0504ae643c587ee0f12060cadf018107560ea936e802f130c2e0400f801e005a1e2c155078903360ac80cc89330c0c85a448ba2965c5c893445d9d0a39f472e861306b1115611c8429065111366ea8de91bce08ec6d7441b807a00e46b843eda48e13d21c2c53d081618d4077962a86b3108c32e43358a7a18d41844171830e05c20ffd64f05661052025c0550096116c059ce4100ab012c05981ff066a015421b82d3087244f4312835922722f148a086150dc6203a02ac1ff1c9e01546a281c5082d01562408089178a01547418e8b0dc6185424080891cfa11c428387f50fda54020ffc4bd03fe10dc89d9717224107fe24080891c9e3a0c28984351d0e3a1430982d31cfa07fc2b8853d06f718a4613920316e90d7e92991de86b3152c83c41ff83563a1473e8e8b046a18f42b881fe866b02cc02584bc85f318a4b0b4197886a39e2059c04b032e10dc059417d8a7a4bba034c633099610bca908bc504b201a4606846708860acc37c9641038206e458780d525d604a42f5844d2a3e05f41f640b38166120489c912108e20be46e396ff28f610947b487dd0e621dc47e4831b8b3220fa17cd0790c66132c217825900d23da40ab864908861be406a8333140d02ce17c843701650bfe1319558842b10ccb0d411b9b9a1acc3058c2281670bdc83c8481227644e410a853d2c3610cc07c912125de18f423881770fb202cc3f982cd0a1e046a17cc43705f20bda10ac62d090244ec89c91410c221a5c37187e5042a42d217cd0791ed244ec890863d0ae20a9c19987d50b5a47b49ab90b485ef10e489e40ef81de1d120f8d25d03e10856b2782b32402098c62441f1803e4f848ee41eba12e183484d4197832e393c09d82f703d608540f88e82842b18b4b0d821505663a0c6a28e7d1cba23e4a3d42158d622ba20f5c2f7038a18b4240808908663a14b0d8e8303d60854308869706d6300a17bc4810112132c07c81ab1d0a3a0c28982f71d161b8c73e863d08e253c217bc5130a7a4bbc0bb93191cf908562898e9508362fa40bb92ed1c7507fe34b96a083d7351c6a6851317d24c642cc8d3a832f012c240808903d65c4c2338e83032e07c67458d4503e239f20f5c13b0c5a012c24080891c9e5c4c23381eb03fe3a14217952104b201a422182b3161e07042a685eb25d622cca8f88c083ff2f1474241eb8b0206ac7418513032e3a2c3088c0b08762f820cbc5130a7a24ea09dc481011203ee21a8e8681370acc13f936f2645012e04d813b01f607ac0cb848109be012c7ff901707a60cd420b4197813604ec0f580fb0902137c0258fff1b1e405c016829d032e1da440593da832f3ffc013875f00de04c4432808d2ac24f3c23981972b724d8a0f5c0fb0902137c02581eb1ffe0c1c8058439205e0f9c815903303e240920f5c481031e03ec6c7418f8c6600b48e88259085e01041c2806681f7120426f804b02ce03ec0c781eb03fe085414e8233082e53ac212861526ca44aa10ad0ef26ca43f40f890f483ff41a483a8425063641ea0f5c48109be012c07d818f05fe120426f804b0b46105c1ec8425224d063e03181eb1b3a059c0318dbb1b864d946e88615053a0b4c0c741eb8dda018e2998167090200b407c842f24562f14031967503d60bdc24740fb8a66059c24084df00960bac31984cb06ee1314b1080fb0842113c22e95432c5207fc10a936526ee1b3c92386ff1a26420c895914924a60c1c398965b2c9e3eda10ac01f08724514893847106f6250407085192cfe454a0ffcdc91b8600f423893530fb21fa42458dd1248e307a09dc09b03fe1154816848109be012c09d801f08523ffc11b880b261504ee816848109be012c09d8fff1b1e409431e87d523da4d5c34a900a83ff026c24084df00960d640ff801f042a0be4a2c85c285f343dc00f823708524c2c0bb956117c5085600f907d0852170c83441ff83fe085417c8dbb0932372a17cc53302ce120401680f9245659d40e1936507e205dc23b95d505f20b4c14e95050c2618548a742f98cfa43f210ad07d1b3a14cc0b3802d01f248acb3a82f926ca14cc240906b21fa11dcaea965520e107fe10a835f1b7615d40ff8dcc89335c5c6e1435f8a66059c07c922b03860fc40bb85a305a60a74a82860f0c26452a1acc48109be012c1ac849909c624e21acc53302ce03ec0c4802d01f2022c0e1873506be0d640cc44998a66059c07d802d01f2022c39a835f1215100e0bb95610e79030691a95490181026e2fd809b080635bc79f8f5b082e10947b244038136100c0748499092e43d42cfd6ff21dd126624c90688807120426f804b013617ec201433588420cd2201cd9d1b76167c6e141e98c2a100a04dc5fb0136120426f804b0c963cbc24084df0096363c7ff8307201603a4153857f0eca1d843cd877703d21534b2783d28c9759943198533098a10843258d6f1ed63d94398837b28f63c9407087dd02ba)) (q (ReplayFast.packedGroup 6 0x5c609c888882470ba41ae86552941022e1ee8541122a022a07dc24d005e0802062c7710101028624080a123fa02240628d450ca603ea062c481014247f4044801502e902de12682da814302dc00a80a109be011c02581230c6635147278c7b18fa00b4217825923a2110c0338037008215140628e5d039a03ecb3382870b8a3a0a062d3a1181a00b416e876306420aac1ed80c4824702dc023804b0246028205bc481016e05c48fe8d45002a00bc12681ab040310bc31991d104b655ba0d5c01523fa05d60918e4082e347f404440b7802a120405084df016e04342338d8f1ade1144a3740b7802a05c4a1a949725aa04c402780b702ea06ac7b78f5105aa16e20d5c1ab086a449a0d5c4352176452c24d835882eb41fc286907c82e3137c2408467002a012cb8980af1cfa048c217825900ce3a0c06a847102ea28a2091ce7d0356158c74140a1802a120404483651b8e50d4a4b9121216a41e489e82952276013e217804e802b005421b80a081e7450c10091488167372c6e889451b91028605080f3024602cc90a81711cde4bcc3b587d728f639f2056c61510ed023e01a8481056e4ae497381d10f3e0f8c123855f01da0b9c102835b069208941ea83d724f6023c05685b3087e0eda0b8c0a10166485474140b381e6005426f80a103361204059816509160b8c233817102b60c6c16988df09d221ba18dc4df0902119c25182e301ba0f3c7ad4171863603cc050819b0166122c1718165077a005418d8513033602cc0b284df0902119c07980a109160b8c09184a302e20b545b6853d21fa1b8c3628b71248e2dba18dc19b0166059400a84df0902119c07980a109160b8c87a82d329963daa0b8cf4f02e23eaa12fc2d30b59048e0508123242a351409180a1242a097c079848106360cdc22e8e6e84bf048c7418d45002a144c26f848108ce5c4c05080f3063606ac49482e303762d9421d8b6c824703cc00a80a1033602cc0b283ff09160b8c12f812302b636b416a84df0902119c6b78451079f05544fb412387fe097c07980a1033602cc24582e302ca0f3c6d681231b390f3e6cd8d6d1b564a646bc425f81e602840cd80b309160b8c0b296f704be0ef600a83bd079e048ea7c87ad0ede1eac3c382d3002a137c240846709ae3c941c5812289af53e43d587c90a26114494c83c516da14f47e943cfa0ea3e841e78f3e84bf120412f448b8572475c34e807704fe0a0c312815b2e1e4b04202d5890d3d0ffe050819b01660ffc079819b0166059400a84df0902119c1718f6b01ba532a1ffc2b9295e3722079c0a1090203cc022862d07fe47f415e9321042a1c2c1318e831d0a251474543ff814218b4079801509be066c24080b302ca4dec15f81850d3a056cacd967b09be1204233803906020ef41ff8f650b7a3c921ffc45102e23e84199829116210ef68588f51079e3eb2180cf6b20f642dc3438fca84330af4316824d293e18ac18e840507fe022c02a82e90082556a0c2d4350c5a08ac2199589124903ce0508481030a47f46a280f31d050616050862d033602cc0b2943526f61a746b78d9d02b636b494c8d7a80ab18b495c964f0ffa1f7a00ac19b090200340358055014200540c2821905fe241c1808dc723d61dac3eb947b22410c060cd806b00aa0284483816726ca0ef41ef91eb0ede1dac3dc87d728f644ac150830087bf370c6e882a107ee1854a2343bd9b7643bc8f5925d28f50bfe15e818d264218b410a913b05fe450210cc185002a066c240800d00d6015405091391b92059c9b29149031a43d448392f30c2a1dbc3dc8722831b4c840c44185802a066c240800d00d60154050818d030a066c03580550142241c10c838923d61da43b5875f0fae51ec37783af85425bb21c4cd6f1b860094110d1e905420e2210ccdbb0b3e3d6a0c2c481057a18b49a48185042a44ec10c9140831b00540cd8481001a01ac02a80a1227237247b5818521ea135c2d54185a692062200ac19b090200340358055014200540798221066e03e40c283af031a02340ac94012c510ebe1d7889c866f0adc95c92e703a24e0c1f186c71081061607c818519da43cc19b83af8a66059c0e1936524e20ef2110c4810142066c006806b00aa088418dcbc5085e18942af8253253a23dc8ec85ec84431204050819b001a01ac02a801501e600bc3c782e304420b4c150831b07be5c5c1d780251ed90f7e89086ef02ba21ba1d7d717075d0c6e169806b09de26747e297171f99088624090f721e643bc7ad853308e2108c0a883df125205749ff82e301ba550c4fc40f3805e0af431696c9049a122c3158803293e0c74131840507fe022caad885119e6341cac08d128117093415e802f0a8208849ae401583361204006806b00aa028467f913919fa14cc891801521ea5c5c2589142802b14cc15e862d049a022c191831d07fe03cc00a85410cd502860cd848101420c6c0358165001a16646e691451ede5b9c07481711f9e49e40ad803300ee41fc24b90f9056242ec327815510e51666240819b0b320c6a2e0c2a307550c6e2e08e8701424514a7a81031b9a13142109127285a5bfc39887dd1ede3f3c3b8831a8b8712042ba45c1886a1702050c5c301425bdc240819b00d600340b291451ede3f3c1e791268b8712040cd8599014302842e194b2891709340178bc5085e) (q (ReplayFast.packedGroup 6 0x53c9d790f48167109402f8e7c8157120426f8364812310d4817405f808a003c00a806b003e017c055804b03b6024480b8cbb197e0f4c1e382d30542115419482d7069e5bb4816822d01c204c4312855f048617bc43281ef09b9024604880ab801e007c07580ab2e020d3c16990f4815703ac02f800f084a028421c92f30eda449c24b879120ea51642af91230a3606042ec86892b490286007842521dd027e150946480bf005402f845a8123011400a84ae80bf003c075805f086e0d3c16990f280bf1094389400f81f60244055800f022202ac2c080a1001e017c0488481013e18b495c964f07ce1efc90080b2813f003c04886ed013d04466d683031b8503ee055800f0122108c6e140ab801e02446e5800f00be024404f93210dd9028604f80910706003e02f809f001e005401c801f01d6028499482d508721da43b5834f23da490c2108425086e0124116912128b201ac240863301f603b405582bd2b3903ee2a4811081db137413a93a48143027c007812700be027c00780eb014210a41a782cd25c90286050809f01da003a050c00f00be027c06780a1087202ae07d8fce8143017c05580cf013e0744007806b002a028426e8111a28a04449d740cf8abe189c38140ab819e027a02fc09f001e02ac02f968d024e4ca41a98768824f052c9d790b681f704d407d40ab8156003c02f80eb013e007c076842927125c043a987d301e7550489140ed82964ebc8a140ab813e017c079800f014218cc09382b3067203b404f805f003e003c83d914922460a9c2928425015605d45984127829603ee9d7914481e7027c02f80cf801e033c076c14b275d033e1dd809e815f4624aa091608123011402f809f001e005401780a101e6137c0a68521012203c4093914b085e4744ab7803701c24e648a2409185d607b407d802f049a0abc94b8c5f03a2120440180ed015e452c31692b9039e0c8ca08841106e6033c04887370136217c23e864d091103ce0508015090203cc0788127229606bc89e40f185d607b412682bd0c5a03c418e808b0645049e89384e7217503ce17581ed01e603ee32981ab01f503ce017824d055e4a5c40180af2276452c31692b907ce104419140af89020abc62f802f01da0934057862d0232049a057c103034d017e057805f02e2027c0079079216a081489c405f815e017c04f80a10706027c21b913b0c6609642178067088644f41599666815f027c007848101e608340c780ae841b03cc02f907d013e003c85c8205228507169ea91b726ad03ce0e280f3013e083431983e70566098c240818f1ba23724127c6e3054e2352106c09f0902063c37640f3841a017c15983e70c5a098c240836b0cca027c00780f30296453cb348506841f521c033420d813e017ca1e41c580be120483e8d9d031f063c2e840af9b3a36b4013939d26ae0a4c0bb81790f5a35ec3b2956100de05146b7405f815e027c02f81c508461c4a0e2c20d013e18b42c082b32c9e199433c8597059a0714389420d82e212648904171886e027a02fc581015e017c31681712c9e07fc1f386650cf2083c210842322460834895420f815e017c240858102e218b41f3836b03fe1604007858b01e610ec39582098a0e44aa0b8c09f001e05c4211820882e3027c00781710413448c858820583024e720b8c00f0e560c0c85b405f815e003c00a820900be08142c0869502e1017e10480af0c5a16040078481040a593c0ff83e70cca0dac0b886790ad204642c5865708d211dc21d8ae500be2b52104c42320e9081682e830320e905c66cf872b1b4902be00780a1224e1cac8a2400f813e01ac00a804b015e00d40078171205a093c050902f057a157cb2782092016072c14b932905aa47ba0b8c09f001e01ac02580af002a05c4102900b26520b543b491ed052e09c421b86612051081697382cd23d61dac3eb95412049003e057809f00d6012c00a8171057a003a0d5c24d28c602dc21786332c81003e316800e82470c7419183dd104d03c601a824d063a0c8c48a83dd0245003e17583771982363c12680b7063a0c8c45a83dd001e0ba443380f1294102be00a80af03563cba057c09f00d6012c00a80af02e218b4102809f00d6012c15e80150902363c1758377005e093418e8323122a22d41ee8cc1021e4bd2102c015204a027c035804b02e24b9c16681c5818e18f20d5d0252dfe40aa0b8c09f027700541e940af9b1e03ec81640a18872027e04f91fd0276027c15f80a1035603ac02280150902011c3168077021a221c4318131275e448c055c425074e083a04fc0a1035603ac09d8039002a120404484df0a4205c471580af1c9e0af4218807f0ed21d5c8f68205049e157cb6f964f255e0cc432d8e5d013e053c05582750389081609d80a1015e393c01c843100fe1dac3eb8e850403550473e41c581d65b1c0ee40af814206ac01181c4813f5c4c70c80af013d071607580451d060714b8041ab8276028400a8481001a06ac8fe804709be12042338045021a0afc7ff8f2f01d211444c282010522402a100cf2f1ffe18b4b2786650cf20d0413e41ab802a390209dc0a1008a0054240813b23fa011c08681ab0b06080426f96e708ce2172100c48106ca44f20d5c4350142170c07580150902011409d8047021a47f401c836520f21bec85a82b1090505d621e843b1299) (ReplayFast.packedGroup 6 0xfd43a4420d801e451c2c49128840b1204233885d03e7114489f41ef82f206047f941af890a2f720d5c47701aa59d202fc00f00be43ea0cfcdcf1ee24edc7e8410f9fa21a1c85e405f8096017c0078481021e011c08682790322118c6e7413ba28e373c4439700821f47f4a4b92d5241e529c098804f225222e41808fd1042e4532025c04b01c7003c74440df866629fa02fc05f00fb003c89f405f801e52aa025c439001e454200ac481113e039c6bb400f821e01f424080e3001a01ac025805f01be0054007819f1e5e009401782a10c4a157c129842f2a6e23dc80582ad041605440e591c8801f005403e80e309020034035804b021e003c04780df205204ec0cfc449205904ee80586250abe40ac30f8f95011a0584232410f80fa1204071813b001903fe8179025045e40b2071c10f09be12042338015001e038c171807d01be0b4ca658f2e81c7038c02f832d01fd057e1e98e40821f01f400a80df05a6038c08780ff00be4b54a57815f050e049e90a900b204a064c7ff81cd0e0a091202fc07d00be00546c7410f81c600c48ea80ff80fa005404840e380fa005421b8e4081bf01f40078015202d03461fa81f28167034403840ab82d601e417192d5067a07cc6c2407d890202cc03580df00fa137c90a836480fb017c03e80b301be02ac0718d6f295e3d9416082b91e7e0bbc7a840ab81be02cc035807d00be003c2408dbb1eb652bc07382c1057241a405590a50946163206fc0b300fa037c07f810f295e529c1438272821f017c06f8dcd0cea370a07fc0df01fe038e07382d3016601f402f800f002a043c96a813101c6067c89c410f9b8e043c6e440ff80fa138206fc0b300fa017c00784811b7643e47ad94af25aa43bc09880df294e0d847dc82b5010e0374a8390f481bf003c06f40b38902017c05980ff0112049c0d58145033e37240d791432e2e448a0d7c145035e42dc9369122835f54dc83d857f0eba46fc8f49122835701f47b58127090203fc0d78088824f003c87a848101fe0224007807d1eb605140739399007a43ba07fc07d001e005407f82d3024e039c071412780fa0caa059c07d090202cc09384df011214fc0a2819f032f10e48a241278902065c17b808881c7120426f845108ce237c071885c821f11440a480e72e06000407383cc81c7521c1738357068e043a040c3f5024d01f603e80e30102017c0d581ef295e4b5415c815f02d622720f7d20f1b8d06ae071807d0102017c007801505a606aca5792d50572057c17187050322222a0d5c1fb1b91049e20988da80fb1204093808901c60204007807d011e06ac0d7c51b03020da43b687910f4506ae85b8739224501f624081270112020400a807d005a06ac24081270112020400a818106d21da43b6875f0fe606bc0f7955d20e907be1b4876d0fe606049ce955d216106be0d7907920ea03ecb028fa0835f009c14e806f026a55747e280fb224106ae891913920f647a4013829d0ed21d7c8f6806f29f204d485b80fb1f9501f624081270112020402f8dc31b92146c0a5807c824f020421b97091cfa479c3b687f31d060604aae40e38102017c07181271b9a4b54098815f02d63f3c89e81790a422292093c0e301020b4c02f860f086a049c0d594af25aa0ad40af816b216a546c7e441ab8c1e0b4c6e3816b257601e43d993d91b59049e21a80e300d6020405586752241038e040805f001e005424081970112049c0d5913d0e3a4f6c3b787b90ed247b43c182d3228a06bc07190bb04de03b400595f91f9d06be16980a1097205d43de899c824f0224093802d035644f483f871d004e0a749ed939d0ed242ec3af80fb29e601ba0d5c4390111069e0139078832f10d4a5941278dda3512040c05f001e02040938dbb295e4b5416082b902be05ac83490a51f7243cc327838b0f561e1c46641278102017c00781271b7643cc0a6c16b25a9049e00784d4822310d46e04081801e005424080b301fe02248798111011e241c85290f50302052c14b8081133a1da47dc91ed01d90446007805f01fe12040448dbb21e600548348027005a43d40c0939d214a03ec7dc84b30f7a1f1a07fc00f05d902ce00784810166168c04440fbaac24e940468161071e16d2059c00f086e065a050c1d109b9017e022800f002a028402f84af078d017e05980150142003c80b92f30ed247b402f8e4101f64df40af889b011e402a07dc0150142003c80b80451ffe12bc20b40b3802a028402f848101220032050c0eb014202cc07d92f30b561db43c880ff02224df4160869b034e3da40b182311e4904460a680fa81ff028407d92f30ede1ee42d582d3016603ac00a80ff02225bbc7b7411185a606aa07fc12701f702cc02f800f002a120407d90f306ca03fc24080fb00be003c87983650166028401c8f5b07924b640b1875300f21b4207fc16b27fa01e4143833d01fd02ce02f800f090202240938e6e81431094059811101424df409893af2245069e038816b04623f22050c0a1029b4bcc3b6879101d6125c02f80ab0d3641e2088c0150902011407580b301424bcc3b787b9022205340d7810d05a6003c0b881a702c601e417189732dde52020d7c2d3002a06ae0b8833d034f08c40bad6ef1f9d05c6b77913c829b0284093d2f30eda1e4434d4111814203ac24b805f20fe02ac99e40fb801e)))) (q (q (ReplayFast.packedGroup 6 0x10dc3b5912122761f5ca6740db82fa01a406d862d228e46e47e883a10a7255d40ae93ff0da60a6426386ff22a9036e0be842b0a7210840348045004a44a48a690fb04724acc9858753237e1f4c8e3882d228e241c06d417d801e44d40348045086605f421080690c4a085410c800f21e2105c83b4219856e4c7a10ac625001e4c8415986652c9e44bc83b85c9063a18c459c824f226d05f62108069001e05f410a93211109085600790b321e2447c0a8926c82fb01a4007817d2262224c878417d80d200e40228215024b003c8599131225e44dc16a808b8c225382034c097001e0934092805b04b201a4210842f223e44c4a6787d50fba47b43b891e921e202e4859935720ee022c10c40b98c5a003c02d911f007a33dc67a81ff2b320acc33281d50cf2165c16682dd1672020c8de827102ee05f2034c259049a049402d800f05f202e4221853304b609b4034950d226209c4a5e8267159d01a60cd837700b601a48784271a25e44dc88f9581226109b60cd837700b61bac13192470c8219442f690f100d20e0212dc2f905a6096caea951f248e1efc46d88eb0746236212dc2f900b6003c89794a9226d02e6092824d05f2096402d8097001e18b4312950d21e244bc89b913105a61b8c05c825b126e25bc2ce895c84b75754a8f924711b623ac38788e88173016c17c86252a1a18b42f385e5017223ac47688e90e1e575446d40b980b60be4a86800f05c64814494825b0ad60a7445d951f0171096e472896112c6547c37b896484b3049402d8257801e44d2092c24d012e003c6e28dcf04b2095c29c8dcf18ae31641fe82b30c5a0754b278dcb03fe04ac6e486792b06165c6e18b3907c61aec98d958101ea37442058309024a071a12ccdcf001e371412680971b5a0b5412c83fd048a372c2108dc3299e00f42b887d5086e46ac3ca8dc70c22191c6e881051b3909666e78257871236ea126c00f087244cc21c805b1b990916316956a8197140c06587fb0a4d090e007916b27f640f2120c191048508760078f5d220e406c35f8dbc84271454875420d801e37746be877f1bb50816007951283fb003c7e341f7801e45b43bf8fde83e7003c73f41ef885a040401684610a5657d492c92350896030a0d8c73d20a106ae109913a834f01bc21b81a6820f11fc08394d8834b109c9854173885a04040b9418d830226b40d28a84831306440c4868902f204dc4d64189832236046bc8d890e7a14741fd8a8482b310dc7b44133a86a3a32091c11503ed043e89c93fb2051036e28080da81d340843e7911881c70a8c10e40cd81ca06049fd93932bf5030670e805b1c2902f604381330c41023e0c095b680c7003c02ac4392265012e21a8dcc806b3714007c08f086e003a00ac08d02b218b415e8035066a03340c580550482048a007c08f09be012c00a800f09023a240b292151ee2119c0f98063091607ba031c00f011e137c00a8e8902ca3dc40f9806301d2012c90a888726f6451c0ad809d1fa1023e031800f017a0304047908121f608cc89487290ea61f4ca3d9146811f030405e804b002a003c89f890721f614cc087808f217a038c7e8873b2251043e031801f001e3dc4150815100de1d748df91c72251038e0b3808d280255d2060c063017a01140258015001e120431680c1227e451c2998189098a192c89492a1077211c4aa1950922a9030600a804b00c601140078481031a44fa05ec063009600540078205227e3a2429993f902ca122c3798f711fa20efc8a34063801e373c031843701c5018e087802d002a03e4025800f090244fc894853302ce018c9159365038603048a681ab228e57548aa8177091e108c05e86fe81c70054087816501c5043e00781b103fa373c21b800f1ee20054025800f01c65bdc19688b9021e42020fec1b10096485421b80e28363003c89f800f1b9e0054299804b001e12c40fe81b1225107f60078f71041a07f400a820d0a66012c007848102ba13dc9b29543228e455489484710a32054451c420d802a4b5c07142058096485407141fd801e451c894832f1fa1022e15e862d031a527c126808b063907be17180dd11bd012e007804b002a05947b8915103de373c89496ff228d07be007801525ae10d489f41b1884645320b0cfe721aa09b48c1413b85d6098408a8dcb0d6635ec6b7823528a903ae0b286a681b7098445640bd817a4494ab2914e817b02f433b942c817b121c8954015801e005481840a18846095a00ac015001e07bc7e89129228e47e4a85960480fb10dc7e4405f8cf20d0a00ac0a10166003c240807d021a005402f82051ee1017e007807d0142017c00a80eb017a109489440bd801e058c9be813a80fb02f4106807c817b529c050c00f014244a48a383a91b9d0286050800f0b25028602f81b1011a0584ab0802d279e0fac239957701b602f49b183d7014207f438341b1801e038c0a58f71001e039c8a388b92731017e007805f295601f2075c00f1b9d017e025920f00be003c0f781910362120400a810d10a5017e0d8804b00be0bac0078481067a005408683f5048a051c7c780eb1aed09160b1848112ee104c95f853108f222fc4bd89792a4e12344be41b180be012ca5392d502d60fd4175800f090206440f7888f04860df428d885301ce3e3a075c0eb0a3606049fd93930361090e17588950a62) (ReplayFast.packedGroup 6 0x9c46c7827d07065bec6bd84092ba637441f38dac84fb37240d1876b0fae1dbc40f8105044236ec1558dcb04fa15c429b838d1ba10aae082842b0c4a110c295838284e337240d1876b0fae1dbc40f8125020a088429c82711b760b4c13e842b07be1b941c1427d85a600f46e585710c26107c1c686051ba213fc1bd4271848a0ff421094cf1b95068e092803d020a37249c78d8f017e0e0a092c0691add041601a806304420414127800f024a43c40d1932120ed068e007824f024a43c418390b3040a0a9c1598625225e0f9c89b82632af90496007801f00724bcc16987690ede1d7c3dc812520ee125c14e823300de538c17d8437026218540d1912d226e4d948134125a5e61da48f6800f0c4a0864859828d086e20ec8968387274a15447e341058442003c898810521e20a841d54105801e088413e9077007218b415e8105024a098c0ff8270820b003c110827d20ee0414a89427d801e44c4b55911e849f01a40078f668443003c89a8437227e373c110824f2df6007c8a38fd128d61da43af843902825b948a896ed21f60a1c153862d0be23054840424f9b9e10dc110913f228e42f4b7d8fd128d6061c3b48783097908860348f7084130a9ca32419d85aa42a20cbc51d033901a60348197049d01a60cb806904fa40b411082092a82109c3ee877123d60b3418196ab032e01a41e989011ffd09f60cb827d00d2116a149c6330cca402a13ec19700d2003c1e9827d204e1894b2f427d8856409a110c197044201a46c74273a4620b7c27a424f80d240c2110c19700d2003c1109026849b003c81342218412065c034824d206201a40128221202d09360cb8069049a18b4ac7845a849b01a41e94209832e01a481241cf885a58f20cbc24d001e073c0cb9135074208241278dce84130e8401e814501ca451c396939708720a1c28e915126b645520cbc1cf007a09340cb820904e610b4b1e8437228252b489c4273840a082601e800f0412093eac7862d09c5065e0e7803d049a065c1c18dc90e5a52b421c82871ba24d6c6e64197839e09340cb93bf068a093c04b83bb086e4fec3b484390ebe44f4206857f20f1093e012842126020eea0cbc1cf277e0094007819708424c048a1842b225d065e0e7803d049a003c0cb8209a25e1cb4a568439050e44dc9ad9132832f073c01e824d0412093c0358197099e1cb2127c1cf277e50f40cb824d0c6603940e7803d004a4fec39694ad0ed610e41439153248607543518049045a1512104d3bf01ca00f40a280970412593c1f3854d049e15248a18811229d093e0a28025049e01bc39687650ec241ec3cd87770e81093e12794ad054e41ea127c2a72105082601e8145012e082485c90b7081a220a104c025049e4f520e7c24d012e003c894911f086e448429582091b86039413990b105aa10e418381cf069e449c83a912508421522104c00f223e44a4216963d0412448a139c437224244a412680390872449c1f39123295a44aa126c2730e2609f41398293086e43cc6e3824d23d10a4e21b8145004a01ac8798439227a47a493682150ed242d489d875f2a6e12cc037427d886e44fc139c27304fa0aac0a2802522460a4c1b442ab828a00948f482938ed21d7cac8421585a6184c10a427d84e622e48a382a10e5909d60479393271d09ce13990fd21f643bc01e94ad21e909ce877803d0b4618a436985f1050e1cb487a426d8c524ce212dc60d25b909660708016849f0a5c9994215a38e15c49dd41cf81ca00e401291eb069e1dbc3b5881f248601242d385950c01036e16a91e526ad01a621b80db049e01a489f40db886e036a0bed09b210e42544ec907c82bb189498f40db81b605f403490f30a720914271844282a308b4b03406982a201a487a824f228d05460be80db02a101a60be80db00d20546262824509c501a60ae815100d243ec87b85a321de109c10a415d82fa5c8c0a8817d07fa168a0a8c15d049e05420aec15d01b605f403491b904b2176c0e742599f7213141228102839f01a48dc84a682bb093c12c415182fa14e4034957502ba4ffc0c5843922a21b4c36786eb02a2073c3ae91bf107e05dc2df845908fd096603491b91fa1093e034803923ce09363b4875f039d05f6102806300d205f40bb883f0ed21d7c26f8045001e05442bf96ed226a44bc83b82a105fe43c20f8c00f226505f60be800f1f8e14cc04b957527fe50bc33d966282fb01a400791b9225d036e0be80db001e10e48a5842b226505f606d842100d205f421c889322a106d630589d882fb05f406d95d082fb036c2d180db084201a4b5196ab060610e4081907f21760abc0f840db81b605f42158539084201a40da82150c5a09348a191b902a23f34aba815d27fe1b4c14c887b1102131c2dd914e849b01a401c824d049e5aac18181f105664172127c5a920e909360cd82eb06ee01a415e85ef03e233cc8918807237205747e241f183e2533a10ac069042a224c87794cf2d561f748348771120e47aa10ac0691a0a340487b841705ae073e0a883ae836b036c0be842b084201a40da8345112612da0dac0db02fa10ac29c8069012e18b41a28215036a19940e7812b050e055c0d3875d237e1f4c9949541216108562108025086e085208cc3b50632046210ac62d22420c0c8ee90b503fe04620dac42109a606d40e38177107e)) (q (ReplayFast.packedGroup 6 0x137c05b40cf800a3a0a036c62d0cca593c33c82b309be0014007809f01723a64067806d059a1ff4311406d801e001474f851509be02dc141801906c638bc0978e8d02ee01b4a3040cf800a003c01c803d0266352205cc62d0cca593c33c82b307fa560c05bc6bb0db1027e15981d50c5a1994b2786792d8a586cb15833508160e1429e862b05ba1a342bd85cd01ea560c18981c681374a647e7408f8ee24f9a046c427060501f616791c70ed61f5c01e828b07ea33a4a2385a70b1d01ee16a93bb27a901be01e863f0fe101a697d811d059a01ea02ad1a7010500fe0028e89084210ac7428e7d0476307420e8e5d059a0b4c72792e51cdd00de7e88fcd1f723f148fe841d1f4100560d59120800b005402a800500d2016c0e780370a56009c7b880691ed63cbc2838f72806f10dc89f806900aa001421b806f085a3ddc68a81730202231cb1d9087298600dc01f825501b610e4861809b22c101be21b8055000a01a40378f690ae216040e7963b04ce4504308843912be18b489e406f886e44ec002805500d210047b4406daa1655b202ac25700aa09a4002800f087244cc078911f038a41da02ac24f00da0014265800f216644c488f806f0842533c3ee877101720152037ccf705d607b407c802d25264b6ca61803f068e026c02a406d800a003c036818f2a2501b6127802d000a0bac0f6800f19ee42cc05b8439226618b4b2786650cf208142b480fb0a8e1752031c461280a07ba005c84d0ef5001600280691ed6002c01380050775009eb1d842d0a561184afa8443244a13d2005c005001e44ba002c00f000a43c421b800b000a01a40078f67225a409c89a81670a6603e416981c3039205dc1f880272266183c1529504804f003c0029135225a002c81380691ece059c29980f903920fc40e1817705a64d9415091370c2a5412005c00504ae001403183690ed247b43c1875f05a6066c0028069001e0a8421b802720ee3d9c896806d04de03b400595f91f8d01b6007800506d21da43af81810542009c169806d0c265be2013c14b004d01b683b91312a6e42ca013c0272a7d001602d800504e210dc21c90f900d2405c0c0807d21e604d43c68461280a1f1487e400580b601ac00282a100da40c4169843720524e347ca8865133901b60348f2e800b016c21c8069000a01b414e828d1ede3cfc4948f5080db005421c800500d2056400280691ede01a47b883690eda1e443b787b905a614ac0c083f50f8a0beca828f73045a182430986d31eda0b642f84005830200148a8814b086e44fc9c684611fa250143c6960d22a9001616983690ed21d7c8f6806d051a09bc002949080db10dc036843706d21da43af82d3005a0a8403790b5029626740d38fc9011a064a037c3690eda1e44169938d08c21ef4a02899d011e3f4a036d13d271a3f3c89381351065005621c810500da005403781a31f9d01b600a8224803f3d1c7c696ab1ef100560378125020a01a421b80151f963c947e480bf1f2a1ef440896791fa50056034810500de01b421b807d0c5a049400f8221002a3dac7b4852b1eca027c797824507fa4ffc7b684c70232477204fc06927f6052c3b488110ebe3dcc47e9464802b01a4082806f00da10dc03e812504425bec00a9029021e1da43b5875f0fae027ca32829708d61c4c06795410689027e08296fb024a043c3b4875f2052082483c4015adf633e467d83fd002a44ec83c96ab224101f67dc8f5b2df643ca036c221024a4bcc3b4875f003e564421b8221020a049403780f304fa01f404f96fb25e61dbc40f803900da0eac89d842b0c4a0a4c30a960922810a4e16994e30c024b74116856f07a2450204fc221020a049403780f304fa4bcc3b7881f0ed21d7c169806905260a8404f96ed1e5e04c49b282e51ee50a4e034815880fb01a479292f30ed21d7c03e852b08c20a84b76813109ed09f621c8fcf0872068c112c43900d23dba0d1d6fb29e9064e97381d10aca050600d822505cd03ce082806f04fa10dc7e596fb227101be092801f044201bc97991c12dc901be079806f21e903ce0378125003e51ac3b4875f087203ccb7290f881e70494037946b0ed21e0c3af801f030e5b940a081a3097a047c1c3906925724292037c12500de03cca3587690ebe1e0c0c381410872068c25e811f20fe42ec1c3962681e70494037946b0ed61f5c3b487830ebe10dc0c38105054e045c11080f3055655040c9882f2052047c0d195d3070e41e495c90b4832751ac3b487830ebe061c08b801f00d60abc432902d0f8e047c0d184bd05260a1c0c98c151ffd0abea35876d0fe61da43c1875f081204d4b7682872b2a0e1c0d195d3055e59e484142afa5724d6c85f42aba04a05040d195d32b2a41d460b90b081e702fc1fe913b2a824482037c105024a0884037875d0fa60aac1fe80f322850aae092806f0eba46fc41f81170e0901be0a08117003e10e40d1806f228a41ec14b862d0b6642da153c117024a01a415381911ed6045c035816d28d61da43c18187003e05043e3811f075a0e941cf89b9135248fc4d642a7824a0414110806907fa09f4a3581870ed21dac3af87830fae050421c81a3097a047c1c382a72a823db2153cf531ef64ae47a0427d80d23daa138c0691eb5068e15381412dd904966e186ed03461db43f987690f06049408282211b92) (q (ReplayFast.packedGroup 6 0x5940078625242a1a7406d81fd21660b540078143020e3d0c84795392109041e0a1800f0c9e1eac3c38f6728da44ba06dc06d242a0594007815b26f60b8c08390a71eaa0b4c06d410780da059400782d501b63d747a185f91ee9036e0aa886e8097012c00c800f226102660258019001e45ec0368165086a0064007917d1f0a189490a869d21264574868803d0d0e3f84b7b815b1bc64dec04c910c809710d4025801904ad012e00c800f009644cc2c0801900da137c00780db242a061424590b321e215c4007861306f241da06dc0190499012e00c800f223d0066083801901b6012c0928141086a449c03681652a821f543ee878323da1dc49798f6f228a43e403691fd20fe0554a36864f1f9e049c85d4141824a52aa099c435232d049e0ad9546824b012c2c0806d09be4854041848b04c20b8c09282e301ba16b487d41258b02097c85290ef20d223e4aa0404b80da137c02592150106122c6e781119b76370c6d6837f1b39036e00c810701b604446f79723086a37c2088c1112e46372a088c435022214e426f8df91bea5894b0585731bf61b8c28a83f70d8a30d4aea8bd08223049c0928110824f01b426f83fd010615e206dc019020e036c092843522960ff487c412580da137cb9190f701075c8c90a8083057e18b42f7812b0cf2562436c862b10ea58aa06dc06d0032041c175843501b64854b9197210265036e06d92f30ede1fb43b4806d024a4a448a596252c161824402909d21461b8c28a9500824b47b416982eb00da14e426f82e311c60494145855109ca22ec47582c50db600ccb0592791fe9049687190df2c16084a06dc2eb024a036c1198127026701b4b91848b04c20b8c00588a2824f14e426f919b232e5894b058573233e145433f412580da0594019921524f23e448b491972dfa3fe206dd0a12e4641f200cc435003102468128d8f28163ffa00cd02f204a036c0489017003240c403684df008e47f415f93c70c5a3cbc0098fff205a40acaa085710faa1f748f68771024a51843278333201607fcb2782830cca56249b0932d24822e8429b85031731049616682d506ea402a06dc1071b1d024604885dd00d902467ff80192062041c06d8421082e02446c940dba056041c00c82eb04c240c4169806d01b64bcc119876923da53e4092905920220ae414d94eb1526182433485f1240a2ce455085f715490496818810700320bac130902b01b60a6c1d540dba0620b4c00c810700da36546c98613046a036c15c829b154618a46cc878b0dc62a9206dc2350c260bac6c582e306f20a245578aa71526161c2f38aaa8123184c210846d1b2100660488125206201b4312801901b609a480b822b0a9a01b402384b481b701b426f813f2015006681881250032041c0a0876923da16447ff401982660bac312806d09be0ae4b6786690be2157409386f5016e0a0c14080190026036a0a0c2d3238e4bcc6c84127820e049c6c7413f8c4a19a42ae82b90be2475cb0580b7050504ce81882d300da3e54815873d26da04fc3b4876d23da1fccab6813323aa582c0188f3c826723fc81841278aae049421590311ffe40cc24b85370d961a8c12c4125812201b408ec2c102b9043e25f9016820f10d403694af050e016c812902f20620b0415c94351ffe03748059017024e193c1bf94ef0f5640b479787c92c160f1481941018c5e197a036c43500da0014743406d800a01b4741407b8ae201ea07dc0051d1614bc6a2406d80da03ea07ac6a300b64bc4966846f088e107c083899280db04040028e8b01ea01b4047805b01720b4c0028629131639f46a292f30ede1dac40f87d72a823a1421586a3021e08642af88f71cba173c116828b19d215bc30383f10dc214ea087c0051cfa016c6a292f30ed61f5caa08e850d4610ac3b787b90a720b4c2598e4f0466125c17d80e107e24bc42e592cc820b00141d5954105363942080c0b901f6185416985150dc6540442787c10c0503ee03680f9800a39ba07ac06d000a39bc05c81fb01e1036e06d80a707d1036e1c7827b0281031631492e725720adc3ef856503f21b2c960810b0126064a05cc0051d11027e312951c80db00140368e888107027c05c406d800a003c73f80051d060014062803900da4fec1e5876b0eda11bc3eb87f301b6080429b80051d0a10ac35184db029e03849e1406d807201b416a800501ea020c3b587d71cfa550472083fd1d0903d60028e7d02ee01b416a862d000a03c41fe8539048a3a142b895412d721f6c745881f0816181c0e386e109a61d12078c0051c81031600280c5030203b402d8e4081db00146a240c5800a03140e78d44818b01b416a80f32ada03143fc40db800a0604078406d80da001472e406d80da023e00281f280db023c002960b1d0a001404781cf1316582c036862d0cca593c33c82b30b2e0b3406d842101da0604041876b0fae533c73e40ed800a262c6a68e912976550206dd63d011d031e23a845680db18b4332808f00da593c33c82b3000a003c72281cf1a7a390cb058e49018e0b342cb40c7818e5502047c06d0566001406780db0c460a0c166801901da023c725812f0dc6145472181770a16542ca30408f830203cc047956c81e7001474540ed800a1cf4076808f01e355b4745408f811e1fe2076c0051c963e5428a82f281b718b4b2786650cf2) (ReplayFast.packedGroup 6 0x5c8c0b4906b20fa4d94b5c90fc81d301b4040805f0a56483c058907d1b3a030e44395fd20e902c621584aa81034b5c7ff406d80be14ac0cd806d294e10b41968191088618243148689082602040c0888e810341c47d3868b20c501b683d819b00da41a479f833d006205ac7d0954f0c3e4172036c05f0a5641a46ce8369019a1da484187830da64f4445f8fa080bf005c002800f00bd006600b8005001e006402fd08d047a424a00cd07f002e50d400c805f0106400202fc0170032017c9e380130c5a4dec15f935b27f2058c1e1812b04c640248038f9503220e6c39e8ffb0dc60e2c541405fa0064fe484a4019a0f6066c00c937b02624f1c00e862d057e50d400b81810096369c6d1852b26b612940b1812b1b52098c21581910456017c28e80e8809700e498080e5084258cc9cb4019a6f604c415f9435008e005c7a38f451ad64d6c9fc8f4d10223caa00bc06d002e011c8fe804b1e7e10d4025806d002e47f400c80810f9e41ea040d1fd1b3a50d483f404b886a012c0409144809702040368017008e006402587cf086a3dba025c0190a2e0204036801723fa030c02580b10a6e18d40e7960b022a046c6e540b18162374400c8081002e030c0cd806d009e525c08ed14f217e454c14a912a816300640c08081002e030c036956d0fde47b421a8dcd295e525c14394fa810301b400b82bf02560204025806d002e18b49e3801326f60afc8fe8047018600640cd84df01b6593c0ff9345050656241668b390626490429b963d084204740a080b1003d05060368017286a372208ec0c30032145c0c080e9951a2a3c2fb8a8a81b74f1c008862d057e50d48fe85b10ada21c4074958506b6036a074c8b501b7101c0974081809601b400b862d278e004415f80190336137cb05813f045617c44388071a4821aec097847326220c7c191821b2a61005e061804b003201b406d80e905a60504038862502960524979876923da005c08e808129f242da040c0db20f5005e038804b00da020435181410a6e03a4061801905a618940a581490856036c15c96cf0cd20864ab185570d96005c070849720f502060a08071009601b426f813f01d2030c00c82d305c6066c040414b83360cb40aa841307ea052a0a4c0db1b9101c60a080c301d20b4c00c80db0096053c8f4876f0ed61ee440f87d700e218a40aa81490c26550436e8c5b1b620314a7e8da48293036c8a1407181d2030c00c814f23d21db43c882d301b601b40ac91950a460fec30a93b1288e3fbc1438071295e3e346f781492905056607480c3042a053a0aac42d2c11053e06d912282970b8c46d4143a5e61dac3eb95412295050621a80db228904e631783d081d343d406dc019018607ec07490a500da036ca578287009603a417180190302145c06182d511c614dc87e956d0fde1fe48f687711051036e09c8019033601b4a778dbb0322036a09cc141003103a600c806d027210d407491d5006205066dd87cf1eb504e6036832d09a903a600c819b00da370407480db1ec253bc0c840db8032053c0c085170096204444a853721f9030e061806d01b6373ca1a94aa81b7030c036804701b504ce2a787ca818743ec0618019228e145c0c093fb0eda1e44a5140db80323dc43e791468187373c02580db0a6e0bac06182e3003210b4b04862902720b3c4718517026504e606d804b085a582431480c3086a43a206dc0c305d600640cd841307ea053c17188db108e0b3c01e90ed04ea4382061c435003201b40a780c3065a45a43939196818700640a78dd90e4e37ca025c04b04ad02ce007910c809700640cd806d09be02cc08b804b008e1abc21a80c300da02cc00c804b008e003c7c196e728523782061c4df00da02cc08b8019033621c4025c019016605e409c804b033601b400784350f1a036c0a0910b1b7a00e49d98ba9274617843b48f5d010a0e1c3f587830062147cb2e90fd214e0ae414080a72ac60b9c360834728fa54a40619107089e145c276414181660064025800f0efe423c00c80b302f24f6c3b787b905a6036c08b84df09d608cc10640db8166006421a811709be003c06d814103ee45d20a0c0190166036c03682d3022e0cb4092c2e301a1036e03694af050e0064059843502f2012c007906d22164e6c19690a68167036c00781411f7600640cd806d0166050406d800f024a050c6de412581b6003c025814120da049403694af065a0a1c85393bd21fd050e00c800f01b605047ae87cf220d0506025800f20ee04940369435001e371403680470032209400c8039009601b402382bf0c5a049c9bd8131033650d4086800f2786216c1998f7e824f529419d83730645049621a81f0820f08cc27540db81b6006400781fb086a45d206dc0db001e041c859801900da003c19681fb1bb9041e06d810705a613c400c410780960064036800f1f4a41841e0832d1e8636843e7908e81b7012c007911f0bf241da025c00f00963f1c03691fd001e43c421a800f2266041c00c80db02f24f6c3b48783119a0e1c00792b92165041e00c80db02f24f6c3b487830716233206dc06d009647f400c800f221a3f843bf917681330b4c3078a7c809710d4036803323fa00640cd800f04ae43c489982d3058202cc3c794af1ece0b8c0868dc501ca216200cc00f0032409c0258099086a0064007913300da))))) (q (q (q (ReplayFast.packedGroup 6 0x18c02d8047003222643d79145011637e47c88ff90fce43a2045c0190116106c7ab823f1e51022e85d809b0031018e8a2801b008e006400b80632096463c7c581810052022c6f4930127f610843b6963d0f221d448c8408b8036006400b949722c2435c01e865880c7018c2168dcd0036011c0318421205e006401193011edd018e29580438206110a00dc0051d0e01440028e89011e14ac05880051cfa023c00d862d2b1e00640028d45000a5ab200dc017000a003c00d804280a3005c0028e80803703e400d805b0032076c00b800500a23a9407e8d4b075600e41198497082e4bcc75194eb01c210843b586250c2a1f5c74780f51d4d014607c801b00b600640ed80052c020144031808b05a60f94259800500b6262c8f3876f0f72006411982d30c4a53ac17d861507e203cc369933481170014045406380a200640ed801b2c02016c00280630117353c7128e39077e3ab2031c0f905a6018c00d801903b60014028960105360eac7118e35077e3aa2031c01b00b600640ed800500a258041f24051803603e402d800500a202e46a2801903b60014979876b0fae04147424051803614e49ff84592aea1b4c36796dd000a3a24002801b00b6262c07c801905a6479c3b787b900a207a46a84051803614e4002805b131603e48f3876f0f720b4c21580190466125c07084c306be0a1c02882fa803702e400c81db002e001400d8e471c7e14ac0318e4b0da618a499c94051c86118417785f11c2a4d8471e83330116184c0588e488117006414d82d316be09dc1ce944680c7006414d82d3000a0fdc30a94471c85006e00d80f880af015c1b4401b81720b4c00c800505360fd400d80631d5e1854a238e9080c7001400d80171d4202e400c862926725014748854d089e11848f488211c41006e1fa8019053602e416981db002e00140c08369003654143b786090c2a184c3dc84eb020e08b40318ea71d46352c29b961105b20404351842b0aae15148d7822304fd018e29580b101720fd400c829b05a60604a8283690ed21e543ab86130c2a0014758826d2cf250142a686911c45006e00282e30586212453692bf15fd006600c801b242a018a042c0ad209d020600790451bc63e147f094df221901ee00b800500a7014c0064063801e018c8ad801b23fa43e400d929100c6005c8b0808100c63f5c00d806329ca40ec295807b02c64ac445f948b2802113c0428dd71ef645a42a980b525e50206031801722c2228400d91fd29ca0b8c817811701a101ee031801b23fa4b54948813100f6529c9078fd722063dec8638087059e51148b24063803647f40078063252201eca7294a70102442c86790431fbe0b3c092408180f6483ca5392d5026252bc143842d0a56110c3048081223a42bc7e08f612e3e4462040c08107ea1a648294081807a511c36482d321d101ee96a8017001e45b488990d700b60b3c1719185209606041fa888b0dce236a031c063003647f46e690f9084e543c8a84063803647f400b800f00c637a46fc8df51b823784a72852b05a610ac6ca83f5015635d46fc91e90eda1e443b48783002e37a40a383f518c6003c6f0803d006637c40c0946d04ea06a46c28dfb01c214a435181d301b1018e8a28017227a006c8fe94e503e2018c3b6879121f240bc0c083f500da3dbca40947080db05acb264063a7f6471c81082d320b5006e002801b1d0d015e3b7881f0c2a0b4c96e401b802e0014007801b0087022474e401b802e0014740800500da39bc00d805b00da02e4002808100861824314862500c601ec02b8eb080c7018c494407b800a01ec72e405785a600141868e4900ae0fec733828b288d010e04080b905a6006c02d842d00da14ac002804305c647a43b4876f0f0647b43dc881f01162dd404680f301260c342f785ed050e491cb7a87091701024e2b8838d019d02363699339013e0c34a5e87d0811700bc00286150c260c342f79339050e392c7368eb10d4a476c1298e3b039623dc105938d0559020605c8005010218543098e95061a09b2040c0b905a6006c02d806d000a02040218e911c86397c9f3876f0f72572a040c0050c523a5431286290036016c03680b9000a390c0f78e9106d224a43b789031cbd006e00d80ec80db006c002862d2b1e351200dc0051d12001400d830d00da020404f826d011a18b4045408d800a0c342fa82bd01150206002801b061a01b401c852b0da602040dd82e3011618940ae9247050e01fc3b787b91d1639bc30a8b8110122dd2045c039000a39dc7338eb10c2a0fdc14586c88103001400d830d0c5a470a036c2b724524ae40e8964f0df9006e022852b002e160403682b724524ae4b69932d07c6006c1f9824705ce1c641ad835d069203142f98561100e1aa4021843d0bca54bc27a878f089e1164928801d040611fc1c984db2bc60ec40b6819901c2066c0408571084e3004544871101962ffa040c0051d22386c04e8e2c80870adc91492b907c60b9c12383490be607441e187df2df6042c3c7401ba5724cb40e882b70b020014316964f07ce19940ea841507861b3c08582650ab60adcb6981d101264944a4e801b018e010a036c0051cba001403680f903c239f2036c2d5057a02349ad8039000a3a440458e94803300640028e4e8033006483f801720f2420402f806d010203a47fe90711b36) (ReplayFast.packedGroup 6 0x2e0218073016200640ed801b002a027c17188db111e00640ed801b0086005403980b1013e002c03b8261003a058c0428179115208d411b8d7880ef00640ed801b0086005403980b1013e02140cd9435085a0b8c22186290d12104c38a40738036005400e81630086021400c81db002e0014007823d00e650d419684b1016643448ae807d22f501ce00c804300360054007801703b6001411e920f1f0a0ccc042819b021a378c040889f057e18b4093885a803b006c00a920f008602140cd801903b6005c00292d526f601dc15c86f3003a08f4040401d8036010c00a80770bd2108415c86f300e600749bd92d5010a066c00c81db0162098404d86d30d12104c0c48191031a1684454409b89f20052049c52b0162483c15f937b0c5a4d6c09585ef0b621b54279830f24aa15a426c865703be11fa042c09b0036005400c8093008602ac04288f304d2011c1cb88fb1e5d021605585810126026c16a8019039a09a400a801703b6001411e852b0036021402193f9170a0b8c08882610de60a1c01c825f17c64c0a055c09b04d2006c00a80170032076c0028093047a021402180ab27f25c8c17182611b96097c87b40ab8126026c00a80170032076c002823d0036010c816842b094a40942fc90168137005400b801903b60014049823d0a56006c02180b1013e402c00d80150086005c00c81db000a024c11e852b0162027c04293f905c6098485281db04be36b2049c085002a010c00d801903b6024c04d852b241e02c404f8db70de63d647da83bf21c1027e15c91d700ee0dd41418163080a4c6a04dc0930086006c00c81db001e411403190d081270054021801b001e09a4049904527f214cc88686f31fc2187c8bb4093802a14ac00d8269010a010c00c81db241e02c4379809327f2027c04d8f8f0c3e3d8a04fc26104d20b8c7e18d87059e16b204dc13d010e1f9c6ec86211be5024e6cb8f3b0fce3e52042c0150086006c00c81db001e50d419692d7241e0b8c0429045202a408c79d842d059e0ccc46b4085802a006c96b94af050e010ca53832d0032076c00b8005047a14ac21684b108861824812900b25d21eb43b782d50c7606c4a3040158086006c00c80170126005404f94af286a0cb402d8287203a4034823808b206a4ba41bf91ed20922064b058084802b066c021801b002e026c3168629002a0cb420982e30d12133446d40158086026c314862d002a005c6f58dbf1bda015c6f2409f802a027600b8dc68137005400b809b1b8d01c611580710be1026e0cd80930086006c00b9435065a055417186890826236c421819d2229024e00a80430036006400b8005001e376ca1a832d220a432c8b794f9001a1eb43b7836922d5005600a8019002e003c0468093013602747be80e50156125c882409d8136005404993fb0ede1ee40468019002e0014007809d0b8d026e04d809f002a024c00b8f69014e02ae00c80230086006c9bd862d0262012a053c01721e5026e04f801501264fec3b687f30ed21e0c0c0808d0072010c00d8019002e011c32c90a905720f041088fbd02625654204838721fa0a0405385370c5255cc07786a30135027e00a809327f61dbc3dc808d0032027616981068127023400a801901260b4c2784093811a027404980150086006c00b910f008e0afc9bd862d278e110cb1e8f870262004411585f10a22039433c888903ba3f940bb80b7025d02760498019002e10ac8c196ab22bd026e88896ab2201024e00b800f2259023600b913e802b0114021801b0032076c00b800f002a022c031916f01064364b9182e3222a0b3c13085ac8117005c82640638d3a18b42454015808a010c00d801903b6005c002800d002a018c04580830915022e15c81db203a011c9bd862d2c9e478c09f8f350cca562420a83750506411c824903516720e642b8812724820ccc29b8b991502140c5d04063802a005c002800d00720114021801b00c6407480682bf0c5a0b549e390470022022c0bf960b0bde17c4288904f00e20d8c7ca408b802e0114002800d002a018c00d901d00860afc06d812a80c7010c00d8017010643ca00ac017000a003402280430032105c979876923da53e4031900d0a7202c400a406380320bac00b80430036076c24590288087006400b80630086444c8c782d3011a37a4979876f0ed61ee43eb81072096022c057408d80c6005c021911303e2463c169801900b64614825805706d246443b781550f72024a021c1f100c6006c021808d2206370402d94a7241e44648108fc1017a3d82046c04303e214ac00d801903b6023404d805b02ca4a1c0b48b851bf235d46f8801105a602746c2957527fe035c0c5812d0f024d3c2078459280e11fca9a833316b22d8427f8b5a813b021c09e95068137006c04d8df920b6529c90791971ff202f47c8409b80360b4c04d8d9525aa529c907813120a63e54a9c8f38813747a43b787b905a607c429580191b9a10b422180938c1253f2046c043003645a46eb82d325aa529c907813122ca3f5ca268f7a8087010c893408b83e20064b1286091009010e03190f90086050c8a8404383e214ac215804280c700640ed8017000a003c031916d047a45f2031c01b008e006400b806300b60ff4045918f1f1646146f480af0faa1e0c8f6864f21ae0ac403b813102b651b47f4408b8036)) (q (ReplayFast.packedGroup 6 0x22e413a915480ab012c00c903121f6373c0669154809700cc00d80190016176c0078533250e2e14a72816900260a1c025803900aa420489a807d0c12022c1fe90fb0466198c27b962929c642f422f8395064d022ea728169001601f48408b850bb618dc08a914d05d603ac18a854f046e515401b407d801e002c89a908122aa14cc2ed84432c4a13dc08a914d0532131c2a78617187630f43808c2280ab002c025801b0066539402a860f07b220f202ac01b0336005c002800d009600cca72800b00aa0ff444c807d20fa417483a8427047501560cd801b002e0014006804b007200cc9438013002205a4299800b0bb643f4371860d09ee58a422f8395025a2f8c02a82cd050a037203ec01b0336005c002800d009600e4019800b0bb60ff40758899006e04740c386e30c1a015416a847b083a42c2025c0330036539496b800b009601f46e88dbb1b3a183444c86811b5901f696b8dce8097006c019853325ae5394943804b033601f400881690016176c6e596250c1213dcb14845f072a04b46e782d31ba235ec6e186e3030e00f402a407d802e0014007800d1bc5012e175800b0bb6160431b8261022a18646ce403380fa029c0258017227e02bc045801b0032002c00b860f05a60f643ff86e3213600cc93c944b1fd9012e00d804b013e02bc02d808b00fa002c00b8deb1bda36fc6ea86e30c1a0b4c01e805502ee061ca748d7e811701f4025801b01160274046809f002e582ca6d929124264444824815b10860a1c0b0409d813e005cb05918a811b027c00b808d2c16002c00b911107b241f2046c08d00b6582c6f3408dac164122045c07d0096027c00c80170116027404680ab2052005c02d8dc68157002c00b83d9083a4402045c07d0096006c00c8017006602ac045911524f24a447f58843289502ae03e804b003600640058017015a02cc4499291122602aa059c581013e002c00b80b3203a249c81a40b38016176c00b805b25221132056c01b0066012c04f807d0032005c05680af00b6536c93c92911b7e37540988d7f108654e2057c017009640a2056c4270157002c00b85c12201027604f801720de4264800805b1b46421c213889280fb012c00d801723fa01f404e80ab20f2005c89f800b002e107489040ab813e582c00b913a813b012c00b9029002e012c04f801b23fa006403e809d0156002c2ed83fd231a462c36d860d0d860aa434090d50562045405d8b48815741f41fe9000813b47f400585db002e160404e909903d605f204ec00b002e08dc2a780ab2326185c04e40ab8016153c11b841d0c16002c00b9163013b1b0c40d407d803647f4025809f0016005c056809d00b652bca4b804f011640048278287201a40d403e9048813f005c002800f001a45ba025c017001e027c055804b225a02b600b81cf1b8d012e04f80ab0c6a00640108147009502ae00d809f23fa006400b80ab0072008407293fb0ed6490c024814700964e5c319851d213608dc8c640ab8036027c0c0819b0032002c00b80ad015618cc0278ded0dc61834b1740ab8032006c04f80ad23fa02aa056d1fd0336002c00b9099232637ac027918b0c2e04ca055c0ab292e002c00b80ad213646348b1829521b502b60c0800b0a3a1b8c30683f90d8613ec38f40ab8036027c8fe80190016005c6f68da31bce1834099409f814e0214046409b830203945e393fa802b0fd400a407fa3fa08f2021c3bf0031006e00585db003601fc05c809b0086057c005800500ae19d474a4043800a38fc87e80510086023a04dc08f2c16006c0028e6f00fe02e4037c2d3001600140428e4300de3922042c00b0c1e0b4c128407f800a3a24002801b1cde023c02d8051007e002c30782d3000a262c047852b085601fca69876f0dc21ee440f809b2ae218bc35180850ade0fc445385d68137002c30780fa8127021c39f4077800a3a2407d8e6e807f002c0028e850b82351200dc051011e001400d81cf00ee586c6a2800b007e023a03bc08f003600640e7963d000a10846a28021260203c2039c52b02fd006e0028e89000a01cc00d83fd1c81006e00d80051a8a03cc0028e85001600140da8e7c80e7001474580438a56141a00dc52b000a016c7448e8b0a0e390200cc0051c32006402180191eb601cc03b8f3e803301cc00d80931e76539400c8f4a8127006c049807301365394797409b80160f6479f409380e6024c0cd92d729ca00646b540939e5e006e1fa801a810b18bc947401b802e006c7b4407d8c1a18ea00dc0051c3201f48fe94e500363d6a040d4af062e563a03ec00b1e7e3dc403b8f5b053e0b4c3078639003101de0078f670a56002c7b8817f1eda3d9414a841d1ea2525c6b7401b80163dc479782a3003501ce00b8f68808747f47ad401b8302005200ccf7100160f646b7801925ae3cba00cc00b000a003c70e80c11c2a389469c83d91c2e0ff4711841d1c35005600582d32de1002e042819b002a010c00d801903b6005c002800f241e002c288852b0a6208f47c291772302051c0c088111bc650d4a5382410165002e042819b002a010c00d801903b601cc058809f00ee024c00c81db00860054039801d010a066c209800a803b02c436986292c1217b4a029589098e0f82005c0730036005400e8163008602140cd807d0d120644005407d8da618a4b0481d92809) (q (ReplayFast.packedGroup 6 0x3c03980148043005400c800f004200ac96b81ed292e01d49e481910a5610b40e7958f0102060c1f6830b062a13d407b839b07dd008600a800f0a56006400a948b002a0064001804723fa007e0138039003e2264180401f8016176c08a8003103a0644010801f29ae225c4a481a110c1007e00b800311ea225c00f8817277e034a013c0031b910086001902a803718343e540198006033a00bc003228d005600180172271003e00b800f225a005400b800504ae0034047823d00f60064a53842f2ade07f407082308033095c00a8017000a0034169800b0c1e00d4b6892f2802b003c8788017000a095c03f808e8007003c01391350032008400d93fd050e059420180270006005c00280150019006e01380190042059400d80030016005c007916f207a090c307866e804f005c013913f0006006c979876f0f72002c1698027003200840b285db002e05c48144027803200840b2801b00060bac04b800b002e003c0b593fd08c25bec2958403050e21f40c884fd0ed21b0440980270c1e0b4c1ec80a30756178c2a1802905c629e4229866d0aaa1f82014c0190042059400d80032df621f43b4881308c205ac29584fd0d82002c9fe8287004e183c2f1854d014615bc1ec8031032a0bac03c81d700ae332c30e4027803200840b2801b00065bec43e876b248614ac230816b0072009c8408233257a008c024842101c25964b704027804200640b596fb00f2000c7e8861f21790086047801b00060bac02280190016001405c860f05a64bcc3b787b900a201dc01f92bb08561b9472040038032008401380b90052006c01c800b0bb6005c0028e8108c25bec05f84031c5639049fd87690ed61db43c192430fae1fcc2048e8b0c6a032409b8e7d1cba047c3109541070e000c742842b0d464b3429680e12c4e1eec1b6402981f2009e010801900da006402380a68043023c00784930031006e00c8017000a003c00d80210b8e023c0b5804725aa36f2010c02100360064023802702d64b546dd402780420064023801b014d008600b80051d0200146a280270031006e00c801b011e002c00b800f02ca008496a816b22ae45bc33a903c804300d400dc005003635140028e8900a2006402d84030016001416993db0ede207c12d806f0e420214725401b803201b400c802105a6002c307816500361cf400b8dc7295e58ec143822d27d5008600b913f029a373a00dd4ef0033002c2ed800f0032006c019804b0a6200a4a538055291622fc33d8021006e37146dd8dc30cea363ca72960b068204541308d9d1b960ccc2a78235156d00de00d8033004200a402a81630016176c01b90ef008643dc20e842720d201e42a54043803600cc0148055009600dc007960b21e100de0108019009600cc014801b02c600f401b94a70016176c00b8005001a330425d8529054603fc192855902a100f600583d9002e00140cd94e5001a030c01e4021809600cc014801b00aa529c00c825721f6373c8948021006e40c4a72960b01ae0dbc8a68177034900f6b0594db20f900de1fa8147013500a600d803725aa04c400c80290066016402d842d03221cf4025960b008651b43c287d70f12207c04381550c1214c402f90fb21de43dc01e85712a0e17fc20f80dd09fe4a442fe80df20d1017ea3687870eda017c81886b72251017e1b482d300f9010e0058fb91f9a3f441178fc4806f006c01980590096002c021805f170a5394b0582871af600dc0059721064a3f4202fc0431f2a017c6bd800b0bb64fec3b787b91fa20b4c0ba405f808600a47dc40438052010c6dd8019003600cc025802900b2010c02f806905a6024c6c740698086373a02fc00b0bb653940b4960b1b7604ec6ce4059805200cc02585310036002c00b800504ae08f4006807b29ca4a440c0862f03220b8c2218099084210bc10e40298066006c00c8017000a003c8fe8059047a017c8ae8fe1005200f40c38087027a1a1c86882b100d10166019804b0a62006c31a8443084247f40bf81cf00b2022c0058091015d022e0b4967f0992506a02cc01b0066002c2ed91fd009614c40bf8115039e18d422184210032066c0c08191112e016435f86b280b33f349db8dca80ab09e4295809e8097016402a804b00b2005c002800f001a0214878404b80b2012c019801b0016176c295805508260234087901725aa529c1518131011502360058689010a43f437186c30a3a2f4c9238bd080af420c7ff805720d1016602c804b0066006c8fe805f0a56420c7ff8507210101660198059011a01cc04e408d811a015202cc0590096006400585db0c3602b4046c1db0096006c00585db0119016602c81db009600cc00d800b013a14acac7809f0886108405780ab0a0e0242057c19f2061027601981db002e001411e825680b3012c00c8609013a0164056c00b20624554099914c80b3006c019800b0bb6027431b81db0096005c002823d0a5602ac283809100b2525c25a40ab8016176c08e912b229e525c20e8dd0813f058caa386f2813b076c025801b0016176c3198055011b023496a809d07b212ec02b8dd0813b006c04692d50096006487e90171b76147401c80e510f1023600d803300960064005813102c60aa404590fd202e065c7dc408b80961cf400c82d3002a01f67ca953920490156025801b00aa4b54098903121f6) (ReplayFast.packedGroup 6 0x1e00494af0112001c00494cc800f003c90a80070472221c8ee801e800f48540078009295e001c0068625110e02b4051828929f208cc3d48797264e4fb2006c2e30019001e90a800f0012122c02f802923be153405182330126000c14d8007035900361309721109a021c83e828915250026007800902ca066c16082b900d6006c006972300b6007405694f90f521e5c3d2806f0122008c11986b8803b027c04e907d03c2012a00dc00903360ae41608001003600c40ad80c2803700740048165057200acb91801a805702b4a7c87a9248602240498021003e08cc0fa401d8012059415c82e305824b54015842f09622f1432481bf003a00cc1fb807680670b4400188d680570024b7b819b05820ae40158031813e03241d980b280570ae400dc05f0f4a02b2004c2c105720a1c004800f0052006c210842f07ea02b4015804b018a41f2015c2d129f21e9c3d9805f0c260bf200dc01b29de009c00782b9015a56bc05b401b80120b04324801b0d5e003c96a82b9005618a40aa803107ea0072018c585257e46c45e18067025e0b1c1c8856680570b042098689003b000c478401b80120b0403584df241e006c312842f096200c400b86490a621a240198413171e00fc19980bc80370024907800f05820ae400d842d0a56192400e84130056015c042805906fe01ea015c2e300561a2446d82d1013e0ccc040401b89be01ac02940098582028c00782b905c600241168235046601bc03a862505a2029c17884130b0a582c03e847d008611c4470400980120ae406e400985720b8c16088a3088a236c1fa8028800310d4002804f001e00040b5816902c6006c05b802901260fd429a802680030004a6d80a28003000402780088037006c0444009803602242c081db0036098411b858103b6176c0914001809e000400281db0036176c295800f0112017c307829f046600240148165250e05a4b058299002613e4013808d09ee19ec1ca86e3007202b4142834d0006097455c40098466524c03680088077092c04640098126039401181db0f6a1edc3ca92430092002400181e28003013c00d806b001a01340028089001e00843078233053e076c00d8001011a0fec18287b7248601a43ba40018c1e006c298862f00d2000401d8bed0a36448a027c04f23fa028a027c04f003602240028073003e107402f404f800a01ac006801b00aa00840278069818e0222027c01f016e1424013401b886a001496a816b01264b5400281630196016c05b80270052032c027960b0036003ca5793d10f121e6c02f95af0a0a02b415a80a2809f006c96a80050196016c209816302d610b4027929100520b8c38d404f8c92013c19980518166015c01f819700a1013e209802900571a24478401b8196016c21694af0056176c15d8047009e58f40608115086a0014295958f062a01940338041021215f413986df0122016483e801b00d1032e06680ca809f134402740cda5aa01ac26f816b02c60034010801f004e024c9da80b680030334000801e819b033402f842b003e00ee051806b046600ea064c0c900ad0336044842f00bd03260b2809a8077025c2ba829f0002017c30782eb03360fd401d80890192483c065c4350009032621780030c922e445c5862f0825013604b8053013100ee011803b07ea4aa402640018c1e0bac2b880012356032494880dc8193183c2b88001250a1f6c3a685df0145000614785710c1e00ec06480a30002002411a854f0f3a079a064c0ad056a52bc04440c7884a007a062c61306cd001e07287990f361de43ac968f000e0792001c003116d030e001886c8183000c1b840bf80063b2205ec0031d8502ee0018eb28173000c75a40b780063b3a05ac0031d9902ce0018eca815f000c77e40ad80063bc2055c0031d79029e0018d5c8147000c773409f80063b9204ec0031aad026e0018eb68133000c78d40978006380a049c0031d7502460018ec4811f000c75f408d80063c32045c0031e1502260018d5a810f000c77a408580063b5a040c0031d7101fe0018ef280fb000c6b1407b80063b6a03cc0031aa501de0018ef880eb000c6ac406f80063592034c0031e45017e0018f0680b3000c770405780063b52028c0031ddd012e0018ee88087000c6af403f80063baa01ec2a10a3606ca01cc6150d0900de0d782e0806b11f406a84772a860d2c32286ab095200d460184a1131d00d624e849f134900ce00184df002e003c01880331c2202241fd86e30a3a14ac3fb4033898a529c20981910d121c14543403189be597c0064017801e00143048017088500a60018ed8804f000c782402180063c0200fc0031dfd00660018f08802f000c30a85311e190056209868917a5003e0018efa801718ccb0a40059e06000e00a80050016000c741400b801e000c00b800b1be6016ca539055241e459c7f986b71f1d002e00b8019001e000c0058dc900b640ac33a9122802f006400b82d30016000c30792f30ede1ee407192bb05460c9411680a30ade17041ec801f02ca05a4a72803d213d007e007800320a2415c21581388033006400190f48033006400a800f0006009c01084610a5647f402a801f004e002c2ed8015001e008400c91fd022a000c40e852b08c2005c0159497295e10b40e7958f062a019c032810904e601042be86df1f1a41f445590dc804f)))) (q (q (ReplayFast.packedGroup 5 0x1c02f8135042e009a011c481000e008c017803700560d6c01c80310a6611f402f8093003e023401480270d2e039c0db4037869200da018c48106b600c201cc48106b614c4018c47d15c900be0158023000e12041a4835b006211f402f803715ca14f40178027003e02342388697181100be0178004806f1ab4321857680630014020821f0062024c0158023000e087c1a48451090200a402f852101ce25fc4ca84411332266c2cd86ad0ce6265a018d2a70066025a015c023000e12041a4835b290e00c401c802b08fa12042bb80050c861ab45ee802f88a2024a015c041043e019401792a7012e110c0118007044e12041aa834906b64ffc27a847d27c600acb28968d059200da01cc05d045200c424094870046001c1ad80390066025c93c969c80734ffcb4e4033886e0012018c481290e087c1138533038206e40de92d5012e00c4019832102ae0bd40074033843e11046068128806310fc2409487037a4b5404b853d000e531c0e08533043e089c190843b00621f0c0894031813202bc0488153062100ae33886ac8047087c1118041004600b405480608047120400385770cae190c23440078046010410f842f000d008e011842f000a00ac018821f000a008c020842f254e025c31285b707a612040c78097085e01041ad853308fa471450182cb006d00c62408005004610bc1aa835b2bb600c431785b7005214cc378808b011a009c28c86e3183e2fcc2488c3280630014011842f005713140144023843e10bc240819b0045001e953800680470d541a8835d06b60924107401d804e007c316854d063200749ad82632b02023200ec2bd0566028c2e980ac8037017c21580208027001c006c08b00060032008c08900b60082006c001003100260018007886e025a001c08b000e011c049800723fa028c199800723fa000cb27862d0cca4dec9e38013057e0a0c13f82dd27c61aec1cc80d70146011c33c834100c650d404480050052007c07294b100be04fc233810d004211444c34003800e4dec0989435008e47f415f8003170a056c0418009014602dc94c80ac801301e404d8081017602f404780ab05220482001c0070c5a011c8fe82bf00060e5c9ad819104c6002404d80b9010202ec05e80bf052205ec04a4009800e0afc001935b072e47f4028800700060e5c15f935b001a0ccc1488008801b021405a807f032e01da004c00700060e5c3168191008e47f415f81270e0a29ba001c007286a022400480070c5a011c8fe82bf024e50d400180a3015a00a4072829113060434006801f2962017a006c007008e4dec0b793c7002218b415f960b00e1002600380470125) (ReplayFast.packedGroup 4 0x118429592a1000a004421c8027000a002cb7d87050116002cb7d81910a56118400c940507da00ec01440118016483c04b400f80260012006c471003d002600480188017004c002800b0003000400c400b801a0054014808b0a66024c013862d098a108400f800f01120044005847100be10643ea8795003a5ad404686110981003e00a8029001a007c0498003012e009431684c50116009cb7f801b2a824774b5587d5045a04640518795055a0af400e8206801b00540498029000200640068533004e12c400f80892dfe02c4010400d8002006400a8029001e009c02f800d008a004400f808b084615c497f86130fb6207c3a686dd015a24a405182350a1e16bc2a6869704da0232006c089001a025c007805f011609ac00f4023885e14c43178442802b000400c8093002a008c00f852b0112022c9df80b100bd008e00080190006025c04980150112009c01087e3003d005600c8027002a0084073851b0046017c045801f08e24bfc21187d90fd212b424a844f011a14c49f74015804e066c295842d0116110c3168629011a147437180150f7e491caea85a480471894217965f0006025c0a28021031e00f400740018872025c000808a800f008c016821f044601040308007012e029496a40078046010410f88410052007c11187b1016e)) (q (ReplayFast.packedGroup 2 0x59cb1093652a860cfc0464007801e007c00080090016017c0458021000e14cc0b3802725fe1f643f484f726ca113c050808c800f00a4007805f003e00240108423011615c40008003012e002c01384710fc6146c9d58089016e001cab092d117ce10ec60d4007800e15f2004c011001210d4008c0050016) (q (ReplayFast.packedGroup 1 0x4c0028017004600d44a140038002001c0058003012e00240c7803280170004005801f0006025c00480890042004c0458005004e11c43f180290a66) (ReplayFast.packedGroup 0 0x138001000e0024010800b001a000c045842f0c4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33790 : (runProg 6 (evenMask 217) (s33790,get4 s33790 0) p33790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h30 h34 h38 h72 h94 h98 h103 h104
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33790 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3776,Z7405,(R u1 Z3 1)⟩,⟨Z928,Z5113,Z928,Z928⟩,⟨Z1641,Z5782,Z1641,Z1641⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z6889 u71 71),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z4764 u8 8) u72 72),(R (R (R Z7529 u34 34) u98 98) u119 119),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1092 u69 69) u117 117),Z5242,(R (R Z1092 u69 69) u117 117),(R (R Z1092 u69 69) u117 117)⟩,⟨Z2223,Z6073,Z2223,Z2223⟩,⟨(R u121 Z2981 121),(R (R Z6995 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z606,(R (R Z4838 u8 8) u72 72),(R Z7654 u99 99),Z606⟩,⟨(R Z1225 u8 8),Z5421,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2389,(R (R Z6553 u34 34) u98 98),Z2389,Z2389⟩,⟨Z3270,(R (R (R Z7130 u34 34) u71 71) u98 98),Z3270,Z3270⟩⟩,⟨⟨Z733,Z4946,(R Z7832 u119 119),Z733⟩,⟨(R u91 Z1428 91),Z5583,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2647,(R Z6774 u111 111),Z2647,Z2647⟩,⟨Z3441,Z7274,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,Z7431,(R u1 Z37 1)⟩,⟨(R u91 Z973 91),Z5153,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1818,Z5838,Z1818,Z1818⟩,⟨(R Z2884 u40 40),(R Z6912 u111 111),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z484,(R (R Z4784 u8 8) u72 72),(R Z7564 u119 119),Z484⟩,⟨(R u30 Z1109 30),Z5322,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2239,(R Z6158 u71 71),Z2239,Z2239⟩,⟨Z3077,(R Z7022 u111 111),Z3077,Z3077⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R (R Z4855 u8 8) u72 72),(R (R (R Z7735 u34 34) u98 98) u99 99),(R (R Z643 u5 5) u45 45)⟩,⟨(R Z1252 u72 72),Z5457,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2448,Z6660,Z2448,Z2448⟩,⟨Z3291,(R (R Z7168 u71 71) u119 119),Z3291,Z3291⟩⟩,⟨⟨Z784,Z5039,Z784,Z784⟩,⟨(R u30 Z1503 30),Z5646,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2663,Z6799,Z2663,Z2663⟩,⟨Z3510,(R (R Z7310 u34 34) u98 98),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,Z7470,(R u65 Z117 65)⟩,⟨Z1016,Z5173,Z1016,Z1016⟩,⟨(R u104 Z2054 104),Z5861,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u121 Z2931 121),(R (R Z6936 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z508,(R (R Z4802 u8 8) u72 72),(R Z7598 u99 99),Z508⟩,⟨Z1140,Z5366,Z1140,Z1140⟩,⟨Z2259,(R (R Z6312 u34 34) u98 98),Z2259,Z2259⟩,⟨Z3158,(R Z7047 u71 71),Z3158,Z3158⟩⟩,⟨⟨(R u30 Z679 30),(R (R Z4876 u8 8) u72 72),(R (R Z7758 u34 34) u98 98),(R u30 Z679 30)⟩,⟨(R Z1358 u94 94),Z5492,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2488,Z6718,Z2488,Z2488⟩,⟨Z3312,(R Z7206 u99 99),Z3312,Z3312⟩⟩,⟨⟨Z822,Z5076,Z822,Z822⟩,⟨(R u30 Z1521 30),Z5714,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2684,Z6826,Z2684,Z2684⟩,⟨Z3575,Z7340,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4745 u8 8) u72 72),Z7494,(R Z188 u72 72)⟩,⟨Z1038,Z5190,Z1038,Z1038⟩,⟨Z2156,Z6018,Z2156,Z2156⟩,⟨(R u57 Z2947 57),Z6964,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z565,(R (R Z4818 u8 8) u72 72),(R (R Z7625 u111 111) u119 119),Z565⟩,⟨(R Z1196 u119 119),Z5397,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z2341,Z6434,Z2341,Z2341⟩,⟨Z3211,(R Z7078 u71 71),Z3211,Z3211⟩⟩,⟨⟨Z704,(R (R Z4895 u8 8) u72 72),(R Z7784 u99 99),Z704⟩,⟨(R u91 Z1393 91),Z5520,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2585,(R Z6742 u71 71),Z2585,Z2585⟩,⟨Z3375,Z7235,Z3375,Z3375⟩⟩,⟨⟨Z901,Z5093,Z901,Z901⟩,⟨(R u91 Z1586 91),Z5757,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2771,Z6866,Z2771,Z2771⟩,⟨Z3712,(R Z7381 u119 119),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3787,Z7410,(R u1 Z10 1)⟩,⟨Z932,Z5127,Z932,Z932⟩,⟨Z1651,Z5793,Z1651,Z1651⟩,⟨Z2859,(R Z6895 u71 71),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4769 u8 8) u72 72),(R (R Z7534 u99 99) u111 111),(R u1 Z417 1)⟩,⟨Z1096,Z5272,Z1096,Z1096⟩,⟨Z2227,(R Z6084 u111 111),Z2227,Z2227⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z6999 u34 34) u98 98) u119 119),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z611,(R (R Z4843 u8 8) u72 72),Z7669,Z611⟩,⟨Z1229,Z5428,Z1229,Z1229⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R Z6558 u34 34) u98 98),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3274,(R (R (R Z7134 u34 34) u71 71) u98 98),Z3274,Z3274⟩⟩,⟨⟨Z742,Z4985,Z7837,Z742⟩,⟨(R u30 Z1450 30),Z5594,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2651,Z6778,Z2651,Z2651⟩,⟨Z3447,Z7279,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R (R Z7447 u34 34) u98 98),(R u1 Z43 1)⟩,⟨(R u91 Z982 91),Z5157,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1838,Z5845,Z1838,Z1838⟩,⟨(R u104 Z2899 104),Z6917,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z489,(R (R Z4788 u8 8) u72 72),Z7572,Z489⟩,⟨(R u30 Z1113 30),Z5333,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2243,Z6232,Z2243,Z2243⟩,⟨Z3100,(R Z7027 u111 111),Z3100,Z3100⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z4859 u8 8) u72 72),(R (R (R (R Z7739 u34 34) u98 98) u99 99) u119 119),(R (R Z666 u69 69) u109 109)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5465,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2461 u40 40),(R Z6694 u119 119),(R Z2461 u40 40),(R Z2461 u40 40)⟩,⟨Z3296,Z7185,Z3296,Z3296⟩⟩,⟨⟨(R Z798 u8 8),Z5060,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u30 Z1507 30),Z5656,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2667,Z6805,Z2667,Z2667⟩,⟨Z3521,Z7317,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3883,Z7475,(R Z162 u8 8)⟩,⟨Z1025,Z5177,Z1025,Z1025⟩,⟨(R u121 Z2100 121),Z5870,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2935 121),Z6942,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z512,(R (R Z4806 u8 8) u72 72),(R (R Z7603 u99 99) u119 119),Z512⟩,⟨(R Z1146 u94 94),Z5375,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2264,(R (R Z6362 u34 34) u98 98),Z2264,Z2264⟩,⟨Z3179,(R Z7052 u71 71),Z3179,Z3179⟩⟩,⟨⟨Z684,(R (R Z4883 u8 8) u72 72),(R (R (R Z7762 u34 34) u98 98) u111 111),Z684⟩,⟨(R u91 Z1380 91),Z5497,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u121 Z2529 121),Z6724,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3320,Z7212,Z3320,Z3320⟩⟩,⟨⟨(R Z829 u72 72),Z5081,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1554 27),Z5725,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2689,(R (R (R Z6843 u34 34) u98 98) u111 111),Z2689,Z2689⟩,⟨Z3602,(R (R Z7356 u34 34) u98 98),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4751 u8 8) u72 72),(R (R Z7502 u34 34) u98 98),(R Z193 u72 72)⟩,⟨Z1042,Z5197,Z1042,Z1042⟩,⟨(R Z2167 u98 98),(R Z6030 u71 71),(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u57 Z2951 57),Z6968,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z580,(R (R Z4823 u8 8) u72 72),(R Z7630 u119 119),Z580⟩,⟨(R (R Z1200 u71 71) u119 119),Z5402,(R (R Z1200 u71 71) u119 119),(R (R Z1200 u71 71) u119 119)⟩,⟨(R u38 Z2347 38),(R Z6442 u119 119),(R u38 Z2347 38),(R u38 Z2347 38)⟩,⟨Z3236,(R (R Z7086 u71 71) u99 99),Z3236,Z3236⟩⟩,⟨⟨Z712,(R (R Z4899 u8 8) u72 72),(R (R Z7794 u99 99) u119 119),Z712⟩,⟨(R u27 Z1398 27),Z5546,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2591 u98 98),Z6748,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3384,(R (R Z7251 u34 34) u98 98),Z3384,Z3384⟩⟩,⟨⟨Z908,Z5098,Z908,Z908⟩,⟨(R u91 Z1596 91),Z5765,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2794,Z6871,Z2794,Z2794⟩,⟨Z3729,Z7385,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,Z7419,(R u65 Z21 65)⟩,⟨Z936,Z5132,Z936,Z936⟩,⟨(R Z1655 u94 94),Z5809,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2864,(R Z6900 u71 71),Z2864,Z2864⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4775 u8 8) u72 72),Z7549,(R u65 Z443 65)⟩,⟨(R u30 Z1100 30),Z5303,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2231,Z6092,Z2231,Z2231⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7004 u99 99) u111 111),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z615,(R (R Z4847 u8 8) u72 72),Z7674,Z615⟩,⟨Z1236,Z5434,Z1236,Z1236⟩,⟨Z2435,(R (R Z6566 u34 34) u98 98),Z2435,Z2435⟩,⟨Z3278,(R (R Z7142 u71 71) u99 99),Z3278,Z3278⟩⟩,⟨⟨(R (R Z772 u71 71) u111 111),Z5018,Z7841,(R (R Z772 u71 71) u111 111)⟩,⟨Z1489,Z5613,Z1489,Z1489⟩,⟨Z2655,(R Z6784 u99 99),Z2655,Z2655⟩,⟨Z3472,(R Z7290 u119 119),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R (R (R Z7451 u34 34) u98 98) u119 119),(R u65 Z66 65)⟩,⟨Z1000,Z5161,Z1000,Z1000⟩,⟨Z1864,Z5850,Z1864,Z1864⟩,⟨Z2903,Z6926,Z2903,Z2903⟩⟩,⟨⟨Z497,(R (R Z4794 u8 8) u72 72),(R (R (R Z7588 u34 34) u98 98) u99 99),Z497⟩,⟨Z1124,Z5337,Z1124,Z1124⟩,⟨Z2248,Z6268,Z2248,Z2248⟩,⟨Z3105,Z7033,Z3105,Z3105⟩⟩,⟨⟨Z671,(R (R Z4864 u8 8) u72 72),(R (R Z7750 u34 34) u98 98),Z671⟩,⟨Z1307,Z5469,Z1307,Z1307⟩,⟨(R u104 Z2475 104),(R Z6704 u119 119),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3302,(R Z7193 u99 99),Z3302,Z3302⟩⟩,⟨⟨(R Z802 u8 8),Z5065,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u30 Z1511 30),Z5693,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2673,(R Z6813 u111 111),Z2673,Z2673⟩,⟨Z3543,Z7328,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3891,(R Z7479 u111 111),(R Z166 u8 8)⟩,⟨Z1029,Z5181,Z1029,Z1029⟩,⟨Z2130,Z5968,Z2130,Z2130⟩,⟨(R u121 Z2939 121),(R Z6950 u99 99),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4810 u8 8) u72 72),(R Z7616 u119 119),(R u91 Z544 91)⟩,⟨Z1152,Z5379,Z1152,Z1152⟩,⟨Z2268,(R Z6382 u111 111),Z2268,Z2268⟩,⟨Z3196,(R Z7061 u71 71),Z3196,Z3196⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4887 u8 8) u72 72),(R (R (R Z7766 u34 34) u98 98) u119 119),(R u30 Z688 30)⟩,⟨(R u91 Z1384 91),Z5503,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2562 u34 34),Z6730,(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3341,(R (R Z7217 u34 34) u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z862 65),Z5085,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u27 Z1564 27),Z5736,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2695,(R (R Z6847 u34 34) u98 98),Z2695,Z2695⟩,⟨Z3620,(R (R (R Z7360 u34 34) u98 98) u119 119),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4756 u8 8) u72 72),(R Z7507 u111 111),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1066 u5 5) u53 53),Z5214,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z2175,Z6046,Z2175,Z2175⟩,⟨(R u121 Z2973 121),Z6975,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z593,(R (R Z4827 u8 8) u72 72),(R (R Z7645 u34 34) u98 98),Z593⟩,⟨Z1206,Z5408,Z1206,Z1206⟩,⟨Z2371,(R (R (R Z6534 u34 34) u98 98) u99 99),Z2371,Z2371⟩,⟨(R (R Z3262 u111 111) u119 119),(R (R (R Z7097 u34 34) u71 71) u98 98),(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4903 u8 8) u72 72),Z7822,(R Z721 u94 94)⟩,⟨(R u27 Z1404 27),Z5558,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2600,(R Z6755 u99 99),Z2600,Z2600⟩,⟨Z3390,(R (R (R Z7255 u34 34) u98 98) u119 119),Z3390,Z3390⟩⟩,⟨⟨Z918,Z5102,Z918,Z918⟩,⟨Z1606,Z5772,Z1606,Z1606⟩,⟨(R (R Z2803 u102 102) u117 117),(R Z6875 u111 111),(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,⟨Z3753,(R Z7389 u111 111),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3820,(R Z7425 u99 99),(R u65 Z31 65)⟩,⟨(R u91 Z964 91),Z5137,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1786 u33 33) u39 39),Z5816,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2872,(R (R Z6907 u34 34) u98 98),Z2872,Z2872⟩⟩,⟨⟨Z462,(R (R Z4780 u8 8) u72 72),(R Z7555 u119 119),Z462⟩,⟨(R u30 Z1104 30),Z5316,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2235,(R Z6114 u71 71),Z2235,Z2235⟩,⟨Z3073,(R Z7017 u111 111),Z3073,Z3073⟩⟩,⟨⟨Z621,(R (R Z4851 u8 8) u72 72),(R Z7679 u111 111),Z621⟩,⟨Z1245,Z5443,Z1245,Z1245⟩,⟨Z2441,(R Z6590 u99 99),Z2441,Z2441⟩,⟨Z3282,(R Z7155 u71 71),Z3282,Z3282⟩⟩,⟨⟨(R (R Z776 u71 71) u111 111),Z5025,(R Z7847 u111 111),(R (R Z776 u71 71) u111 111)⟩,⟨(R Z1496 u94 94),Z5633,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2659,Z6792,Z2659,Z2659⟩,⟨Z3493,Z7301,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3864,(R Z7457 u99 99),(R u1 Z89 1)⟩,⟨Z1008,Z5165,Z1008,Z1008⟩,⟨(R u38 (R u37 Z1915 37) 38),Z5854,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R u57 Z2915 57),(R Z6930 u119 119),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z501,(R (R Z4798 u8 8) u72 72),(R (R Z7593 u34 34) u98 98),Z501⟩,⟨Z1131,Z5351,Z1131,Z1131⟩,⟨Z2255,Z6294,Z2255,Z2255⟩,⟨(R u121 Z3132 121),(R Z7040 u71 71),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z675,(R (R Z4868 u8 8) u72 72),(R (R (R Z7754 u34 34) u98 98) u111 111),Z675⟩,⟨Z1353,Z5487,Z1353,Z1353⟩,⟨(R u104 Z2479 104),Z6714,(R u104 Z2479 104),(R u104 Z2479 104)⟩,⟨Z3308,Z7199,Z3308,Z3308⟩⟩,⟨⟨Z810,Z5071,Z810,Z810⟩,⟨(R u30 Z1515 30),Z5703,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2680,Z6817,Z2680,Z2680⟩,⟨Z3550,(R (R Z7333 u34 34) u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z177,(R (R Z4737 u8 8) u72 72),Z7483,Z177⟩,⟨Z1034,Z5185,Z1034,Z1034⟩,⟨Z2144,(R (R Z5992 u34 34) u98 98),Z2144,Z2144⟩,⟨(R u121 Z2943 121),Z6956,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4814 u8 8) u72 72),(R Z7621 u119 119),(R u91 Z554 91)⟩,⟨Z1173,Z5387,Z1173,Z1173⟩,⟨Z2272,Z6402,Z2272,Z2272⟩,⟨(R Z3207 u94 94),(R (R (R Z7072 u34 34) u71 71) u98 98),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z698,(R (R Z4891 u8 8) u72 72),(R Z7778 u99 99),Z698⟩,⟨(R u91 Z1389 91),Z5513,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2571,(R Z6735 u71 71),Z2571,Z2571⟩,⟨Z3357,(R Z7225 u119 119),Z3357,Z3357⟩⟩,⟨⟨Z878,Z5089,Z878,Z878⟩,⟨(R u27 Z1572 27),Z5749,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2699,(R (R Z6854 u99 99) u119 119),Z2699,Z2699⟩,⟨Z3647,Z7377,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4760 u8 8) u72 72),(R (R Z7525 u34 34) u98 98),(R (R Z298 u69 69) u102 102)⟩,⟨Z1073,Z5226,Z1073,Z1073⟩,⟨(R Z2219 u111 111),Z6056,(R Z2219 u111 111),(R Z2219 u111 111)⟩,⟨(R u121 Z2977 121),Z6979,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z602,(R (R Z4834 u8 8) u72 72),(R (R Z7649 u34 34) u98 98),Z602⟩,⟨Z1219,Z5414,Z1219,Z1219⟩,⟨(R (R Z2379 u102 102) u109 109),(R (R Z6546 u34 34) u98 98),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨Z3266,(R Z7106 u71 71),Z3266,Z3266⟩⟩,⟨⟨Z726,Z4913,Z7827,Z726⟩,⟨(R u91 Z1424 91),Z5574,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2642 u119 119),Z6767,(R Z2642 u119 119),(R Z2642 u119 119)⟩,⟨Z3417,(R (R Z7260 u99 99) u111 111),Z3417,Z3417⟩⟩,⟨⟨Z924,Z5107,Z924,Z924⟩,⟨(R u30 Z1622 30),Z5776,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2813,(R Z6881 u119 119),Z2813,Z2813⟩,⟨Z3757,(R Z7395 u119 119),Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R Z7406 u111 111),(R u1 Z5 1)⟩,⟨Z929,Z5115,Z929,Z929⟩,⟨Z1642,Z5783,Z1642,Z1642⟩,⟨(R (R Z2830 u39 39) u53 53),(R (R (R Z6891 u34 34) u71 71) u98 98),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z4765 u8 8) u72 72),(R (R Z7530 u34 34) u98 98),(R (R Z326 u5 5) u39 39)⟩,⟨(R (R Z1093 u69 69) u117 117),Z5257,(R (R Z1093 u69 69) u117 117),(R (R Z1093 u69 69) u117 117)⟩,⟨Z2224,Z6075,Z2224,Z2224⟩,⟨(R u121 Z2982 121),(R (R (R Z6996 u34 34) u98 98) u111 111),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z608,(R (R Z4839 u8 8) u72 72),(R Z7657 u99 99),Z608⟩,⟨(R Z1226 u8 8),Z5424,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2392,(R (R Z6554 u34 34) u98 98),Z2392,Z2392⟩,⟨Z3271,(R (R (R Z7131 u34 34) u71 71) u98 98),Z3271,Z3271⟩⟩,⟨⟨Z735,Z4953,(R Z7833 u111 111),Z735⟩,⟨(R u91 Z1429 91),Z5584,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2648,Z6775,Z2648,Z2648⟩,⟨Z3443,Z7275,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R Z7432 u119 119),(R u1 Z38 1)⟩,⟨(R u91 Z977 91),Z5154,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1826,Z5839,Z1826,Z1826⟩,⟨Z2896,Z6913,Z2896,Z2896⟩⟩,⟨⟨Z485,(R (R Z4785 u8 8) u72 72),Z7565,Z485⟩,⟨(R u30 Z1110 30),Z5323,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2240,(R (R Z6162 u71 71) u119 119),Z2240,Z2240⟩,⟨Z3095,Z7023,Z3095,Z3095⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R (R Z4856 u8 8) u72 72),(R (R (R (R Z7736 u34 34) u98 98) u99 99) u111 111),(R (R Z644 u5 5) u45 45)⟩,⟨(R Z1253 u72 72),Z5458,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2451,(R Z6676 u111 111),Z2451,Z2451⟩,⟨Z3293,(R Z7169 u71 71),Z3293,Z3293⟩⟩,⟨⟨Z789,Z5043,Z789,Z789⟩,⟨(R u30 Z1504 30),Z5648,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2664,Z6800,Z2664,Z2664⟩,⟨Z3512,(R Z7311 u99 99),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z3880,Z7471,(R (R Z139 u71 71) u99 99)⟩,⟨Z1018,Z5174,Z1018,Z1018⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z5862,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u121 Z2932 121),(R Z6937 u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z509,(R (R Z4803 u8 8) u72 72),(R Z7599 u99 99),Z509⟩,⟨(R Z1142 u94 94),Z5369,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2260,Z6328,Z2260,Z2260⟩,⟨(R u30 Z3173 30),(R (R Z7048 u71 71) u111 111),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R u30 Z681 30),(R (R Z4879 u8 8) u72 72),(R (R (R Z7759 u34 34) u98 98) u111 111),(R u30 Z681 30)⟩,⟨(R u27 Z1377 27),Z5493,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u57 Z2490 57),Z6719,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3314,Z7208,Z3314,Z3314⟩⟩,⟨⟨(R Z825 u72 72),Z5077,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u30 Z1525 30),Z5721,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2686,(R (R (R Z6839 u34 34) u98 98) u99 99),Z2686,Z2686⟩,⟨Z3579,(R Z7341 u119 119),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4747 u8 8) u72 72),(R Z7496 u111 111),(R Z189 u72 72)⟩,⟨Z1039,Z5191,Z1039,Z1039⟩,⟨Z2162,Z6020,Z2162,Z2162⟩,⟨(R u57 Z2948 57),Z6965,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z570,(R (R Z4819 u8 8) u72 72),Z7627,Z570⟩,⟨(R (R Z1197 u71 71) u119 119),Z5399,(R (R Z1197 u71 71) u119 119),(R (R Z1197 u71 71) u119 119)⟩,⟨Z2342,Z6436,Z2342,Z2342⟩,⟨Z3219,(R Z7079 u71 71),Z3219,Z3219⟩⟩,⟨⟨Z706,(R (R Z4896 u8 8) u72 72),(R Z7786 u99 99),Z706⟩,⟨Z1394,Z5537,Z1394,Z1394⟩,⟨(R Z2588 u98 98),(R (R Z6743 u71 71) u111 111),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3376,(R Z7236 u119 119),Z3376,Z3376⟩⟩,⟨⟨Z904,Z5095,Z904,Z904⟩,⟨(R u91 Z1590 91),Z5758,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2775 u53 53),(R Z6867 u119 119),(R Z2775 u53 53),(R Z2775 u53 53)⟩,⟨Z3718,Z7382,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3792,(R (R Z7413 u34 34) u98 98),(R u1 Z15 1)⟩,⟨Z933,Z5128,Z933,Z933⟩,⟨Z1652,Z5798,Z1652,Z1652⟩,⟨Z2860,(R (R Z6896 u71 71) u111 111),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4770 u8 8) u72 72),(R Z7536 u99 99),(R u65 Z434 65)⟩,⟨(R u30 Z1097 30),Z5293,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2228,Z6086,Z2228,Z2228⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7000 u34 34) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z612,(R (R Z4844 u8 8) u72 72),Z7670,Z612⟩,⟨Z1231,Z5430,Z1231,Z1231⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z6560 u34 34) u98 98),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3275,(R (R (R (R Z7135 u34 34) u71 71) u98 98) u119 119),Z3275,Z3275⟩⟩,⟨⟨Z751,Z5013,(R Z7838 u119 119),Z751⟩,⟨(R u30 Z1455 30),Z5598,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2652,Z6780,Z2652,Z2652⟩,⟨Z3449,Z7280,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R (R (R Z7448 u34 34) u98 98) u111 111),(R u65 Z62 65)⟩,⟨Z985,Z5158,Z985,Z985⟩,⟨(R u104 Z1861 104),Z5847,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2900,(R (R Z6922 u34 34) u98 98),Z2900,Z2900⟩⟩,⟨⟨Z491,(R (R Z4789 u8 8) u72 72),(R Z7573 u111 111),Z491⟩,⟨Z1114,Z5334,Z1114,Z1114⟩,⟨Z2244,Z6244,Z2244,Z2244⟩,⟨Z3101,(R Z7028 u111 111),Z3101,Z3101⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z4861 u8 8) u72 72),(R (R (R Z7740 u34 34) u98 98) u99 99),(R (R Z668 u69 69) u109 109)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5466,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u104 Z2472 104),Z6698,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3297,Z7188,Z3297,Z3297⟩⟩,⟨⟨(R Z799 u8 8),Z5061,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u30 Z1508 30),Z5667,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2668,Z6806,Z2668,Z2668⟩,⟨Z3522,Z7320,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3884,Z7476,(R Z163 u8 8)⟩,⟨Z1026,Z5178,Z1026,Z1026⟩,⟨(R u121 Z2106 121),Z5954,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2936 121),Z6945,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4807 u8 8) u72 72),Z7612,(R u27 Z518 27)⟩,⟨(R Z1147 u94 94),Z5376,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2265,(R (R Z6364 u34 34) u98 98),Z2265,Z2265⟩,⟨Z3186,(R Z7054 u71 71),Z3186,Z3186⟩⟩,⟨⟨(R u30 Z685 30),(R (R Z4884 u8 8) u72 72),(R (R Z7763 u34 34) u98 98),(R u30 Z685 30)⟩,⟨(R u91 Z1381 91),Z5498,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2537 u97 97) u117 117),Z6725,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3321,(R Z7213 u119 119),Z3321,Z3321⟩⟩,⟨⟨Z830,Z5082,Z830,Z830⟩,⟨(R u27 Z1558 27),Z5729,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2691,(R (R Z6844 u34 34) u98 98),Z2691,Z2691⟩,⟨Z3604,(R (R (R Z7357 u34 34) u98 98) u111 111),Z3604,Z3604⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4752 u8 8) u72 72),(R Z7503 u99 99),Z247⟩,⟨Z1044,Z5204,Z1044,Z1044⟩,⟨(R Z2168 u98 98),Z6038,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2952 57),(R Z6969 u119 119),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z583,(R (R Z4824 u8 8) u72 72),Z7631,Z583⟩,⟨Z1201,Z5403,Z1201,Z1201⟩,⟨Z2348,(R (R Z6454 u34 34) u98 98),Z2348,Z2348⟩,⟨(R (R Z3258 u111 111) u119 119),(R (R Z7090 u71 71) u111 111),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨Z715,(R (R Z4900 u8 8) u72 72),(R Z7818 u111 111),Z715⟩,⟨(R u27 Z1401 27),Z5548,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2592 u98 98),Z6750,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3385,(R (R (R Z7252 u34 34) u98 98) u111 111),Z3385,Z3385⟩⟩,⟨⟨Z909,Z5099,Z909,Z909⟩,⟨(R u91 Z1597 91),Z5768,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2797,(R Z6872 u119 119),Z2797,Z2797⟩,⟨Z3743,(R Z7386 u119 119),Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,Z7420,(R u65 Z22 65)⟩,⟨(R u27 Z941 27),Z5134,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1656 u94 94),Z5811,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2866,Z6901,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4776 u8 8) u72 72),(R Z7550 u119 119),(R u65 Z450 65)⟩,⟨Z1101,Z5313,Z1101,Z1101⟩,⟨Z2232,(R Z6094 u119 119),Z2232,Z2232⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7005 u99 99),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z616,(R (R Z4848 u8 8) u72 72),Z7675,Z616⟩,⟨Z1238,Z5436,Z1238,Z1238⟩,⟨Z2436,(R (R Z6568 u34 34) u98 98),Z2436,Z2436⟩,⟨Z3279,(R Z7152 u71 71),Z3279,Z3279⟩⟩,⟨⟨(R Z773 u111 111),Z5021,(R Z7842 u119 119),(R Z773 u111 111)⟩,⟨Z1493,Z5623,Z1493,Z1493⟩,⟨Z2656,Z6789,Z2656,Z2656⟩,⟨Z3475,Z7295,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R (R Z7452 u34 34) u98 98),(R u65 Z67 65)⟩,⟨Z1001,Z5162,Z1001,Z1001⟩,⟨(R (R Z1868 u98 98) u99 99),Z5851,(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,⟨(R u104 Z2904 104),(R Z6927 u111 111),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z498,(R (R Z4795 u8 8) u72 72),(R (R Z7590 u34 34) u98 98),Z498⟩,⟨Z1125,Z5338,Z1125,Z1125⟩,⟨Z2252,Z6272,Z2252,Z2252⟩,⟨(R u57 Z3106 57),(R Z7037 u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z672,(R (R Z4865 u8 8) u72 72),(R (R Z7751 u34 34) u98 98),Z672⟩,⟨(R u30 Z1324 30),Z5470,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u104 Z2476 104),Z6706,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3303,Z7195,Z3303,Z3303⟩⟩,⟨⟨(R Z803 u8 8),Z5066,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u30 Z1512 30),Z5695,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2675,Z6814,Z2675,Z2675⟩,⟨Z3545,Z7329,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4734 u8 8) u72 72),(R Z7480 u111 111),(R Z167 u8 8)⟩,⟨Z1031,Z5182,Z1031,Z1031⟩,⟨(R Z2139 u34 34),Z5974,(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨(R u121 Z2940 121),Z6952,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4811 u8 8) u72 72),Z7617,(R u91 Z546 91)⟩,⟨Z1158,Z5382,Z1158,Z1158⟩,⟨Z2269,Z6390,Z2269,Z2269⟩,⟨Z3198,(R Z7065 u71 71),Z3198,Z3198⟩⟩,⟨⟨Z689,(R (R Z4888 u8 8) u72 72),(R (R Z7767 u34 34) u98 98),Z689⟩,⟨(R u91 Z1385 91),Z5505,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2563,(R Z6731 u71 71),Z2563,Z2563⟩,⟨Z3351,(R Z7218 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z866 65),Z5086,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1566 27),Z5737,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2696,(R Z6849 u99 99),Z2696,Z2696⟩,⟨Z3642,(R (R Z7361 u34 34) u98 98),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4757 u8 8) u72 72),Z7509,(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1067 u5 5) u53 53),Z5215,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z2193,Z6050,Z2193,Z2193⟩,⟨(R u121 Z2974 121),Z6976,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z596,(R (R Z4828 u8 8) u72 72),(R (R Z7646 u34 34) u98 98),Z596⟩,⟨Z1208,Z5409,Z1208,Z1208⟩,⟨Z2374,(R (R (R Z6536 u34 34) u98 98) u99 99),Z2374,Z2374⟩,⟨(R (R Z3263 u111 111) u119 119),(R (R Z7102 u71 71) u111 111),(R (R Z3263 u111 111) u119 119),(R (R Z3263 u111 111) u119 119)⟩⟩,⟨⟨(R Z722 u94 94),Z4907,(R Z7823 u111 111),(R Z722 u94 94)⟩,⟨(R u91 Z1421 91),Z5562,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2616,Z6757,Z2616,Z2616⟩,⟨Z3412,(R (R Z7256 u34 34) u98 98),Z3412,Z3412⟩⟩,⟨⟨Z920,Z5103,Z920,Z920⟩,⟨(R u30 Z1617 30),Z5773,(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨(R (R Z2804 u102 102) u117 117),(R (R Z6876 u111 111) u119 119),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,⟨Z3754,(R (R Z7390 u111 111) u119 119),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3821,Z7427,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u91 Z967 91),Z5144,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1787 u33 33) u39 39),Z5818,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2874,(R Z6908 u99 99),Z2874,Z2874⟩⟩,⟨⟨Z480,(R (R Z4781 u8 8) u72 72),Z7556,Z480⟩,⟨(R u30 Z1106 30),Z5317,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2236,(R Z6118 u71 71),Z2236,Z2236⟩,⟨Z3074,Z7018,Z3074,Z3074⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4852 u8 8) u72 72),(R Z7683 u119 119),(R Z639 u5 5)⟩,⟨(R Z1248 u72 72),Z5450,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2442,(R Z6636 u111 111),Z2442,Z2442⟩,⟨Z3283,(R Z7159 u71 71),Z3283,Z3283⟩⟩,⟨⟨Z777,Z5026,(R Z7849 u119 119),Z777⟩,⟨(R Z1498 u94 94),Z5636,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2660,Z6794,Z2660,Z2660⟩,⟨Z3495,(R Z7302 u111 111),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R Z7458 u99 99),(R u1 Z92 1)⟩,⟨Z1011,Z5169,Z1011,Z1011⟩,⟨(R u104 (R u103 Z2042 103) 104),Z5857,(R u104 (R u103 Z2042 103) 104),(R u104 (R u103 Z2042 103) 104)⟩,⟨(R u57 Z2916 57),Z6931,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z504,(R (R Z4799 u8 8) u72 72),(R (R Z7594 u34 34) u98 98),Z504⟩,⟨Z1133,Z5353,Z1133,Z1133⟩,⟨Z2256,(R (R Z6309 u34 34) u98 98),Z2256,Z2256⟩,⟨(R u121 Z3138 121),(R (R (R Z7043 u34 34) u71 71) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z676,(R (R Z4869 u8 8) u72 72),(R (R Z7755 u34 34) u98 98),Z676⟩,⟨(R Z1354 u94 94),Z5489,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2480,Z6715,Z2480,Z2480⟩,⟨Z3309,(R Z7200 u119 119),Z3309,Z3309⟩⟩,⟨⟨Z815,Z5072,Z815,Z815⟩,⟨(R u30 Z1517 30),Z5705,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2681,(R (R Z6819 u34 34) u98 98),Z2681,Z2681⟩,⟨Z3564,Z7336,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z181,(R (R Z4738 u8 8) u72 72),(R Z7486 u119 119),Z181⟩,⟨Z1035,Z5187,Z1035,Z1035⟩,⟨Z2147,(R Z6012 u111 111),Z2147,Z2147⟩,⟨(R u121 Z2944 121),Z6959,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4815 u8 8) u72 72),Z7622,(R u91 Z555 91)⟩,⟨Z1175,Z5390,Z1175,Z1175⟩,⟨Z2274,(R (R Z6410 u34 34) u98 98),Z2274,Z2274⟩,⟨(R Z3208 u94 94),(R (R Z7073 u71 71) u99 99),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z699,(R (R Z4892 u8 8) u72 72),(R Z7779 u99 99),Z699⟩,⟨(R u91 Z1390 91),Z5514,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2574,(R (R (R Z6738 u34 34) u71 71) u98 98),Z2574,Z2574⟩,⟨Z3359,(R (R Z7228 u34 34) u98 98),Z3359,Z3359⟩⟩,⟨⟨Z883,Z5090,Z883,Z883⟩,⟨(R u91 Z1580 91),Z5751,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2753,Z6863,Z2753,Z2753⟩,⟨Z3649,(R Z7378 u111 111),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4761 u8 8) u72 72),(R (R (R Z7526 u34 34) u98 98) u111 111),(R (R Z321 u5 5) u8 8)⟩,⟨Z1079,Z5228,Z1079,Z1079⟩,⟨(R Z2220 u99 99),(R (R Z6062 u34 34) u98 98),(R Z2220 u99 99),(R Z2220 u99 99)⟩,⟨(R u121 Z2978 121),(R Z6980 u119 119),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z603,(R (R Z4835 u8 8) u72 72),(R (R (R Z7650 u34 34) u98 98) u119 119),Z603⟩,⟨(R Z1222 u8 8),Z5415,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2380 u102 102) u109 109),(R (R Z6548 u34 34) u98 98),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨Z3267,(R (R (R Z7108 u34 34) u71 71) u98 98),Z3267,Z3267⟩⟩,⟨⟨Z728,Z4914,(R Z7828 u119 119),Z728⟩,⟨(R u91 Z1425 91),Z5577,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2644 u99 99),(R (R Z6769 u34 34) u98 98),(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3418,(R Z7262 u99 99),Z3418,Z3418⟩⟩,⟨⟨Z925,Z5108,Z925,Z925⟩,⟨Z1626,Z5779,Z1626,Z1626⟩,⟨Z2815,Z6882,Z2815,Z2815⟩,⟨Z3758,Z7398,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3784,Z7408,(R u1 Z6 1)⟩,⟨Z930,Z5116,Z930,Z930⟩,⟨Z1649,Z5785,Z1649,Z1649⟩,⟨(R Z2831 u39 39),(R (R Z6892 u71 71) u99 99),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z406,(R (R Z4766 u8 8) u72 72),(R Z7532 u99 99),Z406⟩,⟨(R (R Z1094 u69 69) u117 117),Z5261,(R (R Z1094 u69 69) u117 117),(R (R Z1094 u69 69) u117 117)⟩,⟨Z2225,Z6076,Z2225,Z2225⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6997 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z609,(R (R Z4840 u8 8) u72 72),Z7667,Z609⟩,⟨(R Z1227 u8 8),Z5425,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2401,(R (R Z6555 u34 34) u98 98),Z2401,Z2401⟩,⟨Z3272,(R (R (R (R Z7132 u34 34) u71 71) u98 98) u111 111),Z3272,Z3272⟩⟩,⟨⟨Z737,Z4957,(R Z7834 u111 111),Z737⟩,⟨(R u91 Z1430 91),Z5587,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2649,Z6776,Z2649,Z2649⟩,⟨Z3445,(R Z7276 u119 119),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3828,(R (R (R Z7444 u34 34) u98 98) u99 99),(R u1 Z40 1)⟩,⟨(R u91 Z979 91),Z5155,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1827,Z5840,Z1827,Z1827⟩,⟨(R u104 Z2897 104),(R Z6915 u119 119),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z486,(R (R Z4786 u8 8) u72 72),(R (R Z7568 u34 34) u98 98),Z486⟩,⟨Z1111,Z5326,Z1111,Z1111⟩,⟨Z2241,(R Z6166 u71 71),Z2241,Z2241⟩,⟨Z3097,(R Z7025 u119 119),Z3097,Z3097⟩⟩,⟨⟨Z647,(R (R Z4857 u8 8) u72 72),(R (R (R Z7737 u34 34) u98 98) u99 99),Z647⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5460,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2454,Z6690,Z2454,Z2454⟩,⟨Z3294,(R (R Z7178 u34 34) u98 98),Z3294,Z3294⟩⟩,⟨⟨Z790,Z5051,Z790,Z790⟩,⟨(R u30 Z1505 30),Z5649,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2665,(R Z6801 u111 111),Z2665,Z2665⟩,⟨Z3517,Z7313,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3881,(R Z7472 u119 119),Z141⟩,⟨Z1021,Z5175,Z1021,Z1021⟩,⟨(R u57 Z2067 57),Z5863,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2933 121),Z6939,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z510,(R (R Z4804 u8 8) u72 72),(R Z7601 u99 99),Z510⟩,⟨(R Z1143 u94 94),Z5370,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2261,Z6350,Z2261,Z2261⟩,⟨(R u30 Z3174 30),(R Z7049 u71 71),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z682,(R (R Z4881 u8 8) u72 72),(R (R (R Z7760 u34 34) u98 98) u111 111),Z682⟩,⟨(R u91 Z1378 91),Z5494,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2516 121),(R (R Z6721 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3315,Z7209,Z3315,Z3315⟩⟩,⟨⟨(R Z827 u72 72),Z5078,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u30 Z1526 30),Z5723,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2687,(R (R Z6841 u34 34) u98 98),Z2687,Z2687⟩,⟨Z3589,(R (R (R Z7353 u34 34) u98 98) u99 99),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4749 u8 8) u72 72),Z7497,(R Z190 u72 72)⟩,⟨Z1040,Z5192,Z1040,Z1040⟩,⟨(R Z2164 u98 98),(R Z6022 u119 119),(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R u57 Z2949 57),(R Z6966 u111 111),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z576,(R (R Z4821 u8 8) u72 72),(R Z7628 u119 119),Z576⟩,⟨(R (R Z1198 u71 71) u119 119),Z5400,(R (R Z1198 u71 71) u119 119),(R (R Z1198 u71 71) u119 119)⟩,⟨(R u38 Z2343 38),Z6438,(R u38 Z2343 38),(R u38 Z2343 38)⟩,⟨Z3233,(R Z7082 u71 71),Z3233,Z3233⟩⟩,⟨⟨Z708,(R (R Z4897 u8 8) u72 72),(R (R Z7788 u99 99) u111 111),Z708⟩,⟨(R u27 Z1395 27),Z5542,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2589,(R Z6744 u71 71),Z2589,Z2589⟩,⟨Z3378,(R (R (R Z7248 u34 34) u98 98) u99 99),Z3378,Z3378⟩⟩,⟨⟨Z905,Z5096,Z905,Z905⟩,⟨(R u91 Z1591 91),Z5761,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2790,(R Z6869 u111 111),Z2790,Z2790⟩,⟨Z3719,(R Z7383 u111 111),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3794,Z7417,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z934,Z5129,Z934,Z934⟩,⟨(R Z1653 u94 94),Z5799,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2861,(R Z6897 u71 71),Z2861,Z2861⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4772 u8 8) u72 72),Z7546,(R u65 Z437 65)⟩,⟨Z1098,Z5294,Z1098,Z1098⟩,⟨Z2229,Z6088,Z2229,Z2229⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7002 u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z613,(R (R Z4845 u8 8) u72 72),(R Z7671 u119 119),Z613⟩,⟨Z1232,Z5431,Z1232,Z1232⟩,⟨(R Z2407 u39 39),(R (R (R Z6561 u34 34) u98 98) u119 119),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3276,(R (R (R Z7136 u34 34) u71 71) u98 98),Z3276,Z3276⟩⟩,⟨⟨Z753,Z5014,Z7839,Z753⟩,⟨Z1473,Z5601,Z1473,Z1473⟩,⟨Z2653,Z6781,Z2653,Z2653⟩,⟨Z3469,(R Z7283 u111 111),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R (R Z7449 u34 34) u98 98),(R u65 Z63 65)⟩,⟨Z989,Z5159,Z989,Z989⟩,⟨(R u104 Z1862 104),Z5848,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u104 Z2901 104),(R Z6923 u99 99),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z495,(R (R Z4792 u8 8) u72 72),Z7574,Z495⟩,⟨(R u30 Z1115 30),Z5335,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2245,Z6248,Z2245,Z2245⟩,⟨Z3102,(R (R Z7029 u111 111) u119 119),Z3102,Z3102⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z4862 u8 8) u72 72),(R (R Z7748 u34 34) u98 98),(R (R Z669 u69 69) u109 109)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5467,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2473,Z6700,Z2473,Z2473⟩,⟨Z3299,Z7190,Z3299,Z3299⟩⟩,⟨⟨Z800,Z5062,Z800,Z800⟩,⟨(R u30 Z1509 30),Z5688,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2670,(R (R Z6808 u34 34) u98 98),Z2670,Z2670⟩,⟨Z3524,(R (R Z7322 u34 34) u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3885,(R Z7477 u119 119),(R Z164 u8 8)⟩,⟨Z1027,Z5179,Z1027,Z1027⟩,⟨(R (R Z2112 u97 97) u109 109),(R Z5958 u71 71),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u121 Z2937 121),Z6946,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4808 u8 8) u72 72),Z7614,(R u27 Z531 27)⟩,⟨Z1148,Z5377,Z1148,Z1148⟩,⟨Z2266,(R Z6366 u99 99),Z2266,Z2266⟩,⟨Z3187,(R Z7055 u71 71),Z3187,Z3187⟩⟩,⟨⟨Z686,(R (R Z4885 u8 8) u72 72),(R (R (R Z7764 u34 34) u98 98) u119 119),Z686⟩,⟨(R u91 Z1382 91),Z5500,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2541,(R Z6726 u111 111),Z2541,Z2541⟩,⟨Z3326,Z7214,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z836 1),Z5083,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u27 Z1559 27),Z5734,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2693,(R (R Z6845 u34 34) u98 98),Z2693,Z2693⟩,⟨Z3613,(R (R Z7358 u34 34) u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u38 Z267 38),(R (R Z4753 u8 8) u72 72),Z7505,(R u38 Z267 38)⟩,⟨(R Z1063 u5 5),Z5208,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R Z2169 u98 98),Z6040,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R u57 Z2954 57),Z6970,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z589,(R (R Z4825 u8 8) u72 72),(R Z7632 u119 119),Z589⟩,⟨Z1202,Z5404,Z1202,Z1202⟩,⟨(R Z2352 u45 45),(R (R Z6456 u34 34) u98 98),(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨(R Z3259 u119 119),(R Z7092 u71 71),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4901 u8 8) u72 72),Z7820,(R Z718 u94 94)⟩,⟨(R u27 Z1402 27),Z5552,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2593 u98 98),Z6752,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3386,(R (R Z7253 u34 34) u98 98),Z3386,Z3386⟩⟩,⟨⟨Z911,Z5100,Z911,Z911⟩,⟨(R u91 Z1598 91),Z5770,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2800 u102 102) u117 117),Z6873,(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,⟨Z3750,Z7387,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R Z7421 u119 119),(R u65 Z25 65)⟩,⟨(R u27 Z945 27),Z5135,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1658 u94 94),Z5812,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2868,Z6902,Z2868,Z2868⟩⟩,⟨⟨Z455,(R (R Z4777 u8 8) u72 72),(R Z7552 u111 111),Z455⟩,⟨Z1102,Z5314,Z1102,Z1102⟩,⟨Z2233,Z6098,Z2233,Z2233⟩,⟨Z3052,(R Z7008 u99 99),Z3052,Z3052⟩⟩,⟨⟨Z617,(R (R Z4849 u8 8) u72 72),(R Z7676 u119 119),Z617⟩,⟨Z1240,Z5438,Z1240,Z1240⟩,⟨Z2438,(R Z6580 u99 99),Z2438,Z2438⟩,⟨Z3280,(R (R Z7153 u71 71) u111 111),Z3280,Z3280⟩⟩,⟨⟨(R (R Z774 u71 71) u111 111),Z5022,(R Z7845 u111 111),(R (R Z774 u71 71) u111 111)⟩,⟨(R Z1494 u94 94),Z5628,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2657,Z6790,Z2657,Z2657⟩,⟨Z3489,(R (R Z7297 u34 34) u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R Z7455 u99 99),(R u65 Z69 65)⟩,⟨Z1002,Z5163,Z1002,Z1002⟩,⟨(R u38 (R u37 Z1913 37) 38),Z5852,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R u104 Z2905 104),Z6928,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z499,(R (R Z4796 u8 8) u72 72),(R (R Z7591 u34 34) u98 98),Z499⟩,⟨Z1127,Z5339,Z1127,Z1127⟩,⟨Z2253,(R Z6276 u111 111),Z2253,Z2253⟩,⟨(R u57 Z3112 57),(R Z7038 u71 71),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z673,(R (R Z4866 u8 8) u72 72),(R (R (R Z7752 u34 34) u98 98) u119 119),Z673⟩,⟨Z1331,Z5476,Z1331,Z1331⟩,⟨Z2477,(R Z6710 u119 119),Z2477,Z2477⟩,⟨Z3305,Z7196,Z3305,Z3305⟩⟩,⟨⟨Z806,Z5067,Z806,Z806⟩,⟨(R u30 Z1513 30),Z5696,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2676,Z6815,Z2676,Z2676⟩,⟨Z3546,(R Z7330 u119 119),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4735 u8 8) u72 72),(R (R Z7481 u111 111) u119 119),Z175⟩,⟨Z1032,Z5183,Z1032,Z1032⟩,⟨Z2140,Z5978,Z2140,Z2140⟩,⟨(R u121 Z2941 121),Z6953,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4812 u8 8) u72 72),Z7619,(R u91 Z548 91)⟩,⟨Z1164,Z5383,Z1164,Z1164⟩,⟨Z2270,(R Z6394 u119 119),Z2270,Z2270⟩,⟨Z3201,(R Z7068 u71 71),Z3201,Z3201⟩⟩,⟨⟨(R u30 Z690 30),(R (R Z4889 u8 8) u72 72),(R (R (R Z7768 u34 34) u98 98) u119 119),(R u30 Z690 30)⟩,⟨(R u91 Z1387 91),Z5506,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2565 u34 34),(R Z6733 u71 71),(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3352,Z7220,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z868 65),Z5087,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u27 Z1570 27),Z5741,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2697,(R Z6850 u99 99),Z2697,Z2697⟩,⟨Z3644,(R Z7366 u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4758 u8 8) u72 72),(R (R (R Z7522 u34 34) u98 98) u99 99),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1068 u5 5) u53 53),Z5221,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z2200,Z6052,Z2200,Z2200⟩,⟨(R u121 Z2975 121),(R Z6977 u111 111),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z598,(R (R Z4832 u8 8) u72 72),(R (R (R Z7647 u34 34) u98 98) u111 111),Z598⟩,⟨Z1210,Z5410,Z1210,Z1210⟩,⟨(R (R Z2376 u102 102) u109 109),(R (R Z6542 u34 34) u98 98),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨Z3264,(R Z7103 u71 71),Z3264,Z3264⟩⟩,⟨⟨(R Z723 u94 94),Z4908,(R Z7824 u111 111),(R Z723 u94 94)⟩,⟨(R u91 Z1422 91),Z5568,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2619,Z6761,Z2619,Z2619⟩,⟨Z3413,(R Z7258 u99 99),Z3413,Z3413⟩⟩,⟨⟨Z922,Z5104,Z922,Z922⟩,⟨(R u30 Z1620 30),Z5774,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2805 u102 102),Z6878,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3755,Z7392,Z3755,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3823,Z7428,Z35⟩,⟨(R u91 Z970 91),Z5151,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5820,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2877,Z6910,Z2877,Z2877⟩⟩,⟨⟨Z481,(R (R Z4782 u8 8) u72 72),(R Z7558 u111 111),Z481⟩,⟨Z1107,Z5320,Z1107,Z1107⟩,⟨Z2237,(R (R (R Z6130 u34 34) u71 71) u98 98),Z2237,Z2237⟩,⟨Z3075,(R Z7020 u119 119),Z3075,Z3075⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R (R Z4853 u8 8) u72 72),(R Z7685 u119 119),(R (R Z640 u5 5) u45 45)⟩,⟨(R Z1250 u72 72),Z5451,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2445,Z6640,Z2445,Z2445⟩,⟨Z3284,(R (R Z7164 u71 71) u111 111),Z3284,Z3284⟩⟩,⟨⟨Z781,Z5029,(R Z7851 u119 119),Z781⟩,⟨(R u30 Z1501 30),Z5637,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2661,(R (R Z6796 u34 34) u98 98),Z2661,Z2661⟩,⟨Z3496,Z7303,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,Z7468,(R u1 Z101 1)⟩,⟨Z1014,Z5171,Z1014,Z1014⟩,⟨(R u104 (R u103 Z2043 103) 104),Z5859,(R u104 (R u103 Z2043 103) 104),(R u104 (R u103 Z2043 103) 104)⟩,⟨(R u57 Z2917 57),Z6933,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z506,(R (R Z4800 u8 8) u72 72),(R (R (R Z7595 u34 34) u98 98) u119 119),Z506⟩,⟨Z1134,Z5361,Z1134,Z1134⟩,⟨Z2257,(R (R Z6310 u34 34) u98 98),Z2257,Z2257⟩,⟨(R u121 Z3144 121),(R (R Z7044 u71 71) u99 99),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u30 Z677 30),(R (R Z4872 u8 8) u72 72),(R (R Z7756 u34 34) u98 98),(R u30 Z677 30)⟩,⟨(R Z1355 u94 94),Z5490,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u104 Z2481 104),Z6716,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3310,Z7201,Z3310,Z3310⟩⟩,⟨⟨Z816,Z5073,Z816,Z816⟩,⟨(R u30 Z1518 30),Z5709,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2682,Z6822,Z2682,Z2682⟩,⟨Z3568,Z7337,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4742 u8 8) u72 72),(R (R Z7491 u34 34) u98 98),Z182⟩,⟨Z1036,Z5188,Z1036,Z1036⟩,⟨Z2150,Z6014,Z2150,Z2150⟩,⟨(R u121 Z2945 121),(R (R Z6961 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4816 u8 8) u72 72),(R Z7623 u111 111),(R u91 Z557 91)⟩,⟨Z1176,Z5391,Z1176,Z1176⟩,⟨Z2275,Z6424,Z2275,Z2275⟩,⟨(R Z3209 u94 94),(R Z7075 u71 71),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z701,(R (R Z4893 u8 8) u72 72),(R (R Z7780 u99 99) u119 119),Z701⟩,⟨(R u91 Z1391 91),Z5515,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2578,(R (R Z6739 u71 71) u99 99),Z2578,Z2578⟩,⟨Z3372,Z7231,Z3372,Z3372⟩⟩,⟨⟨Z896,Z5091,Z896,Z896⟩,⟨(R u91 Z1584 91),Z5753,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2764,(R Z6864 u111 111),Z2764,Z2764⟩,⟨Z3651,Z7379,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z4762 u8 8) u72 72),(R (R Z7527 u34 34) u98 98),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R Z1089 u69 69),Z5231,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨(R (R Z2221 u99 99) u111 111),(R (R Z6064 u34 34) u98 98),(R (R Z2221 u99 99) u111 111),(R (R Z2221 u99 99) u111 111)⟩,⟨(R u121 Z2979 121),(R (R (R Z6992 u34 34) u98 98) u99 99),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z604,(R (R Z4836 u8 8) u72 72),(R (R Z7651 u34 34) u98 98),Z604⟩,⟨Z1223,Z5417,Z1223,Z1223⟩,⟨(R Z2381 u102 102),(R (R (R Z6550 u34 34) u98 98) u111 111),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3268,(R Z7114 u71 71),Z3268,Z3268⟩⟩,⟨⟨Z729,Z4918,(R Z7830 u119 119),Z729⟩,⟨(R u91 Z1426 91),Z5578,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2645 u99 99) u119 119),Z6772,(R (R Z2645 u99 99) u119 119),(R (R Z2645 u99 99) u119 119)⟩,⟨Z3432,Z7272,Z3432,Z3432⟩⟩,⟨⟨Z926,Z5111,Z926,Z926⟩,⟨Z1631,Z5780,Z1631,Z1631⟩,⟨Z2824,(R Z6884 u71 71),Z2824,Z2824⟩,⟨Z3762,Z7399,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3786,(R Z7409 u119 119),(R u1 Z9 1)⟩,⟨Z931,Z5119,Z931,Z931⟩,⟨Z1650,Z5789,Z1650,Z1650⟩,⟨(R (R Z2832 u39 39) u53 53),(R Z6894 u71 71),(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4767 u8 8) u72 72),(R Z7533 u99 99),(R u1 Z411 1)⟩,⟨Z1095,Z5264,Z1095,Z1095⟩,⟨Z2226,Z6080,Z2226,Z2226⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6998 u34 34) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z610,(R (R Z4842 u8 8) u72 72),(R Z7668 u111 111),Z610⟩,⟨Z1228,Z5426,Z1228,Z1228⟩,⟨(R (R Z2403 u39 39) u45 45),(R (R Z6556 u34 34) u98 98),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3273,(R (R (R Z7133 u34 34) u71 71) u98 98),Z3273,Z3273⟩⟩,⟨⟨Z739,Z4982,(R Z7836 u111 111),Z739⟩,⟨Z1447,Z5591,Z1447,Z1447⟩,⟨Z2650,(R Z6777 u119 119),Z2650,Z2650⟩,⟨Z3446,(R Z7278 u111 111),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R (R Z7446 u34 34) u98 98),(R u1 Z41 1)⟩,⟨(R u91 Z980 91),Z5156,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1828,Z5843,Z1828,Z1828⟩,⟨Z2898,Z6916,Z2898,Z2898⟩⟩,⟨⟨Z488,(R (R Z4787 u8 8) u72 72),Z7571,Z488⟩,⟨(R u30 Z1112 30),Z5330,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2242,(R (R Z6194 u34 34) u98 98),Z2242,Z2242⟩,⟨Z3099,Z7026,Z3099,Z3099⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4858 u8 8) u72 72),(R (R (R Z7738 u34 34) u98 98) u99 99),(R Z665 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5462,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2459 u40 40),Z6692,(R Z2459 u40 40),(R Z2459 u40 40)⟩,⟨Z3295,Z7182,Z3295,Z3295⟩⟩,⟨⟨Z796,Z5058,Z796,Z796⟩,⟨(R u30 Z1506 30),Z5651,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2666,(R Z6804 u119 119),Z2666,Z2666⟩,⟨Z3519,(R Z7315 u111 111),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z161,Z3882,(R Z7474 u111 111),Z161⟩,⟨Z1022,Z5176,Z1022,Z1022⟩,⟨(R u121 Z2093 121),Z5865,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2934 121),Z6940,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z511,(R (R Z4805 u8 8) u72 72),(R Z7602 u99 99),Z511⟩,⟨(R Z1145 u94 94),Z5372,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2263,Z6354,Z2263,Z2263⟩,⟨(R u30 Z3178 30),(R Z7050 u71 71),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨(R u30 Z683 30),(R (R Z4882 u8 8) u72 72),(R (R (R (R Z7761 u34 34) u98 98) u111 111) u119 119),(R u30 Z683 30)⟩,⟨(R u91 Z1379 91),Z5496,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2523 121),(R Z6722 u99 99),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3316,(R Z7210 u111 111),Z3316,Z3316⟩⟩,⟨⟨(R Z828 u72 72),Z5079,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1553,Z5724,Z1553,Z1553⟩,⟨Z2688,(R (R Z6842 u34 34) u98 98),Z2688,Z2688⟩,⟨Z3601,(R (R Z7355 u34 34) u98 98),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4750 u8 8) u72 72),Z7498,(R Z192 u72 72)⟩,⟨Z1041,Z5194,Z1041,Z1041⟩,⟨(R Z2165 u98 98),Z6026,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R u57 Z2950 57),Z6967,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z578,(R (R Z4822 u8 8) u72 72),Z7629,Z578⟩,⟨(R (R Z1199 u71 71) u119 119),Z5401,(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨Z2345,Z6440,Z2345,Z2345⟩,⟨Z3234,(R (R (R Z7085 u34 34) u71 71) u98 98),Z3234,Z3234⟩⟩,⟨⟨Z710,(R (R Z4898 u8 8) u72 72),(R (R (R Z7789 u99 99) u111 111) u119 119),Z710⟩,⟨(R u27 Z1396 27),Z5545,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2590 u98 98),(R (R Z6746 u71 71) u119 119),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3382,(R (R Z7250 u34 34) u98 98),Z3382,Z3382⟩⟩,⟨⟨Z906,Z5097,Z906,Z906⟩,⟨(R u91 Z1592 91),Z5763,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2792,Z6870,Z2792,Z2792⟩,⟨Z3722,Z7384,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R Z7418 u111 111),(R u65 Z19 65)⟩,⟨Z935,Z5131,Z935,Z935⟩,⟨(R Z1654 u94 94),Z5807,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2863,(R (R Z6899 u71 71) u119 119),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4773 u8 8) u72 72),(R Z7547 u111 111),(R u65 Z441 65)⟩,⟨Z1099,Z5297,Z1099,Z1099⟩,⟨Z2230,Z6090,Z2230,Z2230⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7003 u99 99),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z614,(R (R Z4846 u8 8) u72 72),(R Z7673 u111 111),Z614⟩,⟨Z1234,Z5432,Z1234,Z1234⟩,⟨(R (R Z2408 u39 39) u45 45),(R (R (R Z6562 u34 34) u98 98) u119 119),(R (R Z2408 u39 39) u45 45),(R (R Z2408 u39 39) u45 45)⟩,⟨Z3277,(R (R Z7139 u71 71) u99 99),Z3277,Z3277⟩⟩,⟨⟨(R Z771 u71 71),Z5017,(R Z7840 u119 119),(R Z771 u71 71)⟩,⟨Z1487,Z5604,Z1487,Z1487⟩,⟨Z2654,(R (R Z6783 u34 34) u98 98),Z2654,Z2654⟩,⟨Z3470,(R (R Z7285 u111 111) u119 119),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R (R Z7450 u34 34) u98 98),(R u65 Z64 65)⟩,⟨Z990,Z5160,Z990,Z990⟩,⟨(R u104 Z1863 104),Z5849,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u104 Z2902 104),Z6925,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z496,(R (R Z4793 u8 8) u72 72),Z7575,Z496⟩,⟨Z1122,Z5336,Z1122,Z1122⟩,⟨Z2247,(R (R Z6254 u34 34) u98 98),Z2247,Z2247⟩,⟨Z3103,(R Z7030 u111 111),Z3103,Z3103⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z4863 u8 8) u72 72),(R (R (R Z7749 u34 34) u98 98) u111 111),(R (R Z670 u69 69) u109 109)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5468,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2474,(R Z6702 u119 119),Z2474,Z2474⟩,⟨Z3301,(R (R Z7192 u34 34) u98 98),Z3301,Z3301⟩⟩,⟨⟨(R Z801 u8 8),Z5064,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u30 Z1510 30),Z5691,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2672,Z6812,Z2672,Z2672⟩,⟨Z3525,(R Z7323 u99 99),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z165,Z3887,Z7478,Z165⟩,⟨Z1028,Z5180,Z1028,Z1028⟩,⟨Z2117,Z5966,Z2117,Z2117⟩,⟨(R u121 Z2938 121),(R (R Z6949 u34 34) u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4809 u8 8) u72 72),Z7615,(R u91 Z541 91)⟩,⟨Z1151,Z5378,Z1151,Z1151⟩,⟨Z2267,Z6378,Z2267,Z2267⟩,⟨Z3192,(R (R (R Z7058 u34 34) u71 71) u98 98),Z3192,Z3192⟩⟩,⟨⟨(R u30 Z687 30),(R (R Z4886 u8 8) u72 72),(R (R Z7765 u34 34) u98 98),(R u30 Z687 30)⟩,⟨(R u91 Z1383 91),Z5501,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2554,(R Z6729 u119 119),Z2554,Z2554⟩,⟨Z3339,Z7215,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z859 65),Z5084,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1560 27),Z5735,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2694,(R (R (R Z6846 u34 34) u98 98) u119 119),Z2694,Z2694⟩,⟨Z3619,(R (R Z7359 u34 34) u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z4754 u8 8) u72 72),Z7506,(R (R Z268 u5 5) u8 8)⟩,⟨(R (R Z1065 u5 5) u53 53),Z5209,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z2170,Z6044,Z2170,Z2170⟩,⟨(R u57 Z2955 57),(R (R Z6972 u34 34) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z590,(R (R Z4826 u8 8) u72 72),(R (R (R Z7643 u34 34) u98 98) u99 99),Z590⟩,⟨Z1205,Z5405,Z1205,Z1205⟩,⟨Z2367,Z6478,Z2367,Z2367⟩,⟨(R Z3260 u111 111),(R Z7094 u71 71),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4902 u8 8) u72 72),(R Z7821 u119 119),(R Z720 u94 94)⟩,⟨(R u27 Z1403 27),Z5557,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2594,(R (R Z6754 u34 34) u98 98),Z2594,Z2594⟩,⟨Z3388,(R (R Z7254 u34 34) u98 98),Z3388,Z3388⟩⟩,⟨⟨Z914,Z5101,Z914,Z914⟩,⟨Z1603,Z5771,Z1603,Z1603⟩,⟨(R (R Z2802 u102 102) u117 117),(R Z6874 u111 111),(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,⟨Z3752,(R Z7388 u111 111),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3818,(R (R Z7424 u34 34) u98 98),(R u65 Z26 65)⟩,⟨(R u27 Z954 27),Z5136,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1773,Z5813,Z1773,Z1773⟩,⟨Z2870,Z6905,Z2870,Z2870⟩⟩,⟨⟨Z459,(R (R Z4778 u8 8) u72 72),Z7554,Z459⟩,⟨(R u30 Z1103 30),Z5315,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2234,Z6100,Z2234,Z2234⟩,⟨Z3069,Z7016,Z3069,Z3069⟩⟩,⟨⟨Z618,(R (R Z4850 u8 8) u72 72),(R Z7678 u111 111),Z618⟩,⟨Z1242,Z5441,Z1242,Z1242⟩,⟨Z2439,(R Z6586 u99 99),Z2439,Z2439⟩,⟨Z3281,(R Z7154 u71 71),Z3281,Z3281⟩⟩,⟨⟨(R (R Z775 u71 71) u111 111),Z5023,(R (R Z7846 u111 111) u119 119),(R (R Z775 u71 71) u111 111)⟩,⟨(R Z1495 u94 94),Z5631,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2658,(R Z6791 u119 119),Z2658,Z2658⟩,⟨Z3491,Z7300,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3863,(R (R Z7456 u99 99) u111 111),Z88⟩,⟨Z1005,Z5164,Z1005,Z1005⟩,⟨(R u38 (R u37 Z1914 37) 38),Z5853,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R Z2907 u119 119),Z6929,(R Z2907 u119 119),(R Z2907 u119 119)⟩⟩,⟨⟨Z500,(R (R Z4797 u8 8) u72 72),(R (R (R Z7592 u34 34) u98 98) u111 111),Z500⟩,⟨Z1128,Z5346,Z1128,Z1128⟩,⟨Z2254,Z6280,Z2254,Z2254⟩,⟨(R u57 Z3118 57),(R Z7039 u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u30 Z674 30),(R (R Z4867 u8 8) u72 72),(R (R Z7753 u34 34) u98 98),(R u30 Z674 30)⟩,⟨Z1347,Z5481,Z1347,Z1347⟩,⟨(R u104 Z2478 104),(R Z6713 u71 71),(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3306,Z7198,Z3306,Z3306⟩⟩,⟨⟨Z809,Z5070,Z809,Z809⟩,⟨(R u30 Z1514 30),Z5700,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2678,(R Z6816 u119 119),Z2678,Z2678⟩,⟨Z3547,Z7331,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z176,(R (R Z4736 u8 8) u72 72),(R Z7482 u111 111),Z176⟩,⟨Z1033,Z5184,Z1033,Z1033⟩,⟨(R Z2143 u34 34),(R (R Z5990 u34 34) u98 98),(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨(R u121 Z2942 121),(R Z6954 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4813 u8 8) u72 72),Z7620,(R u91 Z550 91)⟩,⟨Z1167,Z5384,Z1167,Z1167⟩,⟨Z2271,Z6398,Z2271,Z2271⟩,⟨(R Z3206 u94 94),(R Z7069 u71 71),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u30 Z691 30),(R (R Z4890 u8 8) u72 72),(R Z7776 u99 99),(R u30 Z691 30)⟩,⟨(R u91 Z1388 91),Z5507,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2568,(R Z6734 u71 71),Z2568,Z2568⟩,⟨Z3353,Z7224,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z875 65),Z5088,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u27 Z1571 27),Z5747,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2698,(R Z6853 u99 99),Z2698,Z2698⟩,⟨Z3645,(R Z7367 u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4759 u8 8) u72 72),(R (R Z7524 u34 34) u98 98),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1070,Z5224,Z1070,Z1070⟩,⟨(R (R Z2217 u99 99) u111 111),Z6054,(R (R Z2217 u99 99) u111 111),(R (R Z2217 u99 99) u111 111)⟩,⟨(R u121 Z2976 121),Z6978,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z600,(R (R Z4833 u8 8) u72 72),(R (R Z7648 u34 34) u98 98),Z600⟩,⟨Z1212,Z5412,Z1212,Z1212⟩,⟨(R (R Z2377 u102 102) u109 109),(R (R Z6544 u34 34) u98 98),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨Z3265,(R Z7104 u71 71),Z3265,Z3265⟩⟩,⟨⟨Z724,Z4910,(R (R Z7825 u111 111) u119 119),Z724⟩,⟨(R u91 Z1423 91),Z5572,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2641 u99 99) u119 119),(R Z6762 u119 119),(R (R Z2641 u99 99) u119 119),(R (R Z2641 u99 99) u119 119)⟩,⟨Z3415,(R Z7259 u99 99),Z3415,Z3415⟩⟩,⟨⟨Z923,Z5106,Z923,Z923⟩,⟨(R u30 Z1621 30),Z5775,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2811,(R Z6879 u119 119),Z2811,Z2811⟩,⟨Z3756,Z7394,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3824,Z7430,(R u1 Z36 1)⟩,⟨(R u91 Z971 91),Z5152,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1791 u33 33) u39 39),Z5822,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2881,Z6911,Z2881,Z2881⟩⟩,⟨⟨Z482,(R (R Z4783 u8 8) u72 72),(R Z7560 u111 111),Z482⟩,⟨Z1108,Z5321,Z1108,Z1108⟩,⟨Z2238,(R Z6154 u71 71),Z2238,Z2238⟩,⟨Z3076,Z7021,Z3076,Z3076⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R (R Z4854 u8 8) u72 72),(R (R (R Z7734 u34 34) u98 98) u99 99),(R (R Z642 u5 5) u45 45)⟩,⟨(R Z1251 u72 72),Z5452,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2447,(R Z6656 u111 111),Z2447,Z2447⟩,⟨Z3288,(R (R (R Z7165 u71 71) u111 111) u119 119),Z3288,Z3288⟩⟩,⟨⟨Z783,Z5033,(R Z7852 u119 119),Z783⟩,⟨(R u30 Z1502 30),Z5641,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2662,(R Z6797 u99 99),Z2662,Z2662⟩,⟨Z3508,Z7304,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R Z7469 u111 111),(R u65 Z116 65)⟩,⟨Z1015,Z5172,Z1015,Z1015⟩,⟨(R u104 (R u103 Z2045 103) 104),Z5860,(R u104 (R u103 Z2045 103) 104),(R u104 (R u103 Z2045 103) 104)⟩,⟨(R u121 Z2930 121),Z6934,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z507,(R (R Z4801 u8 8) u72 72),(R (R Z7596 u34 34) u98 98),Z507⟩,⟨Z1137,Z5362,Z1137,Z1137⟩,⟨Z2258,(R (R Z6311 u34 34) u98 98),Z2258,Z2258⟩,⟨(R (R Z3155 u109 109) u117 117),(R Z7046 u71 71),(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z678,(R (R Z4874 u8 8) u72 72),(R (R (R Z7757 u34 34) u98 98) u119 119),Z678⟩,⟨(R Z1356 u94 94),Z5491,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R Z2484 u111 111),Z6717,(R Z2484 u111 111),(R Z2484 u111 111)⟩,⟨Z3311,(R (R Z7205 u34 34) u98 98),Z3311,Z3311⟩⟩,⟨⟨Z819,Z5074,Z819,Z819⟩,⟨(R u30 Z1520 30),Z5710,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2683,Z6823,Z2683,Z2683⟩,⟨Z3572,(R Z7338 u111 111),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z187,(R (R Z4744 u8 8) u72 72),(R Z7492 u99 99),Z187⟩,⟨Z1037,Z5189,Z1037,Z1037⟩,⟨Z2155,Z6016,Z2155,Z2155⟩,⟨Z2946,(R Z6962 u99 99),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4817 u8 8) u72 72),(R Z7624 u111 111),(R u91 Z558 91)⟩,⟨(R Z1195 u71 71),Z5394,(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨Z2329,(R Z6432 u111 111),Z2329,Z2329⟩,⟨(R Z3210 u94 94),(R Z7076 u71 71),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z702,(R (R Z4894 u8 8) u72 72),(R (R Z7782 u99 99) u111 111),Z702⟩,⟨(R u91 Z1392 91),Z5517,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2580,(R Z6741 u71 71),Z2580,Z2580⟩,⟨Z3373,Z7232,Z3373,Z3373⟩⟩,⟨⟨Z898,Z5092,Z898,Z898⟩,⟨(R u91 Z1585 91),Z5754,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2766,Z6865,Z2766,Z2766⟩,⟨Z3708,Z7380,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z4763 u8 8) u72 72),(R (R Z7528 u34 34) u98 98),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1091 u69 69) u117 117),Z5240,(R (R Z1091 u69 69) u117 117),(R (R Z1091 u69 69) u117 117)⟩,⟨(R (R Z2222 u99 99) u111 111),(R Z6068 u99 99),(R (R Z2222 u99 99) u111 111),(R (R Z2222 u99 99) u111 111)⟩,⟨(R u121 Z2980 121),(R (R Z6994 u34 34) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z605,(R (R Z4837 u8 8) u72 72),(R Z7653 u99 99),Z605⟩,⟨(R Z1224 u8 8),Z5420,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2388,(R (R (R Z6552 u34 34) u98 98) u111 111),Z2388,Z2388⟩,⟨Z3269,(R (R (R (R Z7128 u34 34) u71 71) u98 98) u99 99),Z3269,Z3269⟩⟩,⟨⟨Z731,Z4943,Z7831,Z731⟩,⟨(R u91 Z1427 91),Z5580,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2646 u99 99) u119 119),Z6773,(R (R Z2646 u99 99) u119 119),(R (R Z2646 u99 99) u119 119)⟩,⟨Z3436,(R Z7273 u111 111),Z3436,Z3436⟩⟩,⟨⟨Z927,Z5112,Z927,Z927⟩,⟨Z1640,Z5781,Z1640,Z1640⟩,⟨(R (R Z2827 u39 39) u53 53),(R Z6888 u71 71),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩,⟨Z3763,(R (R Z7401 u34 34) u98 98),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33790 ok33790)
