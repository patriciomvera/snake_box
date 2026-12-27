import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s33933 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980582593) (lf 8781713156148537688168) (lf 57349)) (node (lf 55528088969251) (lf 783720902490964012) (lf 55528088969251) (lf 55528088969251)) (node (lf 117111478853765) (lf 78074452492296) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074085041039229092) (lf 8707601874500905631764) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1122313) (lf 3506485) (lf 1122313) (lf 1122313)) (node (lf 828755251310133384) (lf 131954818703472) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695823) (lf 8781641045777941495816) (lf 1695823) (lf 1695823)) (node (lf 8255299691) (lf 8117414153830718210074) (lf 8255299691) (lf 8255299691))) (node (node (lf 117110136283283) (lf 3424615) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322458773) (lf 7084333436405832597532) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976533143) (lf 7674728317161321299980) (lf 122609976533143) (lf 122609976533143)) (node (lf 62129722695761) (lf 107764756545596) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 51131384569869) (lf 1144021517937393688) (lf 51131384569869) (lf 51131384569869)) (node (lf 33538661785629) (lf 7084360466799689891884) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202699612375) (lf 114358739402766) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114833147) (lf 8781541999571487998020) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 1135014320024813612) (lf 99517413531813) (lf 99517413531813)) (node (lf 7896134315035445444742) (lf 7231817306008113594376) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143526599) (lf 8707709960891962720276) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1269899) (lf 3440961) (lf 1269899) (lf 1269899)) (node (lf 130304812884133) (lf 1026943873429831776) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893165199) (lf 8781289767206029213708) (lf 13893165199) (lf 13893165199)) (node (lf 139104127639781) (lf 129752707727386) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 5838725143) (lf 3285391) (lf 5838725143) (lf 5838725143)) (node (lf 4362543157) (lf 1080973872201596956) (lf 4362543157) (lf 4362543157)) (node (lf 16846135515) (lf 8707800028486463782924) (lf 16846135515) (lf 16846135515)) (node (lf 958547) (lf 120959567364166) (lf 958547) (lf 958547))) (node (node (lf 103914386137229) (lf 109964250284060) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100905971885) (lf 8855446056262632734764) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101321437) (lf 8191237152325639897102) (lf 15101321437) (lf 15101321437)) (node (lf 14020088509751603462204) (lf 114362497499206) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 2483134469) (lf 3162383) (lf 2483134469) (lf 2483134469)) (node (lf 6912548903) (lf 1008913530995081268) (lf 6912548903) (lf 6912548903)) (node (lf 1044949476249731208) (lf 114358336749576) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66527500738601) (lf 8707800032884510294036) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1171597) (lf 3293515) (lf 1171597) (lf 1171597)) (node (lf 131404458745999) (lf 1144046256076603504) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698586323) (lf 8117261023746805940236) (lf 14698586323) (lf 14698586323)) (node (lf 62129856929839) (lf 122056797306916) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1261038683667202056) (lf 3506553) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 16711622825) (lf 7084306415907579953182) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441861204) (lf 6051198666989325418510) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8121131061) (lf 127558113624156) (lf 8121131061) (lf 8121131061))) (node (node (lf 12819095707) (lf 878294296917508126) (lf 12819095707) (lf 12819095707)) (node (lf 8523341855) (lf 9298023803242437673012) (lf 8523341855) (lf 8523341855)) (node (lf 15772442787) (lf 120955809267726) (lf 15772442787) (lf 15772442787)) (node (lf 139104127525053) (lf 122059750096976) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1543577607) (lf 3408159) (lf 1543577607) (lf 1543577607)) (node (lf 3825541157) (lf 109964250579008) (lf 3825541157) (lf 3825541157)) (node (lf 1794243) (lf 8707745983091911983112) (lf 1794243) (lf 1794243)) (node (lf 132506789388457) (lf 7305649328194964455450) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14161240211) (lf 3195229) (lf 14161240211) (lf 14161240211)) (node (lf 7583834153) (lf 7822176177757792567324) (lf 7583834153) (lf 7583834153)) (node (lf 117112149942421) (lf 103363488743436) (lf 117112149942421) (lf 117112149942421)) (node (lf 131407411994799) (lf 8191246171619522560036) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 102815008792731) (lf 756688309610414104) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026805) (lf 9298023796645367906344) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298154428528259072156) (lf 8117261024846317568014) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9298276040562678857908) (lf 8560181066288524214332) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1286297) (lf 878300894658461736) (lf 1286297) (lf 1286297)) (node (lf 1581247) (lf 1117018065336205412) (lf 1581247) (lf 1581247)) (node (lf 128108474425541) (lf 6936669407425293664276) (lf 128108474425541) (lf 128108474425541)) (node (lf 140204578824415) (lf 129757136912476) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 90119) (lf 16712081633) (lf 90119) (lf 90119)) (node (lf 55528894341157) (lf 878304193461829676) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 5682263782215928414216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 108861583835156) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1188972293469052934) (lf 3473719) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1044936279962452104) (lf 1008922877850550356) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5436465167) (lf 8781713103371979554824) (lf 5436465167) (lf 5436465167)) (node (lf 16846266603) (lf 8117450182627737239578) (lf 16846266603) (lf 16846266603))) (node (node (lf 117110136348821) (lf 3211625) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098979476296204436) (lf 900818891990007836) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122060220711062) (lf 8707745985290935238668) (lf 122060220711062) (lf 122060220711062)) (node (lf 132507192107241) (lf 127555966140476) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14832345243) (lf 878294296783290396) (lf 14832345243) (lf 14832345243)) (node (lf 95509714830349899516968988) (lf 7084387488397454164012) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371954918371161194702) (lf 127552879132686) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17114816747) (lf 122058944790596) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 125905424130181) (lf 109964250431534) (lf 125905424130181) (lf 125905424130181)) (node (lf 114912455614661) (lf 8559982879317617229832) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071984270166999206) (lf 8117450179329202356244) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1206988891270258698) (lf 3178821) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 129754989961380) (lf 1144037463741677664) (lf 129754989961380) (lf 129754989961380)) (node (lf 1712209) (lf 7305577262904345001996) (lf 1712209) (lf 1712209)) (node (lf 139104127590605) (lf 8707854079378573721626) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671546503) (lf 3359091) (lf 10671546503) (lf 10671546503)) (node (lf 4362543129) (lf 8855392004271011168284) (lf 4362543129) (lf 4362543129)) (node (lf 14967070875) (lf 127552744914956) (lf 14967070875) (lf 14967070875)) (node (lf 1666398940121808978) (lf 1704016) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 8117414155484147122316) (lf 1008892087766876188) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9298023808194401697964) (lf 9298239971626505338924) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15101305041) (lf 7674737325460087685134) (lf 15101305041) (lf 15101305041)) (node (lf 139105067180253) (lf 8781587036667273412678) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4630814725) (lf 3326223) (lf 4630814725) (lf 4630814725)) (node (lf 11745435815) (lf 1116999922052169780) (lf 11745435815) (lf 11745435815)) (node (lf 647179) (lf 127552476479496) (lf 647179) (lf 647179)) (node (lf 13282196226605860028456) (lf 127553281785876) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1155209) (lf 3244369) (lf 1155209) (lf 1155209)) (node (lf 130854635823246) (lf 6346382606463792283672) (lf 130854635823246) (lf 130854635823246)) (node (lf 14698569875) (lf 8781343810401557757964) (lf 14698569875) (lf 14698569875)) (node (lf 61030076833839) (lf 103365099356196) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10268876937) (lf 3391869) (lf 10268876937) (lf 10268876937)) (node (lf 34638710399003) (lf 8855220868584682405918) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709890978005) (lf 7674512145478718750734) (lf 123709890978005) (lf 123709890978005)) (node (lf 7852564565) (lf 129757271130206) (lf 7852564565) (lf 7852564565))) (node (node (lf 12819095695) (lf 109964250300446) (lf 12819095695) (lf 12819095695)) (node (lf 12819325103) (lf 9298023806540972556346) (lf 12819325103) (lf 12819325103)) (node (lf 59930162520133) (lf 130851414065166) (lf 59930162520133) (lf 59930162520133)) (node (lf 1720444884832075870) (lf 8191345275000580702288) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 2617368583) (lf 3522851) (lf 2617368583) (lf 2617368583)) (node (lf 57727112224777) (lf 1026927930309902400) (lf 57727112224777) (lf 57727112224777)) (node (lf 1925259) (lf 8117504215927661133832) (lf 1925259) (lf 1925259)) (node (lf 136905372803273) (lf 8707601877799440515098) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 29138736029715) (lf 3375457) (lf 29138736029715) (lf 29138736029715)) (node (lf 1369155863667114024) (lf 9150341751067296202780) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 134704470204565) (lf 1146892) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372026984762366017710) (lf 8117504231320823922724) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8043618171440365453450) (lf 783709907374686232) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504365) (lf 1080973873006903336) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701911) (lf 90169483231246) (lf 69825498701911) (lf 69825498701911)) (node (lf 206716307144760) (lf 122058407919676) (lf 206716307144760) (lf 206716307144760))) (node (node (lf 1843353) (lf 878307491728326696) (lf 1843353) (lf 1843353)) (node (lf 581699) (lf 8855446078252865290324) (lf 581699) (lf 581699)) (node (lf 125909316706469) (lf 8117261028144852451348) (lf 125909316706469) (lf 125909316706469)) (node (lf 17114833145) (lf 130856782774366) (lf 17114833145) (lf 17114833145))))) (node (node (node (node (lf 286739) (lf 1144052860462170304) (lf 286739) (lf 286739)) (node (lf 88255274414894044026257412) (lf 109964250415148) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027664488512300269574) (lf 81372987424776) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 57731273252903) (lf 122055723565076) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13490266249) (lf 3391803) (lf 13490266249) (lf 13490266249)) (node (lf 7315234853) (lf 1135023663659057236) (lf 7315234853) (lf 7315234853)) (node (lf 7449862223) (lf 6936615359831718608908) (lf 7449862223) (lf 7449862223)) (node (lf 1941613) (lf 108861986488346) (lf 1941613) (lf 1941613))) (node (node (lf 7822230218758660702340) (lf 3178861) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1396149973103722518) (lf 8855274910680699322396) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 6241869907) (lf 8117459182130410602508) (lf 6241869907) (lf 6241869907)) (node (lf 132507192074449) (lf 1605700) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 121506572230797) (lf 878297595318222876) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100906021045) (lf 900825490133614636) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918370892693662) (lf 7305757407988951777294) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16846119099) (lf 8560280149878373056580) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597603) (lf 3227913) (lf 1597603) (lf 1597603)) (node (lf 125906229436549) (lf 1080971124630487086) (lf 125906229436549) (lf 125906229436549)) (node (lf 128106595147913) (lf 6936714436824497684488) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129454243941) (lf 108861583835156) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 95118293049477) (lf 3293509) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877763625100) (lf 1117018065000661092) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 184725470322766) (lf 8781316788803793485836) (lf 184725470322766) (lf 184725470322766)) (node (lf 9298240007368016167116) (lf 8781695098869074690074) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1253401) (lf 3506547) (lf 1253401) (lf 1253401)) (node (lf 8120639513) (lf 9371954881531346681884) (lf 8120639513) (lf 8120639513)) (node (lf 1810525) (lf 8560280119092047478796) (lf 1810525) (lf 1810525)) (node (lf 2056419) (lf 129756331606096) (lf 2056419) (lf 2056419))) (node (node (lf 52228882915343) (lf 1080971123422527516) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808193998979228) (lf 9297996778346138517550) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6913040483) (lf 8560181040999756775438) (lf 6913040483) (lf 6913040483)) (node (lf 16980549853) (lf 129755660517446) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 10000375941) (lf 3375385) (lf 10000375941) (lf 10000375941)) (node (lf 15503515811) (lf 109964250529850) (lf 15503515811) (lf 15503515811)) (node (lf 1679555) (lf 103363220307976) (lf 1679555) (lf 1679555)) (node (lf 128108608659625) (lf 8707854076080038838292) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1204243) (lf 3391829) (lf 1204243) (lf 1204243)) (node (lf 4362461229) (lf 900806797361922076) (lf 4362461229) (lf 4362461229)) (node (lf 46734814781461) (lf 7305649320498383061004) (lf 46734814781461) (lf 46734814781461)) (node (lf 110621361578709332567638062) (lf 107763145932836) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 828746454143238280) (lf 3383707) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138001394393243) (lf 7084360464600666636328) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218709) (lf 8559955861018387841038) (lf 139103322218709) (lf 139103322218709)) (node (lf 16712114389) (lf 7305793462074738245692) (lf 16712114389) (lf 16712114389))) (node (node (lf 122608365592719) (lf 1080950781316562974) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325167) (lf 8265096213702441074752) (lf 17114325167) (lf 17114325167)) (node (lf 59930430971941) (lf 8560289127390813863950) (lf 59930430971941) (lf 59930430971941)) (node (lf 1720444884026638398) (lf 8560289163674697580624) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 10134560903) (lf 3457321) (lf 10134560903) (lf 10134560903)) (node (lf 89464347826474012186542088) (lf 1135014321366990912) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 15906513101) (lf 120955406614536) (lf 15906513101) (lf 15906513101)) (node (lf 9150666052579048063144) (lf 114359544709146) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 46732801155093) (lf 3514795) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363716799950966136868) (lf 7084324429206577840156) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1098995421161226388) (lf 7231970430594467725324) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9372022478413690945710) (lf 122056797306916) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 33537051025429) (lf 878307490654584856) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860077) (lf 9298113868637915480104) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418591) (lf 7674584203072756809742) (lf 69825364418591) (lf 69825364418591)) (node (lf 16712016057) (lf 8560280145480326545468) (lf 16712016057) (lf 16712016057))) (node (node (lf 2617548835) (lf 1008913530189774888) (lf 2617548835) (lf 2617548835)) (node (lf 1859779) (lf 76974940848136) (lf 1859779) (lf 1859779)) (node (lf 134705812644037) (lf 90169885884436) (lf 134705812644037) (lf 134705812644037)) (node (lf 17114800369) (lf 8707863122861712195676) (lf 17114800369) (lf 17114800369))))) (node (node (node (node (lf 1204357) (lf 1135043461647171776) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 1080958477897957420) (lf 125905424130211) (lf 125905424130211)) (node (lf 127008023060679) (lf 8707529810309797806088) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608643271) (lf 7231970434992514236436) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 122891) (lf 3309885) (lf 122891) (lf 122891)) (node (lf 33538124849165) (lf 1026938375871692886) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966989007) (lf 78074720927756) (lf 14966989007) (lf 14966989007)) (node (lf 13429734148749317144620) (lf 8781587012478017601562) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 2080579607) (lf 3309933) (lf 2080579607) (lf 2080579607)) (node (lf 1564839) (lf 9298023790048298139676) (lf 1564839) (lf 1564839)) (node (lf 6376087579) (lf 114358605185036) (lf 6376087579) (lf 6376087579)) (node (lf 16175177937) (lf 129755526299716) (lf 16175177937) (lf 16175177937))) (node (node (lf 14832345237) (lf 878304192388087836) (lf 14832345237) (lf 14832345237)) (node (lf 106115557138605) (lf 8265096202707324796972) (lf 106115557138605) (lf 106115557138605)) (node (lf 193520556818524) (lf 8781496933888400261134) (lf 193520556818524) (lf 193520556818524)) (node (lf 68726792364093) (lf 8781650085962545086532) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1409359877) (lf 3244301) (lf 1409359877) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 878304193998700596) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 936859236700815496) (lf 8707601867903835865096) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129454243881) (lf 114359142055956) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9961593105863866925062) (lf 3227975) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 7449600047) (lf 1117019164512288870) (lf 7449600047) (lf 7449600047)) (node (lf 16174948553) (lf 7231817308207136849932) (lf 16174948553) (lf 16174948553)) (node (lf 9298226494919463764140) (lf 108862657576996) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1261021641035644936) (lf 3408249) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16711622837) (lf 9298239962830412316700) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057749) (lf 8707863078881247084556) (lf 68725987057749) (lf 68725987057749)) (node (lf 2007157) (lf 1900648) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399830) (lf 1135014318951071772) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 8855274923874838855732) (lf 8523358271) (lf 8523358271)) (node (lf 15772459235) (lf 8117504219226196017166) (lf 15772459235) (lf 15772459235)) (node (lf 16980353213) (lf 8560289158177139441734) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 13221666949) (lf 3490073) (lf 13221666949) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 1135009370007896122) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695939) (lf 107761266884616) (lf 1695939) (lf 1695939)) (node (lf 136904835915977) (lf 8707908119275567382548) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403094675) (lf 3424599) (lf 10403094675) (lf 10403094675)) (node (lf 7583834159) (lf 9371657643955939688476) (lf 7583834159) (lf 7583834159)) (node (lf 12544308438262509879316) (lf 8191093036038052151308) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140203907735783) (lf 8781532974780047196196) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 85232590831888008332066826) (lf 3539327) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1126004373065261210) (lf 900822191330246696) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9298167940976811344076) (lf 84671925010446) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980549813) (lf 8707746011679214305340) (lf 16980549813) (lf 16980549813))) (node (node (lf 1302681) (lf 1144021518340046878) (lf 1302681) (lf 1302681)) (node (lf 4362592317) (lf 1135023667752697940) (lf 4362592317) (lf 4362592317)) (node (lf 59930162274341) (lf 8781695092272004923406) (lf 59930162274341) (lf 59930162274341)) (node (lf 17114816703) (lf 8781695128555888640080) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 11208351879) (lf 3211569) (lf 11208351879) (lf 11208351879)) (node (lf 101716168319113) (lf 123158725681248) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906611405) (lf 130851011411976) (lf 15906611405) (lf 15906611405)) (node (lf 7449976939) (lf 129752707727386) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840614172431630340) (lf 3457381) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447573) (lf 8855211860285916020764) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641470535) (lf 8560136003903971360780) (lf 52232641470535) (lf 52232641470535)) (node (lf 7584211053) (lf 8191345250811324891172) (lf 7584211053) (lf 7584211053))) (node (node (lf 51131384569883) (lf 1080947482781679640) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311925) (lf 9150666016837537234984) (lf 68723839311925) (lf 68723839311925)) (node (lf 123710025195679) (lf 8707601871202370748430) (lf 123710025195679) (lf 123710025195679)) (node (lf 8389615675) (lf 108864805060676) (lf 8389615675) (lf 8389615675))) (node (node (lf 15235063971) (lf 1080971124227833896) (lf 15235063971) (lf 15235063971)) (node (lf 1459212463387459588) (lf 6051171642093026263048) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 134706081079461) (lf 7674584206371291693076) (lf 134706081079461) (lf 134706081079461)) (node (lf 17114734785) (lf 8781713149551467921500) (lf 17114734785) (lf 17114734785)))))) (node (node (node (node (node (lf 155653) (lf 16980517089) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 878297596391964716) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 8117206978352254140424) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8707908163813707907236) (lf 8781388850795878055956) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 9740061028098481635332) (lf 3359031) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1044936279962468516) (lf 136352865214584) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5436465223) (lf 8560289124092278980616) (lf 5436465223) (lf 5436465223)) (node (lf 13355992209000642732130) (lf 8781496940485470027802) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 99516339658901) (lf 3457383) (lf 99516339658901) (lf 99516339658901)) (node (lf 846777897163456660) (lf 8855220867485170778140) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122060220809414) (lf 107761535320076) (lf 122060220809414) (lf 122060220809414)) (node (lf 7584194665) (lf 108864268189756) (lf 7584194665) (lf 7584194665))) (node (node (lf 10537361557) (lf 711654512359882780) (lf 10537361557) (lf 10537361557)) (node (lf 68723570810925) (lf 900818893063749676) (lf 68723570810925) (lf 68723570810925)) (node (lf 122610245099679) (lf 1163278) (lf 122610245099679) (lf 122610245099679)) (node (lf 16980599019) (lf 114362363281476) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 95119098552453) (lf 1144008872681259052) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486430125394151096454) (lf 84671522357256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 127008828350631) (lf 8781496937186935144468) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1155085) (lf 3506497) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 1080987065200279648) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 5682263784414951669772) (lf 16040845519) (lf 16040845519)) (node (lf 132507057823949) (lf 130852219371546) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14429659287) (lf 3309935) (lf 14429659287) (lf 14429659287)) (node (lf 3825639449) (lf 1117002669220626460) (lf 3825639449) (lf 3825639449)) (node (lf 14832853147) (lf 8781587004781436207116) (lf 14832853147) (lf 14832853147)) (node (lf 1007715) (lf 122059079008326) (lf 1007715) (lf 1007715))) (node (node (lf 121506572181645) (lf 954848892238331932) (lf 121506572181645) (lf 121506572181645)) (node (lf 139100905971869) (lf 9298167914032467279916) (lf 139100905971869) (lf 139100905971869)) (node (lf 15101321425) (lf 8560172033800502018062) (lf 15101321425) (lf 15101321425)) (node (lf 16980599021) (lf 8117504250012521594950) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 4630618117) (lf 3211535) (lf 4630618117) (lf 4630618117)) (node (lf 6912532515) (lf 1026927929504596020) (lf 6912532515) (lf 6912532515)) (node (lf 647235) (lf 1114120) (lf 647235) (lf 647235)) (node (lf 66528037642281) (lf 8781587009179482718228) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14026924173) (lf 3342667) (lf 14026924173) (lf 14026924173)) (node (lf 104465350049934) (lf 1144046259834699888) (lf 104465350049934) (lf 104465350049934)) (node (lf 14295916691) (lf 8191048000041778364428) (lf 14295916691) (lf 14295916691)) (node (lf 69826572574823) (lf 129753378816036) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10268893333) (lf 3539321) (lf 10268893333) (lf 10268893333)) (node (lf 16711622809) (lf 8855193846986918133790) (lf 16711622809) (lf 16711622809)) (node (lf 12839366271999406669852) (lf 81373390077966) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389566565) (lf 129757136912476) (lf 8389566565) (lf 8389566565))) (node (node (lf 14966579355) (lf 774706006654812190) (lf 14966579355) (lf 14966579355)) (node (lf 12953575611) (lf 9298239976024551850036) (lf 12953575611) (lf 12953575611)) (node (lf 8634112179769926238370) (lf 122055320911886) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9335178535360133824700) (lf 127557308317776) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617319431) (lf 3440927) (lf 2617319431) (lf 2617319431)) (node (lf 2751766537) (lf 954870336271843392) (lf 2751766537) (lf 2751766537)) (node (lf 1925315) (lf 8781532959386884407304) (lf 1925315) (lf 1925315)) (node (lf 136904835899593) (lf 7674584209669826576410) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 945840594210685075) (lf 3277149) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1369155862459154472) (lf 8264898035527627112476) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 134705007206597) (lf 107761535320076) (lf 134705007206597) (lf 134705007206597)) (node (lf 140203773452495) (lf 8707755005684329529380) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 6862900449933387776138) (lf 878294296514854936) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738222026797) (lf 954873083440300072) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976408625308) (lf 8559982882616152113166) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2039929) (lf 8781541995173441486908) (lf 2039929) (lf 2039929))) (node (node (lf 1581213) (lf 837761898996252712) (lf 1581213) (lf 1581213)) (node (lf 1581245) (lf 1080990367828803686) (lf 1581245) (lf 1581245)) (node (lf 128108474425509) (lf 7305604288900155785236) (lf 128108474425509) (lf 128108474425509)) (node (lf 140204578824383) (lf 130856648556636) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 155655) (lf 16712081601) (lf 155655) (lf 155655)) (node (lf 88253503491431971867082756) (lf 864785695783780396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172895966150788) (lf 6051198663690790535176) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 114359142055956) (lf 1892455) (lf 1892455))) (node (node (lf 1188972293469052932) (lf 3506487) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1417261) (lf 1026937276360065108) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 5682236762817187397644) (lf 6375989319) (lf 6375989319)) (node (lf 16040943843) (lf 8191237158922709663770) (lf 16040943843) (lf 16040943843))) (node (node (lf 6641530511650192507012) (lf 3309929) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098981675319459988) (lf 8855247889082935050268) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 999917328870719638) (lf 8781532961585907662860) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16175194349) (lf 129754989428796) (lf 16175194349) (lf 16175194349))) (node (node (lf 86322065875085) (lf 774704907143184412) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557187765) (lf 900822191598682156) (lf 106115557187765) (lf 106115557187765)) (node (lf 8265145767599913156766) (lf 129751902421006) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17114816731) (lf 127556503011396) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 99517413499013) (lf 954870335063883822) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147973) (lf 8707556831907562078216) (lf 128106595147973) (lf 128106595147973)) (node (lf 1044962122311188646) (lf 8560172037099036901396) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 9887652997285959254020) (lf 3195205) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 129753983254668) (lf 1035953271707844708) (lf 129753983254668) (lf 129753983254668)) (node (lf 62128917192783) (lf 7674512144379207122956) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590573) (lf 8781641055673546145818) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429708439) (lf 3391859) (lf 14429708439) (lf 14429708439)) (node (lf 8120705081) (lf 8265105201110486532124) (lf 8120705081) (lf 8120705081)) (node (lf 14698569883) (lf 129751768203276) (lf 14698569883) (lf 14698569883)) (node (lf 2056437) (lf 120960238452816) (lf 2056437) (lf 2056437))) (node (node (lf 1302559) (lf 1008913529384468508) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401697948) (lf 9372026947921477763116) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101305041) (lf 108861181181966) (lf 15101305041) (lf 15101305041)) (node (lf 139105067180221) (lf 120959567364166) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 10000343173) (lf 3195157) (lf 10000343173) (lf 10000343173)) (node (lf 11342766215) (lf 1135014320561684532) (lf 11342766215) (lf 11342766215)) (node (lf 876635) (lf 129751499767816) (lf 876635) (lf 876635)) (node (lf 132506789404901) (lf 129752305074196) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1712269) (lf 3260753) (lf 1712269) (lf 1712269)) (node (lf 1071961176664227982) (lf 8855139800492854706200) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8043744303020015894674) (lf 90169349013516) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69826438324271) (lf 8117414159328276348964) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12416393365) (lf 3416479) (lf 12416393365) (lf 12416393365)) (node (lf 1414197357364871227) (lf 8855301933377975222302) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 139103053766869) (lf 81373390077966) (lf 139103053766869) (lf 139103053766869)) (node (lf 7852433461) (lf 130856782774366) (lf 7852433461) (lf 7852433461))) (node (node (lf 14966579343) (lf 963877533244899358) (lf 14966579343) (lf 14966579343)) (node (lf 12819325087) (lf 9298239979323086733370) (lf 12819325087) (lf 12819325087)) (node (lf 59930162520101) (lf 8560280120191559106574) (lf 59930162520101) (lf 59930162520101)) (node (lf 1720444884832075838) (lf 8560280156475442823248) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 4764852231) (lf 3195173) (lf 4764852231) (lf 4764852231)) (node (lf 3825541129) (lf 1080969473014235200) (lf 3825541129) (lf 3825541129)) (node (lf 8634058124478226382986) (lf 8191291192222633558024) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 136905372803241) (lf 103364428267546) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 46730922074131) (lf 3408225) (lf 46730922074131) (lf 46730922074131)) (node (lf 1482805) (lf 9297915703657241051164) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 120955675049996) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8855513644349823500462) (lf 8707800041680603316260) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 8043618172539877081226) (lf 878297595049787416) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064504349) (lf 1117002670025932840) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690001951) (lf 6936714440123032567822) (lf 53332690001951) (lf 53332690001951)) (node (lf 1693419988130267192) (lf 127555966140476) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 1843393) (lf 109964250382376) (lf 1843393) (lf 1843393)) (node (lf 1614019) (lf 9298239993616737894484) (lf 1614019) (lf 1614019)) (node (lf 134706081112293) (lf 8559982885914686996500) (lf 134706081112293) (lf 134706081112293)) (node (lf 17114833137) (lf 129757942218856) (lf 17114833137) (lf 17114833137))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144052860462039232) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414894044227608580) (lf 954857688331354156) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12027736546106338197510) (lf 8117233999950018412552) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13208364209916567371814) (lf 127553281785876) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 7379454317793297612932) (lf 3440955) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4094009357) (lf 1135023667417153620) (lf 4094009357) (lf 4094009357)) (node (lf 6375989263) (lf 7231763265011608305676) (lf 6375989263) (lf 6375989263)) (node (lf 68727060930667) (lf 114359544709146) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7822230220957683957892) (lf 3195245) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564857) (lf 9297996768450533867548) (lf 1564857) (lf 1564857)) (node (lf 8255152219) (lf 8191246158425383026700) (lf 8255152219) (lf 8255152219)) (node (lf 16175194321) (lf 120959433146436) (lf 16175194321) (lf 16175194321))) (node (node (lf 121508719730843) (lf 810733704162213916) (lf 121508719730843) (lf 121508719730843)) (node (lf 103916399599773) (lf 8855301941074556616748) (lf 103916399599773) (lf 103916399599773)) (node (lf 9371950412022486253726) (lf 103363622961166) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9372081034554964132026) (lf 8707854102468317904964) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 7158066364012550996100) (lf 3326217) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 1116999921649516590) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128107132035269) (lf 7231862342004387381256) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500755045) (lf 8117459186528457113620) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7527046286980775231620) (lf 3342661) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433647) (lf 1135032463510175844) (lf 1433647) (lf 1433647)) (node (lf 1513271053890756686) (lf 6051225687487578062860) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 9298240007368016167084) (lf 8781713113267584204826) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13745439023113) (lf 3539315) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526453) (lf 8855464061865049227292) (lf 12953526453) (lf 12953526453)) (node (lf 53332555817045) (lf 8707854071681992327180) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056403) (lf 130855843250256) (lf 2056403) (lf 2056403))) (node (node (lf 52228882882575) (lf 1116978478823964700) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362592315) (lf 9298023799943902789678) (lf 4362592315) (lf 4362592315)) (node (lf 7181492323) (lf 8707754993589701623822) (lf 7181492323) (lf 7181492323)) (node (lf 16980549821) (lf 130855172161606) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 11074117765) (lf 3408153) (lf 11074117765) (lf 11074117765)) (node (lf 11745419399) (lf 954870335869190202) (lf 11745419399) (lf 11745419399)) (node (lf 1794253) (lf 8560136001704948105224) (lf 1794253) (lf 1794253)) (node (lf 136905372803303) (lf 8781641052375011262484) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1812111379) (lf 3490133) (lf 1812111379) (lf 1812111379)) (node (lf 7583686701) (lf 7895918118056491204636) (lf 7583686701) (lf 7583686701)) (node (lf 64327672045637) (lf 7674584201973245181964) (lf 64327672045637) (lf 64327672045637)) (node (lf 110621361578709332299202606) (lf 8117450188125295378468) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1269787) (lf 3408255) (lf 1269787) (lf 1269787)) (node (lf 138001528610971) (lf 8855247895680004816936) (lf 138001528610971) (lf 138001528610971)) (node (lf 123709890928797) (lf 8707529813608332689422) (lf 123709890928797) (lf 123709890928797)) (node (lf 16712114357) (lf 107764756545596) (lf 16712114357) (lf 16712114357))) (node (node (lf 8191210140077751713934) (lf 1080971123556745246) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 8855446067257749012544) (lf 17114325151) (lf 17114325151)) (node (lf 64328477483077) (lf 8707863079980758712334) (lf 64328477483077) (lf 64328477483077)) (node (lf 14093884496544365527102) (lf 8707863116264642429008) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11208302727) (lf 3440943) (lf 11208302727) (lf 11208302727)) (node (lf 92919941079177) (lf 1144021520621748288) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832738501) (lf 122054918258696) (lf 14832738501) (lf 14832738501)) (node (lf 8855486620552901755048) (lf 1261594) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 46732801187861) (lf 3539297) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363716799950966136852) (lf 900814493943431196) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 9003002017000365523092) (lf 7305757406889440149516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1974385) (lf 127554355527716) (lf 1974385) (lf 1974385))) (node (node (lf 51129237069845) (lf 109964250251288) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570860061) (lf 8855446054063609479208) (lf 68723570860061) (lf 68723570860061)) (node (lf 105785658228184424664186958) (lf 90169483231246) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 136905574121656) (lf 8707854098070271393852) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 6644080675) (lf 1026927928699289640) (lf 6644080675) (lf 6644080675)) (node (lf 1613893) (lf 8707493781512778776584) (lf 1613893) (lf 1613893)) (node (lf 134705812644005) (lf 6936714443421567451156) (lf 134705812644005) (lf 134705812644005)) (node (lf 17114800353) (lf 8781650099156684619868) (lf 17114800353) (lf 17114800353))))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 1116987274916986924) (lf 99517413499043) (lf 99517413499043)) (node (lf 127007083520135) (lf 8781316786604770230280) (lf 127007083520135) (lf 127007083520135)) (node (lf 131407277777095) (lf 103364025614356) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 221195) (lf 3350935) (lf 221195) (lf 221195)) (node (lf 59926403915789) (lf 1080981571400237142) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040730831) (lf 8117206980551277395980) (lf 16040730831) (lf 16040730831)) (node (lf 13429788193594314407980) (lf 120956614574106) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1677910023) (lf 3342701) (lf 1677910023) (lf 1677910023)) (node (lf 1564823) (lf 954873082634993692) (lf 1564823) (lf 1564823)) (node (lf 6107586587) (lf 8117504218126684389388) (lf 6107586587) (lf 6107586587)) (node (lf 16175145169) (lf 130855037943876) (lf 16175145169) (lf 16175145169))) (node (node (lf 12684861581) (lf 864776899690758172) (lf 12684861581) (lf 12684861581)) (node (lf 106115557138589) (lf 8855392013067104190508) (lf 106115557138589) (lf 106115557138589)) (node (lf 193520556818512) (lf 7305793436785970806798) (lf 193520556818512) (lf 193520556818512)) (node (lf 14020088513050675347548) (lf 8707908145663846449220) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483101701) (lf 3260685) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 878307492533633076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8560226109437932765320) (lf 103363220307976) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500754985) (lf 8117504222524730900500) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9961593105864873598986) (lf 3342663) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 7449468943) (lf 1135033563021803622) (lf 7449468943) (lf 7449468943)) (node (lf 8855446076609906966728) (lf 7305604284502109274124) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9298240007367613317292) (lf 114360215797796) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1261038683667218452) (lf 3424633) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12953526441) (lf 9372026939125384740892) (lf 12953526441) (lf 12953526441)) (node (lf 53332555767837) (lf 8707908114877520871436) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389599349) (lf 1933420) (lf 8389599349) (lf 8389599349))) (node (node (lf 10551960982613777367054) (lf 1144000076588236828) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4228341791) (lf 9297996781644673400884) (lf 4228341791) (lf 4228341791)) (node (lf 15369789603) (lf 8191291195521168441358) (lf 15369789603) (lf 15369789603)) (node (lf 139104664527069) (lf 8781650087062056714310) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221798021) (lf 3522841) (lf 13221798021) (lf 13221798021)) (node (lf 1384489) (lf 1135014320964337722) (lf 1384489) (lf 1384489)) (node (lf 1794255) (lf 8117450172732132589576) (lf 1794255) (lf 1794255)) (node (lf 136904835915945) (lf 8781713109969049321492) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14161191059) (lf 3473751) (lf 14161191059) (lf 14161191059)) (node (lf 4362444841) (lf 6420223628153316507676) (lf 4362444841) (lf 4362444841)) (node (lf 12544308434414017740820) (lf 8560027917512914272268) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507192058031) (lf 7674737337554715590692) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 85232590957989897477251082) (lf 94567328669740) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 137451571470490) (lf 8855274917277769089064) (lf 137451571470490) (lf 137451571470490)) (node (lf 8265136760400524181660) (lf 6936669404126758780942) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16443547861) (lf 8781532987974186729532) (lf 16443547861) (lf 16443547861))) (node (node (lf 15100797081) (lf 774711504212951080) (lf 15100797081) (lf 15100797081)) (node (lf 4362575929) (lf 1135030264822464608) (lf 4362575929) (lf 4362575929)) (node (lf 107598678076773038304280644) (lf 8781713106670514438158) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 17114718431) (lf 8781713142954398154832) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 13355835527) (lf 3309873) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160357) (lf 125357748936804) (lf 128105521160357) (lf 128105521160357)) (node (lf 14832738445) (lf 8191345235418162102280) (lf 14832738445) (lf 14832738445)) (node (lf 7315742819) (lf 130852219371546) (lf 7315742819) (lf 7315742819))) (node (node (lf 83418980840616371454885892) (lf 3539301) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101716973625493) (lf 9150359765465805717532) (lf 101716973625493) (lf 101716973625493)) (node (lf 1540282755446358038) (lf 8707709956493916209164) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 62129856913489) (lf 8707854084876131860516) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 33537050976269) (lf 1080971123154092056) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221912093) (lf 9298239969427482083368) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202833862871) (lf 103363622961166) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523833435) (lf 8117459212916736180292) (lf 8523833435) (lf 8523833435))) (node (node (lf 15235080355) (lf 1116999921246863400) (lf 15235080355) (lf 15235080355)) (node (lf 1459221259480481796) (lf 78074452492296) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 130307497435301) (lf 90169885884436) (lf 130307497435301) (lf 130307497435301)) (node (lf 17114603713) (lf 8707908159957497610334) (lf 17114603713) (lf 17114603713)))))) (node (node (node (node (node (lf 286725) (lf 16980517057) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 878300894926897196) (lf 55528357437477) (lf 55528357437477)) (node (lf 7822338331541218279556) (lf 8559928836122088685576) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003056068993060733092) (lf 103364025614356) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1188963496369373188) (lf 3408183) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1044928033423917192) (lf 138551888470140) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6376005711) (lf 8707863076682223829000) (lf 6376005711) (lf 6376005711)) (node (lf 16040960235) (lf 7305793443383040573466) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525703317) (lf 3506535) (lf 117108525703317) (lf 117108525703317)) (node (lf 1098981675520925860) (lf 6862999529118679597084) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 122060220809366) (lf 8117450174931155845132) (lf 122060220809366) (lf 122060220809366)) (node (lf 7584194641) (lf 1540156) (lf 7584194641) (lf 7584194641))) (node (node (lf 10537361549) (lf 878288799225069596) (lf 10537361549) (lf 10537361549)) (node (lf 68723570810909) (lf 8855247897879028072492) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699612319) (lf 120955809267726) (lf 140202699612319) (lf 140202699612319)) (node (lf 16980599003) (lf 8560226106682844512324) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1597575) (lf 3326211) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 864786795295408174) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466154191170060422) (lf 8117261021547782684680) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 7305793440084505690132) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1206980094170578948) (lf 3522881) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 130304812884109) (lf 1080987068958376032) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966972559) (lf 6936642381429482881036) (lf 14966972559) (lf 14966972559)) (node (lf 132507057823917) (lf 8191345245313766752282) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671546515) (lf 3342703) (lf 10671546515) (lf 10671546515)) (node (lf 8120639541) (lf 1135017067730141212) (lf 8120639541) (lf 8120639541)) (node (lf 14967070931) (lf 120955675049996) (lf 14967070931) (lf 14967070931)) (node (lf 1007699) (lf 127556637229126) (lf 1007699) (lf 1007699))) (node (node (lf 121508719730837) (lf 954870333855924252) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100905906333) (lf 8855464070661142249516) (lf 139100905906333) (lf 139100905906333)) (node (lf 15101321425) (lf 8707745986390446866446) (lf 15101321425) (lf 15101321425)) (node (lf 16980599005) (lf 8191291226307494019142) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 2483200005) (lf 3244303) (lf 2483200005) (lf 2483200005)) (node (lf 6912598055) (lf 1080962875944468532) (lf 6912598055) (lf 6912598055)) (node (lf 745551) (lf 120955406614536) (lf 745551) (lf 745551)) (node (lf 13282160193960349040680) (lf 120956211920916) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1171593) (lf 3178833) (lf 1171593) (lf 1171593)) (node (lf 130854635823270) (lf 1135043458626453624) (lf 130854635823270) (lf 130854635823270)) (node (lf 14698602707) (lf 8559982881516640485388) (lf 14698602707) (lf 14698602707)) (node (lf 62129856897071) (lf 130852890460196) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 84122774184073) (lf 3187075) (lf 84122774184073) (lf 84122774184073)) (node (lf 9150449853405299277976) (lf 8855211861385427648542) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492374438441861148) (lf 6936642382528994508814) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8389566549) (lf 130856648556636) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671546511) (lf 783713205909569566) (lf 10671546511) (lf 10671546511)) (node (lf 12953575599) (lf 8412580091001303466042) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 127552879132686) (lf 1876069) (lf 1876069)) (node (lf 2089087) (lf 129756331606096) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764803079) (lf 3490079) (lf 4764803079) (lf 4764803079)) (node (lf 7046766629) (lf 963877535526600768) (lf 7046766629) (lf 7046766629)) (node (lf 1925339) (lf 108860778528776) (lf 1925339) (lf 1925339)) (node (lf 136904835899561) (lf 90170288537626) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1220629) (lf 3162463) (lf 1220629) (lf 1220629)) (node (lf 1369155863667130412) (lf 8412471988117571960860) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 121510330671253) (lf 108861046964236) (lf 121510330671253) (lf 121510330671253)) (node (lf 140203773452463) (lf 8781541981979301953572) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8043492070650799079562) (lf 774702708119928856) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738222026781) (lf 1026930677478359080) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 8707556835206096961550) (lf 1826911) (lf 1826911)) (node (lf 206716307144808) (lf 114361826410556) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1843357) (lf 878304193193394216) (lf 1843357) (lf 1843357)) (node (lf 1581241) (lf 1117019164847833190) (lf 1581241) (lf 1581241)) (node (lf 130307497681093) (lf 7674539170375017906196) (lf 130307497681093) (lf 130307497681093)) (node (lf 140203773386943) (lf 127558247841886) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 286727) (lf 16175079617) (lf 286727) (lf 286727)) (node (lf 88255274414894044227608610) (lf 878307491996762156) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630279) (lf 81372987424776) (lf 1630279) (lf 1630279)) (node (lf 57731273482311) (lf 1212436) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 11342651529) (lf 3522871) (lf 11342651529) (lf 11342651529)) (node (lf 4094009381) (lf 1080980471888609364) (lf 4094009381) (lf 4094009381)) (node (lf 7449731143) (lf 6051171644292049518604) (lf 7449731143) (lf 7449731143)) (node (lf 16846282987) (lf 8707745992987516633114) (lf 16846282987) (lf 16846282987))) (node (node (lf 7822122132367603810436) (lf 3441003) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 466967) (lf 9297969746852769595420) (lf 466967) (lf 466967)) (node (lf 1794139) (lf 7674737324360576057356) (lf 1794139) (lf 1794139)) (node (lf 132507192107217) (lf 130854501072956) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 103914386186389) (lf 878296495806578716) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916399665325) (lf 8855274919476792344620) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918371161194654) (lf 130851414065166) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 17114816699) (lf 129755526299716) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1335443) (lf 3178761) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 1026927929101942830) (lf 125906229502117) (lf 125906229502117)) (node (lf 110514274869385) (lf 8781343808202534502408) (lf 110514274869385) (lf 110514274869385)) (node (lf 1071983720075411622) (lf 8707745989688981749780) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 11611119757) (lf 3227973) (lf 11611119757) (lf 11611119757)) (node (lf 129754989961356) (lf 1080989264223535204) (lf 129754989961356) (lf 129754989961356)) (node (lf 1513271053890756686) (lf 81373255860236) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 130307497500845) (lf 8707863086577828479002) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14429642887) (lf 3424627) (lf 14429642887) (lf 14429642887)) (node (lf 3825541145) (lf 9371909845535072895004) (lf 3825541145) (lf 3825541145)) (node (lf 16846119067) (lf 130851279847436) (lf 16846119067) (lf 16846119067)) (node (lf 2007267) (lf 122059750096976) (lf 2007267) (lf 2007267))) (node (node (lf 17044242358287) (lf 1026927927893983260) (lf 17044242358287) (lf 17044242358287)) (node (lf 9298023808194401632412) (lf 6862999539014284247086) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1843421) (lf 8117459183229922230286) (lf 1843421) (lf 1843421)) (node (lf 139105067049149) (lf 122059079008326) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 11074084997) (lf 3227925) (lf 11074084997) (lf 11074084997)) (node (lf 15503532199) (lf 864793392365174842) (lf 15503532199) (lf 15503532199)) (node (lf 12175328519692063621130) (lf 130851011411976) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 136904835916005) (lf 130851816718356) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1712265) (lf 3293521) (lf 1712265) (lf 1712265)) (node (lf 1071961176664227982) (lf 8855193843688383250456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 6936714439023520940044) (lf 1744981) (lf 1744981)) (node (lf 69826438291503) (lf 8707709969688055742500) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 101715094446217) (lf 3539325) (lf 101715094446217) (lf 101715094446217)) (node (lf 11585104751533025091610) (lf 8855211866882985787432) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 121510733455517) (lf 8117234003248553295886) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980582645) (lf 129757942218856) (lf 16980582645) (lf 16980582645))) (node (node (lf 14966841503) (lf 1008913529518686238) (lf 14966841503) (lf 14966841503)) (node (lf 17114325179) (lf 1080973874617516096) (lf 17114325179) (lf 17114325179)) (node (lf 64328745951333) (lf 8707854072781503954958) (lf 64328745951333) (lf 64328745951333)) (node (lf 1720444884831944766) (lf 8707854109065387671632) (lf 1720444884831944766) (lf 1720444884831944766)))) (node (node (node (lf 4764917767) (lf 3227941) (lf 4764917767) (lf 4764917767)) (node (lf 7046897705) (lf 1080971125838446656) (lf 7046897705) (lf 7046897705)) (node (lf 14027432133) (lf 8707800026287440527368) (lf 14027432133) (lf 14027432133)) (node (lf 132506789159081) (lf 107762474844186) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 29139004497941) (lf 3440993) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638464533) (lf 6641602571436743295004) (lf 31339638464533) (lf 31339638464533)) (node (lf 990909030104334484) (lf 127552744914956) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9372026984762365821102) (lf 8781587017975575740452) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1286173) (lf 878300893584719896) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 1135017068535447592) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701855) (lf 7231862345302922264590) (lf 69825498701855) (lf 69825498701855)) (node (lf 206716307046456) (lf 129754989428796) (lf 206716307046456) (lf 206716307046456))) (node (node (lf 1008911880251736216) (lf 954870334661230632) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1630403) (lf 76974940848136) (lf 1630403) (lf 1630403)) (node (lf 130307766132933) (lf 8707556838504631844884) (lf 130307766132933) (lf 130307766132933)) (node (lf 17114833121) (lf 130857453863016) (lf 17114833121) (lf 17114833121))))) (node (node (node (node (lf 1106053) (lf 1144052859925168320) (lf 1106053) (lf 1106053)) (node (lf 95119098552483) (lf 1008900883859898412) (lf 95119098552483) (lf 95119098552483)) (node (lf 12027736550504384708614) (lf 8191020976244990836744) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13208337187768711561254) (lf 129752305074196) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 1138699) (lf 3522875) (lf 1138699) (lf 1138699)) (node (lf 7315365933) (lf 1144030866671910996) (lf 7315365933) (lf 7315365933)) (node (lf 7449731087) (lf 7305550241306580729868) (lf 7449731087) (lf 7449731087)) (node (lf 68726792478821) (lf 8117504225823265783834) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 7822230220957885309060) (lf 3244397) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515687) (lf 900825489059872796) (lf 1515687) (lf 1515687)) (node (lf 6241869851) (lf 8707754992490189996044) (lf 6241869851) (lf 6241869851)) (node (lf 16175177961) (lf 122058944790596) (lf 16175177961) (lf 16175177961))) (node (node (lf 10537312397) (lf 878300893853155356) (lf 10537312397) (lf 10537312397)) (node (lf 139100906021037) (lf 9298023798844391161900) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843297) (lf 8117414147233648443406) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 8560289157077627813956) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3178765) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855906) (lf 1135014320159031342) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128106595131529) (lf 90169080578056) (lf 128106595131529) (lf 128106595131529)) (node (lf 57731273498665) (lf 8707754996888236507156) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1171471) (lf 3162439) (lf 1171471) (lf 1171471)) (node (lf 3154436111) (lf 1080990363735162982) (lf 3154436111) (lf 3154436111)) (node (lf 184725470445649) (lf 84671790792716) (lf 184725470445649) (lf 184725470445649)) (node (lf 8855504637150434525356) (lf 103365099356196) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 31337759285257) (lf 3252619) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416622761) (lf 9150611967044938924060) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057755) (lf 8781641047976964751372) (lf 68725987057755) (lf 68725987057755)) (node (lf 1859795) (lf 1802332) (lf 1859795) (lf 1859795))) (node (node (lf 52231030431759) (lf 1116999920441557020) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362592303) (lf 1080973873409556526) (lf 4362592303) (lf 4362592303)) (node (lf 6913024035) (lf 8781541969884674048014) (lf 6913024035) (lf 6913024035)) (node (lf 16980484317) (lf 8707854103567829532742) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 13221601413) (lf 3424537) (lf 13221601413) (lf 13221601413)) (node (lf 15503581351) (lf 1080966174479351866) (lf 15503581351) (lf 15503581351)) (node (lf 1925325) (lf 8781496930589865377800) (lf 1925325) (lf 1925325)) (node (lf 132506789404873) (lf 8560289130689348747284) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1812127763) (lf 3359063) (lf 1812127763) (lf 1812127763)) (node (lf 4362461225) (lf 8264852999531353325596) (lf 4362461225) (lf 4362461225)) (node (lf 51132995510293) (lf 90169349013516) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192090855) (lf 8191237164420267802660) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 32437673631771) (lf 3441023) (lf 32437673631771) (lf 32437673631771)) (node (lf 104466222637210) (lf 9297969753449839362088) (lf 104466222637210) (lf 104466222637210)) (node (lf 139103322218653) (lf 8781316789903305113614) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980549861) (lf 8117450201319434911804) (lf 16980549861) (lf 16980549861))) (node (node (lf 1302685) (lf 1135014319085289502) (lf 1302685) (lf 1302685)) (node (lf 9371810785588751483038) (lf 9298239982621621616704) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 57731139018789) (lf 8781650056275731136526) (lf 57731139018789) (lf 57731139018789)) (node (lf 17114816751) (lf 8781650092559614853200) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 13355786375) (lf 3522863) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402149) (lf 116561655914580) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906480325) (lf 127552476479496) (lf 15906480325) (lf 15906480325)) (node (lf 9150666052578913616040) (lf 120956614574106) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 83417800140907063963435012) (lf 3375461) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11363716797751741415444) (lf 7822194192156302082076) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1098999269653250196) (lf 103363488743436) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 62129856946281) (lf 129753378816036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 33537051025421) (lf 954870333587488792) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221977645) (lf 9298167911833444024360) (lf 35738221977645) (lf 35738221977645)) (node (lf 105785658228184424664121374) (lf 8117306060842591354894) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2056315) (lf 8781641074365243818044) (lf 2056315) (lf 2056315))) (node (node (lf 1306097770557636643) (lf 1035935127954047016) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 55531042021381) (lf 5460875831733246869512) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108474179749) (lf 7231862348601457147924) (lf 128108474179749) (lf 128108474179749)) (node (lf 17114800321) (lf 8707908158857985982556) (lf 17114800321) (lf 17114800321))))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 1116999921515298860) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023044231) (lf 6051225685288554807304) (lf 127008023044231) (lf 127008023044231)) (node (lf 131407277777063) (lf 8117414150532183326740) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1155211) (lf 3375425) (lf 1155211) (lf 1155211)) (node (lf 59927477723149) (lf 1135024766928781398) (lf 59927477723149) (lf 59927477723149)) (node (lf 14966972615) (lf 8559928838321111941132) (lf 14966972615) (lf 14966972615)) (node (lf 13429788193594314358828) (lf 122056126218266) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5838675991) (lf 3162479) (lf 5838675991) (lf 5838675991)) (node (lf 1368215) (lf 1008916278163537948) (lf 1368215) (lf 1368215)) (node (lf 14967087323) (lf 8191291194421656813580) (lf 14967087323) (lf 14967087323)) (node (lf 1085498367919587536) (lf 114362497499206) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14832345229) (lf 878307490923020316) (lf 14832345229) (lf 14832345229)) (node (lf 139101174472885) (lf 9298113870836938735660) (lf 139101174472885) (lf 139101174472885)) (node (lf 123710025212113) (lf 107761669537806) (lf 123710025212113) (lf 123710025212113)) (node (lf 14020088513050675347516) (lf 8781695121958818873412) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4630585349) (lf 3293453) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113757855876) (lf 109964250480692) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1044945627757707400) (lf 107761266884616) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66528037642341) (lf 8191291198819703324692) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11745353871) (lf 3162443) (lf 11745353871) (lf 11745353871)) (node (lf 11142328850567594819598) (lf 1117024662070427760) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5839167571) (lf 7674539165976971395084) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 1343524) (lf 1957999) (lf 1957999))) (node (node (lf 10330428896601853558792) (lf 3449251) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711688377) (lf 9298275991627431346204) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057693) (lf 8781695091172493295628) (lf 68725987057693) (lf 68725987057693)) (node (lf 8121131109) (lf 1949806) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671579287) (lf 1144021518205829148) (lf 10671579287) (lf 10671579287)) (node (lf 4228243487) (lf 8412580087702768582708) (lf 4228243487) (lf 4228243487)) (node (lf 15772475619) (lf 8707800029585975410702) (lf 15772475619) (lf 15772475619)) (node (lf 139104664527037) (lf 8781695123058330501190) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1105927) (lf 3162395) (lf 1105927) (lf 1105927)) (node (lf 2751782949) (lf 1144021520219095098) (lf 2751782949) (lf 2751782949)) (node (lf 1925327) (lf 8191237149027105013768) (lf 1925327) (lf 1925327)) (node (lf 128108608430249) (lf 90170288537626) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10403111059) (lf 3490135) (lf 10403111059) (lf 10403111059)) (node (lf 7583670313) (lf 7084306414808068325404) (lf 7583670313) (lf 7583670313)) (node (lf 121510330785989) (lf 8707601870102859120652) (lf 121510330785989) (lf 121510330785989)) (node (lf 140203907735759) (lf 108862657576996) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 85232590957988797898440714) (lf 702645114081869848) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 137451705688218) (lf 9297996775047603634216) (lf 137451705688218) (lf 137451705688218)) (node (lf 9298167940976811344028) (lf 7674539167076483022862) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16443547829) (lf 108864268189756) (lf 16443547829) (lf 16443547829))) (node (node (lf 1581215) (lf 878296496611885096) (lf 1581215) (lf 1581215)) (node (lf 1441187619047702584) (lf 1035953272043389028) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 107598678076773038304280612) (lf 6051225691885624573972) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 17114718399) (lf 122060555403356) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 13355901063) (lf 3326257) (lf 13355901063) (lf 13355901063)) (node (lf 128104447385737) (lf 126457260564582) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906480269) (lf 8560280116893024223240) (lf 15906480269) (lf 15906480269)) (node (lf 8255283307) (lf 7231970438291049119770) (lf 8255283307) (lf 8255283307))) (node (node (lf 99516339626131) (lf 3359079) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025317) (lf 9297933718055750565916) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976631495) (lf 8781496932788888633356) (lf 122609976631495) (lf 122609976631495)) (node (lf 7584211049) (lf 8781641061171104284708) (lf 7584211049) (lf 7584211049))) (node (node (lf 51129237020685) (lf 1116999920173121560) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311917) (lf 8855220876281263800364) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025162911) (lf 107761669537806) (lf 123710025162911) (lf 123710025162911)) (node (lf 8523833403) (lf 8191246189211708604484) (lf 8523833403) (lf 8523833403))) (node (node (lf 124255955353763) (lf 1135014319756378152) (lf 124255955353763) (lf 124255955353763)) (node (lf 11953940565910645915652) (lf 6936615357632695353352) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 134705543946405) (lf 8117306064141126238228) (lf 134705543946405) (lf 134705543946405)) (node (lf 16980582641) (lf 8781695136252470034526) (lf 16980582641) (lf 16980582641)))))) (node (node (node (node (node (lf 548869) (lf 16980385985) (lf 548869) (lf 548869)) (node (lf 55528894308389) (lf 837764098019508268) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412634141899923931268) (lf 8707502788712033533960) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074083391570215076) (lf 107762072190996) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1188972292462395396) (lf 3424567) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1044936279962468488) (lf 139651400097918) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7449747535) (lf 8781650052977196253192) (lf 7449747535) (lf 7449747535)) (node (lf 15906726115) (lf 107762474844186) (lf 15906726115) (lf 15906726115))) (node (node (lf 117110136316053) (lf 3539303) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098981675520925844) (lf 7084360458003596869660) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 118211594469526) (lf 8560172032700990390284) (lf 118211594469526) (lf 118211594469526)) (node (lf 7584161873) (lf 120958896275516) (lf 7584161873) (lf 7584161873))) (node (node (lf 12684861595) (lf 756690508633669660) (lf 12684861595) (lf 12684861595)) (node (lf 68723570745373) (lf 9297969755648862617644) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202699579551) (lf 122055320911886) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980598971) (lf 120959433146436) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 125906229469349) (lf 109962840858670) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489704943750) (lf 8191047997842755108872) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071984270166999238) (lf 107762072190996) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1206988890263601156) (lf 3547567) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 103365704188044) (lf 1135030264486920288) (lf 103365704188044) (lf 103365704188044)) (node (lf 16040714383) (lf 7231790286609372577804) (lf 16040714383) (lf 16040714383)) (node (lf 139104396091565) (lf 8560280126788628873242) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14429642899) (lf 3482023) (lf 14429642899) (lf 14429642899)) (node (lf 4362543145) (lf 1144024266984898588) (lf 4362543145) (lf 4362543145)) (node (lf 16846151899) (lf 122055186694156) (lf 16846151899) (lf 16846151899)) (node (lf 811091) (lf 129755660517446) (lf 811091) (lf 811091))) (node (node (lf 121508719730829) (lf 963877533110681628) (lf 121508719730829) (lf 121508719730829)) (node (lf 7084401006900703232156) (lf 9150666019036560490540) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1843423) (lf 8781532962685419290638) (lf 1843423) (lf 1843423)) (node (lf 16980598973) (lf 8707800060372300988486) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 4630683653) (lf 3293455) (lf 4630683653) (lf 4630683653)) (node (lf 11342766243) (lf 1080971125033140276) (lf 11342766243) (lf 11342766243)) (node (lf 876623) (lf 122054918258696) (lf 876623) (lf 876623)) (node (lf 13282196226605860044840) (lf 122055723565076) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1712271) (lf 3211601) (lf 1712271) (lf 1712271)) (node (lf 130853629116558) (lf 1144050657881211000) (lf 130853629116558) (lf 130853629116558)) (node (lf 14430134419) (lf 8707556834106585333772) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574767) (lf 7231970443788607258660) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10268893321) (lf 3219847) (lf 10268893321) (lf 10268893321)) (node (lf 1531963) (lf 7084333437505344225310) (lf 1531963) (lf 1531963)) (node (lf 12839492372788973043740) (lf 7305577264003856629774) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8389566517) (lf 127558247841886) (lf 8389566517) (lf 8389566517))) (node (node (lf 14966579351) (lf 837756401438113822) (lf 14966579351) (lf 14966579351)) (node (lf 17114341567) (lf 8855301948771138011194) (lf 17114341567) (lf 17114341567)) (node (lf 57731139264581) (lf 129751902421006) (lf 57731139264581) (lf 57731139264581)) (node (lf 69826438225983) (lf 130855843250256) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1543626759) (lf 3457315) (lf 1543626759) (lf 1543626759)) (node (lf 31338833158153) (lf 1008913531800387648) (lf 31338833158153) (lf 31338833158153)) (node (lf 1794187) (lf 114358336749576) (lf 1794187) (lf 1794187)) (node (lf 128108474212521) (lf 8117306067439661121562) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 15944596496403) (lf 3318163) (lf 15944596496403) (lf 15944596496403)) (node (lf 1369155863667130408) (lf 8855193845887406506012) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 134705007206549) (lf 114358605185036) (lf 134705007206549) (lf 134705007206549)) (node (lf 9372026984762366017742) (lf 114360215797796) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 8043618172539944263818) (lf 878296495538143256) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723839311931) (lf 1035937876733116456) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690034719) (lf 8781343811501069385742) (lf 53332690034719) (lf 53332690034719)) (node (lf 1693419988130267192) (lf 120958896275516) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 1581209) (lf 864783496760524840) (lf 1581209) (lf 1581209)) (node (lf 565315) (lf 1117024662405972080) (lf 565315) (lf 565315)) (node (lf 130307497681061) (lf 84672327663636) (lf 130307497681061) (lf 130307497681061)) (node (lf 1148555359906676926) (lf 129757271130206) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 548871) (lf 1144052860462170336) (lf 548871) (lf 548871)) (node (lf 88255274378863047984037892) (lf 109962706640940) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504854511682) (lf 7231790284410349322248) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 61029942616135) (lf 120956211920916) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 13490135177) (lf 3359035) (lf 13490135177) (lf 13490135177)) (node (lf 3020201997) (lf 1117009268907638868) (lf 3020201997) (lf 3020201997)) (node (lf 5302181903) (lf 78074720927756) (lf 5302181903) (lf 5302181903)) (node (lf 1126030764565946594) (lf 8781532969282489057306) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 7822230220957885309074) (lf 3539307) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 516119) (lf 7084387479601361141788) (lf 516119) (lf 516119)) (node (lf 6376104027) (lf 108861046964236) (lf 6376104027) (lf 6376104027)) (node (lf 16175194345) (lf 114362363281476) (lf 16175194345) (lf 16175194345))) (node (node (lf 121506572230805) (lf 783712106397941788) (lf 121506572230805) (lf 121506572230805)) (node (lf 103916399665309) (lf 9297996777246626889772) (lf 103916399665309) (lf 103916399665309)) (node (lf 9371954918371161129118) (lf 7231970431693979353102) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16846250171) (lf 130855037943876) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597587) (lf 3211529) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 1080959577409585198) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107132035271) (lf 90169080578056) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 7674737328758622568468) (lf 1908841) (lf 1908841))) (node (node (lf 13758734477) (lf 3260741) (lf 13758734477) (lf 13758734477)) (node (lf 1062952877763625100) (lf 1080989267981631588) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 184724396580942) (lf 8117234002149041668108) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104127393965) (lf 8707908122574102265882) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7895918115861830975622) (lf 3473779) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639529) (lf 8855446047466539712540) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956933029675162) (lf 8191345237617185357836) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2007251) (lf 127557308317776) (lf 2007251) (lf 2007251))) (node (node (lf 34636696870927) (lf 1080949681804935196) (lf 34636696870927) (lf 34636696870927)) (node (lf 9298010295745849426076) (lf 9297969756748374245422) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1843409) (lf 8191246159524894654478) (lf 1843409) (lf 1843409)) (node (lf 16980549869) (lf 127556637229126) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 13221568645) (lf 3277077) (lf 13221568645) (lf 13221568645)) (node (lf 11745419427) (lf 878307492936286266) (lf 11745419427) (lf 11745419427)) (node (lf 1695949) (lf 7231970428395444469768) (lf 1695949) (lf 1695949)) (node (lf 128108608659657) (lf 8560280123490093989908) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 114358739894408) (lf 3342673) (lf 114358739894408) (lf 114358739894408)) (node (lf 3154485289) (lf 8855211858086892765208) (lf 3154485289) (lf 3154485289)) (node (lf 51132995625029) (lf 7231862344203410636812) (lf 51132995625029) (lf 51132995625029)) (node (lf 110620845065368920025317422) (lf 7305793448880598712356) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12416393353) (lf 3359103) (lf 12416393353) (lf 12416393353)) (node (lf 105016045559963) (lf 6862999535715749363752) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709890928845) (lf 8191020979543525720078) (lf 123709890928845) (lf 123709890928845)) (node (lf 16712114405) (lf 130857453863016) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606218076303) (lf 1026927928028200990) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819226783) (lf 1144024269400817728) (lf 12819226783) (lf 12819226783)) (node (lf 59930430971973) (lf 8781641049076476379150) (lf 59930430971973) (lf 59930430971973)) (node (lf 14093884496544365527102) (lf 8781641085360360095824) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4765048839) (lf 3309861) (lf 4765048839) (lf 4765048839)) (node (lf 7046766601) (lf 1116999922857476160) (lf 7046766601) (lf 7046766601)) (node (lf 14832771277) (lf 8781587002582412951560) (lf 14832771277) (lf 14832771277)) (node (lf 136904835670185) (lf 108861986488346) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 46731190542357) (lf 3490145) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538661720085) (lf 6862963500321660567580) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269653364884) (lf 129751768203276) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372026984762097385646) (lf 120957285662756) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 15944730714125) (lf 878304192119652376) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064438813) (lf 8265096200508301541416) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364451359) (lf 7305649321597894688782) (lf 69825364451359) (lf 69825364451359)) (node (lf 16712114409) (lf 130854501072956) (lf 16712114409) (lf 16712114409))) (node (node (lf 1335331) (lf 963877533915988008) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 7674476113383164837896) (lf 1728707) (lf 1728707)) (node (lf 130307766132901) (lf 8781343814799604269076) (lf 130307766132901) (lf 130307766132901)) (node (lf 17114833089) (lf 130857722298476) (lf 17114833089) (lf 17114833089))))) (node (node (node (node (lf 1138821) (lf 1144050660901912768) (lf 1138821) (lf 1138821)) (node (lf 99517145063587) (lf 1026927928967725100) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217821735768159698950) (lf 8559955857719852957704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777123) (lf 130851816718356) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 106507) (lf 3277117) (lf 106507) (lf 106507)) (node (lf 7315234829) (lf 1008923977362178134) (lf 7315234829) (lf 7315234829)) (node (lf 14027448519) (lf 7674485122781442850828) (lf 14027448519) (lf 14027448519)) (node (lf 68727060930661) (lf 8191291202118238208026) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1237015) (lf 3260781) (lf 1237015) (lf 1237015)) (node (lf 1515671) (lf 8855301932278463594524) (lf 1515671) (lf 1515671)) (node (lf 8255168603) (lf 8781541968785162420236) (lf 8255168603) (lf 8255168603)) (node (lf 132507057856721) (lf 127556503011396) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12684861589) (lf 837755301926486044) (lf 12684861589) (lf 12684861589)) (node (lf 139100906021021) (lf 1080973873275338796) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332690051153) (lf 8560136005003482988558) (lf 53332690051153) (lf 53332690051153)) (node (lf 68727732019261) (lf 8707863109667572662340) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 872488965) (lf 3195149) (lf 872488965) (lf 872488965)) (node (lf 8412490009117514285188) (lf 837768496066019380) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1044949476249747652) (lf 8117306057544056471560) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66528037642343) (lf 8781541973183208931348) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9961593097067773902854) (lf 3211591) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4228243471) (lf 1080990367493259366) (lf 4228243471) (lf 4228243471)) (node (lf 15101206729) (lf 6936669403027247153164) (lf 15101206729) (lf 15101206729)) (node (lf 9298240007368015970476) (lf 107763145932836) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10330428896601853558792) (lf 3375481) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416622745) (lf 9150666010240467468316) (lf 12416622745) (lf 12416622745)) (node (lf 51133398294557) (lf 8560289126291302236172) (lf 51133398294557) (lf 51133398294557)) (node (lf 137455329886418) (lf 1818718) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 10551816850382935736334) (lf 1134992877333479452) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592287) (lf 7084387492795500675124) (lf 4362592287) (lf 4362592287)) (node (lf 15504023779) (lf 114358739402766) (lf 15504023779) (lf 15504023779)) (node (lf 16980484285) (lf 8781641079862801956934) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 11074183301) (lf 3473689) (lf 11074183301) (lf 11074183301)) (node (lf 15503515783) (lf 1080971125435793466) (lf 15503515783) (lf 15503515783)) (node (lf 1679499) (lf 7305793433487435923464) (lf 1679499) (lf 1679499)) (node (lf 132506789404841) (lf 8707863083279293595668) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10134659219) (lf 3408215) (lf 10134659219) (lf 10134659219)) (node (lf 7583686697) (lf 8855148809891132719132) (lf 7583686697) (lf 7583686697)) (node (lf 64327135043605) (lf 8117306059743079727116) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735787) (lf 8707745998485074772004) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 32437673615379) (lf 3506559) (lf 32437673615379) (lf 32437673615379)) (node (lf 137451705696443) (lf 7084387486198430908456) (lf 137451705696443) (lf 137451705696443)) (node (lf 139103053717661) (lf 6051225688587089690638) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980549845) (lf 8560172059089269456956) (lf 16980549845) (lf 16980549845))) (node (node (lf 12953313437) (lf 1144001176099864606) (lf 12953313437) (lf 12953313437)) (node (lf 1581121) (lf 1008922878186094676) (lf 1581121) (lf 1581121)) (node (lf 64328745918533) (lf 8707908115977032499214) (lf 64328745918533) (lf 64328745918533)) (node (lf 17114816735) (lf 8707908152260916215888) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 10134610055) (lf 3178801) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402121) (lf 117661167542358) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758931085) (lf 129751499767816) (lf 13758931085) (lf 13758931085)) (node (lf 1925227) (lf 127553684439066) (lf 1925227) (lf 1925227))) (node (node (lf 83418980732527781374738436) (lf 3391845) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916265447589) (lf 8264916049926136627228) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 8117414146134136815628) (lf 1761367) (lf 1761367)) (node (lf 62129856946257) (lf 130852890460196) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 51129237069837) (lf 1026927927625547800) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221977629) (lf 8855464068462118993960) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025195735) (lf 8191093037137563779086) (lf 123710025195735) (lf 123710025195735)) (node (lf 8523849851) (lf 8781695117560772362300) (lf 8523849851) (lf 8523849851))) (node (node (lf 11208532131) (lf 1080956278874701864) (lf 11208532131) (lf 11208532131)) (node (lf 1459221260487139394) (lf 5682236760618164142088) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 134706081079493) (lf 7305649324896429572116) (lf 134706081079493) (lf 134706081079493)) (node (lf 17114734817) (lf 8781695135152958406748) (lf 17114734817) (lf 17114734817))))) (node (node (node (node (lf 1138823) (lf 3227907) (lf 1138823) (lf 1138823)) (node (lf 125906229436579) (lf 1135001673426501676) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489772093634) (lf 84671522357256) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108608413863) (lf 8560136008302017871892) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1171595) (lf 3408193) (lf 1171595) (lf 1171595)) (node (lf 103915460010125) (lf 1144031966183538774) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 8707502790911056789516) (lf 16040714439) (lf 16040714439)) (node (lf 139104396091627) (lf 127553684439066) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2080563219) (lf 3211631) (lf 2080563219) (lf 2080563219)) (node (lf 104465954029718) (lf 1026930676673052700) (lf 104465954029718) (lf 104465954029718)) (node (lf 14832853203) (lf 8560226075896518934540) (lf 14832853203) (lf 14832853203)) (node (lf 1007733) (lf 1622086) (lf 1007733) (lf 1007733))) (node (node (lf 14832607389) (lf 109961632899100) (lf 14832607389) (lf 14832607389)) (node (lf 103915996946589) (lf 8855401020266358947884) (lf 103915996946589) (lf 103915996946589)) (node (lf 15101321437) (lf 8117450176030667472910) (lf 15101321437) (lf 15101321437)) (node (lf 14020088513050675216444) (lf 8781713136357328388164) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1409392645) (lf 3326221) (lf 1409392645) (lf 1409392645)) (node (lf 3154452519) (lf 954870335466537012) (lf 3154452519) (lf 3154452519)) (node (lf 1044949476249747592) (lf 108860778528776) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129454227497) (lf 8560226080294565445652) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7600842271574514024582) (lf 3195211) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403384938639) (lf 1135039060579942512) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 84671790792716) (lf 14430150867) (lf 14430150867)) (node (lf 62129856929895) (lf 120957285662756) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1261038683667218440) (lf 3473785) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12416524441) (lf 6420223629252828135454) (lf 12416524441) (lf 12416524441)) (node (lf 68725718556701) (lf 5682263785514463297550) (lf 68725718556701) (lf 68725718556701)) (node (lf 8121131093) (lf 122060555403356) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671579279) (lf 756691608145297438) (lf 10671579279) (lf 10671579279)) (node (lf 8523341871) (lf 8855301945472603127860) (lf 8523341871) (lf 8523341871)) (node (lf 15504007331) (lf 8781587005880947834894) (lf 15504007331) (lf 15504007331)) (node (lf 139104664395965) (lf 120960238452816) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1006706695) (lf 3195163) (lf 1006706695) (lf 1006706695)) (node (lf 2751782921) (lf 109964048818240) (lf 2751782921) (lf 2751782921)) (node (lf 1695883) (lf 8560172030501967134728) (lf 1695883) (lf 1695883)) (node (lf 132506789388489) (lf 7231862351899992031258) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14161207443) (lf 3539287) (lf 14161207443) (lf 14161207443)) (node (lf 7583834157) (lf 900812294920142876) (lf 7583834157) (lf 7583834157)) (node (lf 121510330785941) (lf 8781388846397831544844) (lf 121510330785941) (lf 121510330785941)) (node (lf 140203907735727) (lf 8117459195324550135844) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 85232590957989897410068490) (lf 878287699444989976) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1548349) (lf 8855301938875533361192) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811278492) (lf 84671925010446) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16443416757) (lf 8117459208518689669180) (lf 16443416757) (lf 16443416757))) (node (node (lf 1843359) (lf 783718703467708456) (lf 1843359) (lf 1843359)) (node (lf 12953575613) (lf 1080989268317175908) (lf 12953575613) (lf 12953575613)) (node (lf 130307766132963) (lf 84672327663636) (lf 130307766132963) (lf 130307766132963)) (node (lf 17114587327) (lf 127558113624156) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 13356032135) (lf 3391797) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160329) (lf 131954818244720) (lf 128105521160329) (lf 128105521160329)) (node (lf 8707854109071898083468) (lf 8707854069482969071624) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960547) (lf 103364428267546) (lf 7449960547) (lf 7449960547))) (node (node (lf 117108525670547) (lf 3408231) (lf 117108525670547) (lf 117108525670547)) (node (lf 103915996881045) (lf 9371720694350722990108) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 7305793435686459179020) (lf 118211661586583) (lf 118211661586583)) (node (lf 7584211025) (lf 8781713118765142343716) (lf 7584211025) (lf 7584211025))) (node (node (lf 51131384569877) (lf 1135014318682636312) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311901) (lf 6862999537914772619308) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202833862815) (lf 108861181181966) (lf 140202833862815) (lf 140202833862815)) (node (lf 8255266875) (lf 8560181070686570725444) (lf 8255266875) (lf 8255266875))) (node (node (lf 1351717) (lf 1144021519011135528) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 7231763262812585050120) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041039229124) (lf 8191093040436098662420) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 16980582625) (lf 8781713150650979549278) (lf 16980582625) (lf 16980582625)))))))
set_option maxRecDepth 524288 in
private def p33933 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1124223912d0396371a3e7c7db08e621d414e869b06ce1f3a43ac1cb1b991f3e22a844f05ca0ba4159823f0de20af420c8875114e25643e78bcf03ae2c9a08fc15b02ba047c83381baa23b4374244859508a6113c89e8477223a44ec6ce513d890e122464c859508a6113c89d8d2ca2671f6c2c750f7a1ba448424490f7226644f28a1c04f012545063d387b30e6d44fe03a842d09e944f66e084731b3944ce2ca90dd08a6113c899913b8fb6072c2c751398ba23b4289bc26520b544d622a844f0e1e186c3735133890e437489090f7223a11cc7f14da79b4e11cc6e750f7814612ac24384890892111c2228595095214c423f912f0f2a14f4229845108ae113c87b807b0396163c05f87db0fbe0acc7f780c518f20a5c82c8fed084710ac211913184aa0b1287bc453089e37246e387db07c6163c40a81ab03861c3c6af8dc521b60a5c34c80a90ba220d46b9894510ba056c0ac834701a6352c0cb90f6a25f114c227912f0fb6163c0e58d82a1b7244448c894511ce217441e90daa25f37247f780c518f200dc14b911ba252029a86ed12121ba446a896c799053a060434d901d015144ae1f083e5063d44a680e869aa1bb121423b8d27090a11cc89780c518e6113c895912900f6449c7f2826f0892111489681ab037e00dc7ee8fe71d3a0a5c86e8177014e251c41a882f128a021c42e800b02b144be24284891b8544b68958485018a31cc03d912b225212142558457089e02fc15991271fca416414b8f48a257120c2428faca25312142438fe8a0b300dc1379058a24f186c21584f4a24b096c17451238f2a1a6a890c48508ea3c5423a84890b2a1154229844f223a1c2c3ed858f0dda02f46ce511f91ce21ea88ec4871f1d446e2428f88a1a7010c869511987da405418f84f5084a091c22f849d0066131c282511784fe0534049511580b211cc2728404839307140e4831ea22709048015111807e02ac80e8698a21f239c48c510d88ee02ca2c8c05b081116362c8845b0b191b7622e84650b151b5e36e86d708d5442e0938504a2130d0414351078206441619b8306a20702848755101833e065c27750ff810a21064208945105943f633386b0a1f70c5c18981d2a1f316842af48c39186113287bc2ff075543d645588c6a1e7010c878c0a721df12bc876c83f1136233a875c3cb06a920c649a8830a1d30b0c12a86e6a1cf210c4ebc9471225227e44f82f2869b05541a649c787660ee44e390b113ad439644e90e392a2253a870c5190362056286fd0d1014d260e0ef81e51305437628a8177106e217c86dc0a500060562455c947115543660ac90d7a04220d2869d0d30149435625f8506a1a70fe4868c83f113622ca867c8b9126a2112472c8e5128a2312452c8a5114e2532866c09d013e12e404880cea19703c4179488f92a2223a864c3cf0585431e32b90c4a0ff02841c8907ea18b093431550c38bbe1cda178c32505e143061e886eaa147027485150bf8eb20c22833c31120ce218a70fc1811c3d33060bf8cc0a1630f3485850bd9296234285dd0a9027942e61ce8333216f1d641834871924e21c285ac09f214d42ce2bf8858a16302843c6835ca15f08e415350ad914224ee49e893aa15704fc854c8271281429e36f82c6a13b028484e50a586660c1a851c6a705590bc63b582f1214321fc49c509f9bc205dc70e48299052229242ac93d10a942761e18354a137236c481c9271205214e4a588529253214409d482b905624a439450998592214284bc87f10a542562db862a913f227c43fc94b10fd220e4158883062123f64a888fca12704ec815c31120562142848c7810e6d423e3ae830890b304bc18f4827904e2162846c78d0e6d404e3c6901291ab23f44a888508593254446a42c7858e0c64164508b82460542844c1f704b1213e490884ea10f12fc27850858a460592841c1c1210306f418f507f8f0e0d6a83ec12320f712fc28250798e9e419283bc7550f861cc430050758eae1f0a839c2510b7e18a2304c72b0e6613ba301c6030e5a1822838c7b510321564837c3410ea21dca836c19909ca156a19fc33f050d242e3ee88169047208c485506b922a41a649a88aca01b01548065067927a221a27ac3ed084513b6276872f09e90a26395873309d50a161428315051141961a08772a0c70d0c3b950618b4a164282fc25520bb16dc314505b80820a3c82cc0a720af0b8c82ac837128e21e2829c3e70b9e00f41fd4821814e20e441088ad07f541462e78698a09f20ec826c92111c5412e1f385d900920fea824c4c10e6d411e01d8269010d4116342846aa0870c1419b810c90df239c43750418a4a1cda81fc70d0d0a1ad281ec06b20770aec05c50398a5211aa80dc0412036029e04b80a6a06f012481ac2632067019404340b9813202e2818c5bf04a207f246bc4fb0e52235c4a5892a916b251445a502f90d6251c417502d8df21a62815c951110540a603580b8a04f20d4812c9451081408e0a3831ea043251442e501f90be251c421501d9232239c41e501b841e21b641c893510d9406629c87450f3d23be47888eea02f12f427d5015849a0c7a809c3cd06b940461e6878d06b1403e25380be845308641148032a01b11dc203500b8dca402612a862c96f318c431a8b78a00f0934314500582461412801c5b10c25085610a82230065) (ReplayFast.packedGroup 6 0x1b9c159860b082a327c0ba8d64882b123c2238443052a0b9443c887d128e226c48988bb0d3610543cc8065180522b60b685a508de1474890855b038e22b2490c16d194205d40bd81811ace35546e780a10386436a471c8e3124222ba432c51d0ab506ee07b8f1f091e12345f78dc90916120c2d284810fb61c4c0dd81dd03aa2c5c59d8b2f07b21f444a7895111d2166a0ddc7130fb616948a581e303ce2cec56b8acb078204643e88865037531b66368d2f02f2330a636c17503023a92635c7990d3531a601b826f014e41541744797806e1e5a5f7c0c701ed280e72c84d51f35246682a82e4922f1f7416086ec922b0f2c1ac49098e2612ea480c9dd141a0b5450148ad8fb6459244bc7130fb6452c40a88170e9a1f0c399852722e521ee1498cee90bb139c39b916307e211aa19ec33d0ee503de78f84831eca3c7c24784831b6e030407b484d927a240207bcf1f0916120c07b81cb1e5903de78f8919013e122c24180f7109a21747e481811a3921760b6885d1a3605e40bf8cbd179e32aa42ec16d02ea05ec0c0918a909b05b404f8c6f1a3a05d40bd8e9721b638f2224c89b10f903de0628f1f090624642458449088e03dc5f78c6b18da31bc8968c6881ef03dc78f8483109a122c456885d1f9234747e9879920cd217678f80f7115a120c48c884d013e120422488971a4202a441e88e710f6226417282e90566096c13180bf1dd60054011807900ee369c895885c912f3c7c07b88ad0906213404f8481088e461c44b48ad89062464426809f0916120422488ad1a3a3f4c83380a90f2a20f447385ad10f60b9417482b304de02fc7e8807900ee1c3c89588150fba457a456cc6f1231225e833869b1226245c4a3892110f2225c17282e90566096c13180bf2276334a07bc0c51e3e120c48c884d013e112422380f7115a2fbc634912d18d922b678f809f1232120c42680c501ee122c2248447230a3c7c04f89190906213406280f707ae21747988f1f0906120422384450d36244c48a8917128e24d4490882f121222b447190671a36151c26685a70fb6458423084530a4e3bb43e187550e9a205c3878d1f04de414c8198d01006a102a776c81510261c3c3b18d1f04de414c81986491a0200d4897485d890611243ca8eed0f32348401b85a70fb602a440a88370e1e251c42e8fd69ddb120c2248d1b006e169c3ed80a9102a20dc38789471f962176417918e81ef122c241848101ee4484635484d852a3cc207bc3d907b60f5c2458483089231bc68e8fd320ce00dc2d680a90f2a0d9c41a8837107225144a3893510ba20bc4268eed1d2e0624291855d210a07b426680d101b204c407b8e3c9ddb120c2458065091e1124222811f02ba097c0698083232638f2637c4812241246604f848d0916120c22484471fb6348c7ea81cb225a3f3c48c816d02ea05ec8c14919888e120c2468fdb052a348c240848b1faa072c0628c6f006e029c41e88e712321a642e28839126a213441b8947105e20d44a2885d10f6419c224912d1f9e027c8c882e505d20acc12d8263017e45747765195897e1cda8c8c48b091a120c7ea85a100ca123c224844507ae0f6c1b383d906f2464408f815d04be034c0418e43232704c40cc81eca3233a640c4908503da460c068813101e9463e1379032925724ac394518d80a2062c06c8112a3173a545e78e3aa30f1e648c35189804608da8c3c4831f7d46167e48d1d225a3f4a432c95711e221928c1ce9921b6390a8c0c3eb086a44528bfc0430b9e20828bec54322f721cc46351779226251c463484b88e645da045c947109502260458001011145e602f915aa2ef0fac2ac84e309ba459a8bac711097545ce2c4812b0a0d45c649a884ca2df21744a288a8a2db23b446cc93d11b145ae12482c48e371c6c25d516986860c7a87cc51d21f1459e8b1846aa2cb43542c451638d1a1a2c39b5161839644ca8afd12b063e1dc440c515d802a008c15682369f4b23447d484911f49234624384851f75214e42988d0a2b709bc043515982620432899c5a72265455e3f2858ea2ab1cb439887c2a2a71c4c8a8c7db0dd9453e4c281dd133945361568af8a2971c4c3ed9121102a163c40b878522931d343e1506d88e641b28a3c3cb228b1e1c1ab513d87e21cda470c2950526345241fc89b107d21ce4a388e0857b221c49e88730579221e4438310a27700540118da6a25f171420551218a3a1f6c2cf858ea23b12246d550f787d611dc02a85f5080d437605090db81b24212833c0370f9d369e1c482eb055a08ca5e7c0d90a52059243ac037014d1f3e223911a8f2f029441a8837128a251c42e882f02b2002c04344ab806e021a211d0dd0846120c24384891f66114c22785950fb6163c0e58daa88474374229844f0b2a108c2c487db0b16447487b87ce88473c4486e911d21ee448425584870912111c2ca8453089e1e5c3e7858f0fbe108c8978fef0f323dba211c47308a2115c2278f751b4e3fe403d80bf053a03141598c8120b2108c7fb47cfa242121c24487cf179e072c6d3479788e612242ca8453089e1f6c2c787cf179e21d40ba879690eb072c0e18d608f9f072c6c94797888a112422784530b2a1f6c2c781ab21b611cc24284ab090e12242238bcf10ea0a7434d80a90f2e20f441a88e7128a21ec42e815b06921f3a5e7c4ab0912)) (q (ReplayFast.packedGroup 6 0x488e41f88c2a44314b48b0521f96ba1cdc344846aa43b0fac23a846aa4371ed435c52198926448290bc25b010d483e23a920ea2971a1424f8709229547be24991eea42b07e430c85c2a427036c2655211805a08da907c5fb08854836147826323eb47d46374eed9dda0c1a08ac413219e40a2087c1150032043a905c28f04c6482643a88ad0955406e006901aa40f00dc13491c91fa612aa902c1bf017d480e23a85e50bee0ffc5ae85610d4211aa900c52b0e6d47fe2d882410c261d2443ec8ff11ce17723d4c7bb0f522d7443e8736a3fb06fc8ce51fb80ae08dc016810ca3f30f248a251b982de46e28fbc28f206e47d64568874a3e705f426a8948a3e322ac41891c7a38e21d28f7c1b1016d47b641b80aaa3d71ebc39b51e988f2479e3da86b0a3cb11d421685fb21b1478e26a83f8a3c313142c08504a3bf1bcc3ca86b0a3bb016c2fd840aa3b7409c05551d99032205c3c087e6a3af075405f51d5879a1e343f350c38bd6430a45ec5dd11f222f28e9c44f08ba1ad28e8c90310d1469624a91a4a39f1a1438486b4a39b09bc0438fd307f1408e0a79022a397140409751c98baa0fea8e3c04318de471610283faa38711d42fb86b90eae102a8e0c8b51059468e387892d0fb6468a8dfc7db0b1146f6069817302b104a60928129006546ee81280b6a373034c0ac51b7838205a41ab91450e661cac2788560a36b172488546958d2a151a8d9c61b083d46c64548515110940e62519038a35f10148d6c75b0c0146ae022821301f61714266840aa353119449651a7a0fa10828d2c05f2075468e23286e6a34305dc054512783f2449a8cfc90f11fd46760c19160a33720d405451998de2163430584f7082d465e0fb803282b714540ad519389c21cda8c8c17d007e02aa8c5c059081544560c191148bfb17a42fe8736a30f14a44965185836622328c1c4d507f945fe3ed88149faf015c7eb51738a2a034c0ae51658c1e104a44ac8950695458606c8164a2bb00dc052515788e60164272840aa2a710ac833514b8c361baa8a4c05f016d44ee14b8874a267050c0a5831ea25f127c21051278bc6185c2e1512180be02e288bc4a100f602fa88ac0d90219444628f85210bd21cda886c0a7000202e2885c1f510d143863c683cd06ad436e15d9028a1a706c448e800b016d41c6016810aa0ab19e415d86d09d4b186c27a4d0180f622fa5bcc05f106a409405c4b3b88e6436208fc09b023d252e23c90709293025c8694947812e4442410c0431041251601f9054927b120c6804935890612c2490c295124124ce1f3917e85e31d04178493187ce3a9248bc4a7122d24be0259116925b128c899492b894e4582493c4a322ad247604d90e087f30f9c1fc43fd87ce0ff21fbc3e707ed0fee1f383fa882f0fa420b415f8136057a0aec09b02b9056e04d815a881f0fa4207441387d2104a478c63316f1056604d81588177026405d40b7813202da208c3e90821029604b80a48153025c05440ab812e02aa468cb3b0906234245fc49f224d229e2519120903b229c40e4895914e225242dc8a710b5226e49e88be910f24f4443482591362092424c89b109111364a3844c8027251c009486b928e21aa46ec8f111b9234e47888d283eb249c0fa48f9924e23e2487c94b125523de4a5894891cf252c47b48919296224244cc8e71131207e49a881e917324d445c4885928a221240dc945103524364a2891c8e5324cc39448c192621ca245fc92d0e5122f649787288d07243c341488b921a1a0a226c8bf08992226460844c910b22f4226431191160c42434c8890621219e442831083eb219c0fa481d90d207d2009c81d002520964128012903f207c009481b9036004a6d3c3e70b9e00f46d35029891e026481450d9809e101a842c09d221941e6263910a8b230fac2c8506b814242120b3c0a102cd058e050816282d302840b4416b814205aa213c3ed084d107e1f6841ea01f027c80740bf813e02fa0b2c0a102c9132e1f784ca81670274059440587d61012212c3ed084910861f684208b870fc42e1440387d6100a205c3eb081510261f58408880f0fac2034fd187d63f42833c3eb2229271e1db89c6a0c3199483c500d87d6403282ac09702de034c86c80aa9faf0c7c0a582fb02153f4e455882e9fa3016c23984e30bfa102a7e5c49f08d52d762908b5c9f93113c22d855a9247239c4914fa58bc217c439b4f2788e63c2e1f5843f080d3bb602b82369d4b010c14d85d9104138f60388e3c9d2f182c3394d01812e340271ec073063d373e251851d0b42162a6d3c3fb1a5f41ac34c4ce180863382680c03719c120ce44d883299c312c446388370149330e3cc854498df0194255423d84f60c7a11ac23d003608d25f7c7550f852f3e260852e96bb147c39b4b3b9f4a122c2468fd484ff09fc18f488d8622229c4464b2f902a452440b41bb965e06ea42fc94710bd2cbe2418f2895970b5c5ae49518ede20624a7c4390ce506ee0dd8f1d0e0a3c9a0ddc1bb1e3e123c5f78d9292430a5c670491384de0222456c82f106f251c41b4897844a0a1243ec3ef08d521e614b8f0a88870fac02d840683773c7c5f781bb0916123c6e141bb81ee032c0dd441581422f3a0ddc4811e3e123c07b8bef0376123449088ad019a16943ed8713112e0f5c0ee913320c2119429484f722a6) (ReplayFast.packedGroup 6 0x2e029dcc36706f22dfa9dbc29505223ad29dac19909ca016408953b3807a02129d8c043014d4ebe24480b8a1ff017c87f80b8a75b067c3dc855c96ef09945bb4ecd852e3b32869d021204a124c86953ab906e231c25853a98b9e0fea9d3c70b262d4e9619880f126494e8e1328263182d4e862ef8b5ca6ef491c9bb8843000647b292cc04324b14e7e0938032a73b18842134ecd85260a3c7664cfba71a33ec9cdc28d19b9336e66d85d91a754e663d8875b0ab94e5e2b4901691d3438c4745395891202ea5b2c5d116c94e4e24484b0a72343d4258538f8962011c9a2538d852e0a4414a8ccca7171194229870b0d614a5e3a0929697cb190c31c8be4a713010c86f83f8a70f00ec9c2c05f010d4e0e0ba80a8a70301f427a537f80be4c629bec0570215473601e91cca6f719643b95379a04a40a29bbd24726eb407c48e48b180ae22c408653739c7a024a9b8c70712694dbe41a80a69213126c484536d8cf2121c442536b8e0a12ca9b4c2970df21a6a9b3c1ab0b154d960bb851502b14d8e0be934926c3413c2a1535f8a1e1214226535d907220dc83488c707f212bc26685950ab94d6e24491488ac701ac209455d8aba114c2b15129a25202aa9acc18920d54d5e0358410a6ab14a40e1858aa6a745cc07d836d0a8d4d463cc8546a37b14548de48e391c6151a9a7d0ed096546de8db8164a69b053417c810aa69720f442380a7000202da9a4c03f02fa02929a3c06508214d1687a83f8a68705dc9a0c04301491a561f3804309aa05f40528835107220ec4429069209a1a541fe533f848218d413846bb8cde4192359c6b308aa1aea99ec6db2677095431448f390b623ca99cc52902cd4cde019824f063d4cd608c813ea6671e0c3c2846aa6630efc3e5532f886201d4752532d87d611cc235532b88f606742ad5329a0c241bc2045327902e20543a69064a59f01042e892ce90430f9c41053258e7e04ec8548768a6470ee41ee5321876e0f72883c3a3220d2f86078813a97bb2f745b58b670c662d925eecbe10c8218ec5ee4be197ca18d45f0457391ca15ca98fc3b7215b0cac3b490ad07b9369e8298da720d24c7622388c909614c6e3828934a633122425888cf01714c5e34286b6a62b1c5c989c47109754c4628e84a308d53c9e02d8f26a61f010414d80a6a61b121c37d84b0a617233c814530991a61bec983d2d712694c1633b87950d6d4c0e44289110d354c0642688d90e4f184c39384faa5d74bac11b451180ca143c288528fa51e458297fc4650d694bf60c492fb8a46156a97cc4650ab54bde2cf91bea5eb01440d180b2a5e713a48c952f183164582977d2d9095d46fe25191bea37746ec41652ed8306070c8b052eb83de004a917c6bb0d6a1e0c91752e98bda473a973c7b50b5a157c23286b0a5cb1564971c6890d0e138c970c4dd0e6d4b7e8dd88c4a5b7122496d84ae919f212446752dd910a231296dc8c5204a452296cc833119d4b4e3ed858ca5834b0420952d189064b4c49e52cb8f6a1562793c5fb1e4d48ce2418037259648cc96852d79172232296ad0ed01494b46032882f116e4b42969c065014a20d441c88b510624b46209863918dd4b3e34c92cda03a029a965c037259324d4963d0ed014d4b1628a844ca58700fc05352c18c6a40ca95fd02510ed16ee1f685bb0b6e00cc21284f5093a41e294ec3ed25394af630f831ea577127427a52b9a04a456295bc02101254ad6116810e882b1a1437641cf839e1052950c75d25414ace13c8273042a22c606b831e841f0fec45888b310de20cc107800d010d4ac621590f6a55f10fc80652ad8f0e0d62444c291111140be817820e911319e44449284a55720cc04352a98b6e1cda953c5270a4a4a1a444d10f11114a964468942a547093c0fe515980d6123c05b4513807a0fe48ac80848a23144c288803d0822021408e92a2a2b313348ac52a387f20fec208841309a616c446b52a1845a0c12925c43524954a7e3ed86e6a53b127c8b3529b857602ea94cc169228e059281dc49520754a5e1928766a52b0c7416252938abe156c3ab87830e6d4a467e991e2a51f0f2c0b451e3808e478a946c8f70f394a2e25f84eea51314b429592878bca17dc39b52858bb240b2941c42d20cd4a060958508a05b19e4816427f84ee09fa93fc491110949f691b80aaa4f70afc160831ea4f3137c918527789ee103a93ac4c70a0d49ce0c780d902d149c623581690f1e0d5a937c82f106e4572936c0db09fa132a935c21f0065459628c815880ef01dc03c831e91a712348b248c191a62302934c023047149561f69254a4cf01fc18f5265816e409c05252638d0a40e60509038a4c315848a38168a4bf17ec8ab525d84d240ca92dc05f0109496691b80a49d4b127c752525788fa0a8c02980b2a4ab1a147e55183a1a2460a929c0a5109e20ea928c28f014d493e15d9246a49b05a40ef855f038245124a2c1b11289492e23a85ed21b148d691a9028a4930cec1415247892606c405d52458142036408582170065490e085875f021924563c38914a48316b42af523f8c16109a91ec48d0c1e103a91dc043051e175491cc0a7246f43441fd5235908648ce41b80a6a4631a24917c6870e6d486e23c921aa45b042c086875f060948ae3ca850d0a8d48a6069816f1239489e20982b30c161baa912c7950a81))) (q (q (ReplayFast.packedGroup 6 0xb344cb82a11d7926ee815813e932f265c4cd838d013e52144c382d505c2263c4d7870b058d265e1c682cd0156265c75e8969873e20d4812883d2146020c175809f045a3c1485a91df07b60f644dd82c71e7a07544b489c5234a40ec08c9469827e01a481551df9132447c234845705ca477c1c450b5a1460aec79e89bb88ce51fa4dbc7070961226e44d8834932f028485188351ce6226e8698f36871b02741c682ac91270ce418347d383aa1d0e0f2858e8b970ce43b9411b823651a21c6c0ab2146027404f835f291a0e641cf838d13360aac11089870e86266c4db82e1135e265c1d987790d7a0b5441a80a1131e39cc1a590b521a622444dd89530fa50b36055883d10de0bac04e81ff041608442e282cd291a172c1cc839f1336224c155846908ae1ac479e870904ca3ce2449c09f0d7a1d0e16382d5131d172e166948d06be02ac41e886f05d608442e28835214611a422b80a1012a256c4c58a1f0d720e6c1c7874314161de41d99491092a39cc1a58f3b112619e42e5889b0a362212a48c2eb015620f44378211059a262ca468a1f29220e6c505838f0766171423484570d720d7ca4b8a1b06721dcc79e8f3b0e1e1a5c50c54978e8642b2a48c39b14160e3c1d9874306be1d4c8568a1a859b02ac41e886f05d6084410581ff2922262ca4a8a1b0c820b342e281ff08ae005c79c94971e7a473c1858f3b021217642058f10859b02ac175883d10de082c108949103fe027c35e9497060a0c541898333059a282c16a8a00a92f17142348457002e1d7c3ac840b0d723c442ec8f3aa92b0ce43a98304a927123c913549183fe523e04e82a6a91b0e8c1d0898aa9170e842b0438f873e0e3c5035489844e1ae2a34c11928d2521e22280b6a90b027411082a6a9071d7c08490a4a8f305bc7395253813e027406750a3813e360a548c7ef0b1d26a604f8d8303623cda041c09f1b0604c4929814908ce040c083845703d2156ca3d81e7013a33a46218f35006e017c0bb89a9014a266c41c82db1062020a4d4c33702ee26a44cd947915221d641d090a3060a26bc11082e1130d520614b8f3aa4a702749298ce8a8ff075449652538142494c739547d8f821adaa3dc0a11ce5494e175813124a63832a3cc1e11315494e01f80d302de494c07a547782e632fa548d4770a7614f45485477934614e44db54758ea2418aa39c255059551c63ef81cd0b1d433e86788d2a8df4d5c462530ba61624d27acc2e3064e0b92684cf5905263422a36c293030202a2928c04124a15136244805f04de5132a35c2750c3e42223dfc7bf0e6d51a606a811902b1519e3dc9444a8cb469415d92bea77f124c9df52bfa57e0b8aa31c053053e02caa30c7a50e6d513e032944f1269517e0fe8032a8bb096c82d46d18da202e296ec06b11a545ee8bd8544895b4b7425651bba3760212a2dc13103d941ae06c919d0a5641aca2cd24309d604328c4c01523111b4642389230da1515e011907309e9497601d925ca8ab01d427a545382620222a28c48900be12c4a27d2d9010d513625892d90955470649a92d918dd40ce03290332382234aa25c2bb20ae02a2a24c0dd037a0592a23c2ff0465073e0c681cea88b065c1f183b0a88709cc0fb8232a883035c0a28110a87f05dc0ac504fa09e02a2a1ec5f90bce1cdaa1dd34f269150e60ef80bea86f165c24284b2a5ff114c97f5435809e1022a19c441092e10f2894c7990cf244a2a18c3bb111950be12086148fa30f043e846158b621852a16c4a700f6188427a52c1807a231c46288c9115622d441892c107f550ae24386f7096550a60f29256a84f1c1c25a5357891e4d5aa12c42f097615ec8d954238bf2179c5ae444388da110aa10c487096122f633c86811179507e4aa87cca83b4e449d4541b8bde11f415191cea44f01ac81288b5244e02e21a3c2eb068e1e541d75419807a0fe2a0bc04307f14d9e21a90d8a33f16c42e7867d233e400a9abc8b5204a01ac9ab80b709ee4d9a903c05f240d1a7e23c84650d3e1582a0ac0650825504e14b80a6a82317942fb940f96ba1562a06c2970f9d502e0958504a81317bc359540788da10a420254058a5213f4a01c0e1099550063ab84eea7ff1edc35953fd8a3a167c9655361a6c202a29fdc70720b14fe6215844297c30c8c5f041418242405a09cc141061a04e23e4c7770f914fde1928768a7eb00dc9f2526780fa499a9f9c47708094fc601f80a521da24d297dc19125f54fbe8698834a7db46947f753eb8de64eaa9f4c17521a54f9e02a840aa7cb017c24492ef01094f8e2468410a7c300b400d8110a7bf02b415653dd897a13629edc35702d14f6646584aea1df43bc0524fcb87da3f2a9ebc07b094210828d9c49f23654f560918506a7a7005493453d1890e4f3e37f84b0a143428417a53cd88e6102a9e5c05702224f260168238a78f0ecc95253c5809e102a9e1c48f26ad4f0624484aea77f06c48a453bd82f602929ddc29901554ee639f8768a57711ec0d380b299f7141c95d850497cb016c2054b8186f60e041b78bb696ff2dfc5b58aed06c22bc25b5cb7f06ca0dac5c04b6797ca2dac31b8b66996b017c8dd8086928b39dc7a389451c252e2665a829d1cf12dfe5778b7f06ee2e225cacecd19f525463d88950971f067c1d64b87a7722e545c38361171d4ee69dc8b8906da) (ReplayFast.packedGroup 6 0x5102a1fc04d288550be1dc88a28ac7123c2b153ad8c6a50ba9cec49f27394dee3a8937aa5eb16b49d651878386461a8b9c17322e5444e31a91129a5f34bc1fd41d1894a07441e880be92d311ec97a439b8736520a1cec39d12d14fce02a93f2a7cf11dc9f351078eb2441aa0ec12321a9449e3459126a7ef4bb425853d988f251f29bbc81b105a021a99fc70727253bb67768234a5f70fb423552f18a463f2a976d0f507f5239629181890abd1b2e3ca85608d830fec87a930c8aeb143c2cb86c10d9650dc4728574a557048c27f9458a50b490c275527f8eba17fa937c04b01b205240c1809302160cd49228282a4c3012c0a49114a183430437352278b6e194480351f98b42156a8f6c057288d460e02191832691477e380941c8b2317d42c8494987ce25228eec7190d6d421602a9084a1bb063c86e51db885a43628cdc521250d465e03293b2a2eb120ca0a516785224a1289ec187069e07040b15103838614a40c38164a19f143c9b1503d80d6123c867903ca1fb0aec82d50e9a1a24642872c49d08d543362428597095d42d6266938892670a5c49950b187de44f2856c49b22e9428e1378a0f20a541fe23d81a301b2148c93092f09f87062c06c85129e1700ec131944e9d4b524c4164ac187d613742a49166956b121c37b84b0955b10cc2fa844289170fa4287848b11092a8e02c8f0a94ff042411a4a5f8a524bb252cc475086617b420345438a86121482693d894ab11d48ee4a4d809e10b42024a3784d200eca284a27915222cc83490251066232405c8087144b0b5c2584a2388f64bea50fd1e30275286e24980b6942b1334a0b4a1380a202ca507d2ab1165282e25f85028ddf143c93f46e98e0224d21cac39523f11176377845d0dd1281e23e80b293cf03640b149e387da01fc8cb479f8ef21e7a4e8c56b0281271e3af81072209271639e864113870cbc3b349bf86624ee2234c46908be027c87482c6935304ac0e94997823a04ea4c7c93b0ed1261e0768e0493071d1c17948a586561cec1b3877907ba22943ce497981420d541ad83130e561dca4b4c33312cb1d641824961833e01a24adc74127ed228e3bb87cc91370f241ae486d87921bb242bd0e52641207e5268a3706f22962006c09d001a33a2368c4950da10e8e4679246842321b4108400d801a05b42338457074616b42af87b901423c140ba8e728b971cec85643a3814239cc00681771e69025628a943f21ae02a2041c9870c8626ca034c7b90abd003600680690106261c1cf948f0516428c04e82ad28f602a44b4889a810711a422b809d0442521415583a1073e267c04890cd21fa0a12034c069001a428c04189db130e25840f281e303aa279c4df89c70652046404a83dd114221541cc813e812b0d7c04a40698b960754034800d0746428a2e5c00d2146267c04883a398860e6601b805f24de021a08dc75f210d02564df84670142117c7398f0513520d8c2c790b113c501a606690a3014201a42ca81eb03ca260c4cd898b071a0a3c16f8e731e520e644d484892876168479a4069866a0204041811b03c60e8c4b280951416270c50a8329266a214442d882721c6250c45183dd06be01a45038367143e1d641838305021209f450985cb2772286a034c0a121620d6c511877500d10e8e2348457071a0e8c0cb838f0d7252021c7c3350eba089c184438d85263c1208dc08308d2115c0f6898b05260a5c1478f051e763af41ce9488812b262c0f181d5138e282a006c00d04b60e3404a809d013e267c53f81e314be0b5416d8a27141e0b1c1cf870d0559025612d800d071a033485180830142027c25c89af03c629ac16a82db071e28bc163811b006e09bc04a8e91085e3a7a1c6c38d103e3ca449a90ed0151207e149828f1e523c149f88398871b005c00f8083013a027c067809300520e34145828f1e3e3af421682371e221d0e2e29258871b428c0548837118e4e4c794411b88d2115c04e8a19135e25e41cf81e503c6075419682a7055a2a8c53589d103fe08b499a82d5138e1ac4556885110ae28bc83f90e310e2295499f8ab50dca2b043be80698ada1f32006c25b2146020c04e8017003e027c37982dd05c20b5c1c682c70236033c0498743015220d4812881f091202e4006800100d1207e7d0842d265e3e0c7e1863f24b11d0e234845f091e489c8cd411b85c21d0c16b82dd214603341c7811a8e8707540ee899a871f40a46218843006e47b208dc0a121460b7416b80cd071e027c170838d058e1bcc233845708be046c6118e911d3a09bc2d2858f284a3a7a1c7d3770926308c01b91db2241046e1c690a326ee027c163846702350e3651281e3131d055e2178ea4812b428c03480ab106a4094810800d002202540d590d302ad0b363a985ca82af119c81d8f3d023724b479b4095a90e0562034c0ab107220d48518083059a0e344b2898b02ae0e6c1c78a0b076651ec04a805f00d2046c19489ba812b256c04a881f01a60e6675e82ff1c190d260338069110d046e81090250235055e1c6898b12b6020c4b280ab107220d485180a1012a39cc78290d31e6e078c50583290732281c1a481d5138604640ab881f00be51a21ccc46708be42c48818742871b02ac41e889921460bac2348457013a0e344cb83d707320a9c1168f050712477c3ca82bb0d621c2c79e4997871a)) (q (ReplayFast.packedGroup 6 0x539c35f94f29d2f171474b53c18086029c41c906907f620dc4638835116a40949c495372ace4f02849c119077a424aab6c85302751d0e0b6874290cb1674432556b81b2060c085556988621082ab3d553213555963d18736aac71f0423c86b8aac344cc0f6555fa04a4482aaec1771cb9556e0bb8d64aab31f0434f5557a65e3c7aa75c60b29d5426e2b193c322b240a41229003213627421e3c3c70dd955560d59158aaa740a43628562a4e705a40708736a28f437493991472111187687187cc80f301e430e493192623ae2aa8c61b08ba1fd43384e95830205d474a52cd8a5e11aa911c679244542fe966869c874f0eb485f83a6aa9f124c44254d3a9a620f2aa6c0750849552e8748fdea36346c48f155498b5611bc2af554782f63dc270fce1f1c9d46ee02f91baaa8b143c2a055438bb2173c77954b5a96a2ad2a9ec2ff2a790e461c88168803700b400d8112aa8312249c988cf017554fe2258540aa7b53c48f6553b8a3a4d5aa9cc875115a496a91cc5c5247154de24492c6a59b010c96655358cf21bdc34d55338cf21bdc34c5531a40205aaa97c4cd268b4d14258552da28a438440a429d83020a72a95c46f0b522422a85c07b0841434602185590abe13340b690d08327148c0c9855ea95f0bfca57471b88de16a438d5089831e4222a40c16f01495106a858504a7231bdc2439390a753140c39784bf299251040cb8304823f047c79441bb851e0a5c77a411fa752543c0dd9481023e1bfc3828fee823f010c05a80a7258e4e24964883d106a20dc2228487090a133488f9021118e3fbc7d98fe9096a503403d80c50b2a14e43ca951118f23f8c159951b0aba0b947ac82e31ede05b40c4836707b2097c08f8ea28377010c79d8705052e504c9639389259220dc242940d099a231c25a85390b2a1e540dd8f370c3654a60e591a283773eaca8d81baaa4f092488453a9aa1e010c79d9413107241a49d48f38a0a33fac2ea8ef48deb19e437a9050a95b0624a56552587c6061c0f64fd9833215720fac24303e903ae07580848e071be43818fd8aa470fc40fc8032aa430cc43b5551f85ee0c7a28bc6810a2e2212599c641166554763aa860691d31f344748598a0af415ca09550d890e54328ffc04323bd47c646388c923e247faa8dc19f0ab922f61478ee28cff19fc45e55198cae1c72a8bd0ed136d523e248948eaa2b036c27555138b4214744935511894a072c05f46df8dbe1b94338550f818233a2a86c6790d9d542e25f810caa130bec0875507852a1e6434e55058f2a13342ae48d5a226235450f54e780ca539aa81c60b2345539e01e94e7010d540608e9016a9cf4d1c2099197023a539aa7fc9c7060e1d642ae54fda2ee1a72a7dc3c5058953e63ca855ca9ef12fc802810aa9eb1d6c27554f387ce22d42888884a9e300b49be448d8cf2123444254ef8cf2123422648d789a6133c46b54b385fe0684029810f022604c4016808904b652ca891c47b0322148c05991230ac153b601e91dea9d70acc22e4da78e02369aa74c78f06b5525e3128426a3ff0194241803d118e23144649497115622d4418941907f650548ff8086a9cf405c84d9112a2470a2c89154e5a63a3af2a71c1f90b85535604d94d4a9c3186c21348c1897a23049ee54df8cf21a6aa6ec7e10f25536e23d81a30ac153662e283f6a987044c016823a81d703ac40d487d8b6221f4309531d8e0a4c720a6c14d2985535e1cf8238a9ab14549b6529586364a52a69d10f0d3953461bc82f09a5f01242ec82911a5d533e02391dea99b1bfc7f754cba3c63f82a64c04b028a035c08654c78e0e24d487ad0f52885531613c8273063d06360c68168a9870bec9be54c1828a035c097531da09601242ec829120d24c7469750018dfe1c1c80054bf8e0e3faa95ec431125e4af427a54bd87920b12a5dc02d046552e6160911698d70a54635548ba0f200ca981c6790df24c0a83fd18d031611ec2918969291641faa5bc01101f522261f38888a96b4db446254b3853e47b211ec2750479037606e816aa113148c2b0461d8c3a4222a58c0d903160432a57c0d9031a4df2a56c52302cd523e04d948ea95717641488698a9534a4c23554a78316279a978c47b25e121de4868876a4e7148c939526b846249aa908c0192421529622984650d6d3dd60df81669d073a0c0ba81811d553a0e74181771ee91a7e23c86b30d3e1ae2a51c4bf09d5434605590d107f1528628a850f184d45be8f1916f23793fce24384851fe5527e0bd8f06a1d343a48f1549d80864b1e96384b0a43f11e490f549b88f21ac42328558a93312349a354978906524603292c0a91f1464442548d8eb613c2a44c0d9031a015c17f8112a40314b4900548788a6119435c5485a69e0292a41c44109e951fe00e8031046551f639587310c0951ee095831ea8e311e43e0819f21f14bb602192ed126951a61fd9425a1ea4332955c2ff046915d62238574a253049c955506b830641aa14ec29d2251491624b9424a21b015c9224b818912443204ac17701292dae5c08b6aa5cf11e497352d1806e4b42992c33126494c7e39d931ea59f0a6c96751a38946468a82ac6f920a944b604b912ca89b1c1ca2654478b4e51c29dec04727794e0e14e9382a69b012c9a65443809247228e5c03b239101f603e91caa3e70f9c8f954418096) (q (ReplayFast.packedGroup 6 0x4a3e06c928e85eb1d2c17a54c188fa57fa936c52524d949d60e6951283eb16d40fa407180e253028ccc7512945049e09392749583128c8cc454f8a9e2b028cfc5d7233d49c60509270a4070fac9015119a4ce44623cbc09b0f2d4a4e2329292a74f4e9c4215643809e17d413e8409046a271c8a156418faa1b9ab1fc75b09dd076e291805909ca437483681db222958f628e932aa137409445a909aa8971bfca25411580d61f6c25186ed0dce0acc3058114aa1b1bdca8652bd80ea4af2246c3e9091958ee0bb8e7eac7320d441c88b520d2158c31883faa593010c96451a7885a01d413e85f52286476ca1a844f234d43de21a90f6a1eb43d44db55b58bbe56d2b1bc0552bad58d60fc86212be958ce3da94a52c1d4e1e1319386ac6312c496c925aa38b00f44189069238a4e12817c03b205e4e1245fc8bf002a575aae2c2632b89180639a8600ac5f0a8c35a50e7a1ce436ab16d0c1058524262d78908a6d319e49b45137857644da892c3d7224958ae39a872d09dd42b621990acac5310bc856529b892a4a6ab13d38120f5589624491df00024c6245ec2971179588e02080a6ac430a4466a561fa3e6392aa6bd4d7046d587614782971df5586e14b8f8ca13f0a3c75e5051aa8641421e4c3cf05950e9e18983df07920e9a66ec043213d336e66e8cdaa13f427c05556199f1a0a446674cdd8b9e175466e52bfa57e02e2b0bc04b20d541fe272907eac2b06c48de901f22b1584e849925aac23148c0c7855a8dc31b8412a85bc831b14b40c651b9a3b610b403a85bb2bf5435e01f91b921ae5202b07c7b5248158362e293e681d700e40755225a7ce1ac42669224ac17128c3ed86f0ac13047c06750e58a5202841f690e4a5770a9495d5607a04a40ea8fcc4e523f1581641a95ecac0719e437c8c6aac03070c9ac53a7906e57b28bfc5a722fd4aa6292852708ca128c3ed870b274e1ad437387af255157fe15295fd8f6e4e9aafdd1db235a29320d2c59d0a3a1f040d2855eabf305dc8ae55f7929a1e729fec0ad15d54f6e01b80aaa75311e49fe45bf84a216fc315528ba75214225bfc75125150bd619180f105e92dae149828f1d8d053627680d9029a0284144804d1c7a2dac0838145063e53140fb823900661d6c8584b6b89da03641449243295e13ac26093da961f2dfc5b58b0f160a0d8c5834b0f86ea0da45874cb780ae0bfc11d4ca599ee32940b98cb6abeb1a1c2e14151863a0542960c06509064b044db55f3a6b2437499b44b58dfe40ec46784b4a4d301349348092abe31df41a555ef88f21ed49d355ed82ee0292af5c175052602aaaf4c4c7024e038a50dc05f1435579e3428f1aa60f0104a9b52cfa60e45d214dc70100820a6c9678447258d579603d84a109e9056642f8158abc7128c8a8551b8f82546aaf0c60b2a51577e9e895dd919e4692aedc26320b5576634284792621575e23a95d6aba35744ae555d78bda10ac20355d58952033aae9c63f2a6d57463db82a6a19f165c86755cf918e231441b90251701573698c80012a6d4d760219259014e05b49ae55cb88ea17b435855c98e0e44daae3c5fb054d5716382944eab8700e4ae0c70704de513aadfc37906ce2ee2adec44b0a8d56ee462942aa5734ae441a558d88ea10acac655b988f24952877c03f21dd2c6658c836d161d56de1528a06aa17043419b8112a8bf01ec25083ed013e542c27a90790c3e517aadac5eb243d407614d930f203a54caa45c07b09420fb404f950b28ae522aad9c009001e4db2ad8c5c5099a10220c6c0d906a20632ad7d1412b5b206440a87710fbe0c7a2dec5bd0c5156ae3ae8736ab5317d4acd55a7a1e64e2429d9258ab4b20c48f6522f89c213a491755a3aa6a443c4668934a9ab535446253a18bd64e82ad0c5fb08ea2a8a8f6c03705fe015c0328c6f010a096c098907123d9567e83391570bea10faaced04b186953fe19b94fea13f427c41c559b80b611cc2035599806e021445692c2929f17bc4a75597918e232441b88ab10624574a0c80ef232d56562069593887e483aac0c4792b0156462e2949aa337147c8cd558f80ca234aac6c5ed0805562e9189562a77701049dd4a1788e6157a103ca05040e285a653d58b194e0114667558b808200fc6fa421182f60bbc10880aaa2ef45dca995589809a33529c8d3912095561e0248cd4a13f41a41fe4f7382de3a02710ce2102fa3dca6f4d09f02ea06046f45585898a141234fc043106e22ac05283fb07f205b434f558382d605940c38356ab031f040c9557f8afa14124a3c7b903251efe33c89468f5b1eb43df557da69e029aa61c4df01b604325f3c2ff29852d9e5b38be717c618ec5b454c380ae530aabdc75b09d61cd4302557989aa3f821c8c23524220e420a8c31502a155de0e0834f2959530e1fd83f90b8a1334a61557582ee3a8234fc5c5099a1a7aa79c483095d4cde07084f0a3e34cdc129831e8e8711e435994a50e86157a8e3c483095e120c0218097118e23144648837115620c48e391f107f60fe4a798749099e19fa7b9c17b1ee5388671081811ca155ce07783f8a86705dc8695043a086044a97dd43325f610f28f3c68523cd54ee24c859d2a7531460c08c50a1270cb402f9121016e08fc8495083a10605928fcc51d033247e2ab8d3dd023a55b2ab7c85b02751afe49a848322ea) (ReplayFast.packedGroup 6 0x5af6027847316764d6420284c31f495aee67a92511d911de68ac88cf0dd10d363bc834ca14f02f485356b984de51420acd3bf03621464069815910855ade454906926ae23242ca94f2ad6b1a7c46356718b3e59c28e2c05f238a21149d7536f80864dba37ec6fd04de519281fc471207d428e02f90a2ad672e5c44b8b68ad6301fc31284f4ad5f13948ab85c50bd21b2e34e8b5d0d95154e2538552ad5b4f4443e91748a6b14d49b4536fa9264dbab55c7572d53130427756a78b8a47a2aa7c05f270a210481d51518e0a02ea130c261000a0c84174484b886a56a22a9c5530a9a155c425454f89c6153a752c0651d4a021a776c44127ad2f86270810c8f9b128c38591508ea70264aa747258a7223a2187c0ef0b960c3c992433986721d4c776949485eb0bd484b8be08497013c12591428e3f0ee409d87cd21c6214226cc71f0e4a136209fc11d027d255e2b883c12d02228c46e8956a2db15ac4e8916d0b31224e3a98892a1d70584875539f8ea60ce4184412d825a4e7ab44c11917c104f608e813ca55b12fc67d4397872e4ab2b06c4cd2c1932862448487194159362e283fc8aa3154427555338cf212544615483a92620d2a0fd02714354afe3ed8b2ea377017c8dd4b7988de5932486c07b0942520a3bdcb7910e9112615d8495257d0d2688795328177121c488890d1236112481282bb20aa40ec05d82e51eb20ee4ad9856f06921deca0f5631890e409415d9055207602ec1728f590eee0ee4ad9856f0692507ab03c06b2c0d584e81291a4a9f3121496351bba04a4eba86fc037258d38a641e83fd221e1334a7c869c9bd30ef408c888297d7017c24480a72c2648225edc29719c50ff602190df07f92f660dd8ce897af1cfc39d8bea974733ac1478ebe973b1e2c8204b99809a37a229ec53d1c512dd624491ba8a7b2f6c5ec853d17ad2dc61488ebe95eb1224b184aeb95ea2bac5ce8ba295d714fc29e8b9895c32bacb44853d0a722b82575cb7116ea14ec575561dac3a34cc1488cd6ad135a245714b9d8a762e72b52c46708c200cab51c5230a3e038a6f4c2731bd151de65694771a495a8623a840aad3f059caf448e98eee15b41e088e8869b0eec1a6569d8ada0f04451569b86e61e7ab4cc99f134200cab4bc6c726615a5638a82acad2711d48c556918e2a1aca59ccb3906e22c4259ec73f0e8a2cf2b47c47d0d612f6e29d853f17b55a360fc8736ad173d940bf81791bc95a265b7853f16e95a1e22784530b1d31b66368f68a92f01fc24f9496ad0b21343094f73998a33e40bc8d309bd307dc11b4caf88a211842ad4ca5995e32946f4817d1ee532966578ca4ad0705d40c08ea69c3305f470c56818ae20502b3bc44f09e954e6aa68421093e41ca714cb1b164a14e458e4cc193c618a2598c149088119062e28641166132be7148cc1194605e46574cc182e23302714c17b1bd12f8e0bd8e288c83190431e89f8966327ec55e863f15612cb629f853d15112cae01b953895b32da431a8be295a72b4c56acad5165615c45984ad58ada15ac5964ad395aa2b4c2b48ad8896b165c25a4d098cf244b257bcd09052a0a5c67846c58d8a21f257acaf715fa14e457a424b849659da1e4c249017a0f22b09c839106220d481280372c2559be0be92d0accb24d496b93c2ac2f05dcb3246938a1e165cb3745418292585a245c50f0b2e13548f188a9115e41a4245904d119215043499436acff1a3423556518db6445a469c06b11a61becb2851bf891e4f0c08a84f708ca46fa91bc03d246e21d2b3ec489115241a481288b5119259ee8ac9679a78615ac2574bbb84422eeab3bc247006559d62a884ecace71cf431e8766ace311e428e87b52752157c266816d129159be26a9362acdb1c3498951dd88e24772b1ac2490595411604f84a720894be62d687b50ab94a3622a92f884271d0494b820da51a24e2002c213000a0832966d2cd2c6a30da966c26504c631f289cd1391f154a0627493e68afb15f494047318e6a1cc429745c1806207f439a87310b824b32b35c65b2189107683c8033083a04b42844a138342284ab34c31906260a02b33c1b11969428e01e90a2accb120c02180972bda59864a4925919c220dc8079660acc7456446794f2acc3231ca79565f838e0734a62565d8d0a128c90e565b8dda1b9c12a862aacb305b4842565780b24a1c203565580b2575aaddd36d2b75594e0648438a40706649019156aca34b5c9c9501fa452407c9df50ef82fa43ba8bbd1772855593e2329492ac9b167424c84baac731d5c843501d8bb2407234ac0970a1e124c34a500f906a22d481296392acd0b06160900e942711f41528a12ac9757b40bb93eea3974e1441788ab23952eee19a896494030cd418f49f78c9e417244fc321113e4c8a1c3c38706d20e0c1c08b12870f27dc5828387177527de1b8836f1619277e1c18371176d276e4ed8a0113be0b4c4fb4a0185ba0b3c51749db9432276c16b8a00ac930d8c1be8375177546e602791b8a6ef0fa40329376ac8f01eca885035807640d28fcc47323f15916027842d00ea024ab1ec2632c6b09bc7794879852621e2b07c4792c1d5206194932084eb00fca40407984ea01e2381c7050e0540063829000a5e3028497855ff8e024dfa452c3b31149415624a9054aa271684b1e45e78bce58d2061c0c3023d))))) (q (q (q (ReplayFast.packedGroup 6 0xfc41f686db2011080e1038203040a290ab9fc031003a17bc11c45518eae1542b10d6211af95cbe0ee80be8af715ec2814aab957218f455546398c725cbc55e573d8f0242c2b98d73114f55cee31d8a82ae7314e44d5573787d60fb4048843aae6b2dac678828d199d5cce3a78604ae6318cc541572f8c7627e2b96ca830c8627aab95c1771cf95ca6241949109612a2654484b714e926864d584b713411b4603582bb0cf21b421c9c46107254d3e9a780a8ae4f4744309448d8a2a1232b92c6ff258d554e81288b52aa543fe01b90fe8c7318dc31c89faae47093431657218eb208e2b8fc2df05b62a0433389f8acff28ec1b68a4eacc32abc4f9864315610dc61b8836306ce28821b8ca0d06e229c2a73d4e7141a0da451d54e786c60d84502518585ba2832889c25f04d600f451383f907f601ac244870526364b3c98c88c51192444c15b9025116a20c4a738907230a4522105c01104154de6247804307f24e249a288a905a64de2b1fc48f0086025cb309340ac47098c9bb556987da0fac21b54d384de553aa2cca7114960d8452d5027a34a0a5c8138874a6a71cfc3b2533982e2011c9a951cb8eaa17fa85dc3eb003a0fbc017814928b1403e02180a924b226849c484b9201e26c269dc4a5013e149cb3f4b6784d2472a115c14500f9086e10d822b006504de08c81369633047419890bb0ed12c4e24484b1118a409494d91591a6a4cbc68848f980ea55a23d0c2bb1a691c0e02784530a4a4364b1f84048b732c641b083791625053e0f48149028e0314027814f089e127425190d9080a5c7c09385c509c6130c06480e30312070ca5690f90b1a1e3484687950fd223e42fe92870b6e1fac4b0808d16ce3bcc2dc80c9018a033414687031a3e327469e80bb1a751c0e0668feb2c461c0ca6945b99eda33e46cb891b1eed053e0138149028e013c1f5814f21b21014b8f84e30986147499680e30b720624a54414f8292114c0a781cd2d0e162c1e695e903c24ce20a7c47508a600840a4814f009e0334811972103c207640f3858b024e57a426384f52d62187c99c86230e3a1e3484687a1081251d43ab88188f431e843aa8818ae430764b43571f809e4364202875b098613ba9ddc17b277523ce05085232b7104e62cc88f302710e4e0178165072605aab8ec7d50f255c6e2ac81090abd5456087951502155c662f78d28a8d300f4a345305a60a231ab8bc0e128795c5618a8307287d5c4e0de80dcae23017c8e656bd82da32942959298a12b5c0484a86e69ee31edc7b851b3ad6e24d285ec5252879415e293943c97bf597423a840695b30b348378110927f2b645ef48f9886a5af2224c6f9052e112415d800120ad1e863a78fa50ee51e6e21591b289b324e447b90bd127e23e437986970c7a20643d0879b06660d7c39184d90bba03940ff8302ae1f0a7c84240bb8df202eca9a48838f0e1f0a429c36506ee2ee226dc119076e220a25ec4bd027a214c26d570d8e761da2362c2450d8955fe095957e97df1aac5f750758aae41d2b85c0e502750f2e26184c1253105860b083cb072d2eee1d08bbaa1d70e4c87557098c7a082417853ab8a3a157a42dd3ab01511c8608e899710a2216c164894309f61c843b457078192307ab82c0c918895b769338426ad1309bc65a5477804e005c08550aba8ee285ea3c96dc80ef01dc05f472b8e661cac3048a1709e1425e4af914f132a26e44d283232d1203c484b898281e703cc077896c8ed742ac3b550a9a52e42a409d570380924d12b80c6e704aa1bb2b7fc4750bf61ad2b2bc4752cad18ae23a84048b7f16fc31583f10065217634287090dcd137e26f885cadfb21049c2568d8e2a1e8c358562185763c6a576c36d15d906ee0dd962087470e8ca1b54458f6e0bfc1509444a223455c8368fd12221562e02194128f7b0a84ac5401b85fe006cb6c47ab8f561ef452a85fb09c25a34b6c557d891255f2034c5ad00d15baeb0787152dd55bee0f68773018a43eab7cc489090e359ab7bd34f24a15bd62398a4d09ba138c8ed8075085a013c23385210b761cdab79c6d910255bc6a0990ed26d55bbe1f1917eaddb11cc027843526ce10142f085f109ba2d743d6855eadd74e84973564d899a5932007d0250cf22214007903aadd31374a54cb5d2951466e8cd9486adcf4a5428247178e2e125c2179312adcb504cb71d02720755b8614792c6880711cc28f85211f4a100c271845b08ca2d7430c85c3004613d2b6fcb5d09ba458c99656dd9c8a05dc6f356918f6e5a42350c6a10d5211aab6dc51f08ce116cada565da54e59720d0c1a128c55b661508cb6ac83118c1f883ef08b217cc32796410e6d5b5e3d187af2161083e01e820eadab098c01d954ea6a7034c28a84d523c622a44579021109e41349a956d386320c4c143540b88f602ca91cc0430f824f64358828b2471160e2c1940aa00709143669002ada30ed42e556cf88da100ab66c35d0755258628e8960a60b21cc22693050a894b7e00092dead97165c28784acad9314a40b256b7807a0194043863922e9150e2cb850f0a85232e82688cb2199593e25188a92c9e5ada48dc297205a244448d9025107e40ec0009412ad8f165ca1d56c580ea10c404956c3a5c647a2b60c4412859289e02f8489007a289ab5fc7db1ed11afe86688b50d7d160626285810a5d) (ReplayFast.packedGroup 6 0x2a1c40b83b905c20b6416f89eb14522844519830d072a2eec3738a51147a0f243be8a430642272442b87ca820f041c079821314c22a0440c8a8508b2114425d846307e20fbc17082d913d628a4519866507a229f453d86b10d2e18c408f96350faa1cdc3b78fea820f03cc53082130fd22a0c22c845109760fc41f7973d2dae45043ac8633147a041c1b08f6d1eca4c7417840f381e61fbc079880501e62a1c54088011506118c22c820514521bb436382d705a627ac508863720562eec53e8a3d048a4a5c49b88fd21c6184c3919696840b03cc1098a7915022004541830d05b62a0418680f3042629e4400972d04090c361f883ed0d7a1b0c8048a7c85b718dc102ca8303ce25cc0ee83310eda272449b856d21c61f42079ca8501e61fd4541873b07c6079c4b98769126e223c2308031003a009401781dd03c62724b4c8165069a40445284107a1c22942079ca850426118422c8a8701e627acb58858914ee041c53e820515065cec39d8765126e438c39e81dd1391081653e8a8714f215a4231845910162a0437386c31fd1041e5438a792d6229dc2b4846108b21624542846308a2041c4058a810c4e193453d86b10d2e3f9a083ca8714f229dc2b48a850eee2a0c407832f040a5c345148937077e1872079ca85150e084c53c825b05b62a0440580f32d622a0c39d8a770ad215544aa893b11b25c343b2895b0ed20c34b988a3d12e64e5c1c7810714e915563bb86cd0e7a1f2451489c90d7a0f2216dca87150a084c231845108b21bcc4078a330cca29f43738a7b0d621b0c4154213842618ec4518a83131e0b6c195833114c2079c4b942db901a2a0c5408a870c6e0fc41f783d710220b6c49b88fd111e27145218a510f0e1554ba48a3c8aab290c528878706be2a1c2318031003a009422c802f06ee0dd4b4c8a110aaa0e545f786ed145229ec815900314f9290e1b08363147a2eec50849c587720b6416f8a2914220e54af88a50931f084c540863b11462a0c31b87ed0ff62a14530873b06561d9c4a1882900620074012802f03ca077cb4c89c906fe4c8231bc3f107da18bc31b90c514f9228e45187f3150d228e45187ff1509228e109845908c618ec51987c50dce2a0453e86c308a21e543328a7b0d6220ae34b8fee8c7718ec406c1eb14c11cf61e08571114518ee4f5821305c22a0216dc7670e7e154453a4213842627ac07988091506203440187f714c22a14543832b0eee18ec36682db145118ee39d898f12a90b6e1dc877707de0fb4a1787cb0aca1af428183c914ee15c44e4421390122a0c10982db10062a1216dc809150629ec39e83ef07da20343fb89c514c22a1c49b82d50eee23f48718a29285e08142b28a7d0a0616c49d68a7709f220aa109c6f310062a1439d880d0fee298454382d505b61ddc1dc8a29142208143528a7d0c0e18ec51e89c306f2084ca6889371a5e438c33c87ca8c731d543ac8a428c6718bc1f883ed0eaa18cc31c57498eb21cdaba3c7051ec95c8e1ba8a0894bb0ee41d98a5cad1b29942b48a7293ff27044ff4557803a00bc4d2810d194915461f583ef0aa113ce082875707d60fbc2ab84f2a8b30b2480b463987e20fbc31c86410c4e1d54848462787e20fb42df8626938351642b689c0acff0fac1f687150e3210daa2cc5650ad2142c4f7527d87d60fbc3af84eaa1432a4c34b8a8c8c0f08b43034ab9808649f24fac741214118e631c89f5156e190c55c539ba73651624fcc9fd0d2e27e22dfc463003a00ac0128459005e0fb4b8085bf0dcd18ce86286328c0f0fc41f58606ab570fc41f795aaaa7325c451d8a6f14ca5a345314a0d941a0de4502539baa7259fa766cf6d1d9a4e6a865cabd153625ec523968d15192aae5558abd0c672aac55b8633155d2aae55586310c6e2ac2332c665219540ae1f883ed2e45265e815899693070de44c15733862e0c7414356b188c20fbc22c83ed0a06141c095858ead1b03c458c50a1864a42844ad450b87de0fb4095850a8ed30cc43b4566d86620ca4537566b92e225f44b7896b06ce5b42998c5391fb91b363669330a197118c22883f107d6432c3a782250d6e17fa54fc56b153d54e61bc83671471432e1f883eb2e650846022821099c3025c670422b81ae08aa4b0c6892d1901a60cf80688b3f167c4b043238646432a187c37f061d4fe603a9538932f0cc44cb49df86fa277a90ac04307f5178e2f19214a11717d49fc434d86e60d321a1c3432115590e24d966c90cb11bc43254b180a252c2974c47525d101e615f8078a8d701fca354583898a160ab19c49f2d6114462228510a44b11f49124115891e04528cfc679233d4aa622992a884230a6410855518e1e5542949c455252533862418ce0a9df10d4b21524588f258ca28bc4910a2d431e1f494ee947f1c449224a3387e20fb4b3549e1811e10e24bac9751465080e10189f313c208244ee498d994a263250ec1eb03c626aa4baca1d059e27ea079c3f107da29f486389ea81db03cc51f80ed12e95d163ab83eb07de13aa93fc3f107d649fa157c0ad055d15ee1f783ed0af5181e3ae8606ae87274c4bd8abd151a291c08c8325215303c4854574183d6157ab90c031003a1d54b9043c7878a0f1ab30c7570225081e228801d040d586e1f58f10ac33586cb0c46418c8259825edcbdb1f19081e0f180b2840b)) (q (ReplayFast.packedGroup 6 0x1aec285820d1d3605d40658d24841b05e40c080cb197d041e3a6813708a21ffc22c87fd09761aecb6b85ff0c8200c4106810706710836b6b8031003a08e41d28636840f1e9410642038062007411c82ad04060f44666413f81220a1a09bd6d7026e081c2be863b102e04fc079863301220abc00e80310e9a17fc11b8107047117fe1f883eb0cc617fa157c137040e15f431d88170c8203cc3198091065e04fc3619495055e18da320c787041918ee1f883ef228203cc09b967f023e081c3ca846107d611641f684372d621c3c2c4863b07063da47f48fc11fce370c14a80ba8c77075409f463784060f44764457d83c604fe07983eb07da594c09f42eba226513a09fc13f026e32bc3ab87a5216104fe079801d005e0bac1cb967f2c12023c09f87550eb21eccb909243055a080c2a8cdfb1dde47cc66a413f85d603ccb3f9609011e0fc41f79141026e081c230802f01e60bacb3f888302d20e5c1f5801d07da5d140868ca5027e10e2175c137040e0f24b6b82ea87931184017816902ca1e1c0ee820d102d0bae0798207026e58241758323a17642aa175c08f012204fe040895f13120cb44d589bd2e8a5ac44d289a70ad2047409f9099202d04de10380f308c20fc41f5801d005e0fb431881370eb215443ff857d07422eec40181e5021a0c1c1858315045a0bac32087750f0e1e940b484390d8e032431683230aae329435e8a5d136a0f244c445bf9eca43cc67a457d81e604dc0f28803005e18c400e8551021a42e422880b30eb211841978307066a0bac3c387a502d2329428543978cda5cda191c02f0c6200742a8810d21721d641f883ef07da1ffc537832314ca141c8a08317060d0c8e4b8811d133a298c09ec0ef264904de0f280f30c620fac00e802f07da201c2df810b072e1e1cb3a89a5132a26744af874b0c760c8419180f11102209c3198081026e04f44c2857d134d0e5e1f5802f003a042cb3a80ed0b7e0e5c31b87a70f4a5a2c71d463787d600bc00e810b2cea03b42df8787072e201c10388030c6e1c143d387a30f4a37b47b681791ca118de0768ac3148e29b431b8a8d0e96227a2dfc397100e081c079846307e200741f78459005e200c33585bf0dce42c48a0865d0eae1ec408986330a160324652466b841a03cc1f883eb003a0fbc01783ed0d9a0c6485896d722821d5c3aa87b1022610e4401839701e6047c04880c90d8e3294a39866a8d9b0fc41f6862d041a1b343aa90b08d9b200c07986c787d60fb421b8439012219c2335c9b113120b5c4c8439788c200bc1f883ef22824a62106c74d2161081e3f5866b2dae189c317878105d603cc2288031003a083404886670cde08ec19796092cd202cc0c281e103aa081c1cb90752e860f44ba38f6c87a3539c527972314710836197866b0f020bacb6b947f0d86080c3f586270c5e0fc41f687e90ce2402c870820d1eda1fbca73897507a2293a106c66b07da0fc43f596d70fd2189c3c082eb28fe1b0c338900b0fde0832361c3f107d654721d2c3a527bd19ae19796d701e60fac1f6843901920ab2332c63b132a0d9451c463b86ee0d844cc463790a629b2319c3ed07d610e2318c3eb07da2782313d56901e5187623084590fae16222b8cabf14e20b844fe456d8bde2582109c56d14e2084c51d456d8ada292c1ba8a208adb0df4506455585c24612285c989133a0b844d844f38526343a1e8c3d105e20d84b9143d1948e0b7c50243c9a6a624dc87182e10f962b0a1dfc9ed14c60b545154395933226944dc84d50f3d0e3e021923487070e0c5548a9f13b10e0e1c189cd0ad2272a1c1c56d0ae22a5a1bdc2bb07450d365ec898c865f0fc41f79140861b2ac44bb83310ed50bae1f883ef2e910b6e1f583ef29e9084e1758383141908369db8900840b1cec195820d0ecd05860f08092820f0e7c9ef40f3820e03cc10981610fe2084c079810702c22984541832b0fd62a1410282db2e1a250c414830d13924c841af8379138e28f2186c21301e6041c0b081d904090b6e5418a8514c20cac53c8a750a724ee449b8941059223bc53a8a7907de0fb42cc85650a0629dc4e881d9139108165418a6114f21fac542873b006200741f78025005e0fb44b98769128223bc1028a750a720c3c2cc96990aca075428189c90ad629da102ca610fd62a141f883ef040a0de41b38a3d14a21d7c8464205950629843f58a85263e5b444e490a7145105865308a79150e081454188130656058416d8a79150e11841f883ef08b20fb41868a75283a162453b856922823da2186c32b2772250c414932282c329e4543820515060cac23083ef08b20fb4186832f14ea4ee449b82c9069a441c51e836114a205842c789c90a065a0453b434d86be11842288031003a009401796990ab60ddc1bd8365147a284452887590d4e220a197c35f00620074012802f09e6271cb4c837714790c36541832b05b725cc16d8757150e29e41f583ef2d6213c453b80e50ad21c8216dc97315062a1c53c8a75137e5ac449b8a77059215a4a80420580620074012802f0ffa2a14102835f06fa0dfc1bc836714225a6451e8a511126042453a872521d62722102c7fd150a08144ac882912a623dc3bb901914ea4c8c193832913d625cc3359474840b50bcb4e85650ad227242858a76820f03cc530821308c611645408107102a) (q (ReplayFast.packedGroup 6 0x2af417a857b08721cec4bd8a9b01022c62085c0250056116416d810b040a198c38d410b804a1d6c1f7821307d613c4072802b020e03b41f680f30c6210e43338663010220642bd82af026e0b844fd89ef0216258a09bc0ed026e29ba157c0ed020e15c2109c02b020e03b41068810804b00ac0128205041b198c0794205820e03b407984b71031009608380ed00560fc41f780f30cce198c327881910220bd42bd80250eba56ac8468775041a09641028a6f13f60b8455e42058c0e1a4401580f30cce18bc076821313d227941b3820484271cec3038691045a1d7407982f5005618bc00e802f138624e447b879d06be084c1854259820e03b45388a9312fe27f45628a9d1576296c195873f0ed2047412093c6841b041c076802b01e6198c408802507e20fbc3ae908d103208340f283ac841b0fc408380ed005603cc331881107de00943ae908d041a56ac3eb83ed0faa234440c82f50b2a171400e802f1eca12bc46388ab07f6011c70d821383ca0432106c0ed020e0dc45278a5b06fa2822012c10701e603b4015866310322044327820d004a0e0c8704025820e03b401580f30cce193c331881910220bd42bd8345041a00941f883ef211a17ac017801d022215fc12c821305e203cc1978f6484b31e3415790e0804b0f342318031004a116401786eb04b242cc8ea4383879a1e3423184590fce1bac0ef810701da0abc0f283b085e30fc408380ed005603cc331881107de08348468739079a1e3440c82f50cce0d142bd864f07d600c4012802f07da15fc21c812f01020c7c865953904b20abc2aa971f13b90abe1c9889a841b00bc08380f301da00ac331881905ea007408885c505e20abc1068f6507520eac0b680ad24b2339a106c2f1020e03b401580f30cc62064106832f820e03b401586631032165440886670b8a3db41c188c711560fec197804728fe0a2cb2091771c450e0e1f68ab5095e53cc24296bf1ec50cbe1fd904b008e37ca157c2f1005e041c07980ed0056198c40c82f5003a04442ca88110cce17141f783ed2e7e0abc7b290c30fae1f5446884af118e22ac1fd8047009237ca178c0ed020e4e6a157c107005603cc0768663103208360f283aa840f121c2448d98826f1cec5328b1912e100ae079862708c6118422883eb0056033497d410b8e762c62076c10703d603b4230845107d60074017813703c6157c27681e7021504de23084510736157c93e40ed840e1fec178820d0c5e081c08381e3050203b409b8a93151e269439d8765127223dcb4d8a530716438209bc207041a0abc178810708c211442ac81e7026e078c14080ed1c8a18bc1f883ef09ae0cbc4dc89b513624d4c49c84d911ee26b43ae908d214a0d7c1ca432f81de25f44bd935312fe24e447b897d07e20fbc3a284d912ee5a6c3ae908d12dd03b60f1820703ce041c1c1835f026e11842288559005e07740b29011065e3914076895f01e226521c1c1e303ce04dc083846108a215641eb83e31c3a03b484b434d9fc21c147df4137803a00bc09b433992f61a5c4bb413d95262b144ea897f1372046409e432f952626941b98a5285eb12dc31842f18fea081a157c7f9040d092612486ea85030a0454989b90a762a9a140cb2d2e722692106c3e303c6118401781dd02ca00740f3810d020e11440f585590502081c1eb87f501e60abc6528557143a453c4dc895f136a2cf429c8119137e1fe410689b109b249fc4d64281840e1fd42288463020e081c23082810ff21ac40f1802f03ba059400e81e7021a07ac2ac83d701e60f8c1f292a1055e32948a7895f02320832157c3eb07da032c064843a8503114423187f90d6d081e0f58206847755e47254209896e18ca103c0f3041218c4104810708c211442ac83eb003a00bc1f681e3021a081c21c420d936a257c4d293a51329081e1eb8461005e03241f181e303ba05946528557143a081c8a74209820e1184228855908c2007401780cb03ce0f8c0f181dd021a05946528557130a2684103c9bd0e4a26e209bc1e3021904ae07889f4820f04dc08380f3096e12e41f883eb07de0fb410687390eae1d543ac82072d62141c28193d50fde045c18b831b063a04ac2b287db0c5a2aac06380cd2e860b2c21e8671050207fc104897105b225aa104c4a92cda082452082f5151108262cd88ed12762154a90813b151e03c45244207826e032c017820d0eb21d5c00e82af0222041c09b80f30f621ecc3aa96d707d600c41f680cd040e10f431782ad04761544104966d05e22ac45458a99023a42a431c42f187da17647d88c7723ee34aa104c96d12ce08244bb42af820e04dc07984b7041a1d5c3d887b30eb212e4b6b83eb07da023c21e82070c5e205c06582af08c2007401781d903c20ac40b2811303fe404465289b5133a265433282f0855f04dcb6b820d0eae1d543ac87b301961ec42308031003a00bc11d81d903c20594089834c841b04dc08380f3096e12e4103973d102d081e09b80f3096e11843f784592d62162425c83ed0196031c0f181dd07c60f241c18e9d1a4e3eb46e18f69052605d480789a0820f2004197813708a21ffc22c87fd09761fa43a684612d62162410386bb020e08347b483392d1a27fc15782e115850ce65528a6705c227c2157c9c12d1a15a41708a9a841b1184017864102d21d3422884590976) (ReplayFast.packedGroup 6 0x74342847d208a1c24b6d91e887db00ec46388c5119222ac41883fb07f2021c10080ea87d705c40ac43d18132120c1f488c7118a23244559025116a20c481491750a221b244424267813200ec032848307d2231c46288c9204a22d4418902922b245d49a38087048a0ef40908267110e223443189070c2616cc226935f0a2a06e21e6cde910a10f262cb90ee877f019481288b5275e53ac8ba43b9807a020425488c7118a22ac45a83fb22ea10e474b43b3a19a165c9824327807a0c9a1d2c51f09ba500a1cfc51d25ed0e6e4b484e503464ad48ab4397851657ba1cac2a725fd0e4e28b88c08707019424183e9126a513c9fb88c704b61714975437da7ee4d143a4887c86e31bccb27433991aa4fda197c25f2d590cb601d95c0864f120c49a9491090624d4a2793f7268a4b3c46288c90e9213542d888b5106217749a3919711f60474196956e8647120c49a93f7268a4b3c46288c90e9216c412088b51062177443e9499232e23d408e945886431214b33430fa5b24332186c18119850bd63d191ea85e305fc26a8b1a85b708dc11a81f90ebe1cda165c01d01b2016401942af8306279a144c3a112c90a068b894b684e31ed423c8743051643449ae84652d4d09668d790d884af06c4249817724c909461288b41168e0b5c5a5425184a22cfc16c8b4284a30b541708b48847f131426392551981084e3ad9194841b3a4c71c8db71f8248a468c420988f2451c3e09088840b13742ad41bb803a094412b8032827b0ca426d8928822f120c08b8934820f025c29a936c81e75bcc40c40ed8642260a017c3e3103100ae01b8ea4804b19e48a88698803b586c012801d012203ca00ec0f30412009400e810701da03cc40c866f0055009600e8107005e114423180250d623cea085c5972cc500be083801d07de0fb408593d5037600bc85080f305ea07840ec8281027a1a5c54d89d322da2a9209ec10701da00742b8402f821606ec1f6802b005e0fbc9ea876f004a42c409e820503b2273a09ec13d021508160128a8b1532041c559846108a22a8430e85590ad64cc20ddc02b020e00bc3b7846108a20fac1f784eb09e204142af813d85ea03ca085c01d020e0fbc1f6802b01da00bc085876f2162140c3eb85a71029042e00e810701da15c4012801d020e00ac076802f0ede0ce409e85d713f217242ec869714da2a6c10281bb0482042c55b420587e20fbc1dc83b31586423452b41bb823a0074196802b005e1dbc317888710d22234476890310e209c404080f30cb218cc8588ab7095212dc3ba8615154a1ca427c859a827b009400e80ed14d22abc17089f282171964079402f80560074012810701da0fc41f688110ce2402c0178a6913e60b54516402f87da0fc400e810701da204401580250ce2402c017810b13f21a5c53682d51461042e00e802b004a19c4305810701da20642ca810b037604f4035801d040a11442318025020e1ac4101c11f1b8d06ee00e8107040a114423180250d623f1209ec48329e6045e96b841282170074083845108c6009435883ed1f6100be1f683f1003a041c076881100560094338900b01e620642bd82f514e227f45628abf12fe2a7451a83272ce604741da823f25490076017801d0cd203ca017c627097203ca00ec3eb07da03cc25c843701e612e41f783ed0216045c00e87f70a0603cc17a810701da07942d681df027a06ec083813d005e26944d38957130900be1f580f307da10e4230802f02ca032419141bb94e62b1c54a89bd061e260200ec70f01e612e408b810b0e2a19541cb86f3003900c601e8af4803b03b4083881323aa1f1423084510ab20fb4468811f01e60fac1f784390a06023c12c81bb003a12c47d08fc70da236da00ec10708c211442ac80250062007446388ab2096080c6e08d7305021e64a6b8d928407233449180ed020e204c8ea87c507da080c82a8fb28407231445a902501e6023c04080ed00d640a48ac841108260acc1de8121048a59acb3689ba83773f846e38fb11fde3f147f3806b0969045e07984b90e2a047c379846108b20fb410981171b8e3ec41068fc4822f03cc1f583ed0972080c07681070426204c3eb8439011e020438a870f023e042c23084510ab20a24012845921621d8439c87df0c5e0e5c37983ef03760a2c056839f03aa0ac407b858b0602141c08b831d061a0b2c1df84d507ea32b49638e38837703cc08f810707d60fb421c80ed10261f7c0128031003a08dc23083ef08b20fb40ea80c90b16141c18e82cb03762402144c46108b20fb47f08fe31b823eac7df946f1569084e0f28203821603cc25c8715072e1bcc101420da6ae231449a420388c2041c2288561023e03cc01280ed07d600c400e83ed0b4e0a04106820308720a2c06482372c39083623083ef08b20fb42c593d503d9080e31780f307d60fb40d584391b823eac7df80c927822c4a09bc4b125be4d12085c0f3097218c42668715072e0fac00e83ef005e0fb421c810b09d649f42768289248605b44a4802501da060c064819706b6080a085c0f3020e03b408585ad1025042e1f584b9099a041c38a839708c211441f787f70abe05b44a4819909e21d7c01280ed033e06240ce90110405009601580250cbe03ca012c02b07d60fbc012875b09e2042c10980e5041a041c55f80ed07d60fb40798819040a)))) (q (q (ReplayFast.packedGroup 6 0x13e63628c48848f12d43428195048e4dc424188c529221aea123c6850d7a065492b8ef3048e53cc86685331905091e35e88c504ce1aea057c0c90f561da40ca8247015e1a14384851309f21aec46290cd0dc712d463946bba04a524c8ac845b094606ac8b08c470216307a27cc62f0ed2506c3b286bd0d8a13e4a7990cd0a6700f4513941907f6426c41690371d81144e62280af0ed21c24a0d82470f561af428994f3007a18bc513941907f6426c41690371ddd144e1f984830952103435d44f9896a1da2057c2470f561d943b4880318ee1af431786c5219a3f9c31786bd0d8a53cc49a86f3090600f40358099032a01441f4964f28320fec26685330b8a426c41693b30a264e1409880d101b6096c0578ef5040213e44128677118502be087809d224e47ec1808737015e1a32362c03d118e231413388ab204a22d4193941907f640a42b184d30d89091e3d587690c5e201c406941b0e12091c61e83bf8d0a1af41df90cd0f910efe1338eb6848f20343b487090d0a11f440387ab032a02742f695cb25021fd412383bf219a31ca1dfc685118e23144399025116a524c8ac93c308b606ac8b094a1244a15ac6394247813a1da423e86850e12572c2f692810fea091c46290cd1e6d091e3b486850e12572c2f68195204a0efca4991590f021fa437181ab048d20363b28f3a900f1eac4018c710ed2201c4168769283640d47774807832a1c243429025116a4564814856303560acc789860b0bda572c22e87810fd2091e36886712bea1f743f787ed048e5582401c7651fc10ee6317840d180e1dd437983b88ffb301c81a8d788ff7165c6e147f589461a8430b929e8ecb03243b247c9822a3c523b2c7650f921da462186bd0e0a0ce478847f197f6047c61e4339890612c446288b5268e4b3c4648831118e22ac01e9197289e047413583388ecb1f243b487650d931af436447c98ed23cd424187050962231c3e4872918851f2675e89d710e61c140ca84770bea2f94b8784cd1e0a1f243f585971e6d1fae3cc953f18d51f2623b809d0d1a17d489386d08d1b128c34647ab8182360a3c8c52708d51da63c8876901921eac63b47918ed21e440648c788f3b4c746b447918ed203240608ab5118a409486d8c008ed31e443e4879d09521f9c3b4811f1e351da63e487910fce1c146c687691e351f9e06080e50fa22ad44629025118e275c33c86f718d6436c6c98ab5118a409486d8729119220c446388ab1ae652cc26694191af91f462418ab5118a22d49a388c91062231c45586f70fa2367c01e83f907f6465ca27874927ba0474135956c8fa3577455a47918f92030479e8791156a231481290db1b091e463e48f3d0dee0654842828b2b4603043cc879108ee518c78247cb8dfe4f4446288c9204a20c486d90351b4a0c9c6e647c98f3a03047f795df1b8d1eae621879d832a495c06087919e7a19bcaef8d728eef5b546be4775807a4b3ca2782630e891db692582ad29dd1dae15092aa8d933c4c3648c448ed3444c3b3c03d28a11d9678986910952047c6c24761a1c21bc2346c5270d1a11aa332c66521791d3608f8f928e97118c6a64745807a120ca27824106f9199eac98f4c872b11e434287090cb20e549d086668e8712a4101473f823e375a39ecec30c9e3b02191c03d0646513a39dd3911ae51ce604d8d588e5300ecae24725890601249fb47239afa492c6c4461d8cee1872390c2031e311c6e6bc811f1dad1b5e347846a8c5b0364947862c8da34f9c94091928d7710e435d46cda8320fec81a909b10591b2601e82eb8e0a0baa363c4a9023e4c746e646c380324ada35dc8c91062019401e9217118e231445588b507f63a5c20946a1894618cc34146979dfa118c6ba43b9919220c41f98065007a485c1dc468389464104235466f8dfe3c2a19bd4b1231a0cdc4b2466d81364b12335c67f089919a6383949c8ccf1f04358458585421eac35c457983560acc560421b8af2161440b401d803a086a332c01d1a75198e00e86a08cbf0074a544129803a04a2125c01d0495197600e91f0825b00740964659803a411220ec01d0839195600e92628c9f0074aec4641803a56d231dc01d24d518e600e921e8c6f00749374633803a4cca318c01d262118b600e92708c4f0074959461d803a40e230ac01d2219181e00e86d684530074114446b803a11aa10ac01d042900ce00e80328bff1c1496345dd8a3e1484a1e94868baf1f042c4459ba92622a22c4c4830b120a2c964938921e64d7437984cd0b2a56422c4c69f118e24d4a7986f30b2a1d0a2bfc0df287915f615386b4872b00743848479208a5b6c1ca457b85322ae22b8c685090624d49fb88c50b8a474ca49455791c60fda2a2c6ff0a8915569ba91ee8aa7535455a44b98e0a12e2231c48908c5153e27185f127cd151615d93188a6b467c891451787d2145404d88c7118a217c22688b522e646f42b183bb0efe16cc288c8950d05142e148802489770acc25d44f98e1e045226cd0d3118912ee305960a896b1a1425a44b7890612dc25844b98b9e53f44db44b7918e231443989d70a8e151484d869c896b1c2c08a410b8362042a231d0db119e4f3a230c79106b5116628785970a891146045886b235510f6971871523d10fd6264943c87e300747e88473094e027c20384050bd2154c2a796e887df) (ReplayFast.packedGroup 6 0x1f9a175c517015e0304600846305d6042c63847659bba43d46f5451787e6120c6158c1d184a43d43788c28870b12d470b432588c60c9464084b518fd0c9623180af09060e1499c8517136e0c921c2c0af18190bae6428c8718f63054a608648834337b48f18ea8818730248f18c24815f02bc24180c305d643740d581a10e0a12c4462902522b241fc1c242eb85d61d9439487f70102030c05784a9081a03046b9959f1af91d963fb87650182371a3fbc2eb00ca020406180af090612a420681a10e521c1498d9319118e231415d89d7204a22d48ac9347035613dc3fb959f016a39b4b1093bf1b9e3c523fbc08112d20a2c3fb906709ca455c21f85c50a9e178434e879516ba536a3fbce5f1e364efc6e78ed487370e6c0f4911085d70bac06487e781822fea175c48303421c1425888c5116a4f0c27b902522b206ac03593190576030c05780c905d6307c8f78c4685d747e46e78c6283431d9479d40c381ca02bc29881a10eca1de406182eb1b151de601e806509061c1498d944f268a4fdc46288c904d61d2445a8831268e55c49d942eb834200f43b2846305d63cea0d0c0c90ef202bc0d1847b185e06843f3852301b2493486e47e7815e1d943e8c3f309521fc46258c1f0f9301ac2318705189a24d44629025116a45648f793c30356311c27b8dce8ef31d9405780c312d20a2c24190f500924c743bc903704c6083ca27882f105a20c437f88ab11925064a79909b1b8d1de6064931d18961d963bc8765015e12a420680c9087e419c78847798eca02bc0d1925712d20a2c0648769007a4b04b1e8ef3041e513c2e286f325cd1da662494c7185d1d9605781a32dd51bc605780c1077d19267b49339184d0efe1df8d9d1802172e2e5882f1156478c6a54611807a1bfca278263064d172e81b8d7287b722a48f143bf864a3adc61e96d51e361c241df43258906091c6068c2f23c6135423197032cfa3134379964f188d091e1238267944e478a123cdf108c6099c076c4f929e502be06080af01da3702057c0af064a091c0768769070a0304064840d09521bc423b81a1154617149b888c91062231445a88cd1046447c38380e50906065484285cb05163db4603826f259e4d1c17482e30112192430883b507b604744cb46f188ee1bc21c2c0c11af90c963b480af048e03b41c28325019211dc254840d154617140609371119220c43fe81950b974dc446389d70e0e2334411911f210a0a2c34e879917f609bc32482e92da20b8a1c2c0af048e03b43b48325019211f4254840d050a2a8c2e28a1300a206540608a0705161a94355870726e2231c46688c910d6447c41883851ad62fe41378ae705d20dfc5bd4385a4ba09945fe8ae7000a0e145bd432581920304179cd6d065a2ffa076c195048e03b41798f13210a0a2c383806b01ca0c9437487792632599446688c902420ad488f883101921f24622432581da3d0c23e80af0952103419285cb0de3495c15185fb241e2954551809114fd172e0648195015e0c94254847d081a2a8c07692cd050a0bcc84286a50e0e0f4621f8b68864b03b41238f1285e70f44076c0c901da1da43b28247015e12a4206819505e611dc551970f210a171414583250e021ba43bc930b118e23341de89d7223e208c34e8799187609bc32485cb05d10c960ca82470eca1da417990850516039438393712cca4c2c46688c511920ad488f90251062312c8ac826f02421d02179cf190dd2232441888c5119a447c0358701022e1844305930b056659943bc8121035606549848f1b187a09bc044813105e6113c22a94930de21fe43fb81ec85e7065402880e501660a2c19240ed8ed21d9412380af01da01ac206870726e259949858117119a231446482b50c16447c812883122b204840d5870701ca12a40ca82f3210a0a2c61787c984de1d060448325827a0ba2179c285087630cc301893f04de2f7404488091016516a076c195015e0a143b48765048e02bc07284a9081a1c1c9b882652cca4c2c51b88c7119a231415b82b510d6447c411902522b204843e48477154642142e2828b000a19241748741064a219c43f82f301da0d7c1bb907727f91f2621d8c610c062d923b4c0af1e711d9612380af0eca03243b48781832a495a3b4c47d00a212a4206870726e20a1446388cd10d6447c0ca8a0705161da475b8c2f154609bc352843f2d651da638384a904ca28dc509847d00a2281c61e8c3b05162a8c17485c50d4a00141bb8ae68ecb02bc0ca80c924ae1c9677986cd1e9e5b5462446cd8d7a312413384b5219a3d1a364c06b26123fe477d94430baa1c94b3e86f32c9e3fc21e8c0af1e81091e064824707a21b3496084a9023e0fcc6018c7f08c61b2464046cd815e0f441238ff518fa0fcc07284a9023e1f446e586c91fed1aee2548533823e2fea289d50911610f461e892c118850f4612383f3015e12a408f83d11bae301438287e706710f460ca8247095202bc1f9840d0876120c1f48099189200f4289871d20022c8449a9451259e4fdc9a285370482133c29d84ad233e0f4436245138d7a02bc19c87051fd513e601e8a270d99091e12380af018213e49608bfa89f303046e24247815e13e41238f412582311227cc06b09f24c249608c7889f3118c7a74247832a495c34886bd048e1bcc49a88c7115613e4a219729185d)) (q (ReplayFast.packedGroup 6 0x7c4045886b116a06bc0d685630c2623fc48388e7111a0bb409a800501f21d242ed44118192310a022c1f5033a01141a5d2571e75011606080450696026c0fa80c91e32011c3e88ec304c61044aa78d8a882301941f483ed01da362a022c0c103ea06742288045069607d40ce80c90822118c762441188223c6c3bb8c3c808b0d2c0fa819d019202740228451add63622022c64f008a30bc75b87e70e790116022848308223c542288c3c882301ac069809b0a620fa420896eb18910d2e0fa819d015e0d2c92b8e14869703040fa819d015e0d2c6a996eb1aa111461319666869702bc70a834b08c6385a1a5c1f5019202bc04e864f00d6381c6068df10372210481b42438d1a4afa099c03900ca034c04d848307d204ca0fac0c31e6905061319035051a1142099d31b0e0a570446388c511924b3c00988b510624d1c04281330b6a090c04d83e903ea207446d89070c2619e4863948f0a3613ea061c13b01860504ae197068283030c09d814106960dc60628d8286970fa42419371118e19b433b88c5116a409481e96152052158c159860b1e6e582c79e4141ab86310a061c34b0276030c739837102810ece0cd970e828305043d54385903a241c3094371819203040b983711b062954266854300d615141c2941b1e790dc678b8c3d1afa506c03285451e350d2e1a5813b06e203241d995c3185e13641f4848326e2231c33686772b86231445a8707207a58549858563189a12ec6234371869604ec06180c92b8614641b88c1e841701140bf828d05de082c2a34371ab8630bc9b888c702e6034c02a847d2b8621ac045826506e2151c28b80c117f9151e14682ef23550dc6ae1903d2c2a0dc228cd5c318664dc44648831206a30f228bc19b2b6d13660608d8b0e522fea25bcbff0e5236921a5c34b0f5511461778451105d10e60bf879918d6112c25b43bd8cf65c9a1d9ce79183e1ca472e434b9ce604ec064834a870b3d3c25a8f4686970d2c0a0cf3b02e6585428a806b0a8a120c1f4814086970d2c4178ebd07074e1c621434b8d225854035854509060fa442f866d22e61dfc1a5882d1d7a4e1c1b8c6e318990d2e81288b52052158c15a85b30c26213444541418e0a12c498c88c7118a0ad415b887310be19b445a91bd22e619f433d85632786184c47f8905112223741a5814126a10d1e3788f16867337d481a8c0e85d7492c70942c989b2433214fcc0d146e37c20dccddf23de3842061c29f0372030c73a86910952047c6e08463064a07fc241804723be034c035809b07d21c14164429f8372030c14f931d1ccd0a7e0dc80c3015e1a44254811f053e0ce417586c71ae90ce634884a9023e1af49c8869685d701ac241804723be034c04d83e90e0a4c74164c93526324fdc9a288c7118a0ad42e4909b0026409445a9663103a47bc9e188df02810a7e98e8dfc8373030c24181b9027702bc706411d823a04ec42888fd05921c9a100c705067106e602384d50e0a4d120d0d1592052158c9e183bd048a04840dc930110c5042e98e8c0a8187030c7a182010186042c0d080c1053e358496084631d4e506c755429f8546014c04d803d01a60e0c96086ff1e8a506c7a041a1815e394496080c11c9e1d2ca0d8e5282175c14061c201015e120c25483e90186019401e810b023e38548f188a9116622d4419934722ea4ecc043811d026a09045138d6502e60682085c483007a01941f4925702da030408591e3115222cc83488b5106623249a39175276646cc043811d026a09040d08a271ac61844a0d8d668343478c457904d109e22a481084d501361454069916f267246c48b9854701f650c43bf87472bed042e0ff82a324ae05b405781a11bbe11f419386f309060fa41d9810a834302bc96086111aa2506c6aa410b815e384430883848187080405784830952030c08f810b1bda06846b2804709aa118cb3e93451d660dc4756410b8a2a042c02391e309aa034c0b99339115222bc7b69021109e41340cd829f22e603ec1a38546821702bc0648c18818702bc241925702da066c06080c9021630240618bf7008e1354b3e93450a2e1922085c4830216011c8f184d5267222a49a2854317fa3da4aa986f32c9e3152085cbf50216118c60a84b51835080621c8e9b05d6019421c832509520fa404d80d30402047c6e686c91df610463f383ed0a31080617592c105d610e4100832508221d960608d748823034c04d806507d20fb42088519a9e600f40328483206e098c9e8882d26ee166445a81f303e223b4b428412882314641f4809b00ca0fb449a86f329e611f4069803d090640dc417882d10be22ac22688b507f619dc20885c50d6a15ac152916502e23c1a100d2c1064a1f9c05a82010d2e12d477c420181a6026c03283e907da53cc513803d00ca0fa4a0c83fb0eca004c100954f09f11f9e069803d0aaa59f40d8941901de2dd21d9c51501360eca3b2c843116e231cab3893488730bac04083f3015e12a4206876509da10e43f384d502e64ce458d819b1e091f9e04083f3015e392c96086f11c911d9601e806501020fcc24184a90eca478c26a88a911664d1445a88332d6e021cb1e86f1023e39a49c38d648ecb02041f980af090637b496086f10ec9155603585548a2f1bcc4548bf72aa6593c61642eb81920baa192c0af1c890bae28b82eb064a) (q (ReplayFast.packedGroup 6 0x120c382931909620ad446388c513ae22ac81288b5016e158c0d5816501a2004c61e804707f20fec26684d10a69011609a80af01da042c2068005018611ec04e804508c632240a981f519090116100824708c6011477f42479f3e5b5476b42018d7a0d1a085c4831c0238b460c90352daa13e497740ed826a03b406180050322148c241806b0e0a12c44629025016e06ac0b280d10026231c455959d18b1004e241806b0e0a12c44629025016e22d49e181210ac6232441888c726320ad415b83e90e52004a076c0c30a6202bc08580ec826b068479d81ff015e383403580c3000a0644291848307d21c1498c84b1056e0ad446388c51192409445a8831016e158c9e181ab024205940688c430027026401c925b002604d42da910a83eb120c63b8ef5206a00e4131882d106232d445a88c92cf1068606180050322148c842847b00d20aa20a9d6010c6216840e181270db903e63a68dcc81873cd40648153034207d407c80af0952030c060818524ae369460383cb0e7e1f2c1dc8ddb219a461c6e94153834207d407c80af0186061492b81531e320e149608c1882a703e4061818524ae06840fa80af0402054c0358545048e3e32100ce2d1832118c1928266834307d40d080af090606b4a678200853f039c0094201ab8630f20d6c4831c0e53b460641a183ea030c06081a1035a120c38284b1118e22ac8f18d7c834303040a98483013201ac100840b053e588424591e309aa011c45493450dee068214fc06b0816054c35e806b0132120c1f48705056e0ad425888c7118a23244559025116a20c48f180b70ac64f0c61e8121007206849c2829f2d95102e3829318840301ac2a280af1c0e080460641f5819207d2122c0e102d507d612280f903ea030c057818524ae0fb670a8385ab86312a122c0c901f20ecc23b80af03ea030c0608185210a0a2c12295c317f61ba446288b5118e275c38092dd187605fc3cc83390d36313430e8c46848b1ba44648831118a22d481288cd223e231c4eb87010906350c03580b7017259942b182450242381460687010f321a7431a8740869703146ce43398a1e165c8bd9436865b03146e241f58182360c0fa80f9000a06141a542f3a30e3f9a0fac005030a421414580f9076604ec0fa8f0481f303e40608d85065a03e419c80c901820e1424190f505e50e160648384877f35b48f18d40870b03046b692c117f10ce6064833901820cb407c80af070a0efc3788d511b4630148f18fd320690efe6d287fd2522354a1c2c691263a12da19cc0c1065a03e405784831ada350426a8047268a1c146bc85cb01920ce2196c0c9077e0e1407c80c1065a2fea1e5cc072b86354a1dfc38501f202bc06080c91a82570c5fc438581f2030406483851ae6310c3378f3c870b02bc00280f9077e061406080551b8e145c1c28d88877f03240608bfb01821ca46b4426784ce396a123d1e3115259f40d040f98822091c07c429f84d60ef2123c7291d7907d624187050962231c4eb806b0a8a10e207cc0f903e9068681288b5034107d603585451e7903e60fa80f9015e1c1c04095c3053d03e60fa80f90192312c064805508ee02bc28b9371118e022c4358c2f188a303461d8265041503e607c81f583ea0efc79d41f583ea1af412343258d7a289c36291e305d9091e0578325048e38541a3cf19008a3b0a192cf13064a3afc022c06b01320fa40224247810202bc123834683eb07d40648c4b077f00140c280c900aa02bc28b83850e4a3d021c2c6850e12015423b85ed2b96102c3ab83cb09dd07d600281f508fa115422780af1f1a120c1c284b1118e22aca658e14870b1bcca4988a9118a532c176ce51219a461c72b41f5816a03240fa8483077e011c176934509aa3112176c0b50192312c19c94c105d90ce6057833885db0e1400c86f3000a03241df8c4b0d0a02d40fa8047030a0bb498b86b52532171422d859b07f50e1600280c9030a0e1405943bf98c20d1c62d4385816a02bc625851705da0ce661b83bf1de50bb605a80af055231141df86cc83eb02bc6098c19077e305a0f9cfd1224e17d4b6f840a83e320b48cb41b98b6a0e120d7c03d16cd06b60578d4282671c2c5b440059ce606b40608005015e04cc6a18005035a04cc24187050962231445a934709ee019481281f5015e15148ac81ab0372373c70b41ad83ea00140648c1f018203243e48bfa82671ca4099410b89061c1425888c910621de419c40ed8216303a002c0051ce501161f680ec800b07d40578005008a06b40d795c31c2906be0648c4a835b18bc064819d210a12a420692af112e030402a870708f602bc92b92bb0d561a9487c81ad04de0f420d6c707181a06b45fc8bfd04ca05c457341ad81a630ec62381710aa9011600281f5019201140d692c11e3106b63e88c608283120c7c690f5258230e2022c1f5000a02740228141258200e4137918f206620b406090251e36193c6be93bf1e29050600281f5033a495c07cc0c90c5e1da461e404583ea03240ce9257015e120c02292c11c0d011660790f5181500160fa8045000a06741a54005833a421414580c107e6032407c80af1c2a312c6c580051de903e60ce90850516030409d841101a6015495d847b01f235a46bd8171028103e61f98ebd000b00e4069809b090640d413196232daa20bc4168cb503e6) (ReplayFast.packedGroup 6 0x19a414988c705163db44558be71e86587c0c845178b9615c40c880c309064dc43348293118e22ac7a291f30a2d174e0a494ae8b9706449e0828b2c7e010c06181ff26f20df414986f305a640a442190251156231490a94f30b8a14ec7b886b28ae3064402184830e0e19a4145870b0ae1145e70b85171e190cb6196834b0e0e03140c88043090624d49a288c7099a20dc6c2934323e6172a28bc1490a2d172e6a192611ab117260b693408b6b139c93c45b3a84615e22cdc2a12ac51626342870b0dcd15f62e984d307ed15e623c870b23cd15569ab882d231d151e7e8805b279a538c97044bb8e1612ea009c09f002514d61928bec8a37165caa245198a5a47f228bc2ff032e4df4087802d099a5364b6c4351830e0d440b3451189ba2952283c019279113ee344879089f31a1ca7144d9919e4efa15cc2b90f8e1b4a25dc4790f6a479c2d685f70bca0ffca0740c38186064225bc483108622dc463967a82bb1c1c241817702ba0a4c42d40c39d7a030c2418438895b3da46a28a5f1ab5129e23a87b50b5a529497286b68777137494387d5101e0cf440a415d926a231c42f883709060fa40bb85150cda57b40008003022e4d940ae860d0efe0eec288448b8b8a4852228c59721e110e602087072dc1105e267866a8827408c42c440fa04a424a1dec2991af50e7e0698554868f0e7c45381992986071c2834325818a3262061c19101860c941de8439068e105c9e0434781860c9420784390952120c02180b708261144149828b1de60d1c24586f31dee3ad4b4887b707c617148bf8c3528d23bc2245cef30906010c05b92ed0eea1714b488c30868f030c20783bd08720d1c228cc35065f4ec441b88c7107220c441a88b5271220843a48483008602dc1978c6e8873103c9068c750186120c14793c1081e49448798595106e231c41a88b5241a0ef41928439219a31e46008c73039654a43ed860b24ee163221cd20d18e1104e08f8d78881f0c9406183bd081e104c21c841785260a2c7798483008602dc00293792c7e0df416990291086409445588c5242a53cc2e2853b082e587221cc0c3064a0ef420780c51ae5105eb488eca8827030c19283bd081e3bcc2418043016e0fcc25493c10e364ec441a88b52042104a207c483008602dc928828f106a20e496393c1204222d483486f30e86105c9c484cd2782120c87984390d0a03142ca84831b96478c2cb8d511ba2498425187db1ac6103c3734439818a376220bc043090602dc14793c124a21d0c41a88b520424f04209c40b018a120c87984118b2a120c6e087fb09461f6c8c3885d1abe103e3058413081e002c27b936503561632205c0c51b910fc67f183cb8b2e3fa21dec0c3077a0f2c1f6c7b50b110f2e2418043016e3b0a1bec483126a231481288b52052158c15a837c877b120c0618043016e0a3c96393c10de61d0c061848321e6165413843b98d0a15f2192c4830186010cb92828f0dfe4bb46708097064a030c24193450e920fa41a384cf0a7614dc33f84ac868f00145d143258952118c2418043016e0fccb92828f0e361bfc9a284cd25da1714670816d05260a2caac8eb4835b03146d2410b8f462042061c1911d7a030c147848300825c92061c0c31e7903b63cc95bd225903463af84ee8187030c0688f1101da48340628c4281db129c04f80051de603b423983950216013c21a9367080a17c42f096de821730d41308ef481db03142418c351dde00dc1308ef525d20a2c43a90f1106a165c45a8ef12bc25052068c0d11b05030e06880051a0600146948005064a03140618cd5072a00145f880050e5234aa061c325018a030c076810b013e1c3ca94892b068e185c22984650a4e14940d686831f4a0e163d786b08217001469340ed8e1e00141a3810b01d90d1e002872917e10c960028c9884cf072c96942618906080601b80b6835b00142418bf3193e34e481a81cb105a22d4a81941481db00146998bf3061e40d2068cf39035a03b40c88f1124963cec239936701a21c14241829708e64d9c2f085c5086a013c2028ebd24a2010441e88352de2443c81285950d32456433b81ab1e6e147425181a10b161f8410940d18b8a01ac35e8483052e1c1475e9251008220f441a96f1223e21bc81280b922b20ad415b826101a107ce14592e8835b3cd40c881ad03e6120c0358ef324a220d481280b9056608047f58fe5048f1a143e6420189063bcc0fac041016d07ce0d6819101da3c449258f3b052e07cc1599029108620dc9a4930f015237ec778817714be39920f9c70f1d7a494441a902522b206ac79b91a92bc506b679c819101da3c449258f3b0b2e120cb7880411d7906860359025116a02e42bc9158832300146744153918e232441b8831028321d409dc2dd095504d68668597118a43c481282d30171042e34295d125d103b62548005016a033a068c8b500d60fa42b3856b03661d4c1de84168187001466a40b7852e17fa057c523236d004e25383f103e610fa002c7ab0026030c00280478322148cb0740138192004a022c6772245004e057804507da030c00280b700a612a402280af081a1ba438088c713ae011c00981ac808f0644029940b0516011a05bc04501da06840a040478c5e0644291847b255e171434e87952481011679d804500a604d409d801380d6030c00281910a46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50602180b681f30bac07c81411e2601ac0c880c3000a120c0bb8143006e0c9c28b8f9717b61142193d4450185050e02b8bff1842027c0df91fd01b252bc22d913d0286052c32e807682833c4c0c8817d1c0d03e6175816d00d6064406184a90086050419380f905422f9c4599069106623248f689350816105a193c191008605b403580c3090605dc231828b17ce22cc8348833119247b48668c2314be31ca0a0c2eb018612a419380f9054212d419186f327fe01940c885c5242a22cc41f883302810c8e03281910086025c06181ff09060fa4258934525da4b3cb9488c52b2e1d243a285b1116a0c8c1c993e2896b01ac6224327818607fc0c8806b23e6120c2318c0d02770c9c25a853b0276505a25ac191090653cca4891c6827701940c888b3106604ea231d3890a7643ca175c06b05d631640c880c325a23e347c582a108150bae03584a90322030c002894924b213342e282eb032e006cb0442eb8186064467092590b8a1bcc25482eb01f20a849ff42eb80d6064406191f306fa0bac1508c18889b06449a0883910623384032813a882f1c1c63e42eb832249642e2806b23e60bac1be969118310df60c89341106a20dc463883920d220c492c8949012e1afa175c19123e64d0441a8837118e20e4834883119c249644a4806b012e1afc3838c16836f0a2c85a406b85d601ac34880c3009a00140db827d0292105c21a85f501261b0c8c4832b05590d2e0c08f5286570bfc0cb937c836f06440358705052e4b2417580c3065606dc0b6834b1e2e3d047e8847322ae13942e285e9126a231c4eb86ca869701ac0c882eb036e05b414b870501861ba446389d7082e0d2c1be4417832201ac382829725923c421bec32b1e690d2e7e884732d5d0cae0c882eb029206dc0bb81811e0a030ca578e7285d7064403584831c1a09b601f80b6836f064403581a1890601b2037c465034101b6382829710b501ae79d80c300de01b403581b704fa17bc3b586ff0186497c9e888c5204a436c1a5819125920a4c0628d7a836f120c0c8806b018601bc036925f036e045c78b8f0126120a4c0009724836f030c037806d24be06442eb8f1080db01b40db8191018601bc2c28f0503023cd20dbc06f00da030c0358191090612dc92586ff10b60a4c2c28f0880db01bc035806d018606440db826d018617bc13e876b0c5e06440218097018607fc24183e90dfe4f3cb92934525da231c0ae84d3057314dc20b41b7818617bc13e876b0322120c25a86ff06fa216a036c1b700da01bc061819104db3c4c0bb81811cda174c780406d8322010c0b6806f00d6030c24186ff268a4bb426685c50036064424180432e4a0a4c78481910906010cb92806d02b906de03584b7096a3c5a037c06f036e0ae40c8803f018629542fd806b090609b215cc0c3036e29542fd806f00d6064424182eb26120004136d72505164b8c90d41b780de01ac0db8f11032200fc24185d7071a5c920dbc06f022e381a037c59b032238340be806b08c603146c2406d832205dc241930d118a22d491e88cd1046248c88f88c711561bec984800100da01bc469860f012e0fa49a292150afa14dc26785c7089a1a0446b890f10c20ae40db88670aea09b4173832b0c8d166e2cd806b096e064417586ff27e1166e0358191096a166c01f80a5106a409403590db0695166e25a8e06896f0644984930d00024b5225ac1910dfe3382205c5ef2d2101ae0358f3b08163cf406185fb0af2166c061924b14aa17ec25b84e109d212d42ff88c526e23f7c0c881811ed517fe0c880c3204a22d48ac85630356182c27c8f3502da06040bb8e6b24421cda25ad24b096912de25b84b48bb7387c0be9546896f0644706817d293d12d634280c30322120c38584b52dfe0a2c42d80a90e0e20dc25b8f468b371a1406185fb009a0a842cd96ff23861bcc49a88c5204a45640d580c314aa17ec02685db032213bc26084c30bfe05b40b28a168bff06449f88e0c8817184424180c30322102c92f85fb249615e42ff83ed1c9a00fc0bd92c70e0e3dda308c4830186064420585fb0af217fc52a85fb07da216c37996c28bff14447e885fb0f79161652a84e909c248c423a85fb0b0915c63838fec881715c420545db832e5b6417f814920e115c62b880c50bfe176c0c8460d830212b22ffc0c309060644062868507e61c2cb7f828b10b61c1c39144ad9b2a05dc25645db9b8206046c945cb8d621ae4379828b10b515c606185fb018a15c40cb96d905fe0524a7845718322030c34282a12dfe1bcc49a88c710e620dc23a85fb0d721e5452a84cd0b96176c2b893491b81176e23a8655142d172e0c893f11a8515c66a6851b1a9d01ae788806b1e750d1e0a4834680d7045c035451782fa05dc7168a5f1d1901ae0358f1086fb0a4c780406b80d60dc43178191278258fc02180c303fe0df49bc82d32052409446294f30a763cd21f6c2931e1905761498f0680d73c4403581171e9a01ac0ae81170322120c9bc866905260cb626692f51ed905760358743022f0fb40c8406b8a2e3c6428b832d1e2e01ac0c880c30e0e4dc4af3930b022e231c46282b30c1620dc81291591e363c4c0d5815d269239b4703919d055e052422d94af0ec1145e19681910a2e4de42b884cd1fea585c50192611d5d15c60c8963f02da010c061848326e2) (ReplayFast.packedGroup 6 0x51e47b695770a46064ca24823d072103a607c806508e600140c881a10906004c1338143095e16548ae80c300b601ac254840d087e101c20285e909ba039c0bd94791eda1eb40c940e7800a392a032c11d1e86001624181a10322004c133814310ea12c4379828b01f2030c52a96ff25c6030c07c8a5503420644009826710ea0a2c2fd8483028612c437986b30eae4574002806509de130cb4896bc802703e403580c309521034009959f01ce004c07480c301f2497c08e81b90dfe3f8a0dcc0c301f2497c2fd811d0322068401b848323824b1c12d876b02b903a620684a9018601ac07c95a108ea2954893856d25e5039e08e8fe080cb03e403580c309525652009c01301f2030c07385f501d23854a66806481d3030c07c85f5023a295407480650dfe10f47f140e9823a06440d0803701f2030c24180e92e4a3932074c2931c1e0cbc70240e78322068401b95c10026047407c806b018607cc7a68191034200dcae0811d01f201ac06184a9081a17ec79380650dfe3fda032c191034200dc03280c301f2016c04b848307d2470449e84b1258e096c46388c9051608dc41881ef053d004e0dc82f301ce004c37980c301f217d408e8191034200dc032805b012e120c1f484750d0a4ba4358828b07261e5443a9209107a20d441c825b05c2226445a8831282a02143058671112608e40f7881b064605ec07483888647479c72240e783721af408e8191034200dc07c806b0186120c254840d127a4b1c073828b25d20c8a179c0c3037203e417986f305da004e06180f9023a016c03584a9081a0d340098dc68647016c7288d53002711cc00942f381f21af40c881a1006e120c49e92c701ce118a0dcc191034200dcae080f900d6030c254840d0ccd039e0c881a1006e57040328097018607fc24183e9238212c4967825f118a2324418808501ce06e440d42ed8d0a0a84b7f41f3ab8212a42068e4f1e4e102a08ec1910342120c0f9811c82a73ffc52f8eb2823b06840c8826105e604740a994cd06f9054e19180f905e6030c2fa819102a606040bb816d023a0bb437f85851edd0bb607c80c314aa13a427081a1259e0bb43058d7b1cd613e428c873686470bcc08e840d01f201ac06184a92b4240041be42f38322054c0be811d05e60c8c37f8e4c8647030c07c85f50322054c0c0817d0342120c01b92c705163854b488e0485e706440d0803708a1054e08e81a109060644298806501f2030c968915d127a20d441c86f302a64f4445a8831095e4d1ca0a84ab0b2a13dc305825b1fda17d43388dc91fde0fc43b784f9064d04760d0819104c20472176c191034200dc061848309624b1c464828b2b4904760d08483032204740f9c26710ea050c19184b0823b0bb407286bd0342064403283c90c5e04740bb818103e60e4c0a990cd05e63a821c9c0c301f217d423a83931e0907ce0c881a1006e03e424192c703e60df208ec1a10906064401b806522ba24f441a883902a622d441890cd268e50542558085048209ac08e43c985da10340d08191006e03e403580c309525684ae08fea86fb06440d080370186120c49e84b1258e05b40c088c9051656947b642ed8342120c0c8844d05da05f49a483c921de20d441d9021116a4134a0a860b06fa371ca948fe686fb064406180f90bea120c2988a5508ea13341be841085db113425284b5018603e42fa81a1032214c4032817703020bb423a83931c350bb66f6815305d912d60d08483032201948ae883502a622d486694150c16352ca948e46894b03e42268191034200dc24192c708c70a2c9748e14889b06440d08037089a1bcc49e845182fa5704709444d881a06840c880f900d6030c254844d2cde199a226c0c3032203e40d0844d0a6200dc241840b14aa11d434284cd2dfe0a2c1508875246620ec2ed8d51209a0df2226c40d090600dc2fd840b079259bc7fd8dd7094a072c49687db08ca4252205d5c11cb1041e083942a87270a848e7437d8d0a196491585ca869705dc611432f9fa214443de429f853e0212191c2dd05a631bc420902884cf06440328483106a20e441b90251062231c8148a250955050e0c8887500ca23144649025106240a416784aa822f579c9ec40f99e2206440a1826101f2050c0c88323106e4ec408b82668647120c0c888c7096222dc41791b318de030c0ff82dd065d099e1498f6c81f3064407c814300ca14c406181ff25820c8c19782dd02a6113463794f302da1ee441785950aba22ac50a414384ce050a175c17510b5099e08b8191008601ac241813b816e312a08bc11701f303e405a806b000a575207cc13b1f0e04ec0c880f906960644241806d02763e1c0c882eb0906457441b88c7095e16540328839106212ac12d8835116a5054305934709ee24f437992d10276433437f82671f3636947cb95291f3d099e03580c3095210346ce894f04cd0c9e0e584a50b162e742c642679f2a099c7ce42eb8276050e0358c58827706442418043016e0bac0a180f90276064406181ff25820574197413b8322030c0ff84830276118a175c14301f206440358c5118e1050e0c8806b018607fc175814318e10bae1be81a180d6310a0a1d2d1089a0cba07cc06b0322030c07c82eb064e06840be8177072609840a1439384c2303a0d0c0f903420642193c26118b50bae07c81910906)) (q (ReplayFast.packedGroup 6 0x6442959201218616dc37582b307f6122402f80b9108621144398831208e3e5422c8f9087f7367c6d088cb08b10cde01d83fb115e41343ca855708b2133426a83371caa2d9c6a7444d8bd6177c356840fa40249521c8c47507221ac21ddc07b24090e1623a83848773017c12b4117822e3ca21c2c191070a48021cbc44d27090e5643a9209258e20d416b91ba822f0eec66a84b7022e0e542b9411787760ef461a83bb096e0ef41cb80cf1de600dc38584790cb2147c290809f0c9e1af4207928707720a2c08b8b6a881f11e4342860e87733b5438394f8872f12dc38584790d0a48e41dc85c5242a22cc41f83972761103614f83bd18c90eee1de829f0776319420683bb0c09103625b83bd081a0e54067440d877a033c25b88f3077611e41de809f0cb2193c28685210a3e103420784850872184c62f440f896e0ef41dd88f3013e193c23c86590a1a148428f840d090a010423c8685051e4b1c41086f30b8a48e41dc440d984e320cae4923b0566317488b92870356455c86b8c148777103c28d840f096e0eec45f839519c6452c159803b1932017c9d79025115210341fd43bb8c7a18d430b84b7081e1214479803b19da09a432485790bee17945ae95b9002e0eea324cc932cce32e231ec4b708f21964290851f0c260ef4207963d1a520a14383870b08822da231ac4b72c7a0e5c315c40d041d185e30b85728c3b1c1cb5c4617881e12dc04f864f1a4d184e9438578881f0ef420780ce8c231a1423c846b274215e2307c6b10f820ee623c83b8881f0a3c25b83952c7a103480d9208826b122402f80370b2e47cc257813527ea231420794508c1b5574a4244b79d7a3cd425b8573877a033a27bc28f21e112de25b850f0b2e12142c58ce909ee10e479c44f7890a01ec24f861b10ba109c3e284f70ae612ba25bcf37039612dc4964605877a2fc225bc4b7054e4aa22ffd0ed284d0c3e18793868baf06c42cb92da8b8f00fc6fb45c18082494441c906923923ce21dec0c50779163620693f68aa3002c93244cf809250948e444bb9d720a34781440ba3e638221dec0c90779099e133852f098a525a1decf290b160ef499780750976102c3e0819f28e223cc2bc870b0b5a0f8c9cc88151032181483187dd273a26a40f6440b88160ef203ec1c700f90ef62c584bb0b1a0ef49978dc51b3a48ec6b943bd877a16342c584bb0aa2133a2bdc17727de4d0a2a8d32f0aa215ec7ef8489174619a22bdc5c11de63a7c9288177106a434c2bd45c1891215b473295172685154699784f90aa2166e7ef856d1ddd15462a88e4909aa433c2bdc4b71fc913e60c3804b029241acab5926101b2490c0e081bd05f2528c269d497063d133e25d8f10877b16342c584bb09f2166c2e0932f1b8a0ef46ba8d611b2a17540ba857a877b134c9978dc51ae60ef426745c18976162c2c684f91b3a166e997859b091217042e386691fbd17062448f390b823b2414986688b830a3c2ea95a68b375cd49978f871f163b4402080a7106a3d4c743818121a657247c482b3048d13e625d858b0b1a166c2e0932f1b82371427c80e524c21334a0b906911922524866860c89f313e48f9828f1a8113e68748d4109f235122e0d32f230e17042e38fdf0b97122433445c7851e0a4c76545c189124cbc2e08ef31fca0a3c2cb90f28b8312242a8804b029241ac93081ab099a16c638381368aa3122487a85508b3716342c584bb2e6a3e1c8c3859b014e02a402081811d8d166e9978837118e3e2c7c48707286d16362c5932f0976340c66a8c8f091243d4694458b853e3c7a2b6c48921e914de0bb8e6e897714dc027924b077715e438584bb0b5a1ed42fb83bb0c5514de2b685368b0b41f42bed64505060c5c28245758b2e143c8be94368adb11d48ed8a4d085a01d489785e5093e084c25f9633009e492c30481492c8a0a0c18b83350a0a2f7c95387e10fa651da29bc5370a770a7c7d04537853e3ae49258d0f223a10e47d7451b853e3392268c68508ea4874b2e84d08a3312142448dae8a2f231c439851a8327128c342870b0b4e064a27cc181099d134e0c081771ab5134629296a128021ac2140c47506161d7c2fb93c484230bbc9dd8211050220e2057c479031202ba267c5d5157112de38587b72ddd12d60bc891c829b01340a49261030641ac0e0814c8957010401f8df8894b05e465e44638faa203a228c0c91a31113642093be887b0a949ec441188f21ac4b268558881b17142bc440b854e57ba1c8c39123150abe0df82ae879303640c1922c8727073449343918c664bca1bec4d109ae243a1a6c68d0d050cbe0779416864f438420a43238d0a1c2c35a42f3915a4f6a14fc0051e510986a3e826084cf14bc2e084c900650986398852f0e5e1812105c0db01b214ba0f9c73108d506e605080d90065022e045886b04150686b1686ea8327091c3ed970121920b0c2c6831b21a90646050928908d5050e9f396ab2d1d04765738ae50c7a2ba207cc4c901c503a6b1e8c4081cf135465640c38baa0192035c6650cb1019601e8a0f07f5004e2fd903e800b06440d08261023a103425480c300d603e424181a10322004c1338143000a567c43a84b105161bcc7f085fb14aa11d49174005890606840c8801304ce45740a184af0b2a21d4145816d01f2030c002806508e603a42fa80e702f6) (q (ReplayFast.packedGroup 6 0xef4074811700aa00ec0238f6508fa36049c2882f1e56022c705401187f600440a18116802302b41de83fb0172011c0748117013a11f492a81fb093e0a2c02a803b008e3d940ca844d1b024e14417885f002240bc2e2938a802300447958e71096a3cb205cc3bd07f6011c0748f0f1b02017c0618f2e815b02b405e8116815b011c1fd83bd01d202b4787803b1b024e1441788ab1e5600ec8f18b671c7d02b60c98116808f0a7c0568eb9077a02b414f8c650d0a02e408b81330e1210f4056829f008e12ec1f7818b041f17b42bc418b813a193c28c8f2304c6062c3158d9a8317098c01d8cb5036239ba099c29f015a3ae405683bd053e30fc1de829f022e02e405682851e4a09a43838133255e067484286a507a1011e08b8047017104ce21d8132815b045c04e80b908fa127c92a851f015a19042bc40ad815a0ef461780ad1de6045c04e847d24aa02e4348851f0a42062c10786131d6d083e2428707007a16320c5c09d0e7902b608b94c1022e027423e92550d0a02e497883bd015a11841428288815b045ca6083bd050a094c1348117013a11f492a868501724bc4230864f06421c1c0c5820f015a3c02190c117013a11f492a80b904c3147c290861284a7045c04e868501724bc41fd803b0c9e098c6c48e7706423d1a107c28d1e01062e134803b0baa083c9fb8485051a3da205cc11729820a7c05c8eb9022e11f4130865503160cdc129418b8316045c0a182608317098408b809d08fa4954292868d093e1a1438587db03161b9c02a92870c421b44268426184c202e41de8c2e84c3045c13082f1866e0bc41294337813a11f492a807b066e0d32130c0b91d7e098408b83bf210a02e477983bd07f60a140fd81e52c7a0e142cb8dff007210321dfc0b91d7e045c1fd83bd050a0a2c13080b91de6027423e92550e0e02f423083bf286e3bc21dfd63d118a409476083bf277e39721dfc0ad1ad50e16383870b16e5098608b80b91de60984769803d0c3a1d92130c3fb01723bcc1308385007a103486688c70c3a22ac1df440d8c3a35da1c2cdf51ada099e01c861c84c3045c04e847d24aa127c028819503260984226938a832711f404e92550d0a1c2c06c852b0a5a0654028849f06ae529c0ec9285296102e608b94c10172103408b826708fa1a1404e84a308d6149434681930e12430cb4787af0fe9064e08b829f01720fec23e8267013a1a341c28685094611ac292928703264f9a1c2c03b070a105c01d861d1e49105e6cd8db10baa098c146820e870b364430e8f6084cf0fec05c829f04ce3c821b2c5172199099e14f8d7f061e3c8a0a1c70b0285062e385818a81730ef408b83fb04ce094c14280b9013a11f492a8461051330ec1468c4904ca1c1c056c70b169a2d6c0568ae706d60d941b98b5316be2dec199828884a7027423e9255093e1a148a5870904a5099e1fd811705e202f413342f1813a11f492a852b0a5a1a1438490c30aad099e1fd80b9077a0e141de811708820614622849f2c660a1404e847d24aa1a1438581a10c4248043d7938b2af61d74133918d274609941788c5e86af43844368356870b2ff4627856d18a502f638580bc866f027423e92550a5614b4342870921864bfcb47809d08fa4954056870b0d0a12da133cb6916c62b7c5b6853f082d02e638580b883f701440ca8a0681730fec05c8143022d01fe03f81a08287127c342809d08fa4954292868d048e1f6c37397010c420b0c39b83c50f5e20443a7968e81731c2c08b847d01720fec0fd8055066e1a1404e9255093e050c2fb963704ce01fc0d0841b2d524fca19bc49f0d0a045cb1b809d08fa495405c873107f60e442fb849f00aa1cc404e826700fe068420d93f325e61e2c319833684cf127c133878b0c665c0419bc6ed05860c4c1e28773102107ee38583fb0172045c04e847d24aa127c342838508b2127c34283fb0172045c04e847d24aa0ef414282612d1e4bfc319852f098a525c0d0857304ce02b420d963d15be07ec3838b6883f70cdc0fd8f408ae7005428dc441225d11661fd80b9022e027423e9255093e1a140288195089a5a3c1c28260889b18cc297820b0f5e13048214385a296094e30d834d04a60682133c49f04cd0d3624f861b10ba109c3c585808317045c04e847d24aa127c1de86850fb61624310834d0f5e5a3c3a7880f0aee3bb205cc70b022e02f4342809d08fa4954295852d077a02e40c585c521860a141c287550eb61adc14585c32c7a3c4c2208b6d0a7e2d8a1c2c3fb022e027423e9255031648042db847d013a4954294849f0d0a14ac0d0831d0a0a525a0c5c117017a02e4342809d08fa4954b47818b0a350cde7ab8f9102fe38aa0fdc1fb02fe478c5138d9683f735441878e5483171a1408b968f02da027423e845924a902f624f8685013a11f492a852b00aa0644b50968f0eae0e1427781fb031602f205cc49f0d0a045c04e847d24aa14ac29685290a1a0ef422686b5294a171486187550f2a48042db86eb05665b0405c83370b8647141468d94889b045c04e83bd051615cc2e2844d112e170c056963d15ce1c1c78b45c3ac7a083a2b9c3fb022e1a1404e847d24aa155eb47851b83f61ebc90041fb893e18842e181fb034112de35584598f5e02f624f9201122e18842e191450dd600b405e816287f7030408b40b98d0a) (ReplayFast.packedGroup 6 0x78c0ee90e12d3e02c210bc1eb00f6127ca1c82c11021064e34286b108a60044067807b0172127c48b81930352078c0ea81e523ae2064a9695270a0e05aa0c9c6850d62114c067892b122e11d435980110172127c0c982172e66088c17881a72212206210bc0110172033c35986850d62114c23a892b0326085c0ee91170a0e059465284ed0882579437284410a7a2c945688b1d11d22c9a10bc0cf03da06fc652810b8882042a0c9c0cf00f6027c0f581df08824f5c83c821502ca3294085412f8b722c145868367160d042e56f8b1505c22c82084c52729b902e638580b8820729ac1b08a448187042c8f5881081730044097849f0d0a040c03a90c10172015c2f3814901860c0407e8109042e0c640498419001a007497f92132ac9030e05c812f00ea1a1424f810304a6079418d801123ca064c048912f045612fc28280c30fca5a1c358422b825e01d40c98091225e02e408181e507c205240088057022241e43f29326832702e409780750d0a127c08181e506260f840a480112182015c04993cb26f6242a081c12f00ea004405c868500ae064c17d80fd0206085c04980c503aa08ac123c075093e068420c8412845700344f141938492004409780c5032608aca628057047207dc1618246832702e40f281e30022015c24f812f018a052403a85e7032609cc04882c3225e105483c94c515b213fc0ac41938172078c124801100ae127c342812f018a060c1aa814900ea47940b68093046a08e49e5828b005a07dc266828903160b0c0d084150832104c1a287e9032505767b4854302b9064e0c982c906420d845d98b6105ae2f52190cbc116aa0b545d742c997962b2c5d8419383260db41b38bbd16a218fc5df419383260de45e28b570c7e2f1a0c9cbb7169e0b545d6418b9eca3da424287070aea216c67b412f893e1a140c580110172064c097830105f603f493382c886331ac4359845700390b2624f80110bce033c04f91d70162007493d84ff2aca1aca097c0110326127c3428057022e0bc41649109025e4f2a164c0110172064c16442f1862a07dc0d182388593127c06781e303ca01ec164415d82ba33da164d1d7102e0b06372890c854b5c0416186ec853f0dd41b18bb88493075405c41fbab7e2f0c1b08bca82b320643ea91ea825f44249e981428173127c34280110bce07ec180812f0172036c39b87e30dda0f14166810a817300440fd849f0d0a092403a91e5025e094ca5c830100ae179c0ac8217059a0524049810d099a13ac26080b9053e31b41f08145090a094c0f68595095e1f7440888c7118a1bb43ca88ab204a0acc1b282a51b3e491c74442a5a82e33aa14fc0bd05130a1c68f89491f090a1e14389491f2a150c7c842879a6e150c6984217842e088401984570d6909260978685093e062e12994b9019d04be00881fb05f60c0424f86850bce04bc06b80db063e1cdca4b97010fc241e2097c1fb0022015c24f868505f6064c124812f0292499c0a680c5059a0c0408684cd2946525c21384131fae06ac0e381dd03be03cc3ca818b18da0514242836504c23e1c2d88dc084c33dccb418f6a831702f47978fe50a863f7a0a2c18b1ec904be17d92670602015c10b94c504420514a6486b508ae035c094812e8327127c34285e708ea29541c886b109c2064c23486ec849307ec00882fb019e01c624f8685002201c406b831f24f618943754071813e015c4f181c900e1068eb9981a3050d07ee24f86850022015c12481fb04a609840a4937d005a08e40488149021e51dc03a849f0d0a430489780c3083a1ac4229944684c30c4c18c828727a60b0406740b9893e094c3f280b884a70f4c1e786ec83f700440fd8249893e1a1402b85e708ea29548ed83910d6213840149477032608e4b80833e83f7004424f868500ae045c9be810f004200b406b8239298a050c0d3849f01d241ec05841a787ca44ac0d1d0150491064e3ab909082ff064c68d817f1955064e0c0817b1c75062e74a84a51a35045e598811682b348040b24155842602c2097d4a3025d050e8cc80b08107020c4d741338592150c73e84d51bc104761c38afd15da2bba08bd633226503a63ed85a7102d030e3ab94a2817b047405e8643166502f659b863f166902e624f86e70832164a038c05713c60c7c9339129084201c422040b188821082056c893214a2042023c047170e277c5e083691791022e6ca8d8f1a8a460c648404787ae59245c3403ba8f6499c8974011808e14ec08b809d093e004430881170022027423e92550a421a14978803b14260a940d387c12ac6022c1ae808b06260f0c84783b081170ebc1d68333211d00ee02383bd188200ec08b8011013a11f413092548077011c1de811700221a14978809d0c9e11f492a80ad08c23aec04580e9050a110401d8e7116b205546c08f2d092632d2045c0e9050a022c7388d811c160564796408b8346022a056c0112bde02e408b809d08fa4954342801125e211840238f65077a03a414280ad022e004434292f1008e0ef40748285088201ec04e9633285a4f5c56f81fd2bd202c401940b98022045c0d1809d08fa495434292f108c2011c7b283bd01d20a1404580ad8882127c23e809d0d0a50b45ac87a906e62db2045c44115bd004608b94c1022e0bc41de804718ce045ca6080471d76004405c83fb008e)))) (q (q (ReplayFast.packedGroup 6 0x45fc65282c1025e035e7b28f69011604cc7b340b980ea0134049912f043204b4a62407180e201ac008801d01721c2c03a804d043e06e424f822d0d0a0f1c1608117018a042a05cc07100d6004400e85f90bf6079c0f1804d2a2901c63858011003a01ac03a80710d0a127c026821f03720b0405c87a3287a036c006803281730bec1168685262e529422b863b01b6035ca1e81090f2641e43f184d280e31c2c0358149002202e424f801d00e21e8ca1e8075009a17e42fd80db02221304a518663084200a4048823280e301c40f2818300d6052405c816d0022013400e85fb22fe205480887d5008e50f406d8111099a057205cc07102da127c03580750022013400e86850516087435586a503720b040a481e5002217ec2e2917f102a1f54a1e80db022200cc266815d0512207c08187071e1e2ae46734071803a01ac008804d0bf217ec0a4951480d71c2c03881e300e2127c008801d0bf2179c06781e5013e01ec8eb82bf01fa06a4900866300d6224c05c406b803a033c04f849f0022179c34280fd0bf201c40d492010cc6069c03d91d703ca0754035952d0bf24804a989713023a050c93d40fd819e01ec04f8071003a004409180fd0c75048e342849f019e01c40c182c100d601ec04f81e1003a0554023812282ab004402b849f0d0a17e42fd85e70d52198c35086330416055408841238d0a127c00880cf00e201ac02b81a703c2079409193e10466068c0a1c3411031048e008801d0bf61a1424f80cf00e2060c160807b02da179c266815502120572035c07103c601c400885e7003a17e4356816303521aac117821d019e079404f807b0cb201ac019820b0f16205208ec0192975045e342849f078e4c5ca52845705f61a14933863b01b602b6b8e943c80e3050c008801d0bf6033c04f807b00e202b408b818b0c75045e0388011003a050c06780ad194a1a1424f82c100f6027c2f381170d52198c319943d04a613142104117823a3c12056c09f093e1a142fc85e7240206fc7ba8663289205948708123003200b4056823306820cec40840718d0a033c0d38011003a17e42fd805700e2045c17d9514828700442f3801d0bf21ab42fd8163045e0874067809f00f600cc0a1818babd2146a0a1c0cf0d0a127c00e86ad0cb2004410e809f045e01ec01984c90bce17e42fd816300d614bc3c59701034e08b41128071022e144c0a183e50689058e050840e82470d5c3c683532e020c7a085c7ef0549037683c912e817b07ec5e38bbf06da2f5205cc819101e075c87080dd225500eeb19803a803b007405c80110bce127c0f380bd0f5e1e8c882810b009a01d4046808f047208d4a2a912f0e6e00a4357823e821702f43d187af093e1a1438580110bce033c0f481d9013e01ec88b8737057e0cfc11a90630d5e205c7e586e5098a109a05ec70b021601d40479633225e048c0f480bc8217127c06781e903b201ec88b881510321b941a18426817b205440c87dd22d1007605c80bd0352075400e80110e161ebc3d185e7093e1a14900873706ae091205ec70b017a007405c80110bce127c34287af0f46042c03a8279012209cc85b9455225e08ac65295e902c6062c3f488010ffe1bb486481ec83171a1424f87a300220d5c03a912f04e61ebc2f3899f042a1cdc27f912b161e085a0b1c279034e1cdc27f90148217007424f8685017a02e400885e7019e5b4cb99807b228a058c652810b2dfe068c19a833b161e0d04220821682bb3d940ae818b050d085e5848b2115e62c7cb848b228217027c3578217042902f638580b90022042c8f2801d05ae3294178889301790bc6008810b093e1a1400e87af009a0b5c05c91e5047207dc17887e90ee61bb418980c505850bc665280bd817a0b6674f8e491fbe3dac99c8f8a85af179c115c49f02c71a143d787a324020d5c939410b8d0a007405c80110bce033c0d3914502c6329411584750d5e08d485c810a8457033c00e809f093e18cc3428fcb0022179c11582538f5e11048248a548457027c24f86330d0a3f2c008807b0bce44bc26291ea82c706fc7ba81630a561e14ba48506803b1c2c00e4223abd200ca110c1c1007505ae24f89e302d643841ab86ed06a60b0a0b4c49f02ca05a44f190c9064d069e24f825329710076008801d0d0a1ac422980b9034e06a40f181d503ca206440a88930fba43843ea95832e26088a0d3c0110d660a2c00e86850d62114c22b91e5017208ac1f081eb03ba0f940d388930442203c8708167194a02f47248f8b2a9634a20d3c1dd018a01d424f81a705ae085404895e9225d0b5e03a804d0126141c4f18246834f51240b281a70a0d08ae00886b30d0a1ac4229801d00ea02e4062917f0456224c18c8221102220643ee90e103be059c83c8ca5292e0b0c164c249162e2b9c16a8b028493092416c82d715b9092656d82e1160108ae05c801d22fe0044359828b0d0a1ac4229849f23ca08ac65282c1025e3d947b482490b2e3d9a160d0e110da0d52124cf651ed2121425788c7106e02a42df8cf0845745fca24822b102a1f7487094c50a0e05a2115d449093e077c0b3816520f20d5c283949706a609e418f4223a98a141a00ec70b0039085e07c865883272bf45778afb114a2bc200ec011019e01ec04f80b9093e1a1435886b308a611d40c98893003a085c4498819101e) (ReplayFast.packedGroup 6 0x8a4b2242278bfe44ea112c2972939087e0219536820711cc0818068843b41e4a2042198856186c24f96270f35085e215900d27e64f5c2f082158c12084a105c2e310ee54320ffc4bf03f7141418b831b038a01de94a807683af112412d82bb052e246c2e286730c16543448f8925106e21245c041d38e0a0a442ec8024837f0aeca8641b988ee1284215807b09ea1864845805528bd044641e8923223e20d46d081111f31069e14b86f90cf20aec24a891b089240ec82a90db25363d643678241275a019c1e091d081fb03f444e41a38f723f4402d847307c601a497a85ad0a42147c5ae88190bfa07e4166906f047106861638b7c81f3212407c419382920caa0c5c53907f905ce23a9411293505c677296f71a2d05ae2fb86b0828705ac0a18cb082d751e469a8173199105a601e93f682cf37648698eb081f705ec70540d38f823c12024c04905de034c1be80fa82c70a4c0b1416580223cf20b1c91927610576a0f887482b3056457c8b8506d62e320acc15907020dbc5dc415996220da45854155830e059a0a1ce5302ee37ba09fc0051e0504ceb528033213a1e4a097d4e9058104b687b876c825714743814129890e5c92091c7012c49046e2418518822f028416541118df258c2085c03717d5003e04c800e82130ca438f41038856100a07ec32909b501ce039824a81f30264a9940dfaa8644e2038c12903a501ae035807081bb11f4b1740d784f238f431340d18a0e040406840b982f6382203ec17502f6378a03cc50726f901c66888ca902e632ea008c0110b1501aea3c8e08803b13cc7814011802200740358709093e1a1430d90c110ba17bc8a585e70fda1fa43f786df02b209ec11e84ff2db901ae00e849f0c3621743ed801d0e121a1400885ef0d62115ca04849f0c362174860941b265e179c3ea80cf0c36127c03d8079084e41e410a86710ee21dbc18f84ff0e6d007600e87b5003a11e4008806b0c9e00a4013807123ca23cc2f3868528e249d41aa81090a3a16842ac90f924ea01340f081d500fa373ca6280b9042608e2035c01d0f6a01ac008801d08f2179c2bc85f916ba02c60f1974080d700743da801d00e21c2c00885792bde08b414585c50d0a127c03588f301620b04233809d23ca11e42d6960f0ab205b426680d7103e040c06e8cdd2e321c1c67340dd9e2e1c1c78740d79eca3da42428cf50822216c3838f5681731564b8d811a8163004400e84790d0a16cc7e540ad81220372045ccbf02e232b2035c011003a11e40354071803a01c4929864e81070f1c152407180e200740458011063602b415180830e5e02e2038c011011602b4151801d0bce02c4b9980710a3e2d7405cc5051fa211049eb80ce80e30044151847900e102c6008808b015a007434282a308f2127c04187bb1fa21ac422080b124ce00ec067965109e902c6397831705fa14149e9842081070044151801d08f2179c04140ad8022007434284790bce127c35c92530f51022e00e84790022179c2fc808b2bde0072045c2a301072d74038c659019d01ae15095fc80cb01d4b1990230125008e2929056803b004400e82a12bfa00743db870b08a6115c008801d0542127c34286b300460bdc10f823100ca0e2c1e39267006601ac34297010f2615fc18f40658022007415086b3004608c410f82f708ae0194035c7d50fba50f4933803301be131c2694065859a2042011c01d07c6007400882a10762061c1d4901303ca205200ec01d01921c2c0088685003a0a8c23e809d24aa495c0c28071032a17ec060942903c61714029849f0d6e18cca1e84c913c6068401188930c76205c02e841b0dca0b640358c671f0609bc032406b8e0e2f345cb82d11769008e0088685003a0a8c23e809d24aa495c0c28461093e014c0ca80710bf61adc319943d098a078c2e280b100460174119825b1e0a110416c806b01061c1c63380651f05020e14f8bcc80e3007423e801105460c8a035cb9117060d845c5401d8e16022c008801d0bf20cf4008801d0bf601c4035808b0d0a127c1e381e703d613b42fc90a5018a07740568ca503c607fc1f2808304e604fc05c89931366268c095895c810717ec03a804d0d0a024c04180d7287e047412340d7843a1ab4355846301ad020e04182d881af01d4026803307ea4952056c04d0bf2179c34280a102c6114c35680b9012203f2045c07100d601d4008801d0bf2179c0568307062e022c3518163001a18ec07c92548117004403a88930bce022c0d480a1021618ea045c0c50022089c03a85f9060e08b4b8a889301ae18ec00885fb01ae0c4c18b85c50bce127c34880e90216329487d80e30e6613241ac866303260b0c04582491671022e6528f6501163da4128813303623a02085c0e12e2e1f5406140ad8e1601ac008801d0bf202b4831808f03d258cc40b87dd204503f6050811d02d502b60388011003a17e42f380ad035207540f2816308a61ab43548819102a41943ea87dd023a560a056c06b018a01c403a8011003a03f406b80ad01224184114912f01d241e206bc0a1194a262c4cd82df135d02b6008943f0bf613b424f8075009a17e42e285e70d0a024c08e8233034200a420c80ad0d521e8c350822b06b6329458780d6815b127c34294a502d2132c16080ac81fb01c4008801d0bf217ec2e285e7093e1a1435686ab02c6)) (q (ReplayFast.packedGroup 6 0x2e7c1e9856917550c2e0028099090a06c42b38cbf1cca3a4444489331d3e4cbc75142f18e0a121417892f5005e13343a882fdabe60bde0d5813685e312149c68705263a527466a42e186fe0ddc5d48b850f620c2a16bc27d2d890b0e0ce847b0b5a148c51188e50f624a6406c9336826b23e428f844f00d1001e04180071f1a001c7f08f3705ae047c0038083058604d41708dc700a6165c86688c7115631dc01e85d725b650649f28ea1035608ec098906a85c3047c6e38c77061e3bd209ac11f1e6e371c63b81351a5505360a68e4a8587032479b82d7023e001c04182c30456371c03a804d0b2e0bc47f5827d0862024c0a481e903ce13b411d8bd117d20b845b742f1890a26dc46388c51156478c6958e4b286605360a68ea08587001c79b82d705e23bd417b932f1a563fbc37f82c285ef133c7f542f1800a165c2428d151dc6010c27b42d79f8a001e003820181063c42003c2d7023e3ca479b8485000e03241788dc1000a1c142428c45007a05a402f95df28a2171498c8f4504b60b5479082010566186c338955108ba1fcc5e942f1988a00f417891df1b950bc68518f4085af3ca479b8705286e23244188083118e22ac16b8597000e0b04029811f1b06310c01e92db24b6175c8f181ab026239cc8358e0c85bf127ca7042d78192001a160d4e51e51087620f9381043900d61af82950f322e945d491552395001e0418f37000e3ca401a82d705be12140028f7b18ae165c16040359e52001c0418f3705ae00d416fc00519fd00d63828485052e00147bd85970a1e50dca1d96f72de20a244638e251d9e00d47a8883702920bfcab580a902ee3a1216bcf291e6e001c0d18485008600140f596f081f303e486d400799d2001c16b8f291e6e121414b893300864ec4b78883d106a165c88f8923204a047c16f8dc1034e3f8a16fd32f1e81001e0418ce305ae3ca479b808305be3c4c14b80970e0a12142cb850f286e50ecb7b96f1118e37d400388372b7651b40548ed91d8e05dc27c8e5e85bf3c4c14b8705090a165ca1b943b118e20dc05481771c0e0b660a68e6c85af58240418ce31e6e3ca40418f87090a165cb7880371879010668a8ee31c6a2d7402042d18e0e03146eb429f886a1644266827d0bea00147da8d150b2e143c9b18e350292450c934918905fe0a2c14f8f6c845700147d8410580ea03fc082822a808301a402082111ed90b2e40b91d907a607b2161c4850b2e5bdc761408381063cea132c075225e41e40c98cef1e8650ec70a41038b2e3f82041c1030192020a081cf290206094e0028f1e83eb00140f5c5971f55040e04181eb04a6067484281f502060aa20fac08303d6094c7948f37050a1c140fa82650b5a2dca0facc430b2a0674842828b01821c14242963d0962233446288c9223e409441882e901120f5c09881ed0356286c6c141eb83ea094c0418f291e6e07ac215900d27e6171426682190e0a0804161857502da421414591771e790b0e3828d8516e200947a241eb84a607d40418f291e6e0a14132870504022dcc0f281e903be07ac8428acd16862d7c154811906520edc1af83dd11422154b8582c284cb58f46248265185d094e0fa808308ee422c794825307360b0e6c18c431e72099c706425381063ca479b8201090a4dac46389d710e60ecc3828f051e6a541cb0687ea8403165c79a41f58182020e79b8f29010608020d1c0051a1d020e6748083034607d2116d6f71d7107d6002848503ea3b720d1c005034608b442582c2845b12140d1936b118e5bc401f8705052e20dc054816d13ae013c04083f30596094c0a4915709ca530c2e2810f0a061a74166822d0f2a2e6c5d38acf173e2f5c19884bc8597068c00282c39e4209b614b848526d6231c41b80a92de200fc1298149000a51b40bb8e6f295e3c0a129c0051c11068e00284850b2a165c7d5911104da38c2041c2970e0a121421680c50106094c0d196f72de200fc0dd932f05860b2c8a98d7503ae3bf2165c4852de2001c38296f7012e143cadd8ec4858735040eb8e02837710b403a804f0375068e0278705052e020c129842d0b2a165c79a8473167646e420285f109ba2e5c15891012dd9020e14b870503460b0c2d68082858712149b588c72de200fc14b8837015205b44629025000203142168075009e38340a496450c2a0b0c6c291ef1ce90b0e14b848526d6231c41b80a902da5bc400380970a1e51b40bb95bb1cd639ec17f8113225d068e14b87050b2a165c79a8083809e10b4239840509ba2cec2f48fd12506469c062807503460ab4b8a8a1901064174aa69079200a08aa160c0372de108067948f37040233a215fd3690f2a457a100c4850402310a152c075098612fc9fc80328547113c52640838e6e127c8b187d50c66020c40a4113a0f253dc089428983020a22143c509062e4a2a0ddd1b9089e108489f907903760a8c25f828728690a8e802857c853f06049b04289a09e0c32017c5ad0f7200ba143c72f0c0109ee5a68b7d05aa2e4a139cee7042238e20aac1c1069e0552129c2ab143109462e88b76842305ec108424b9b6e069c7e3424780ea10d4830865b2cee4d9a11fc0971ae236fc11f9250848b0a5c67342418fb2205a11fc491244508f6148829719a508ce24491fe8463128403d87630c8e41ec91f422f800a344c14d8ee08457) (q (ReplayFast.packedGroup 6 0x88e210945704450bd621888f905ea51521b5c6190cb60daa05ec8151032404416680bc86e71274025814903da071c95e82cd021e1d44a8a436f9dd205dc73142c980ea1084213809128e60b2217ac50109fa186430f912b05ea56b21b6d0db1e390dae89587df01850da62d3910303865494047814e86cf169c21683672c660524811812b0725058603a804f085a44fc59d9473244e05845814367a65e1f6c03a85a7085a59148979633264e1404895436587c6297c17f96cc848f091c9944363906a409441e8923223e069c7d44361818a0cf67b28181052e0cf4054434780960d1a037c29700de3c721aec297230e3e847498db702ea01be3ed85a7091e0c3c05481ab106a01bc49642e585761be41498843108e275c88f936906fe0b9219ec33d1e650d6e6f28e431c5e3524720851507d203e21acc33d01510d4e8739602867b20d4812883d221e580c6de90db1f4d078e0ea81e3125a119c121411d819204720b9c0051f5504760038011023a05cc12c8343067d05ce0b981a302e6346212cc149067905ce08e800706a616b43da825902e6129a1abc0051f650d4e7948007023a00141a98355067e3eb21aac0050022052419e8f2286a70014925848506a60cfc0f58faf0e0e12cc46388371f564d247184353800a00440a4833d1e3d0d3e0028eb8869b00147924343adea11d492585ad0f6a583c05881e1129659120b9c17325c6571c8f4433f88ea013c925842d149a476c03a85f709de12fc152845f08410cf623a924b085a29348ed964523ca01d427085e5200e109467d831d863a161208ec11d19d10cee2668136823b031408e42d99c9a37249148ea2823b3ca408e8f11000e0b646e1848904e10b66003848504e316b413841c18292012c0e0411d823a3cda0b3c0051f5a370c7f482d72d8a0aec37f945d1de1047679480070022059c16c811d1f1e1bfc19d411d8096052424280051f0e3de47c7859705ae1bfc08e42d980220c8416c833b890a389cb638f8685b3004416c43218dfe1c1c7ce42d99b3a3e1c7c58f8f05761c1cae483a305b23b420b3cf29000e00440b383210292012c002833b05ae3c7a19dc1490096010c242800506761bfc19e83371b823eac77790fd04b65b1219ed52f24c10cee0a4804b000a37247d98fe31dee5b149288277106a50cc75181c18a8255ac0e081bd1401059e79480070022059c190c3210dfe3cd4242859728763832190ce4d0d263f8a0efc4850b2e50ecb7b8dfa82cf077c0218485067651140b38321071a19a219dc04305961bfc19b859b1b810cde24285972dee18320efc149009615040c1956b059a077a165cdc91fda15b477b41df83ba077c16543338b8a0842198c6ff1a6232741bd8cc4865b0c9c5f18f54864f060470c432386463d540ba8e8886470604b9543218dfe121c13080a5290a20d42cb90251d4e493c6e5416780863a0c0528835106e231c0b38ffd267e37520b3c485136e059a18ccdbf1d323f3ca198fd486130eac1d682a106110c3e95c80a8850f45dc2ba828b2cb1096697a802f0ea20f8c3dc819f0b5a11ccb7688e528ea5bea039c197029202842e980d9050e44f49a680731c7a420420941bb8376115c12c430d889e116c0344259a3b610b402781bb04b2117c2db913e85fb38a49d842f18dfe1c1c7cf932f1f35080688f8923204a069a003c00704010b0e14b92c285830134a628064834358840d042259b3a389c7c7891b0892075c01f95d31f150476b7b8eb681074fa441a938280e3010c3838070800f001c79d40718cd20a4c1969344800f3ca400380831e6e01c408e82250582014c002819d28160a2c3828485023e16b41618533007a4d14266932b0aba4a343d88d7f0bc62d72161c11f0fe2369c6c442c1823e3ca43ce8225800e01c479b8f290e0a04740ce82c108f6518c2428083044a0b0c12982f11886577c25884d91cf50bc62d68705090a12c44629025188600f4a288af500be05a48a4825b02624c642e281ab056655440f642259e6e3ca4382811d090a12c446388ab1e72414c6214141823e360a09ad1671b91047606480708117001498e8ee480e301c47948f37023e1c142428225193101c6b0480711e52001c0418f37011612142d692f5005e1d4408e8141026a0bfc178828b28cd04d638292f5099a050417e908709e204d418642fd800a121465d81b1026d050697a84cd052e4e2208ec751099a1c1417e408b80e23ca479b8007023a16b40a0808b12420bc2045c04d0e0a068c18682d703c2076465f8cf50362022c56b430d8e0a121425888c5204a33b4a6791df194600048f742f1809a1c1424281490332068c16b84b1118e22ac67685cf097254141fb4141890a050208ec0711e523cdc003808312420bc40a481890b5a53fc0ec808d26b20ab408e42f1890a05042d6804d090a0bc40d5830d05ae068a186c1890e0a121409b84cd0aba1e54185c4b91a510bc6026935920f2068c16b81890b5a07b41eb90dd0a46512438284b1119a447c17882e5086e0aec181949722550c0e69e94cf19610bc60c4935903da449436140719e523cdc08f8007010658241788071033e16b43dc83e3102a0b861559013075901c61588705271a16b45d0830b168a43ec0ea81d903ba2be45678b9300e20c0c1708987170901c687d8a19009648b4016907900e2) (ReplayFast.packedGroup 6 0x515413f861f0c3244ac811831f22be1cdc3b88759068902f624e85a70e0a02ec29481c3230e43942c78ca10cee1f142588303118e23344eb88ab124631ac8f190551a8902ee29881a9194a039c59440358a621c140628297006a02ec2188225052e1c141f393b1107a20d441d8837221e413446381071c9a3dbc0be84d501d902ee14b80bb064e02a441b88c71b3a1c149c940bb8e0a24cc0a98f6a812300143828f5d01ee343c0c0806c8117070ca924035a30e06a4652914c805f3ca408e8035005e022c00281490b4e065c1f181ed039a071c8fc80911e41022e0a485a7032e0f8c0f681cd038e022c048822a811705242d3819707c607b40e681c70356297c062808b012301d424e842d2c8a4af42108587264d022e0028d0f000a0a5c05d400382ee02540018550805f3ca401a811d0122022c69585a707c608ac0a4819703da07340e3849d257a3f843dc92f5005e45fc40a84cd059a40043eb946706ca0a2c9c48f9b1dae06b489b8f9e811705242d3819707c607b40e680c5011602f46498c9b263a1ee464688150fae0d9205ec5a707c603140a4819703da06ac38280bd039a071c24e92bd00ea012c24480e90f724bd4017917f102a1334273906f0ee61f5c2c38093062a0d9421389f7026e341c1288cce81d3169c0a481ed039a071c24e92bd06e6341469880e90f42048a05ec0051a22325467f92f509120cea045c1490b4e065c1f181ed039a071c06282970116127495e80bd025e4bd426693891b3904be6cf89331b9502f62d383e30292065c0f681cd052e1c140d584892696248c05e87b925ea45fc40a84cd0f8a1f5c82a836527124c1c76c40bd8b4e05240f681cd038e127495e815881170a5c00280c5011636b46cd90b525e9022e14b81490b4e065c1f181ed039a06ac00284892696248c7d583470f7220543e287d720aa0d940458f808123047401a8f29012234ac29881490b4e065c1f181ed039a297c062822b093a0dcc40b80e90b0e55d416440918a6211fc08e81490b4e00d40cb83e303da07340e3804b1e52031405e81a300ea12741b98819102e03a410d87a70f66161ca8a8421084e0be41d0809128e60c7c4ed86230dad02f679487050a6204740a485a7006a065c1f181ed039a012c0628297017a01d424e83731032205c07487b30b0e5454210842707420244a39827a817b0a5c7948149023a169c01a819707c607b40d5800514be031405dce9102ee0254001800b1b56122493240359e52047401a91f914be05240628005017602f47b68fb51d5234cc6e6964502ea0a4c1b3825b28963fe205ec0bb1e52001408e803523f205240628705017a33dc64d8d11052a127489f964506ce182c12d8d350576082a05ec0bb023a00d405e91f90292591412d80c51b8211241b38fe2817b047401a8f29000a02ec8fc8f2081773ca401a811d01763db48fc85a714be05241158075093a10b489f96450842093428083672256489c8ed8453288e09fc800900722aa02f205dcf29006a04740978cf5052a1e640d180c519320d9c05d8d2c825f3ca408e80350292026c09f964504b603146c9844906ce3dba04dc705030244b4223806c806b04742d381491e52031401a812f19ea012c07285651e023db414b8705000a020449993b1013620dc15888c71eba0b5c9c98d96825f00d4794811d027234ac0028fb102f23e340a4804b05ae0a4c52f93b1106a4094097870720020b447fa8eaf114e06640ba81ab03ba597c12482b3272904be149812e82f30a4c0028fb114be0ac40bc8e8d1f260bc40ba819915f105e624e85a7029203942b280811fc214740cc944701364e242668fd9021e5324a4a839d257a03a480041599f0e05364998fde827304747948705052a00d4097c5a7029203942b28081055a026a06fc1a71f6d026e5d08139159d00d67948005023a297c0a4804b018a14c423f803501363db438280df1cfe3d7416b82070962231c41b89d7025e2bdc14b83e70aa633f2097d1a119e233f437a8cf881bf3db438285310b4e297c0f182ad12422be4b1d8cf4813700d4298847f1e520524025811d018a037c04d851502f2053424e82d7025e40040ac887b1f1a06866958feb0b96371a0acc2950f3205640d08c930176342a0d0d12d0cf23e3a0acc799052a0f9c0a98ca109724c0c69e4153808624cc14e8fec825f14c42d38a5f03c60ab4097815310f652fc57c4153852a05620a6c11d1e5214c423f803501be0014062814d1f622384382879901ee054c28a809b07ce0dd20a6c00511c214c42d38a5f0946078c156812f02b23ec206fc53114be052402580e5018a037c16b81a12df240040a682950f32090465c8d091d1d090625c8e9e8343297c06f849d0a62169c07281e3055a2e24097814d02b314c4382879902b228645d483010d1a1f0a0a9cd9b01763e0201acf05056214c423f8f29000a04742d3814900962f640a9817904a601d424e803506ee10c447c96c528aa24bc28082770cb6446489587df04822cba01ac5310b4e078c9978af9006a52fa0a9c2b114be052402580c50aca39bc24e837908625b14997945504b619440d08cc702a639a46b286ff21f906865ec82b10e0a06845d285d91cc90de675080358e0a00d21bbc2b10c06400401a8ecd174a41447c64375a6063eca06fc0051d2100d629880df0069))))) (q (q (q (ReplayFast.packedGroup 6 0x2b40d581ed0b4e048c87a8cb30316491c66c40ada5360b2a016c079023a065c0a4804b1e5200bc097832b05fe0084013802d021e54543ab87510eb632dc28380d704fa0f7c38e81a30fba204c2d380ac825f01e408e81970292012c794802f0de6054c387812f00ea05e42189519021b5154aa6849d225241e4956810c82a7336c0a9848903ae327a0a9d58727ed04be0028d15192a345c0e98cd080f33ca408e802f00f21c54a228011213e068203cc11d032e05240258f29005e04bc38e815305fe09f4a8a85f300f1054e017871d0de6010c0a4804b02a605e4218951904ee515424e816703820cda0a9c005126208aa097c02f1e5204740cb81490e1e04bc6e289331b8d04be3798043091204bc17f952f021d04be2448043025e0a5c0a9413f800a04fc76f411d805e047438a81ad19d108069308541099a0bda0d6c02f0de63ca408e8011071a4ec441b88c7043e37149868dc88343010c09482ca8317337c15d8c8c824734dc1988d3c823b05240258f29005e001408e818b1f564cbc21882d702f22e5432b8fe128aa120424e812300864ec4b78883d07e206841a441238246326a0d0c5d907e205d46ba418b823a05240258f29005e1bcc0d08075265e10c416b8179125e195c1e494552a9a127483c922d02da06b467a818b1a5506b6021833702cd062e3cc818b034f0ce469341a19e52001401786f31eba08ac0d1818b83021e640c5414d91c23db414b8cf2823b04747f0814d19d504760f1802f1e521bcc040811d035a3db208ec1a10f32069c08e8534834f06040d341e3924221e467741d7a63a32320d6cf6b126633d20d3c7990316047464c418b80865034036415382a65bc20bec49d28a905e602581492d8905d641e8201106905ce41a9025107a248c88f824b1f89058611e828f1dd5044e0f2811282b3143c14b8181051202a418788350ad622d49e14153aa86062c85f414f895649440528ee902fa37e209fc28f260d04e6928836e826f013c123412f9dea15b47f5412399ae074c69a411d89120c2a074c3a1021e1d5ca8a408d85fe01e2017c0c9005d00d60028daa805f04740178011011a00d423a80e923b500d679480051a1e3ca40178011000a02349258035023a041c1ab9421118e20dc704803f26924b0c052828b052651e425383691ebd041e0088005249600d452f91f91f665084463883724a20d3ca228e6f003a468479040e9893a44fc1a19227067e0524b22408d99d204740178f290b16041c24e801101d20232083c49d0b4e0bd2046c0c5011a35f419085a72726231c41b8f8f05761514ae78001051602940b69245065a1edc1f183b1059a2062046c0c5008602346e484870dfe04a49fb828b052617149ff8d92811b59c402185a70912041c37f82bb27a204a49fb9541118e233414585c5035620dc49192ff0d664d042c787b70fde1fa40b687c50bb607b4369808d11e1041e2b88489008654dc9fb828b0526171435987b71edd03a62c58075023a1274794802f0022012c0a480e9086223e4b62892f28aa140427e827706d64052074c14901ca127406280e91b92121c37f93d1118e20dc6be8565008659c49fb93b126821714145829327fe12b2074ca5f0b4e03a437f82bb27a21514aa095cf118e00040d5828b106e02940b6924503da0f8c13083230d82171497f8a910d6503a62448a5f01d20c847478f9d08723b64a228f5b05260baa074d6710ae2010c24493932a6e4fdc463828b0b8a20dc35980a50f6e3a0a049c4cd066501c615d86ff24a2416c41a825b204a024c02e903a806b1bfc3838fbc805f00bc794811d006a01c4695822b093a10b403a84210a0244fc09580c506ce511ca3980bb28ae362c800804f1fde3fac15d9137145e3bd401994c5029e1b0a038cf29006a00bc08e807103461274216807508421404095913f018a169ca23836728e603a40838c9b017611cc2cf8b3b149a1d6c2db905d235a0ab4b8a4107893a03142168075084213f42808705227e51cc2168d2d1a4a02ec15d847302c22cec517846b237205b42f4929281d3031464c870506ce10b4095849d288e01d42108501227e182c0278d2d01760aec0df8a2f123e088c4eb83692c0633d2038c11d1e5200bc01a807106e1039e0028091818a36aa038c253093a44fc305809100e20b0a05dc61f04fe408cb22409186ce385c14b870505765732038c83d12460d9c0df8f3c806b3ca408e8035012234ac7c680c51b8e08ac24485a700ea12747f0851d00e2511c7f5843111f213d428084fd0175024608e8f29006a00bc0488d03018a349428e81a3093a511c64c8489034601d424e8cad299e34a421888f9265e13d42808d2d0c3e09fc0e990232b125b12048cf29023a00d47888297018a24cc9d8883d221e024428e8253093a511c073849d00ea169c0628dc5086223e499784f50a02372430f82be81cf0a5c02180bd8e0a54da05dc61f0c3244ac8af895128c102460a6817308624cbc6e081d71fc500d679d802f1e521c1406280350122340c64c8cad091213549c7409187c604742d38f2901220a5c38280c51c4e367401f95368123094c24e8091086223e4a2a850109fa187c30c95ae812324cc79c4035823a169c298802f09da3ca4382847f018a024424e80351a0602ec05e852903864394a0293550862511c2c787890a02) (ReplayFast.packedGroup 6 0x1cdc01380290f4a1e4c0998979102500b60078001085a01d4016801100fb492c23a833f23b6052412c85e5228601e624e9007227d00b67b2800f000210b40648075005e00b438e812d172a0ac4020964502f2078407b8af28083195c330913f089e476a016cf65001e0004064802f0de601047e2802d1a3101be2168075225e127c280812b288e0b02016c29501ee00b2020c0011e6201d4007842d019258cc9978637028a00bc7b286f319ce0a54016c42d009e02a441e883b221e41340768f2a8003003c01786f300fa492c21a802d00de000402080c91096460459d8b950b8a04440028db31a8e36d464a817b0f7d0106017800f00fa00b40378001021d00960fa8dc2800310d4925804f0de6001400080c908e6212c8c08b3b029a10142e285f10bc213340208025123601e47b14025800a009468b4079923638dc03c8ee48003492c0648005029a08ac7ae80051a1e001404d80df1f6e035c00080a905ca40ea037c00f00fa10d40278f6500de03d46dc80c908e6212c8c08b3b192e10146b884ab0126352207ac0c9001e01f4925806f1b7a00b41b08c9680df3d9403e812300de003c21a804f08e61014266884b1676171406480f51a31048e016800f00fa492c064918102463e9c7d1833d1a19048e03e800f23020324016924b1eca048c6918d1b06a63482091cf6510f2048c7e68fdb03020d62091c8791eca0cf47e790db02ea0b94054410f822203249258c99000a36cc04d8dac81eb12ac13940ab8e1e00ba03ec02f0de6003c016871d015603d406485ad08ea1ed447280fb021e00147ae81a3000a1224149807d10b504460028d9081eb00bc05580f5021f36ac00280aa81eb00147ae86f30192068c149800509123eac0c0885a8157003c017802d0e3a11d47b280f501921ed42d688e501f638e46db8d191e3a0a4c01f9479015620d481290db1e6503ee2728fd881eb36dc037c02d08a23efc7b28293030202a441a902506da3cca016c06f005a03d207bc0c902fd03d6037845081732124aaa406f805e1bcc00880f7001e21e4037800501ea043c7ae80050de602e442d40f5800a3c0c0028fb1000a026c790406f805e003c07a810f00223f147b2801110f203ec6c080a9106a408481285ad08e6028c037820d1f423f04050852303124bf48ac860714162b52087c5ad009e05240ed91f922ae13948338199298641b49cc8fd9021e148440285fd009643ec18240f59e563d9407a8db71f420d740ac8fc081eb00447e240ed8302541cad880ec811f026ca368837118e50dc7a44079807e0842026c00500f1003e0078f108097023c0f6400f801e019a016c0c90345003e062800f009a00b40178f2901ea0b1c088812f006a0b5c218946b028e07a40f081e70246194c8118135086209f402682d703d2051c0f081230c9605e406494ff046a0ab423c86a721f21574025855e825f044407a8f29001e00b401786f30e3a02b409782931af504be021967102524b1c2428fe8822303d41638f29001e013401680c9005e044413e825305ae10c4a358179028e07a40f081e70246194c3259023025e04d63dc830d25ea204c47c87df20f904bea7f96950469048e03a94552a9a4ab47e4411181ea3ca4007802d005e1c743da80ad02220a2c14983ed1e125ad498640ad88f21ed405640f582463ca400280f5265e35fa07ac011024603d43904123805a3ca40918489008600bc379952f25e9048e0029557019200440f18111891219a479c40f592663712056c2a10bba01a2046c2451e6101260a4808c801f012400780c919c5003e06280491afa0124017858b01ea0444379800f0e2a3c6c75b91371e2d003e017858b009200b406480f502221c747c69619055602b4007411180224cbc7c68eb705363c5a07acf0f009303140248067819233a2024c02f00ce1c54024404b88b641f447c404980ce012c79480430b1600b4064802f0de62f6415580a7015a01246b48ec502ea3b0a056c5ad0862067c18692f507c61ee447c9455097e2e3c1d886530c321d7c846881280cf012c794802d005e1bcc38e85ad0f6a11e447285c11ad23b1472e82bb2ce255040d88ec080973ca42c5802d019200bc3798011265e012c6b48ef304663b0a025c04317b2029c41c9069107a443c2d691c91e9a3624aa194ab05fa112c0c4819903aa229c4a2400f886203240258ca7014e20f4491800f093a515430581bf1f1d003e41a9025107a248c88784891f1e003ca9a9055253615bc088404b886205e4025865702f9012602180a7107a443c2d68049026a371a024c043014e20e48b888352042409441e911f221e0204abe8049203a0aec87e929b20763db40b18f5904b60974005806707b205e418880ad104e0bbc0bd933501e9012602185311fde3dbc2ec94ab05fa19ec33e816d0312066475182d9015a01244758598809710c403a804b029206644978179245a195c83c954c823b08f40b08d20805b0324062802c821b1224a1b850f001e2312016c02d1e21037e7da941301af20d4812883d1246447c06f8fb4805b3cd40168ce8815b392c726829702ea029a016c02d23e63832016c02d1e6901e609f8dac805b04740cb814900963ca40178079034601d401681790862195c086402d9e5201e4017811d005a51140088ca11932065c37983e30962233c65081490402)) (q (ReplayFast.packedGroup 6 0x4fcc23b809d0f360864346821280071c3c0034001805e003c0008003005a0094239843516761784027840509ba00ec062884b20ce067c92580c90de600d408d8005008e068cb7b80411dc5011e2ca96ec80835bdc2e396f08077067c3d690f8806b3c740648ce7018a3604925884b0192047421a90670956029c41a902522b206ac21a804f08e6101426e8b3b0bc217c45ae873706a239c40d88f2c80532d740344025804a000c01680c903461144012c003005a094c0128003005a3e82012c025018a000c016800f24960004064802f005209f42fa80411e560234387836906b605cc8c84029801e000c9258097004a031400080c9005e047401d80290076053c41a902521b600d4799403b804a00040cb8149001e000c21a804f07c6169c0f681c7039a09fc9b986c3269900a66de8db91a921c3c1b491911b7e35742468834804b000c01680c91e52068c017800f000603140168f2902360004014827d0bea01043798005007600946d6943b1a8d00ee0178003001e492c01680290bea000413e80411e521c3c002803b1c6600fc06f403b9e520014001802d1e463ca4014800f000600b492580c900760a7a020c197009100a6023800f0006492c0648041005a00d401780c50de600140144047801e000c925802d019200bc379804f086a031401a88d1008200140238149009607d47d6404780ca011c0264065800a0094b7b8d6e808f001411580471f7601c47704047800a07ac08681708083000c0168035001e031492580c9008234846868d1b1a3a325c69183e90a1e03e2020c0c5001e000c9258035005a011c0208db7029e20d4b038835204a20f4491911f04963f6a023cfa71db636a41b192508083003c001924b000200d4016843507d201046dd8dbd1b72143c11f4041819204740398041106a04e40544041a04a436c18c40358156000a014cd131a22325468a810d1a2d000e033802f0002000c38e800f1e521bcc0028029015a020c7d98065012100a601780030e3a003c0148f29000a00bc00780010de6011c02080c506d200d4244806a80cb3ebc89b8edc8083011c7948005005e000c38e800f00021bcc4688065008201ae25888c7106e382413a8e6e80cb031402580051f6636ac0fa8ee1226e3ee2025c00500ca5bdc76f40479e52003c01780030e3a0324083800f005e000c38e8001288a3ca400286f311a20d540f5822c8007003c0008003008e0f8c239819f0f724bd4034807908ca148406284dd0b5a11cc472804a808f3ca40018011005e003c00080c90de6162c03a842d093e44bc89f86d900de41e40c9804700d63f9c242810304c901ae79a8f37052e12142cb94372876231c41b91a11bbd011e2168075225e41e40c9804f01ea01f201dc1f504d9000e0078001019200bc00880470076000a023c3e3008d000e0628f29000a0044000802f07c60324379808f0aca169c8c387db1f623eac00180e700d612240364003800a22f40728149032e07b40d5800324a220d481082ab1cde05dc04a815b15922bfc57880d50efa0422001c0051ade39842448002811f046c79b81f5000a08b2032c0052dee50ec6fb403b893e44fc31086d9085a01d489783e3009e06ecafd85a709fa114cb439141072600ec079834100c9020e23996f500d101be058806e80fb44f4032404788e6067c3dc85ad11ca03ec023407988e6167a025c5fd2b36151c02580f321f64dea023c2e10556204c9cf83b08083061c1f187b70bf60a845cc948707620554a24951e80030314000402d801e492c997804080530cfc23a91db0bca0524b22807904b10006007800100ea10b4014807d000200a4041802d001e032401786f30022127c89f86d9008e364c06b806f011e3262023c0930162011c6c940938192364c192808f811e3702014c00f085a01d401784732dea2cec0148093149a010426e91e52c1e17940f09143200e44fcaa692ad093a0c72041c00f000210b403a808300fb01f4020c00f085a013c017871d008259140a3809b0c9602ec8ed8409089e114c47c944720f9026e2168075227e553495682a2810700b40078001005e1bcc008849f227e1b6436d8f050192020c06b81e300de0ab404d8d2b1a4a1e6407680f5194a069a07ac279265e10b403a912f20f258cc02780a1044208a48ed840908a60a9430485050636560a076c42d00ea44bc027964500ca07a40f381e103b241f480283d515d61cbc441409b891210b4027809b1fce3884081934e8137026c79a40d7893e44fc3108075085a44bcb19932f0192013c0dd82b12bf6169c8c3812b0a025a1c0d49447225601945008137161e24540794083819210b403a9633265e18dc02380b119d2023c0418f42816301d42168149228644bcb1985a72cbe140449696872256119c8ed8a4d020a07b2041cf3f010639d2023c42d00ea05248a181372c664cbc31b849f227e188406481bb056257ec92482830b4e5a1c079833503aa2454587402d80023d94023802c8137060414980a9107a20ec887904d01d9011e007842d00ea00bc23996f525062cec52684e309ba00a4049871d0b5a47943da960f0d4a179414080b103c2011c8a1908d026e204a049c473149a13742168b3b00ea010432596452a9a051c67d4029801e11cc52684dd09c65bd403a804f005e4cbc24f913f0b5a1b5431086d9253a) (q (ReplayFast.packedGroup 6 0x6c7798ffd24a243b40534047808200d4023804480cf4a1c3198ae0808f58f402386ff1e6e077c67440478a624f4446688c9104620c4a2984a900220164a4586ff00f6128403383ff09c213a401d8047077500ee23a809f094248c4235801100f600ec027852f0e621dcc21386330f160e4499e94392e5e204a033c05900f61284b4991150b8a013c213860b0c8a3ce2027c04f00c9010601a80452b1a10ac9eb84bf0952004425081fa806b0304250809f008a11d427d84a9002201ecb2382b3006a016c03b85fb14aa422c03380692c564cec21384fd16fe0b6c068828b13c60b140e883c500de01047f18073890e437c67540418082026c696406f8de6030a034c05b00f6027c017806925e5010667493d1118e20dc02d803702524574afc9349051605b416d921103965b2403c4035808a010425496470566004401a80499a5a576c77b4035808a12a4b23804100e6004437987071fda10acb2a95e527ae095401a966905890106039964705661bfc0208ceb2bb63afa020c6ff27a2233488f88c7106e12a4b2382b30942027c23a84fb0022022cb5d8041011a0a2c047806f113652f40e781510091023e21596552bca0e9c898406f856658f417383d700dd0236466911f118e20dc43a82e304c6332a020c16d0081022e466911f118e20dca368ccb04c60a34171405380123e3a028d4651af901160048f10806300e4aa7401b8dfe1c1c69e40099886023400d8009011600c4047825300a2122425888c5204a1d9c46389d704c6289ca0c84cd1e7a3cec75e8053008a3cdc9df8e72808b01149784031811a006c04580510061025e0109079012d023e046808f19d1025e89782df0881023e02f8489007a02ec1ca408b811a289ca0c84cd003612a4047808d01161c14018c05f26321d9c13582b5144e00c424484b1118a40948a481191e6a0f3450f408b803600147d8808d144e5064266801b0952022c047d5132c11022e01e808d0c3a006c7f5801b001202347f78a27283208ec254811f019e023c045408d803612a40a0408b8c3602742d387db0e1e468c89a81dd0485014625486f3000d0026621808d003600f424386ff268a13349e888c713ae12a408f95df04064c74004808b0a1a148c028408b88f606742b0879529be0a2c05980531ae501461f387392969002604b95df1b8200f424386ff268a13349e888c91062231c45588c52bbe13546a58185013a014404580d914be0174ad980332a16002428681f72105025e01e84870dfe4d14aef80971b820f9c2a984d51a7d025e98e803d090e1bfc9a284cd27a2232441888c713ae577c1f38d850aa6580c6ab94b31ab5023600d808d012e2fc429886ff090e010c05580ad052e19e4a0996f1223620f441a8923204a4154474929a815b006c62540ab80361aea04bd5df0952047c64c95df007a12a408f8487016e362a046c01b011a2fc400d808d0086121c00d813a811b00f4aef93d1118e20dc37f8487268a0234254811f1932504c11d408da7a2231c4eb809707ce12a408f803d2bbe20dc05586ff090e4d1426694892bbe12a408f808c812f577c254811f0dfe121c04b8c9b193e580c64840ab8156504c8ae955b1b9902ae64d8c9f0aa6322a04bc8792939006e62180ab2bbe360c00d950e812332b426a8d248037006c04b84a9002202b44688090815b59c400dc0970036001425480111f65006e002803d090e1bfc9e8812902d24d14463828f0b8a133441b915d02da02b475c8f210036102a056c0a30039025e0558097007a4f4409488c705160a4c069869e812f025c05880ac817700f424480bb27261d9c46282cf2abd02ee16982dd2dfa4482056c4a9002202ec14780ad071a02ee7f191f302163722058c03d090e1bfc9e895df025205a49a288c705260a3c2e2883722ba05b478284cd1b0a47cc6b9801b1a9502b62548011012a511477b4097812e02ae2548164812f12a401e83f3090e1bfc9e8812902d24d1446388cd11920a3c41b88231062457404b862f04de456c489890d00c203bc30593250c8d025e04b8f350e920f9c15c40a7a19a3f8a04dd3fb1fd902567f191f31c99024e291818f0c590246049816d0121024e01e85ad0f6a09c42ae86f32a5d024613893eb2681023e0ca80510c360fcc3ed83e30e1e468c89a917f03b203a4059400987ce154c9c886791aee355c37780090115023639d8dc6811701447e14077894201ec7e8805b013e497c52a851125c618e499695232d460c5c18d812500ed020e901906680e7128404f851d00e64cb203ec0552bae027424e851d265a10ac8a9900d27e61784347819d0b421e0c3954079805e377a03ac07b013e13740718505006610049eb4073a5c64ea2038c837118e2ad2037c7b7075901b623a806ba336157a032c4a100f6445c8eb81c503b20192025d295094201ec04f82c5062a0954025406981a2548a033d6d322d5019602c907917c21412027c4a100f6027c94a804f243a1cc499d9585084d013e02c86890d0e1b84979842714aa41e4026d2a30065012e21390790cb901262d3808a808f0abc08b824f297900ee0a580592bae0c5418b84750076016483c850500661cd427081fd05f64f82020d15d19d100ee21386290b7a07ca01ac42b2b1a17b45bf8674805f1384936402d80223cea012c25b2a79003e215900d0bc2) (ReplayFast.packedGroup 6 0x19dca494087893616ac028c47301424bf403d868b00a101be044801582ae005430d842f093607a40f2821c804b0094459803d00be021c1cc882f02da20dc0378874804b20fc2e4802480df0a2c5f38878804b00f441f883310ea4e1492d828b004a21e2034c5ab08de01bc0c68068811711bc31840898e2258a422a807c80db1c4c0364083806e44ec13788ad270901b624d87db0b4601b203fc7110936186c217841f0dce4e048f0407d8936186c03f815680e34854145807080f70284291846a809b0044026847122ae13942f28b5d259501e623881a480ef004434287b50b5247740db855c80e7130403940758a46028423585b5041101cea00816b09dd01c62e2805c808f11bc023406f88de126c049404188de2194b1c804080db04548df8465117602e42c740698a46028426f961080cf016452c4007885211b4a038007080d0196295852d287a4bfa031c5fd0885009609880248027004c008406180a60bb2024c04910b9012e025925480bb40fc008405bac86004202ac04b0ca9014e386801080a3138cb6f404f88ea0642026c5f709d25a4a025c4710021012624d8010808f16a44a34045886617b4b6740418b3a4eaa01dcce90073032c002403391ca4bf43dd84f1098602ba000c0011c7100be0008e7080530004796401b80023cba007c0011e65002e0008fa08013032c6744007ac560852002cf29000312a40008c43003600243828005001e00cc003800b19fe3dfc14b826f21be51349fd9209090a366c159805d2a223df2005c01b0e0a00e414b8037227620e441b8831118e002c1378c69289a4fec8ad930d01120ca41da806100c60af2005c009003600e40058007001e368c01b82970179002e00d8009007244ec41c8831106a408441e910f006e0a5c0038705094200a41378c6921be4fec8ad80890652111422384850f9e0acc1da800b00c2018c34c91172c8e0eec2e681ab1d161e5c0af888d26ca0dfc4a6879e800f00140038041007600bca268d7e805f001c0174041800e00cc007800900361c14254843f005e09bc01d82972276437c11393fb241220f42238481090a108c159805d221e1a6405f85c50396101c02d822e8077001c01981a2800f12a401980cf094201ec04f8029001209bc007801b0e0a1a442548039052e00dc82c913b18d2437c14d8227056620f41eb8447090a1f3c2ca8423222e591c88788230d321e540e285c5000e1c747788be5046203cc40984270b06181a01cc03319d100d623985050b060812019c0091e2200cc014826f00361c143d584892bfe187425882b50072233446288c9223e4094418935b0112046400d87051e0a04f414a82e8806700a413780c100361c141af819b210a0a2c6c184892bfe12c415a88cd118a232488f902510620ba49ad808901fa5202017c00f069900a679c800f806a33a4022825308ee006c348842b256240342f085f1001e067484280290551003e21593f3001e0864007802f08564ac4019900d0b8a006c3828f3d007637042858eee80774fcc266900d0b8a006c3828597050d00ce00d87051e963b04148826328ca361a017c045001e06e4129400f801e00d4674400f808a003c23d809d04a6127402a842b080a153c20385e12dbe094c03e800f84a6003c9588044801f094c017800f008900be017803b0012006c382805300660a44131805080770154129842b08ee101c2f885e10b8a1014017849d08ee027400d869100760654842828b1e7a006c81689112c26360a01dc60909de1a3c260846a805f00bc022403380123b42017c25300f6027424e801b0d22015423b8217001e10ac202908b080e00bc21084f50bc23e9430f864d0c96149c31981fd08d600cc3c78789020203fc84282a9075653ec88b957f101d00d605182530952033c0228d0100363cf4038913a8037094c00d8c42806309bc018401b9e7612a4008801b008a00ecb1b80470f0200d40208d8326fe0aec1338e16808300d4020937f1b89011e254801100363cf46c196d51d7901066c482bb1e9d00ee254801b019d00d637f857080373cec0608035008a11d4254801100f6128404f801b00ee2954845804109c213a401d923120e607e423584272402013a020c4a90022016c23a908b14aa17ec03b807b094258ac02081ff084d010683990070c5208e411b83150ebe0a84183401b806a011402080470952004403d84a1013e012400d806525c61374026932d2bca109c2c184010a0a02fc18d804a80373fcc5d18d350036437a024c4a900f6128404f804900ca4b8c26e932d0a92152c2a6806d054e0f8c0268427200a160c0f6404d813e1284971932d0a46138c5ae8083206201343118075222e0c5c0e4406588ea01ec2508065084e019c88b91d72872160c2ad406788ea12a400892950a0a147c2d692ca80cb128404f8083095201ec02691d725f1013600886e12676417c12a872d24360b14a5e82a706260f143e0819f0611012637f8ba300e5011e0208035008a011c29882852c7a12a4008801b009a0f2c03282b30091019603d84a123ae0eeca1c814315c50136298801100f6128402684e1007641cc21396e700c900ee27484e100220164a4583ff00f6045c01d404d80b201ec250809f2d261794033842720f201340324067ad26016423a809f2062417c01991d72872036c033401b8e0e)))) (q (q (ReplayFast.packedGroup 6 0x4d647b791d520f2009200ec0210b5611bc00080ad01ca005400e88e525fa1d5c89d8835204a00a40d5935901c213c423793590032101c2e2801512363cf2014d149143612547f4401d802a0084056805f007e5b9400e402180260004056805f007e039401080291d420054b728ea2805312642d5805b262a00a475186fd1d3d008624c85ab0a3a11bc05088e503124bf49aa9601008251243ab84dd21aa0064010865f0b76101a009c03f02de004c0524029a8e20e32009c0ad106a40948d280130037005479e4013815a000441a9025234a16ac79d805b1e790006000801b08663ce2000c001002602b404180310052000c7cf4029815a00fc1379385105e20dc9a4882d0062020c00984291fc23ec47f7953b010e02bc7f3401d9fd2407c751401b9e22000600980ad005211bc2d58001003602b2000c3f30002007401d842f1fde00bc7d9403b87e600047f64029a3e60fcc0008fe3003b125415d803c80271a44056805f01ca00a400980031f1e02549058ef7013e3dbc0bd93bd0732252492c883504de097c26b88b51fda21f421785631f65004e0148429086602b402f803b002600741378f3d0087014c24d8685005500769058edc802700ec01f80a300263ecc030826f1eba00749c2817b05e5004e79e805309361a14030801329260a2c41a93db02f63c1201dcfaf1fda014c24d8685292600ac41a963d00c2004c7b5828b02f64f6a014c0ad007610cc014403d807e448487f8843106e22acab99340807702b478891f3092a0aecb6a8f350ef63af404f838c805300c479c402582f62b4a011c2991d79005e77882571cc9005601d8015000a3af49288839106203341c140158076000c055800518862ab40418f3880131a1402740039e2200060128003005a000403480490012010c00a80231e71005600180b3005900260018009005900060128003005a000406680170052005401e804b0086015c0118c73184615ec638405798ea3f9474f83b91fbd012e00b803d0086015c025802384de4e1441788371156008a025c05700020094001802d002e060c01e8471019a012c91d8c3480af00040128003005a005c00a8f38807b00040128003005a005c00a80cd01962fc46938d2900ae00f465f40578002000c01680cb004a005c00a8d29019a2fc4238818300ca012e050804b0a5614b406c80530d0a015c2f3943d24021ac43ac9660802b005438b4029804a005c001802d000203340658199005202c403b8bf11a4e32fc694803d84de00f41cb4017804a000c0168001019a032c05a8d2b18ee01bc7f59207002e3bd2024c4710c360122034c0031e75012651f8048800702d40008025000a01a4066800280d3022403740038006310a032c1af19a9015624d9492804b3c4478f8055004a00ea02acf1f015600ec00080e5091e0a5cac58835188640948fa9093165500960128f3a8053126c034402580a6004424d86850171008e03893b0802f09bc012400ba90621d2000cf110002004424d80530d0a02dc02f800b00aa005c01180a30b4a00a4a498e310e2e392413791cd073213340b688652155008e00b8001001602dc34280530022126c2388cad013a11ac0368e3100fe39240d780231bf500a641a88a900e221d2011c02301b9005e000800b00aa02dc02f83e70022126c0298685013200a40519479268220d441c9493106216948f9839924b2252412d85c501d607bc00b8fab04de1c5c7ef401780ba0044342808b28e2005c00690ae8053000400480108017383405b8001001600a4040901f23e6017c34280530022126c2388e9b014211ac03e920b1f563bbc03f80651fbe0a2c13791cd2b3203bc1cc4029816e002c01e805f00020044238849b00a61a1403d9479268220f441a883911324094a4988310b56024c1cc9259129202142e280f100ba1ac41458795012200a41378fe4812351e480f92191cfe0b541c4407d8022126c02986852926025c41a88a9065e4d02005c0b70002004424d80530d0a02ec04d80110936014c34280b51a4e3494048850f0016343cb88807d1a5102ee238807b0126032c67a8d2707d632fa04bc0110936014c342809681734dbca49828b1152122c02e40b780020044059c0cd188502068f98fdc80030004788401b84de5c441cc84cd25fa51e2000cf3b1c1a02b40008003a1463ce2000c03b23e6000c01d8001015a020400d40898b4a0222040c711085e2de479a401b805e3c7a001c0ad0076028c04096088003383400191f3003600047ee40038036000c0658d26812f524c0f8401b80361a540008f3480370024001400b811a0f6a001c0ad2146000c00d40019c1a0004056800b007500a623796291f59002e2d5802f21463ce423796291e3d000600080ad0076002c014402f807a504c41c8831106a22d4812829700be02641c7915927860adc15a81210165002e01e9413107220c441a9025052e017c0408099203e057490c81ab036a06cc15a80b30016025c9ac802e81670f9c14b91f723ea48dc9c480eb04d646d2058c42f2a5502bea3c839f1d4102b662180ab819a0012053c7190b5e4c4a04fc7c10542067c2ee95488137032c00840938b5611c4a8d87c1033e5524358851f2919023e23690ac800f169423684a30142297c0e1852926aa1a341c99583010e00640038126811b123c1f48099110a) (ReplayFast.packedGroup 5 0x5d4001c0ab1886001c00780ab0012169479e8003001a002c02d842900223f7c7d5826f0085004601b800f015600242d28f3d0006003424c80010a3a47e472485551c61002e79e8003002a02ac00480011fc247e400540079e7a005479d80371e7a003c05580090006001c2d2800d00a61a1402d8429002209bc7d78e9f00aa5812008cf3d001e0e640218536801b1694047400b9c9a005472540099886002c00490271e75002e006800b014602d40088f1100ce033a008c0091e7200dca69400d8002383401b8009092a469415d88430ef620dc455828b051e4d040b6838d17ce3af2005c0011c1900266218f3d006e000400180130936006402980090016391c74e80111fba57b428a8835014e004c24d8003085202347d6400b8012006400180370002124c0058de70362592c722820f2d123922005c00900321a14009849b000600dc033800b243a009c00f800d276a015c00b8e73277e592c4228fab1062463a00bc059093610a402d81130841002e00c80030026019c004868500a6126c01b805f003614c412b80570e62002cb2d8e910f1600ac5e7826914aa005a005c49b0015006e00c80030026019c004849b006e004402b8e9b277e2114418918f1f56002e21480a68013000c009801900a61a1424d846d00f60284235852b003614b401b801d0012595c02e8429051621d400588391f5e20c48bc401d80321a14009800308da126c050846b00f6014c02f800100e629549058dfa8037019c02294012b95004600885ab0099006600a8f3a801f003c009c015005900060028001015a017c01f96e5003600060098f35015a4d2441a90250002007448480ad269220d48128018803b11c4236800327d900668d28f3c80270004056846f0b56004c010801d004a00640d58029108620dc011802f1d41008e05680210002004c00e8025003206ac0148843106e16ac01895810066483c782817b00464f6a019c5ab0062560423780e5006500c623785ab25fa133405680210002004c00e8025003206ac0148843115600fc01883f91f1900c6010801d0002004c0128fef003206f40c4846f0b56239405080ad035600a442288b9108620dc01a83a50062125c7d8958f1fd656a477a93bb008e3db2018c63300c65b5477a40258b56126c001805b00a23a8200cc01d0042004c2d5846f000202b402f802500323a84b71802fa8f24f6c145802f268239fc743819f0f8201aa017d3bd27763a1c9078e64803316ac23780e511ca062497e94ad26b21d5c8ea87870032038483c84f1080e00bc9438fe6805f1e1c569817b005e560479d402fa50e3db2012cea31fde3fa4ac08189295a)) (q (ReplayFast.packedGroup 2 0xa003c003092a02ac00082bb1e760a5c3bd8c111e76000c48d85c50016455c001849505760a5c3bd80ab18b2001cac5400b81560024000800b001a304463b800714be0a5c1a580a8801b002c05580030012000401b800d1c96297c8d293a71d41003601b805f2dca000a005c003015631c48138fe0800f) (q (ReplayFast.packedGroup 1 0x2ac00480011e6a38348d28843106e57b452f8e72800f02ac62180ab001212640038471000200dc0058843106e383403c80751e0a57ac739400ba34a) (ReplayFast.packedGroup 0 0x406380048003360c01c8ce9000a02b401b80070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33933 : (runProg 6 (evenMask 217) (s33933,get4 s33933 0) p33933).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h24 h36 h38 h44 h72 h80 h85 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have good : Claims4 f s33933 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3303 128),Z7849,(R u1 Z3 1)⟩,⟨Z887,Z4314,Z887,Z887⟩,⟨Z1753,(R (R Z6741 u44 44) u108 108),Z1753,Z1753⟩,⟨Z2589,Z7212,Z2589,Z2589⟩⟩,⟨⟨Z141,Z3569,Z141,Z141⟩,⟨(R Z1036 u88 88),(R Z4576 u36 36),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1958,Z6872,Z1958,Z1958⟩,⟨(R u37 Z2714 37),Z7347,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z495,Z3787,Z495,Z495⟩,⟨Z1353,Z5104,Z1353,Z1353⟩,⟨Z2214,Z6993,Z2214,Z2214⟩,⟨Z2871,(R (R Z7578 u21 21) u85 85),Z2871,Z2871⟩⟩,⟨⟨Z691,Z4120,Z691,Z691⟩,⟨Z1517,Z5432,Z1517,Z1517⟩,⟨Z2420,(R (R Z7099 u21 21) u85 85),Z2420,Z2420⟩,⟨(R u121 Z3132 121),Z7739,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3322,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z920,Z4364,Z920,Z920⟩,⟨Z1813,Z6769,Z1813,Z1813⟩,⟨Z2632,Z7245,Z2632,Z2632⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3616,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1139,Z4652,Z1139,Z1139⟩,⟨(R u101 Z1997 101),Z6899,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2784,(R (R Z7380 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R u27 Z531 27),Z3823,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1395 27),(R Z5153 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2310 101),Z7013,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2917 57),(R (R Z7599 u21 21) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z714,(R Z4152 u36 36),Z714,Z714⟩,⟨Z1544,Z5490,Z1544,Z1544⟩,⟨(R u80 Z2465 80),Z7132,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨(R Z3184 u64 64),(R (R Z7769 u44 44) u108 108),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3382,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z945 27),Z4444,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1870 u108 108),(R (R Z6810 u21 21) u85 85),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2662,Z7269,Z2662,Z2662⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3668,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1194,Z4718,Z1194,Z1194⟩,⟨(R u121 Z2096 121),Z6926,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2810,(R (R Z7496 u21 21) u85 85),Z2810,Z2810⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3863,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1429 91),Z5197,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2350 u38 38),Z7039,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z2950 57),(R (R Z7619 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u80 Z753 80),Z4192,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u27 Z1572 27),Z5606,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2532 121),(R (R Z7152 u44 44) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3204,(R (R Z7798 u44 44) u108 108),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3462,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1000 24),(R Z4516 u36 36),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u101 Z1898 101),Z6845,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2686,Z7311,Z2686,Z2686⟩⟩,⟨⟨(R u65 Z450 65),Z3743,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u24 Z1219 24),Z5079,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2152,(R (R Z6960 u21 21) u85 85),Z2152,Z2152⟩,⟨Z2845,Z7534,Z2845,Z2845⟩⟩,⟨⟨Z647,Z4058,Z647,Z647⟩,⟨Z1501,Z5371,Z1501,Z1501⟩,⟨Z2380,Z7062,Z2380,Z2380⟩,⟨Z2998,Z7701,Z2998,Z2998⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4264,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5776 u36 36),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨Z2570,Z7177,Z2570,Z2570⟩,⟨Z3251,(R (R Z7820 u44 44) u108 108),Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u128 Z3307 128),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z901,Z4324,Z901,Z901⟩,⟨Z1762,Z6748,Z1762,Z1762⟩,⟨Z2593,(R (R Z7218 u21 21) u85 85),Z2593,Z2593⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3577,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1041 u88 88),Z4596,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u37 Z1962 37),Z6881,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u101 Z2734 101),Z7356,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z504,Z3794,Z504,Z504⟩,⟨(R Z1357 u89 89),(R Z5117 u36 36),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R (R Z2221 u108 108) u123 123),Z6998,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨Z2886,(R (R Z7584 u21 21) u85 85),Z2886,Z2886⟩⟩,⟨⟨(R u80 Z701 80),Z4128,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1526,Z5443,Z1526,Z1526⟩,⟨Z2429,(R (R Z7103 u21 21) u85 85),Z2429,Z2429⟩,⟨(R u121 Z3142 121),(R (R Z7749 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3339,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z925,(R Z4384 u36 36),Z925,Z925⟩,⟨Z1845,Z6775,Z1845,Z1845⟩,⟨(R Z2642 u123 123),Z7251,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3632,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4672,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2011,Z6908,Z2011,Z2011⟩,⟨Z2796,Z7385,Z2796,Z2796⟩⟩,⟨⟨(R u91 Z555 91),Z3833,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1400 27),Z5161,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2317 101),(R (R Z7018 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z722,Z4162,Z722,Z722⟩,⟨Z1548,Z5504,Z1548,Z1548⟩,⟨(R u128 Z2475 128),Z7137,(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3192,Z7774,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3390,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z967 91),Z4460,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1881 37),(R (R Z6814 u21 21) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2673 u36 36),(R (R Z7274 u44 44) u108 108),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3691,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4906,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u121 Z2109 121),Z6930,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2819,(R (R Z7515 u44 44) u108 108),Z2819,Z2819⟩⟩,⟨⟨(R u80 Z602 80),Z3874,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1450,Z5231,Z1450,Z1450⟩,⟨Z2356,Z7045,Z2356,Z2356⟩,⟨(R u57 Z2954 57),(R (R Z7624 u21 21) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4216 u36 36),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1590 91),Z5661,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2547,(R (R Z7156 u44 44) u108 108),Z2547,Z2547⟩,⟨(R (R Z3232 u59 59) u64 64),Z7803,(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3486,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1005,Z4532,Z1005,Z1005⟩,⟨(R u101 Z1903 101),Z6857,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2690,Z7317,Z2690,Z2690⟩⟩,⟨⟨Z462,Z3758,Z462,Z462⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5085,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2163,(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),Z2163,Z2163⟩,⟨Z2854,Z7540,Z2854,Z2854⟩⟩,⟨⟨Z669,Z4066,Z669,Z669⟩,⟨Z1505,(R Z5378 u36 36),Z1505,Z1505⟩,⟨Z2388,(R (R Z7082 u21 21) u85 85),Z2388,Z2388⟩,⟨(R (R (R Z3075 u44 44) u59 59) u64 64),(R (R Z7713 u44 44) u108 108),(R (R (R Z3075 u44 44) u59 59) u64 64),(R (R (R Z3075 u44 44) u59 59) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4272,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5798,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2577,Z7182,Z2577,Z2577⟩,⟨(R u128 Z3291 128),(R (R Z7825 u44 44) u108 108),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3312 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z908,(R Z4332 u36 36),Z908,Z908⟩,⟨(R Z1787 u36 36),(R (R Z6757 u44 44) u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2604,(R (R Z7222 u21 21) u85 85),Z2604,Z2604⟩⟩,⟨⟨(R u72 Z186 72),Z3591,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u24 Z1108 24),Z4614,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u37 Z1972 37),Z6890,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2753,(R (R Z7363 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z509,Z3810,Z509,Z509⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5134,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u37 Z2281 37),Z7003,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2891,(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),Z2891,Z2891⟩⟩,⟨⟨Z706,Z4136,Z706,Z706⟩,⟨Z1533,(R Z5454 u36 36),Z1533,Z1533⟩,⟨Z2433,Z7119,Z2433,Z2433⟩,⟨(R u121 Z3150 121),Z7755,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3353,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z929,Z4408,Z929,Z929⟩,⟨Z1854,Z6795,Z1854,Z1854⟩,⟨Z2648,(R (R Z7258 u44 44) u108 108),Z2648,Z2648⟩⟩,⟨⟨Z290,Z3639,Z290,Z290⟩,⟨(R Z1147 u88 88),Z4684,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6915,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2800,Z7393,Z2800,Z2800⟩⟩,⟨⟨Z565,Z3840,Z565,Z565⟩,⟨(R u27 Z1404 27),Z5177,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2329,Z7023,Z2329,Z2329⟩,⟨(R u121 Z2939 121),(R (R Z7609 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z739,Z4176,Z739,Z739⟩,⟨Z1552,Z5530,Z1552,Z1552⟩,⟨(R u57 Z2490 57),Z7141,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u128 Z3196 128),(R (R Z7779 u44 44) u108 108),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3432,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z977 91),(R Z4476 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1890 101),(R (R Z6832 u44 44) u108 108),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2677,Z7280,Z2677,Z2677⟩⟩,⟨⟨Z406,Z3708,Z406,Z406⟩,⟨(R u24 Z1203 24),(R Z5063 u36 36),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2126,Z6950,Z2126,Z2126⟩,⟨Z2830,(R (R Z7524 u44 44) u108 108),Z2830,Z2830⟩⟩,⟨⟨(R Z615 u108 108),Z3881,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1483,Z5341,Z1483,Z1483⟩,⟨Z2367,Z7049,Z2367,Z2367⟩,⟨(R u121 Z2975 121),Z7688,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z770,Z4238,Z770,Z770⟩,⟨(R u91 Z1597 91),Z5718,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2554,Z7163,Z2554,Z2554⟩,⟨(R (R Z3236 u59 59) u64 64),Z7808,(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3512,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1013,Z4548,Z1013,Z1013⟩,⟨(R u101 Z1934 101),(R (R Z6863 u44 44) u108 108),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2695,(R (R Z7324 u21 21) u85 85),Z2695,Z2695⟩⟩,⟨⟨Z475,Z3763,Z475,Z475⟩,⟨(R Z1329 u25 25),Z5091,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2167 u108 108),Z6982,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨Z2858,(R (R Z7547 u44 44) u108 108),Z2858,Z2858⟩⟩,⟨⟨Z677,Z4080,Z677,Z677⟩,⟨Z1509,Z5388,Z1509,Z1509⟩,⟨Z2401,Z7087,Z2401,Z2401⟩,⟨(R u128 Z3096 128),Z7719,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u1 Z833 1),Z4288,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6724 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2581,(R (R Z7202 u21 21) u85 85),Z2581,Z2581⟩,⟨(R u128 Z3295 128),Z7834,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3316 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z913,Z4354,Z913,Z913⟩,⟨Z1799,Z6761,Z1799,Z1799⟩,⟨Z2623,Z7238,Z2623,Z2623⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3603,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1112,Z4628,Z1112,Z1112⟩,⟨(R u101 Z1986 101),(R (R Z6894 u44 44) u108 108),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R Z2776 u38 38),Z7375,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u27 Z518 27),Z3816,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1387 91),Z5146,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2291 37),(R (R Z7009 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u128 Z2899 128),(R (R Z7594 u21 21) u85 85),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u80 Z710 80),Z4144,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1537,Z5474,Z1537,Z1537⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z7126,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3178,Z7761,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3375,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z933,Z4424,Z933,Z933⟩,⟨(R Z1866 u108 108),Z6803,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2654,(R (R Z7265 u44 44) u108 108),Z2654,Z2654⟩⟩,⟨⟨(R Z323 u8 8),Z3645,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u24 Z1157 24),Z4700,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u72 Z2056 72),Z6922,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2804,(R (R Z7492 u21 21) u85 85),Z2804,Z2804⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3859,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1424 91),Z5188,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2341,Z7028,Z2341,Z2341⟩,⟨Z2946,(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R Z747 u16 16),Z4184,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1560 27),Z5594,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2519 121),Z7146,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u128 Z3200 128),Z7787,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3437,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z985,Z4506,Z985,Z985⟩,⟨(R u101 Z1894 101),(R (R Z6841 u44 44) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2681,Z7287,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z437 65),Z3719,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u24 Z1210 24),Z5072,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2140 u44 44),Z6954,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2837,Z7529,Z2837,Z2837⟩⟩,⟨⟨Z640,Z3886,Z640,Z640⟩,⟨(R Z1496 u89 89),(R Z5353 u36 36),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2376,(R (R Z7055 u21 21) u85 85),Z2376,Z2376⟩,⟨(R u121 Z2979 121),Z7694,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4252,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u24 Z1608 24),(R Z5759 u36 36),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2560,Z7168,Z2560,Z2560⟩,⟨(R u128 Z3241 128),Z7813,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3546,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1029,(R Z4564 u36 36),Z1029,Z1029⟩,⟨(R u101 Z1939 101),(R (R Z6867 u44 44) u108 108),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u37 Z2703 37),(R (R Z7329 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z483,Z3780,Z483,Z483⟩,⟨Z1345,Z5098,Z1345,Z1345⟩,⟨Z2181,Z6988,Z2181,Z2181⟩,⟨(R u24 Z2863 24),Z7552,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z681,Z4106,Z681,Z681⟩,⟨Z1513,Z5412,Z1513,Z1513⟩,⟨Z2412,Z7092,Z2412,Z2412⟩,⟨(R u57 Z3112 57),(R (R Z7734 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u65 Z866 65),Z4300,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6734,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2585,Z7207,Z2585,Z2585⟩,⟨(R u128 Z3299 128),Z7840,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3304 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z894,Z4316,Z894,Z894⟩,⟨Z1759,Z6742,Z1759,Z1759⟩,⟨Z2590,Z7213,Z2590,Z2590⟩⟩,⟨⟨(R Z162 u8 8),Z3572,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1037 u88 88),(R Z4580 u36 36),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1959 37),Z6874,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2722 u21 21),Z7351,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z497,Z3789,Z497,Z497⟩,⟨(R Z1354 u89 89),Z5111,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z6994 u44 44) u108 108),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u24 Z2872 24),(R (R Z7579 u21 21) u85 85),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u80 Z698 80),Z4122,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1518,(R Z5433 u36 36),Z1518,Z1518⟩,⟨Z2421,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z2421,Z2421⟩,⟨(R u121 Z3136 121),(R (R Z7741 u44 44) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3326,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,Z4366,Z921,Z921⟩,⟨Z1814,(R (R Z6772 u44 44) u108 108),Z1814,Z1814⟩,⟨Z2636,Z7246,Z2636,Z2636⟩⟩,⟨⟨Z247,Z3618,Z247,Z247⟩,⟨Z1140,Z4658,Z1140,Z1140⟩,⟨(R u101 Z1998 101),Z6901,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2791,(R (R Z7381 u44 44) u108 108),Z2791,Z2791⟩⟩,⟨⟨(R u91 Z548 91),Z3824,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1397 27),(R Z5154 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2311 101),Z7014,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2923 57),(R (R Z7600 u21 21) u85 85),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z715,Z4154,Z715,Z715⟩,⟨Z1545,Z5492,Z1545,Z1545⟩,⟨(R u128 Z2469 128),Z7133,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨(R u128 Z3186 128),Z7770,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3384,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u27 Z951 27),Z4448,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u37 Z1878 37),(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2665,Z7270,Z2665,Z2665⟩⟩,⟨⟨(R u72 Z383 72),Z3670,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4720,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u121 Z2100 121),Z6927,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2811,(R (R Z7498 u21 21) u85 85),Z2811,Z2811⟩⟩,⟨⟨(R u80 Z592 80),Z3864,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u91 Z1430 91),Z5204,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2351 u38 38),(R (R Z7040 u21 21) u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z2951 57),(R (R Z7620 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 Z754 80),Z4194,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1580 91),Z5648,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2537,(R (R Z7153 u44 44) u108 108),Z2537,Z2537⟩,⟨Z3209,(R (R Z7799 u44 44) u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3463,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1001 24),Z4520,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1899 101),Z6846,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2687,Z7312,Z2687,Z2687⟩⟩,⟨⟨(R Z455 u89 89),Z3746,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5081,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2160,(R (R Z6961 u21 21) u85 85),Z2160,Z2160⟩,⟨Z2849,Z7536,Z2849,Z2849⟩⟩,⟨⟨Z665,Z4060,Z665,Z665⟩,⟨Z1502,(R Z5373 u36 36),Z1502,Z1502⟩,⟨Z2381,Z7064,Z2381,Z2381⟩,⟨Z3052,Z7703,Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4266,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5779 u36 36),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨Z2571,Z7179,Z2571,Z2571⟩,⟨Z3252,(R (R Z7821 u44 44) u108 108),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3308 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z904,Z4326,Z904,Z904⟩,⟨Z1763,Z6750,Z1763,Z1763⟩,⟨Z2594,(R (R Z7219 u21 21) u85 85),Z2594,Z2594⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3578,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1095,Z4600,Z1095,Z1095⟩,⟨(R u37 Z1969 37),Z6885,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 Z2738 101),Z7357,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z506,Z3799,Z506,Z506⟩,⟨(R Z1358 u89 89),Z5123,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R Z2222 u123 123),Z6999,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u128 Z2887 128),(R (R Z7585 u21 21) u85 85),(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨Z702,Z4130,Z702,Z702⟩,⟨Z1527,(R Z5444 u36 36),Z1527,Z1527⟩,⟨Z2430,(R (R Z7104 u21 21) u85 85),Z2430,Z2430⟩,⟨(R u121 Z3143 121),(R (R Z7750 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3341,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z926,Z4388,Z926,Z926⟩,⟨Z1847,Z6776,Z1847,Z1847⟩,⟨(R Z2644 u123 123),Z7253,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R Z272 u38 38),Z3633,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4676,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2019,Z6909,Z2019,Z2019⟩,⟨Z2797,Z7386,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z557 91),Z3835,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1401 27),Z5165,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2320 101),(R (R Z7019 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2931 121),(R (R Z7606 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z724,Z4164,Z724,Z724⟩,⟨Z1549,Z5505,Z1549,Z1549⟩,⟨(R u80 Z2476 80),(R (R Z7138 u44 44) u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3193,(R (R Z7776 u44 44) u108 108),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3413,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z970 91),Z4464,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1885 37),(R (R Z6815 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2674,(R (R Z7275 u44 44) u108 108),Z2674,Z2674⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3692,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R Z1199 u88 88),Z4917,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2112,(R (R Z6946 u21 21) u85 85),Z2112,Z2112⟩,⟨Z2821,Z7516,Z2821,Z2821⟩⟩,⟨⟨(R u80 Z603 80),Z3875,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R (R Z1469 u21 21) u25 25),Z5264,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2361,(R (R Z7046 u44 44) u108 108),Z2361,Z2361⟩,⟨(R u57 Z2956 57),(R (R Z7625 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 Z759 80),Z4224,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1591 91),Z5703,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2548,Z7159,Z2548,Z2548⟩,⟨(R (R Z3233 u59 59) u64 64),Z7804,(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3489,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1006 24),Z4538,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u101 Z1904 101),Z6858,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2691,(R (R Z7321 u21 21) u85 85),Z2691,Z2691⟩⟩,⟨⟨Z463,Z3759,Z463,Z463⟩,⟨Z1307,Z5086,Z1307,Z1307⟩,⟨(R Z2164 u108 108),(R (R Z6965 u21 21) u85 85),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2855,Z7543,Z2855,Z2855⟩⟩,⟨⟨Z670,Z4068,Z670,Z670⟩,⟨Z1506,(R Z5379 u36 36),Z1506,Z1506⟩,⟨Z2389,Z7084,Z2389,Z2389⟩,⟨(R (R Z3076 u44 44) u59 59),(R (R Z7714 u44 44) u108 108),(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4276 u36 36),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5812,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2578,Z7184,Z2578,Z2578⟩,⟨(R u128 Z3292 128),(R (R Z7827 u44 44) u108 108),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3313 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z909,Z4334,Z909,Z909⟩,⟨(R Z1788 u36 36),Z6758,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2616 u59 59),(R (R Z7223 u21 21) u85 85),(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨Z191,Z3593,Z191,Z191⟩,⟨(R u24 Z1109 24),Z4616,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u37 Z1973 37),Z6891,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2755,(R (R Z7370 u44 44) u108 108),Z2755,Z2755⟩⟩,⟨⟨Z510,Z3811,Z510,Z510⟩,⟨(R u91 Z1379 91),Z5136,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2284 37),Z7004,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u128 Z2893 128),(R (R Z7591 u21 21) u85 85),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z707,Z4138,Z707,Z707⟩,⟨Z1534,Z5460,Z1534,Z1534⟩,⟨Z2434,(R (R Z7121 u44 44) u108 108),Z2434,Z2434⟩,⟨Z3155,Z7756,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3359,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z930,Z4412,Z930,Z930⟩,⟨Z1856,Z6796,Z1856,Z1856⟩,⟨Z2649,Z7259,Z2649,Z2649⟩⟩,⟨⟨Z298,Z3641,Z298,Z298⟩,⟨Z1148,Z4688,Z1148,Z1148⟩,⟨(R (R Z2035 u8 8) u38 38),Z6918,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2801,Z7395,Z2801,Z2801⟩⟩,⟨⟨Z567,Z3841,Z567,Z567⟩,⟨(R u91 Z1421 91),Z5179,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2330,Z7024,Z2330,Z2330⟩,⟨(R u121 Z2940 121),(R (R Z7610 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z742,Z4178,Z742,Z742⟩,⟨(R u27 Z1554 27),Z5540,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2499 57),Z7142,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R u128 Z3197 128),(R (R Z7780 u44 44) u108 108),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3433,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z979 91),Z4480,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1891 101),Z6835,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2678,Z7281,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z411 1),Z3713,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u24 Z1205 24),Z5065,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2134,Z6951,Z2134,Z2134⟩,⟨Z2831,Z7525,Z2831,Z2831⟩⟩,⟨⟨Z618,Z3882,Z618,Z618⟩,⟨Z1489,Z5348,Z1489,Z1489⟩,⟨Z2368,Z7050,Z2368,Z2368⟩,⟨(R u121 Z2976 121),(R (R Z7690 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z776,Z4240,Z776,Z776⟩,⟨(R u91 Z1598 91),Z5734,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2555,Z7164,Z2555,Z2555⟩,⟨(R Z3237 u59 59),Z7809,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3539,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1018,Z4552,Z1018,Z1018⟩,⟨(R u101 Z1936 101),(R (R Z6864 u44 44) u108 108),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2696,(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),Z2696,Z2696⟩⟩,⟨⟨Z478,Z3764,Z478,Z478⟩,⟨(R Z1330 u25 25),(R Z5092 u36 36),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2168,Z6983,Z2168,Z2168⟩,⟨Z2859,(R (R Z7548 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨Z678,(R Z4084 u36 36),Z678,Z678⟩,⟨Z1510,Z5399,Z1510,Z1510⟩,⟨Z2403,(R (R Z7088 u44 44) u108 108),Z2403,Z2403⟩,⟨(R (R Z3102 u108 108) u123 123),Z7720,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨(R u1 Z840 1),Z4292,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1712,Z6728,Z1712,Z1712⟩,⟨Z2582,Z7204,Z2582,Z2582⟩,⟨(R u128 Z3296 128),Z7835,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z914,Z4358,Z914,Z914⟩,⟨Z1801,Z6762,Z1801,Z1801⟩,⟨Z2626,(R (R Z7241 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3613,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1114,Z4636,Z1114,Z1114⟩,⟨(R u101 Z1987 101),Z6895,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R Z2777 u38 38),(R (R Z7377 u44 44) u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u27 Z520 27),Z3817,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u91 Z1388 91),(R Z5148 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2294 37),Z7010,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u128 Z2902 128),(R (R Z7595 u21 21) u85 85),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u80 Z711 80),Z4146,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1538,Z5477,Z1538,Z1538⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z7128,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R Z3179 u64 64),Z7763,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3376,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z934,Z4428,Z934,Z934⟩,⟨Z1867,(R (R Z6807 u21 21) u85 85),Z1867,Z1867⟩,⟨Z2656,Z7266,Z2656,Z2656⟩⟩,⟨⟨(R Z324 u8 8),Z3651,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u24 Z1158 24),Z4704,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2058,Z6923,Z2058,Z2058⟩,⟨Z2805,(R (R Z7493 u21 21) u85 85),Z2805,Z2805⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3860,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1425 91),Z5189,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2342,Z7031,Z2342,Z2342⟩,⟨(R u57 Z2947 57),(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z749 u16 16),Z4186,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u27 Z1565 27),Z5596,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2523 121),Z7147,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3201,Z7789,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3439,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z989,Z4508,Z989,Z989⟩,⟨(R u101 Z1895 101),Z6842,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2682,Z7290,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z441 65),Z3721,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1212 24),Z5074,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2141 u44 44),Z6955,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2839,Z7531,Z2839,Z2839⟩⟩,⟨⟨Z642,Z3915,Z642,Z642⟩,⟨(R (R Z1498 u85 85) u89 89),Z5359,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2377,Z7057,Z2377,Z2377⟩,⟨(R u121 Z2980 121),Z7695,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 Z810 80),Z4254,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u24 Z1617 24),(R Z5772 u36 36),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2562,Z7170,Z2562,Z2562⟩,⟨(R u128 Z3245 128),Z7815,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3550,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1030,(R Z4568 u36 36),Z1030,Z1030⟩,⟨(R u101 Z1940 101),Z6869,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u37 Z2706 37),(R (R Z7330 u21 21) u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z484,Z3783,Z484,Z484⟩,⟨Z1347,Z5099,Z1347,Z1347⟩,⟨(R (R Z2193 u44 44) u59 59),Z6989,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨Z2865,Z7554,Z2865,Z2865⟩⟩,⟨⟨Z688,Z4108,Z688,Z688⟩,⟨Z1514,Z5413,Z1514,Z1514⟩,⟨Z2414,(R (R Z7096 u21 21) u85 85),Z2414,Z2414⟩,⟨(R u57 Z3117 57),Z7735,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u65 Z872 65),Z4304,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6735 u21 21) u85 85),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2586,(R (R Z7208 u44 44) u108 108),Z2586,Z2586⟩,⟨(R u128 Z3300 128),Z7843,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 Z3305 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z896,Z4320,Z896,Z896⟩,⟨Z1760,Z6744,Z1760,Z1760⟩,⟨Z2591,(R (R Z7216 u21 21) u85 85),Z2591,Z2591⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3574,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1038 u88 88),(R Z4584 u36 36),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1960 37),Z6875,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u101 Z2729 101),Z7353,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z498,Z3791,Z498,Z498⟩,⟨(R Z1355 u89 89),Z5115,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2219 u108 108) u123 123),Z6995,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u24 Z2875 24),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u80 Z699 80),Z4124,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1519,Z5439,Z1519,Z1519⟩,⟨Z2424,(R (R Z7101 u21 21) u85 85),Z2424,Z2424⟩,⟨(R u121 Z3137 121),Z7744,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3327,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,Z4378,Z922,Z922⟩,⟨Z1815,Z6773,Z1815,Z1815⟩,⟨Z2639,Z7248,Z2639,Z2639⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3619,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1141,Z4660,Z1141,Z1141⟩,⟨(R u101 Z1999 101),Z6906,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2792,Z7383,Z2792,Z2792⟩⟩,⟨⟨(R u91 Z550 91),Z3825,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1398 27),(R Z5155 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2313 101),(R (R Z7016 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2924 57),(R (R Z7601 u21 21) u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z716,Z4156,Z716,Z716⟩,⟨Z1546,Z5495,Z1546,Z1546⟩,⟨(R u80 Z2470 80),Z7134,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u128 Z3187 128),Z7771,(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3385,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u27 Z954 27),Z4454,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1879 37),(R (R Z6812 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2670 u36 36),(R (R Z7272 u44 44) u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3689,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4724,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u121 Z2102 121),Z6928,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2813,(R (R Z7499 u21 21) u85 85),Z2813,Z2813⟩⟩,⟨⟨Z593,Z3866,Z593,Z593⟩,⟨Z1446,Z5218,Z1446,Z1446⟩,⟨(R Z2353 u38 38),Z7042,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z2952 57),(R (R Z7621 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u80 Z755 80),Z4198,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1584 91),Z5657,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2541,(R (R Z7154 u44 44) u108 108),Z2541,Z2541⟩,⟨Z3211,(R (R Z7800 u44 44) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3465,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1002 24),Z4524,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u101 Z1901 101),(R (R Z6849 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2688,(R (R Z7313 u44 44) u108 108),Z2688,Z2688⟩⟩,⟨⟨Z459,Z3750,Z459,Z459⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5082,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2161,(R (R Z6962 u21 21) u85 85),Z2161,Z2161⟩,⟨Z2850,Z7537,Z2850,Z2850⟩⟩,⟨⟨Z666,Z4062,Z666,Z666⟩,⟨Z1503,(R Z5376 u36 36),Z1503,Z1503⟩,⟨Z2382,Z7065,Z2382,Z2382⟩,⟨(R (R (R Z3073 u44 44) u59 59) u64 64),(R (R Z7705 u44 44) u108 108),(R (R (R Z3073 u44 44) u59 59) u64 64),(R (R (R Z3073 u44 44) u59 59) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4268,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5780 u36 36),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨Z2573,Z7180,Z2573,Z2573⟩,⟨Z3257,(R (R Z7823 u44 44) u108 108),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u128 Z3310 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z905,Z4328,Z905,Z905⟩,⟨Z1765,(R (R Z6751 u21 21) u85 85),Z1765,Z1765⟩,⟨Z2597,(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),Z2597,Z2597⟩⟩,⟨⟨(R u72 Z184 72),Z3579,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u24 Z1106 24),Z4608,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u37 Z1970 37),Z6887,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2740 101),Z7359,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z507,Z3805,Z507,Z507⟩,⟨(R u27 Z1365 27),Z5125,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2276,Z7001,Z2276,Z2276⟩,⟨Z2888,(R (R Z7586 u21 21) u85 85),Z2888,Z2888⟩⟩,⟨⟨Z703,Z4132,Z703,Z703⟩,⟨Z1531,Z5450,Z1531,Z1531⟩,⟨Z2431,(R (R Z7105 u21 21) u85 85),Z2431,Z2431⟩,⟨(R u121 Z3144 121),(R (R Z7751 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3351,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z927,Z4400,Z927,Z927⟩,⟨Z1848,Z6777,Z1848,Z1848⟩,⟨(R Z2646 u123 123),Z7254,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R u72 Z287 72),Z3635,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4678,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z6910 u44 44) u108 108),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2798,Z7389,Z2798,Z2798⟩⟩,⟨⟨(R u91 Z558 91),Z3837,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1402 27),Z5171,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2322 101),(R (R Z7020 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2932 121),(R (R Z7607 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z735,Z4168,Z735,Z735⟩,⟨Z1550,Z5509,Z1550,Z1550⟩,⟨(R u128 (R u80 Z2477 80) 128),Z7139,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3194,(R (R Z7777 u44 44) u108 108),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3415,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z971 91),Z4470,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6816 u21 21) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2675,(R (R Z7276 u44 44) u108 108),Z2675,Z2675⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3694,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R Z1200 u85 85),Z4948,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2117,Z6948,Z2117,Z2117⟩,⟨Z2824,Z7519,Z2824,Z2824⟩⟩,⟨⟨Z605,Z3879,Z605,Z605⟩,⟨(R Z1470 u25 25),Z5323,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2362,Z7047,Z2362,Z2362⟩,⟨(R u121 Z2973 121),(R (R Z7627 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 Z760 80),Z4228,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1592 91),(R Z5713 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2552,Z7160,Z2552,Z2552⟩,⟨(R (R Z3234 u59 59) u64 64),Z7805,(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3491,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1007 24),Z4540,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u101 Z1932 101),Z6860,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2692,(R (R Z7322 u21 21) u85 85),Z2692,Z2692⟩⟩,⟨⟨Z471,Z3760,Z471,Z471⟩,⟨Z1321,Z5089,Z1321,Z1321⟩,⟨(R Z2165 u108 108),(R (R Z6967 u21 21) u85 85),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z2856,Z7544,Z2856,Z2856⟩⟩,⟨⟨Z671,Z4072,Z671,Z671⟩,⟨Z1507,(R Z5380 u36 36),Z1507,Z1507⟩,⟨Z2392,Z7085,Z2392,Z2392⟩,⟨(R (R (R Z3077 u44 44) u59 59) u64 64),(R (R Z7715 u44 44) u108 108),(R (R (R Z3077 u44 44) u59 59) u64 64),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩⟩,⟨⟨(R u80 Z826 80),Z4280,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6718 u21 21) u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2579,Z7185,Z2579,Z2579⟩,⟨(R u128 Z3293 128),(R (R Z7828 u44 44) u108 108),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3314 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z910,Z4342,Z910,Z910⟩,⟨(R Z1789 u36 36),Z6759,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2618 u59 59),(R (R Z7224 u21 21) u85 85),(R Z2618 u59 59),(R Z2618 u59 59)⟩⟩,⟨⟨Z194,Z3596,Z194,Z194⟩,⟨(R u24 Z1110 24),Z4620,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u37 Z1974 37),Z6892,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2758,Z7371,Z2758,Z2758⟩⟩,⟨⟨Z511,Z3813,Z511,Z511⟩,⟨(R u91 Z1380 91),(R Z5138 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2285 37),Z7006,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u128 Z2896 128),(R (R Z7592 u21 21) u85 85),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u80 Z708 80),Z4140,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1535,Z5462,Z1535,Z1535⟩,⟨Z2435,Z7122,Z2435,Z2435⟩,⟨Z3158,Z7759,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z35,Z3372,Z35,Z35⟩,⟨Z931,Z4416,Z931,Z931⟩,⟨Z1860,(R (R Z6799 u44 44) u108 108),Z1860,Z1860⟩,⟨Z2651,Z7262,Z2651,Z2651⟩⟩,⟨⟨Z300,Z3642,Z300,Z300⟩,⟨(R u24 Z1154 24),Z4694,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z6919 u21 21) u85 85),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2802,(R (R Z7490 u21 21) u85 85),Z2802,Z2802⟩⟩,⟨⟨Z579,Z3854,Z579,Z579⟩,⟨(R u91 Z1422 91),Z5180,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2332,Z7025,Z2332,Z2332⟩,⟨(R u121 Z2942 121),(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z744,Z4180,Z744,Z744⟩,⟨(R u27 Z1558 27),(R Z5547 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2503 57),Z7143,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨(R u128 Z3198 128),Z7784,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3434,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z980 91),Z4498,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1892 101),Z6837,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2679,Z7283,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z417 1),Z3716,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u24 Z1206 24),Z5066,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2135,(R (R Z6952 u44 44) u108 108),Z2135,Z2135⟩,⟨Z2833,Z7526,Z2833,Z2833⟩⟩,⟨⟨Z621,Z3883,Z621,Z621⟩,⟨(R (R Z1494 u85 85) u89 89),Z5350,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2371,Z7051,Z2371,Z2371⟩,⟨(R u121 Z2977 121),Z7691,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4248,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1603,Z5748,Z1603,Z1603⟩,⟨Z2557,Z7165,Z2557,Z2557⟩,⟨(R u128 Z3239 128),Z7810,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3543,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1019,(R Z4556 u36 36),Z1019,Z1019⟩,⟨(R u101 Z1937 101),(R (R Z6865 u44 44) u108 108),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2699,(R (R Z7326 u21 21) u85 85),Z2699,Z2699⟩⟩,⟨⟨Z480,Z3775,Z480,Z480⟩,⟨(R Z1331 u25 25),Z5093,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R Z2169 u108 108),(R (R Z6985 u44 44) u108 108),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨Z2860,(R (R Z7549 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨Z679,Z4088,Z679,Z679⟩,⟨Z1511,Z5401,Z1511,Z1511⟩,⟨Z2406,Z7089,Z2406,Z2406⟩,⟨Z3105,Z7721,Z3105,Z3105⟩⟩,⟨⟨(R (R Z852 u21 21) u25 25),Z4296,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨Z1732,Z6731,Z1732,Z1732⟩,⟨Z2583,Z7205,Z2583,Z2583⟩,⟨(R u128 Z3297 128),Z7837,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z916,Z4360,Z916,Z916⟩,⟨Z1811,Z6765,Z1811,Z1811⟩,⟨Z2627,Z7242,Z2627,Z2627⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3614,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1115,Z4644,Z1115,Z1115⟩,⟨(R u101 Z1995 101),Z6897,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2779 u38 38),(R (R Z7378 u44 44) u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u27 Z522 27),Z3818,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1390 91),(R Z5150 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2304 101),Z7011,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z2908 u88 88),(R (R Z7597 u21 21) u85 85),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u80 Z712 80),Z4148,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1539,Z5479,Z1539,Z1539⟩,⟨Z2463,(R (R Z7130 u44 44) u108 108),Z2463,Z2463⟩,⟨(R Z3180 u64 64),Z7764,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3378,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,(R Z4432 u36 36),Z935,Z935⟩,⟨(R Z1868 u108 108),(R (R Z6808 u21 21) u85 85),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2658,Z7267,Z2658,Z2658⟩⟩,⟨⟨(R u72 Z334 72),Z3661,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1174 u21 21),Z4712,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u57 Z2067 57),Z6924,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2806,(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R Z589 u44 44),Z3861,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1427 91),Z5190,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2345,Z7032,Z2345,Z2345⟩,⟨(R u57 Z2948 57),(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 Z751 80),Z4188,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u27 Z1570 27),Z5602,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2525 121),Z7149,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3202,Z7792,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z88,Z3441,Z88,Z88⟩,⟨(R u24 Z990 24),Z4512,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u101 Z1896 101),Z6843,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2683,(R (R Z7307 u21 21) u85 85),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z443 65),Z3722,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u24 Z1214 24),Z5077,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2148,Z6956,Z2148,Z2148⟩,⟨Z2840,(R (R Z7532 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨Z643,Z4050,Z643,Z643⟩,⟨(R (R Z1499 u85 85) u89 89),Z5361,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2378,Z7060,Z2378,Z2378⟩,⟨(R u121 Z2981 121),(R (R Z7698 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4256,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5774 u36 36),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2563,Z7174,Z2563,Z2563⟩,⟨(R u128 Z3246 128),(R (R Z7818 u44 44) u108 108),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3551,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1031,(R Z4572 u36 36),Z1031,Z1031⟩,⟨(R u101 Z1941 101),Z6870,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u37 Z2708 37),Z7343,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z491,Z3784,Z491,Z491⟩,⟨Z1348,Z5100,Z1348,Z1348⟩,⟨Z2207,Z6990,Z2207,Z2207⟩,⟨(R u24 Z2866 24),Z7555,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z689,Z4112,Z689,Z689⟩,⟨Z1515,Z5427,Z1515,Z1515⟩,⟨Z2415,(R (R Z7097 u21 21) u85 85),Z2415,Z2415⟩,⟨(R u57 Z3118 57),Z7736,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4308,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R Z1737 u38 38),Z6737,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2587,Z7209,Z2587,Z2587⟩,⟨(R u128 Z3301 128),Z7844,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 Z3306 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z898,Z4322,Z898,Z898⟩,⟨Z1761,Z6745,Z1761,Z1761⟩,⟨Z2592,(R (R Z7217 u21 21) u85 85),Z2592,Z2592⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3575,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1040 u88 88),(R Z4588 u36 36),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u37 Z1961 37),Z6876,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u101 Z2732 101),(R (R Z7355 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z501,Z3792,Z501,Z501⟩,⟨(R Z1356 u89 89),Z5116,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R (R Z2220 u108 108) u123 123),Z6997,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R u24 Z2878 24),(R (R Z7582 u21 21) u85 85),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u80 Z700 80),Z4126,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1520,Z5441,Z1520,Z1520⟩,⟨Z2427,(R (R Z7102 u21 21) u85 85),Z2427,Z2427⟩,⟨(R u121 Z3138 121),(R (R Z7748 u44 44) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3337,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z924,(R Z4382 u36 36),Z924,Z924⟩,⟨Z1817,Z6774,Z1817,Z1817⟩,⟨(R Z2641 u123 123),(R (R Z7250 u44 44) u108 108),(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3620,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4668,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u101 Z2000 101),Z6907,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2794,Z7384,Z2794,Z2794⟩⟩,⟨⟨(R u91 Z554 91),Z3830,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1399 27),(R Z5156 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2316 101),(R (R Z7017 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2926 57),(R (R Z7602 u21 21) u85 85),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z717,Z4160,Z717,Z717⟩,⟨Z1547,Z5503,Z1547,Z1547⟩,⟨(R u128 (R u80 Z2471 80) 128),Z7135,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 Z3188 128),Z7773,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3388,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z964 91),Z4456,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1880 37),(R (R Z6813 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2672 u36 36),(R (R Z7273 u44 44) u108 108),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3690,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4728,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u121 Z2106 121),Z6929,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2815,Z7512,Z2815,Z2815⟩⟩,⟨⟨(R u80 Z596 80),Z3868,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1447,Z5224,Z1447,Z1447⟩,⟨(R Z2354 u38 38),Z7044,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z2953 57),(R (R Z7623 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z757 80),Z4206,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1586 91),Z5659,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2544,(R (R Z7155 u44 44) u108 108),Z2544,Z2544⟩,⟨Z3231,(R (R Z7801 u44 44) u108 108),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3483,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1003,Z4528,Z1003,Z1003⟩,⟨(R u101 Z1902 101),(R (R Z6856 u44 44) u108 108),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2689,Z7314,Z2689,Z2689⟩⟩,⟨⟨Z460,Z3756,Z460,Z460⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5084,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2162,(R (R Z6963 u21 21) u85 85),Z2162,Z2162⟩,⟨Z2853,(R (R Z7539 u44 44) u108 108),Z2853,Z2853⟩⟩,⟨⟨Z668,Z4064,Z668,Z668⟩,⟨Z1504,(R Z5377 u36 36),Z1504,Z1504⟩,⟨Z2386,Z7066,Z2386,Z2386⟩,⟨(R (R Z3074 u59 59) u64 64),(R (R Z7712 u44 44) u108 108),(R (R Z3074 u59 59) u64 64),(R (R Z3074 u59 59) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4270,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5783 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2574,(R (R Z7181 u44 44) u108 108),Z2574,Z2574⟩,⟨(R Z3263 u123 123),(R (R Z7824 u44 44) u108 108),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u128 Z3311 128),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z906,(R Z4330 u36 36),Z906,Z906⟩,⟨(R Z1786 u36 36),Z6754,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2600,(R (R Z7221 u21 21) u85 85),Z2600,Z2600⟩⟩,⟨⟨(R u72 Z185 72),Z3589,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u24 Z1107 24),Z4612,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u37 Z1971 37),(R (R Z6888 u21 21) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2748 u85 85),Z7360,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z508,Z3809,Z508,Z508⟩,⟨(R u27 Z1372 27),Z5127,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2278 37),(R (R Z7002 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u128 Z2890 128),(R (R Z7589 u21 21) u85 85),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z704,Z4134,Z704,Z704⟩,⟨Z1532,Z5452,Z1532,Z1532⟩,⟨Z2432,Z7118,Z2432,Z2432⟩,⟨(R u121 Z3149 121),(R (R Z7752 u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3352,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,Z4406,Z928,Z928⟩,⟨Z1850,(R (R Z6793 u21 21) u85 85),Z1850,Z1850⟩,⟨Z2647,Z7257,Z2647,Z2647⟩⟩,⟨⟨(R u72 Z289 72),Z3637,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1146 u85 85),Z4680,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6911,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2799,Z7392,Z2799,Z2799⟩⟩,⟨⟨Z560,Z3839,Z560,Z560⟩,⟨(R u27 Z1403 27),Z5174,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2325,Z7022,Z2325,Z2325⟩,⟨(R u121 Z2933 121),(R (R Z7608 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z738,Z4174,Z738,Z738⟩,⟨Z1551,Z5519,Z1551,Z1551⟩,⟨(R u128 (R u80 Z2481 80) 128),Z7140,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 Z3195 128),(R (R Z7778 u44 44) u108 108),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3417,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z973 91),Z4472,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1889 101),Z6829,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2676,Z7279,Z2676,Z2676⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3696,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u24 Z1202 24),Z4962,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2122,Z6949,Z2122,Z2122⟩,⟨Z2829,Z7522,Z2829,Z2829⟩⟩,⟨⟨(R u80 Z608 80),Z3880,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1476,Z5340,Z1476,Z1476⟩,⟨Z2366,Z7048,Z2366,Z2366⟩,⟨(R u121 Z2974 121),(R (R Z7628 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z765,Z4232,Z765,Z765⟩,⟨(R u91 Z1596 91),(R Z5716 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2553,Z7161,Z2553,Z2553⟩,⟨(R Z3235 u64 64),Z7806,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3495,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1008 24),Z4544,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u101 Z1933 101),Z6861,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2693,(R (R Z7323 u21 21) u85 85),Z2693,Z2693⟩⟩,⟨⟨Z472,Z3762,Z472,Z472⟩,⟨Z1324,Z5090,Z1324,Z1324⟩,⟨(R Z2166 u108 108),(R (R Z6968 u21 21) u85 85),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2857,(R (R Z7546 u44 44) u108 108),Z2857,Z2857⟩⟩,⟨⟨Z676,Z4076,Z676,Z676⟩,⟨Z1508,Z5383,Z1508,Z1508⟩,⟨Z2398,Z7086,Z2398,Z2398⟩,⟨(R u128 Z3089 128),(R (R Z7716 u44 44) u108 108),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z830,Z4284,Z830,Z830⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6723,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2580,Z7186,Z2580,Z2580⟩,⟨(R u128 Z3294 128),(R (R Z7830 u44 44) u108 108),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3315 128),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z911,Z4348,Z911,Z911⟩,⟨Z1791,Z6760,Z1791,Z1791⟩,⟨Z2621,(R (R Z7225 u21 21) u85 85),Z2621,Z2621⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3602,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u24 Z1111 24),Z4624,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u101 Z1985 101),Z6893,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2764,Z7372,Z2764,Z2764⟩⟩,⟨⟨Z512,Z3814,Z512,Z512⟩,⟨(R u91 Z1381 91),Z5144,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2290 37),Z7007,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2897,(R (R Z7593 u21 21) u85 85),Z2897,Z2897⟩⟩,⟨⟨(R u80 Z709 80),Z4142,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1536,(R Z5469 u36 36),Z1536,Z1536⟩,⟨Z2437,Z7124,Z2437,Z2437⟩,⟨Z3167,Z7760,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3373,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z932,Z4422,Z932,Z932⟩,⟨(R Z1865 u108 108),Z6800,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2652,Z7263,Z2652,Z2652⟩⟩,⟨⟨(R Z322 u8 8),Z3644,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u24 Z1156 24),Z4696,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u72 Z2055 72),Z6921,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2803,(R (R Z7491 u21 21) u85 85),Z2803,Z2803⟩⟩,⟨⟨(R Z586 u16 16),Z3858,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1423 91),Z5187,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2336,Z7027,Z2336,Z2336⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R Z745 u16 16),Z4182,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u27 Z1559 27),Z5587,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2516 121),(R (R Z7145 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u128 Z3199 128),Z7785,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3436,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z982 91),Z4500,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1893 101),Z6839,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2680,Z7284,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z434 65),Z3718,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1208 24),Z5069,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2137,Z6953,Z2137,Z2137⟩,⟨Z2834,Z7528,Z2834,Z2834⟩⟩,⟨⟨Z630,Z3885,Z630,Z630⟩,⟨(R (R Z1495 u85 85) u89 89),Z5352,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2374,Z7054,Z2374,Z2374⟩,⟨(R u121 Z2978 121),Z7693,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z806 80),Z4250,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1606,(R Z5754 u36 36),Z1606,Z1606⟩,⟨Z2558,Z7167,Z2558,Z2558⟩,⟨(R u128 Z3240 128),Z7812,(R u128 Z3240 128),(R u128 Z3240 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3545,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1025,(R Z4560 u36 36),Z1025,Z1025⟩,⟨(R u101 Z1938 101),(R (R Z6866 u44 44) u108 108),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2700,(R (R Z7328 u21 21) u85 85),Z2700,Z2700⟩⟩,⟨⟨Z481,Z3776,Z481,Z481⟩,⟨Z1344,Z5095,Z1344,Z1344⟩,⟨Z2170,Z6986,Z2170,Z2170⟩,⟨Z2862,(R (R Z7550 u44 44) u108 108),Z2862,Z2862⟩⟩,⟨⟨Z680,Z4100,Z680,Z680⟩,⟨Z1512,Z5404,Z1512,Z1512⟩,⟨Z2409,Z7090,Z2409,Z2409⟩,⟨(R u57 Z3106 57),Z7728,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4298,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6732,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2584,Z7206,Z2584,Z2584⟩,⟨(R u128 Z3298 128),Z7838,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3321,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z918,Z4362,Z918,Z918⟩,⟨Z1812,(R (R Z6766 u21 21) u85 85),Z1812,Z1812⟩,⟨Z2630,Z7244,Z2630,Z2630⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3615,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1138,Z4648,Z1138,Z1138⟩,⟨(R u101 Z1996 101),Z6898,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2781,(R (R Z7379 u44 44) u108 108),Z2781,Z2781⟩⟩,⟨⟨(R u27 Z524 27),Z3820,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z5151 u36 36),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u101 Z2307 101),Z7012,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2915 57),(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u80 Z713 80),(R Z4150 u36 36),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1543,Z5484,Z1543,Z1543⟩,⟨(R u128 Z2464 128),Z7131,(R u128 Z2464 128),(R u128 Z2464 128)⟩,⟨(R Z3181 u64 64),Z7766,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3380,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u27 Z941 27),Z4436,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1869 u108 108),(R (R Z6809 u21 21) u85 85),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2660,Z7268,Z2660,Z2660⟩⟩,⟨⟨Z352,Z3663,Z352,Z352⟩,⟨Z1193,Z4716,Z1193,Z1193⟩,⟨(R u121 Z2093 121),(R (R Z6925 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2807,(R (R Z7495 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3862,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1428 91),Z5194,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2348,Z7037,Z2348,Z2348⟩,⟨(R u57 Z2949 57),(R (R Z7618 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u80 Z752 80),Z4190,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u27 Z1571 27),Z5604,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2529 121),Z7150,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3203,(R (R Z7797 u44 44) u108 108),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3443,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z995 24),(R Z4514 u36 36),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1897 101),Z6844,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2685,Z7310,Z2685,Z2685⟩⟩,⟨⟨(R u65 Z447 65),Z3724,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1216 24),(R Z5078 u36 36),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2150,Z6957,Z2150,Z2150⟩,⟨Z2841,Z7533,Z2841,Z2841⟩⟩,⟨⟨Z644,Z4052,Z644,Z644⟩,⟨Z1500,Z5369,Z1500,Z1500⟩,⟨Z2379,(R (R Z7061 u44 44) u108 108),Z2379,Z2379⟩,⟨(R u121 Z2982 121),Z7699,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4258,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u80 Z1635 80),(R Z5775 u36 36),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2568,(R (R Z7175 u21 21) u85 85),Z2568,Z2568⟩,⟨(R u128 Z3247 128),(R (R Z7819 u44 44) u108 108),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3564,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1035,(R Z4574 u36 36),Z1035,Z1035⟩,⟨Z1957,Z6871,Z1957,Z1957⟩,⟨(R u37 Z2712 37),(R (R Z7346 u44 44) u108 108),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z492,Z3786,Z492,Z492⟩,⟨Z1350,Z5101,Z1350,Z1350⟩,⟨Z2211,Z6992,Z2211,Z2211⟩,⟨(R u24 Z2869 24),Z7564,(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨Z690,Z4116,Z690,Z690⟩,⟨Z1516,Z5431,Z1516,Z1516⟩,⟨Z2418,(R (R Z7098 u21 21) u85 85),Z2418,Z2418⟩,⟨(R u57 Z3123 57),Z7737,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z883,Z4312,Z883,Z883⟩,⟨Z1752,Z6738,Z1752,Z1752⟩,⟨Z2588,Z7210,Z2588,Z2588⟩,⟨(R u128 Z3302 128),Z7846,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33933 ok33933)
