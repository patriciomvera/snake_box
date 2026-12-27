import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s13257 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 114354578341924) (lf 155655) (lf 155655)) (lf 1712329) (lf 16980599019) (lf 9298167915131978907694)) (node (lf 14765490333) (lf 14967038163) (lf 3244331) (lf 891811144321777712)) (node (lf 61026184060943) (lf 15101321437) (lf 7895918118056491204636) (lf 7674539167076483022862)) (node (lf 35738222026781) (lf 16040927409) (lf 7084324435803647606824) (lf 13959299114))) (node (node (node (lf 3154239495) (lf 1062963868517138474) (lf 3154239495) (lf 3154239495)) (lf 6241755205) (lf 9445872513900345131228) (lf 15570722828)) (node (lf 10773348923201055662114) (lf 1794139) (lf 3457353) (lf 78069889089548)) (node (lf 11879702697) (lf 134156258181349) (lf 6641602571436743295004) (lf 8707655914397899292686)) (node (lf 7084401006900703232156) (lf 2023669) (lf 6862999537914772619308) (lf 12617023548))) (node (node (lf 46732801155093) (lf 5302181903) (lf 70927023841345) (lf 2023460)) (node (lf 15637815465) (lf 53332555767837) (lf 3514795) (lf 1900556)) (node (lf 93696104730989123072213014) (lf 7315742763) (lf 9297942725255005323292) (lf 15972810772)) (node (lf 11806492703664705601584) (lf 8121131109) (lf 9298023798844391161900) (lf 17180917828))) (node (node (lf 119857371906203) (lf 12396644407632502292552) (lf 3195149) (lf 15839158380)) (node (lf 26941055082509) (lf 69825498701915) (lf 3375481) (lf 96761587040268)) (node (lf 12416622761) (lf 15906726061) (lf 8265105201110486532124) (lf 7674638252865355120666)) (node (lf 11953940565911115702338) (lf 974951) (lf 8412724198492798189612) (lf 129757136912476)))) (node (node (node (node (lf 1384601) (lf 103358656905252) (lf 1384601) (lf 1384601)) (lf 99740291233317385855844362) (lf 17114816731) (lf 7084387492795500675124)) (node (lf 105014032031887) (lf 15101255833) (lf 3473717) (lf 1062947930162167856)) (node (lf 97318524477583) (lf 17248821469) (lf 9371657643955939688476) (lf 9530015758)) (node (lf 33539064438813) (lf 15906709713) (lf 9150359772062875484200) (lf 15972810794))) (node (node (node (lf 11678236815) (lf 936845484885573680) (lf 11678236815) (lf 11678236815)) (lf 6241755149) (lf 2089087) (lf 16577052686)) (node (lf 6912548903) (lf 8255168603) (lf 3293515) (lf 96760244633612)) (node (lf 864788446912544936) (lf 128108608643271) (lf 7822194192156302082076) (lf 10334978068)) (node (lf 4228341791) (lf 2007219) (lf 9150395803058917769260) (lf 122058407919676))) (node (node (lf 5838725143) (lf 14027448519) (lf 70926889590881) (lf 16577331248)) (node (lf 90068884478223274941366282) (lf 105180088500219139439820828) (lf 3244397) (lf 2818867212)) (node (lf 1515671) (lf 15906726115) (lf 8412553052910864777244) (lf 10335059994)) (node (lf 106115557171377) (lf 8389566549) (lf 8412616112101741101100) (lf 15570878534))) (node (node (lf 1286173) (lf 5839167571) (lf 3326221) (lf 16577839214)) (node (lf 59926672416781) (lf 69825364418591) (lf 3473785) (lf 114354578554892)) (node (lf 12953526425) (lf 69826438291503) (lf 9150593952646429409308) (lf 12616957988)) (node (lf 117661570236615) (lf 2023655) (lf 8486529189186280128556) (lf 129757271130206)))) (node (node (node (node (lf 106507) (lf 1062963868517138468) (lf 106507) (lf 106507)) (lf 1794255) (lf 2072701) (lf 9298185957018279116896)) (node (lf 999903581552459926) (lf 15101239449) (lf 3473729) (lf 15570722884)) (node (lf 131404458745999) (lf 55531981545509) (lf 7379454319987958022172) (lf 122055320911886)) (node (lf 35738221912093) (lf 15906513073) (lf 9298113868637915480104) (lf 108863462883376))) (node (node (node (lf 113261375897743) (lf 1153043558988234820) (lf 113261375897743) (lf 113261375897743)) (lf 15906611405) (lf 9445881521099734106334) (lf 1071955127135223822)) (node (lf 126455515512999) (lf 16846135515) (lf 3293521) (lf 344076)) (node (lf 1532083) (lf 15638257865) (lf 9297933718055750565916) (lf 11811553300)) (node (lf 12953575583) (lf 2056419) (lf 7822257251347178405932) (lf 140750105870396))) (node (node (lf 1253527) (lf 14966972615) (lf 17249067201) (lf 16577511494)) (node (lf 26941055131661) (lf 139103053652125) (lf 3211631) (lf 120952453365772)) (node (lf 1564839) (lf 68726792429613) (lf 7822320292945868685340) (lf 10335322138)) (node (lf 1153027620231151792) (lf 16712114357) (lf 8265096202707324796972) (lf 120960238452816))) (node (node (lf 51129237069837) (lf 46734814781461) (lf 3227925) (lf 129754385448996)) (node (lf 59927477723149) (lf 9371954918371161129118) (lf 3441021) (lf 1062963868517138444)) (node (lf 1531963) (lf 16040943791) (lf 9371972895929856196636) (lf 14764703780)) (node (lf 44535120453701) (lf 1693419988264583224) (lf 9371981911925203976236) (lf 15973810286)))) (node (node (node (node (lf 3020136461) (lf 1062946276330831914) (lf 3020136461) (lf 3020136461)) (lf 1679437) (lf 114852675792889672658288700) (lf 2023436)) (node (lf 6644080675) (lf 1117015867253227720) (lf 3260741) (lf 130857454428270)) (node (lf 4362477615) (lf 1099008067021611234) (lf 8412471988117571960860) (lf 140747018862606)) (node (lf 139100906021037) (lf 17248690353) (lf 7379481350381815316524) (lf 15570698288))) (node (node (node (lf 5436219405) (lf 8781641085360360095824) (lf 5436219405) (lf 5436219405)) (lf 7449747535) (lf 9408965512754617893054) (lf 10335739930)) (node (lf 1333096279248805926) (lf 53332555817045) (lf 3277149) (lf 13288128524)) (node (lf 93091568025198314593337364) (lf 16712016041) (lf 7895990175650529263644) (lf 13959299092)) (node (lf 12819226783) (lf 1859763) (lf 7822284272944942678060) (lf 14898937924))) (node (node (lf 102815008792731) (lf 14966972559) (lf 17248821441) (lf 16577708126)) (node (lf 59926403964965) (lf 9298167940976811278492) (lf 3482023) (lf 114354578341900)) (node (lf 3825639465) (lf 13429788191944845393964) (lf 8265096193911231774748) (lf 15570518042)) (node (lf 581699) (lf 16443547829) (lf 9371900847131911159852) (lf 130855843250256))) (node (node (lf 51131384569869) (lf 16443482325) (lf 3309861) (lf 15570722858)) (node (lf 15839232173) (lf 70925010329693) (lf 3441023) (lf 9529622542)) (node (lf 9224227824150620029082) (lf 16040960233) (lf 7895981169550786134046) (lf 15972810788)) (node (lf 15638012103) (lf 8389615675) (lf 8412580084404233699374) (lf 140753461313646))))) (node (node (node (node (node (lf 286739) (lf 129749620178980) (lf 286739) (lf 286739)) (lf 1908937) (lf 16980599003) (lf 9150611976940543574062)) (node (lf 1302559) (lf 14967038151) (lf 3309867) (lf 990890336124108848)) (node (lf 61026049810471) (lf 123710025212113) (lf 8264852999531353325596) (lf 9529753614)) (node (lf 68723839311931) (lf 17248936145) (lf 7822194198753371848744) (lf 14764703786))) (node (node (node (lf 3154370575) (lf 1071971067906097194) (lf 3154370575) (lf 3154370575)) (lf 7315497029) (lf 9445872513900345131196) (lf 16577789964)) (node (lf 10773348927599370608674) (lf 6376104027) (lf 3162443) (lf 999877188910170124)) (node (lf 12953460911) (lf 1892455) (lf 6862963500321660567580) (lf 936826793187901454)) (node (lf 9298023808194401697964) (lf 2056437) (lf 7084360466799689891884) (lf 108864268189756))) (node (node (lf 46732801187861) (lf 7449862223) (lf 70927023808609) (lf 1466410)) (node (lf 15637881001) (lf 68725987057693) (lf 3408231) (lf 15838576652)) (node (lf 1515699) (lf 8255299691) (lf 9371729701549977747484) (lf 17180917780)) (node (lf 11806492703664571351088) (lf 8121131093) (lf 9371810775139363586092) (lf 114362497499206))) (node (node (lf 981886983952629915) (lf 15101206733) (lf 3244301) (lf 15838666860)) (node (lf 59926672416805) (lf 69825498701911) (lf 3408249) (lf 127555160375308)) (node (lf 12416622745) (lf 16980484325) (lf 9150548916650155622428) (lf 8707800036183045177370)) (node (lf 1630279) (lf 974935) (lf 9150593961442522431532) (lf 130856648556636)))) (node (node (node (node (lf 1646745) (lf 1062952873400696868) (lf 1646745) (lf 1646745)) (lf 1695949) (lf 17114816699) (lf 7379562419573154644020)) (node (lf 122606218076303) (lf 14430052505) (lf 3408183) (lf 1071955129416925232)) (node (lf 105015240155279) (lf 17248821457) (lf 6346436651858344083484) (lf 108861181181966)) (node (lf 68723570860061) (lf 15906709681) (lf 9297933724652820332584) (lf 17180917802))) (node (node (node (lf 13825720463) (lf 8191291214212866113584) (lf 13825720463) (lf 13825720463)) (lf 7315496973) (lf 70927023726687) (lf 98415820488718)) (node (lf 11745435815) (lf 6376087579) (lf 3342667) (lf 114354578161676)) (node (lf 434227) (lf 131407277777095) (lf 8264916049926136627228) (lf 936833390257324052)) (node (lf 8523341883) (lf 2056439) (lf 9297969755648862617644) (lf 15570796604))) (node (node (lf 10671562903) (lf 14966989007) (lf 70926889590849) (lf 12617932860)) (node (lf 90068884532266470469812234) (lf 105181121531399715726917660) (lf 3309933) (lf 96760244764684)) (node (lf 1564851) (lf 16846266603) (lf 9150449837458353291292) (lf 10335109146)) (node (lf 141300197728433) (lf 7852564565) (lf 9150485875051465343020) (lf 129755660517446))) (node (node (lf 15944730714125) (lf 6107603027) (lf 3162383) (lf 12012830756)) (node (lf 33538124849165) (lf 105785658228184424664121374) (lf 3187075) (lf 127556636950540)) (node (lf 12416524441) (lf 13503584176538450182222) (lf 9371954881531346681884) (lf 557092)) (node (lf 126457663258823) (lf 2023639) (lf 9150611975841031946284) (lf 130856782774366)))) (node (node (node (node (lf 122891) (lf 1071971067906097188) (lf 122891) (lf 122891)) (lf 1925327) (lf 70926889492573) (lf 417804)) (node (lf 999903581552427150) (lf 16711852185) (lf 3178821) (lf 1062958375723958342)) (node (lf 1071961176731410598) (lf 64328745918533) (lf 7822176177757792567324) (lf 15570419726)) (node (lf 33538661785629) (lf 17248886993) (lf 9298167911833444024360) (lf 114361021104176))) (node (node (node (lf 3288457229) (lf 8191291226307494019142) (lf 3288457229) (lf 3288457229)) (lf 1695823) (lf 9445881521099734106302) (lf 1466388)) (node (lf 1384489) (lf 14832853147) (lf 3359063) (lf 11811553292)) (node (lf 31339638464533) (lf 16712016101) (lf 9371720694350722990108) (lf 12616957972)) (node (lf 17114341567) (lf 2056403) (lf 8412553061706957799468) (lf 13288128580))) (node (node (lf 1515673) (lf 16040714439) (lf 141304358772929) (lf 13960110160)) (node (lf 59926672416811) (lf 9298167940976811344076) (lf 3285391) (lf 129749620129804)) (node (lf 1564823) (lf 13429788191944845590604) (lf 8265042150715703230492) (lf 108861986488346)) (node (lf 1153027620231119024) (lf 16980549861) (lf 8412670155297269645356) (lf 122059750096976))) (node (node (lf 33537050976269) (lf 51132995510293) (lf 3162395) (lf 98418102239274)) (node (lf 130304812916909) (lf 9371950412022486253726) (lf 3506557) (lf 1062970465587003404)) (node (lf 94905178124558541550665770) (lf 17114718439) (lf 9298275991627431346204) (lf 14898937892)) (node (lf 180325276262468) (lf 17249018041) (lf 9298276000423524368428) (lf 17181769856)))) (node (node (node (node (lf 5167751181) (lf 1062952873400696874) (lf 5167751181) (lf 5167751181)) (lf 5436448837) (lf 141304224653533) (lf 12012781580)) (node (lf 55528357437477) (lf 1117010369560772760) (lf 3293509) (lf 140753059078272)) (node (lf 3288703017) (lf 1099008067021611234) (lf 9297915703657241051164) (lf 78069889269774)) (node (lf 106115557138605) (lf 1153052362330144944) (lf 7822203208151649861676) (lf 129754184122416))) (node (node (node (lf 149538950479886) (lf 8781650092559614853200) (lf 149538950479886) (lf 149538950479886)) (lf 5436465167) (lf 2105473) (lf 806241100657721370)) (node (lf 11879653543) (lf 53332555816989) (lf 3211615) (lf 13959299084)) (node (lf 103366442524850) (lf 15638012073) (lf 8264925057125391384604) (lf 14764703764)) (node (lf 17114325167) (lf 9224480056518695862450) (lf 8265006130714777223212) (lf 1900612))) (node (node (lf 120407194837147) (lf 16040714383) (lf 3162371) (lf 1900723)) (node (lf 33538124898317) (lf 9298154428528259072156) (lf 3391859) (lf 15569600524)) (node (lf 8120639541) (lf 110016824868412175078228012) (lf 8412670146501176623132) (lf 129752707727386)) (node (lf 55531042054213) (lf 16443416757) (lf 8265105209906579554348) (lf 140751448047696))) (node (node (lf 121508719730843) (lf 134155184283858) (lf 3457321) (lf 129754385449002)) (node (lf 1433647) (lf 70925010329681) (lf 9150359763266782461976) (lf 792711602964168718)) (node (lf 1126004372998078618) (lf 17248936173) (lf 8264916051025648255006) (lf 17180917796)) (node (lf 1646791) (lf 8523833435) (lf 9298059828740921819182) (lf 96760244813860))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 96761587040292) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 876621) (lf 16980598971) (lf 9298185929530488422446)) (node (lf 52228882915343) (lf 14430036119) (lf 3326251) (lf 999897535378866224)) (node (lf 61027123585067) (lf 15101321425) (lf 8412426952121298173980) (lf 9529802766)) (node (lf 33539064504349) (lf 16040730801) (lf 7895981175048344272936) (lf 1900586))) (node (node (node (lf 81605370723245044522893318) (lf 1062970465587003434) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 5167947789) (lf 9445872513899808129212) (lf 129754385448972)) (node (lf 1368103) (lf 6241869851) (lf 3195211) (lf 1062927584632881164)) (node (lf 12953460909) (lf 61029808365639) (lf 7084324429206577840156) (lf 8707800029585975410702)) (node (lf 9298023808194401632412) (lf 2007267) (lf 7379508371979579588652) (lf 114361826410556))) (node (node (lf 10182836931263069331474) (lf 6375989263) (lf 70927023808577) (lf 2023466)) (node (lf 1044936280432255142) (lf 68725718556701) (lf 3178861) (lf 15972810764)) (node (lf 1564857) (lf 7449960491) (lf 7822257242551085383708) (lf 936845484885409812)) (node (lf 106115691421873) (lf 8121131061) (lf 7822320301741961707564) (lf 120959567364166))) (node (node (lf 119859250954395) (lf 15101206729) (lf 3260685) (lf 16577822828)) (node (lf 33538393350157) (lf 53332690001951) (lf 3424633) (lf 1062946276330831884)) (node (lf 16711622837) (lf 16980484269) (lf 9371909845535072895004) (lf 344100)) (node (lf 98531217821735768226848834) (lf 2040055) (lf 9298167914032467279916) (lf 140752253354076)))) (node (node (node (node (lf 1646761) (lf 1062958370958917668) (lf 1646761) (lf 1646761)) (lf 1794253) (lf 16846250171) (lf 8412724220483030745172)) (node (lf 122606218043535) (lf 16711868569) (lf 3359035) (lf 990895284127760444)) (node (lf 131403519221903) (lf 1153045214564942032) (lf 6420223628153316507676) (lf 114358739402766)) (node (lf 35738221977629) (lf 17248919761) (lf 9371720700947792756776) (lf 103365904662576))) (node (node (node (lf 13825851535) (lf 8707800048277673082928) (lf 13825851535) (lf 13825851535)) (lf 14832771277) (lf 115457138711704186634747966) (lf 806241099852414990)) (node (lf 15503532199) (lf 104576584825608357357961242) (lf 3211601) (lf 10334978060)) (node (lf 483379) (lf 128108608413863) (lf 8412490002516081475612) (lf 294932)) (node (lf 8523341871) (lf 2023651) (lf 7084387488397454164012) (lf 129754989428796))) (node (node (lf 14429708439) (lf 16040730831) (lf 70926889394241) (lf 1466436)) (node (lf 1417261) (lf 105181121517887267174711324) (lf 3342701) (lf 4563697676)) (node (lf 1466535) (lf 1126030764565946594) (lf 9298023790048298139676) (lf 96767358402586)) (node (lf 869299194305118384) (lf 7852564533) (lf 9298059827641410191404) (lf 130855172161606))) (node (node (lf 51129237069845) (lf 14430150867) (lf 3211535) (lf 98418102239268)) (node (lf 59927477723173) (lf 9371954918371161194702) (lf 3219847) (lf 1062958370958917644)) (node (lf 16711622825) (lf 13503516619794991923246) (lf 9150611967044938924060) (lf 13288128548)) (node (lf 126458200178887) (lf 1693423836756623476) (lf 9298185928430976794668) (lf 140752387571806)))) (node (node (node (node (lf 221195) (lf 1153035862406725668) (lf 221195) (lf 221195)) (lf 1925339) (lf 70926889492541) (lf 1466380)) (node (lf 2617548835) (lf 15101141145) (lf 3195205) (lf 1071971072536854608)) (node (lf 1450033) (lf 59930162274341) (lf 7895963154052764991516) (lf 129751902421006)) (node (lf 106115557187765) (lf 17248886961) (lf 9298275998224501112872) (lf 120958090969136))) (node (node (node (lf 5435940877) (lf 8781587036667273412678) (lf 5435940877) (lf 5435940877)) (lf 5436465223) (lf 9445881521099733975230) (lf 103366105989140)) (node (lf 10920724719606218145828) (lf 14967070875) (lf 3424599) (lf 12616957964)) (node (lf 33538661720085) (lf 15638241449) (lf 6862972507520915324956) (lf 557076)) (node (lf 12819325087) (lf 2056371) (lf 9297996777246626889772) (lf 13959299140))) (node (node (lf 50031738724379) (lf 13893165199) (lf 17249050873) (lf 16577593424)) (node (lf 33538124898341) (lf 8265136760400524181660) (lf 3309935) (lf 140746078584844)) (node (lf 1368215) (lf 13429788191944845590572) (lf 8412616103305648078876) (lf 114359544709146)) (node (lf 1153027620096901296) (lf 16980549845) (lf 9150539918246993887276) (lf 15570960464))) (node (node (lf 51129237020685) (lf 64327135043605) (lf 3277083) (lf 108863664209962)) (node (lf 15839133869) (lf 1843297) (lf 3359103) (lf 129757942218764)) (node (lf 855787295844221082) (lf 16040911023) (lf 9372062967922403770396) (lf 1900580)) (node (lf 14027399367) (lf 9445854497302812360888) (lf 9372062976718496792620) (lf 130857722298476)))) (node (node (node (node (lf 9887797121271134789642) (lf 1062958370958917674) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7315529805) (lf 139104664527069) (lf 12012830732)) (node (lf 55528894308389) (lf 1117015867253129368) (lf 3342661) (lf 78066667864076)) (node (lf 4362477609) (lf 129757943210210) (lf 9371702679952213475356) (lf 792711604306575374)) (node (lf 106115557138589) (lf 1153052362061512880) (lf 8412499018511429255212) (lf 130853695766576))) (node (node (node (lf 1812111379) (lf 1071984269427851356) (lf 1812111379) (lf 1812111379)) (lf 6375989319) (lf 70927023841401) (lf 846775146571595802)) (node (lf 15637749927) (lf 68725718605853) (lf 3318163) (lf 14764703756)) (node (lf 134152768102578) (lf 9150634525732254580904) (lf 8412499009715336232988) (lf 1900564)) (node (lf 17114325151) (lf 2007157) (lf 8412580083304722071596) (lf 15838576708))) (node (node (lf 120409073901723) (lf 1712209) (lf 3318163) (lf 2023656)) (node (lf 59927477723179) (lf 9298167940976408625308) (lf 3506547) (lf 129749620178956)) (node (lf 8120639529) (lf 13429788191944442740780) (lf 9150539909450900865052) (lf 130852219371546)) (node (lf 11953868503918762827842) (lf 991351) (lf 9150548925446248644652) (lf 122060555403356))) (node (node (lf 12617752730) (lf 52232641372183) (lf 3162411) (lf 130853897093162)) (node (lf 26941189349391) (lf 70925010313297) (lf 6198817663272125448220) (lf 936826793187508238)) (node (lf 1548349) (lf 16040960209) (lf 9150359766565317345310) (lf 11811553322)) (node (lf 15638012103) (lf 8523833403) (lf 8265096203806836424750) (lf 103358119886884))))) (node (node (node (node (node (lf 4764852231) (lf 1062946276330831908) (lf 4764852231) (lf 4764852231)) (lf 876635) (lf 17114816747) (lf 9371972905825460846638)) (node (lf 87421577519247) (lf 9076798001593970114710) (lf 3391797) (lf 127555362750512)) (node (lf 61026049810447) (lf 15101305041) (lf 9150296715071022415900) (lf 96766553096206)) (node (lf 68723570860085) (lf 17248919785) (lf 8264916056523206393896) (lf 15838576682))) (node (node (node (lf 113811198828687) (lf 1062971565098647594) (lf 113811198828687) (lf 113811198828687)) (lf 7315628109) (lf 9445872510601273245884) (lf 12013649934)) (node (lf 3154452519) (lf 6376087635) (lf 3260747) (lf 163852)) (node (lf 12953460905) (lf 13208400238163494748198) (lf 7379472334386467536924) (lf 8707863079980758712334)) (node (lf 9298023808193998979228) (lf 2007251) (lf 8412526040109193527340) (lf 120958896275516))) (node (node (lf 10182981059645553156114) (lf 7449731087) (lf 70927023611969) (lf 12013928496)) (node (lf 32438747504683) (lf 105181121531399715726983244) (lf 3195245) (lf 17180917772)) (node (lf 1515687) (lf 16040960235) (lf 8264979100320919928860) (lf 127555160375316)) (node (lf 141300197744829) (lf 8389566565) (lf 8265042159511796252716) (lf 122059079008326))) (node (node (lf 119859250970779) (lf 1008921229322191048) (lf 3293453) (lf 15973376110)) (node (lf 59927477755949) (lf 69825498701855) (lf 3449251) (lf 1071953475719790604)) (node (lf 12953526441) (lf 9298226494919463764140) (lf 8412724189696705167388) (lf 11811553316)) (node (lf 98531217785703672605851654) (lf 2089207) (lf 9371954890327439704108) (lf 15571075166)))) (node (node (node (node (lf 13423149208) (lf 999913472794427428) (lf 13423149208) (lf 13423149208)) (lf 1925325) (lf 16846119099) (lf 9298185950421209350228)) (node (lf 855771350710796430) (lf 15101239497) (lf 3350935) (lf 1112510066856788028)) (node (lf 131403384938639) (lf 1876069) (lf 6862945485923151052828) (lf 120955809267726)) (node (lf 68723839311925) (lf 17248919729) (lf 8265096200508301541416) (lf 11811717168))) (node (node (node (lf 113261375897743) (lf 8707755018878469062716) (lf 113261375897743) (lf 113261375897743)) (lf 15906513101) (lf 115457138711704186634616894) (lf 127555362471950)) (node (lf 15503581351) (lf 14967087323) (lf 3244369) (lf 294924)) (node (lf 1482931) (lf 9076870068535266394278) (lf 9150359765465805717532) (lf 344084)) (node (lf 12953575599) (lf 2023603) (lf 7379535393577343860780) (lf 130854501072956))) (node (node (lf 1253401) (lf 14027448463) (lf 70926620958785) (lf 2023492)) (node (lf 26941055131685) (lf 139103322218653) (lf 3162479) (lf 114354578292748)) (node (lf 1466519) (lf 1941613) (lf 9371810766343270563868) (lf 103364428267546)) (node (lf 1153027620231151800) (lf 16980582645) (lf 9371846803936382615596) (lf 140750776959046))) (node (node (lf 33537051025421) (lf 1744981) (lf 3457297) (lf 114361222430756)) (node (lf 59926403915789) (lf 8265145767599913156766) (lf 3416479) (lf 127557308121100)) (node (lf 16711622809) (lf 13503584176538449985582) (lf 9298185919634883772444) (lf 13959299108)) (node (lf 1646665) (lf 13872528070710259515448) (lf 9371972904725949218860) (lf 15839592556)))) (node (node (node (node (lf 352267) (lf 1062970465587003428) (lf 352267) (lf 352267)) (lf 128657491869900) (lf 68726792364093) (lf 974860)) (node (lf 2885984291) (lf 16711950489) (lf 3227973) (lf 129757942800492)) (node (lf 3288719405) (lf 64328208785445) (lf 8264898035527627112476) (lf 130851414065166)) (node (lf 139101174472891) (lf 15638077617) (lf 9372080988917983051816) (lf 122057602613296))) (node (node (node (lf 5436219407) (lf 8781650087062056714310) (lf 5436219407) (lf 5436219407)) (lf 6376005711) (lf 9445881518900173848766) (lf 10335182874)) (node (lf 1333096278779019300) (lf 1810525) (lf 3490139) (lf 557068)) (node (lf 93091568025198314593337380) (lf 16712016073) (lf 7822203199355556839452) (lf 13288128532)) (node (lf 17114325179) (lf 1859795) (lf 7379562415175108132908) (lf 14764703812))) (node (node (lf 85232590831888008332066826) (lf 16040845519) (lf 17249018049) (lf 14765416540)) (node (lf 24741897609229) (lf 9298167940976811344028) (lf 3342703) (lf 96760244813836)) (node (lf 9076653869361316282518) (lf 13429720636300764741676) (lf 9298059818845317169180) (lf 120956614574106)) (node (lf 565315) (lf 16980549813) (lf 9298113870836938735660) (lf 129756331606096))) (node (node (lf 51131384569877) (lf 14832804051) (lf 3227941) (lf 114361222430762)) (node (lf 129754989985965) (lf 53332690051153) (lf 3383707) (lf 1153051255569743884)) (node (lf 1126004373065261234) (lf 17114718383) (lf 6346436652957855711262) (lf 15838576676)) (node (lf 14027399367) (lf 8523849851) (lf 9372080991117006307372) (lf 140753327095916)))) (node (node (node (node (lf 1171471) (lf 999913472794427434) (lf 1171471) (lf 1171471)) (lf 5436448781) (lf 139104127525053) (lf 16576233484)) (node (lf 10773132750418941878306) (lf 1117015867118911640) (lf 3162439) (lf 9529573388)) (node (lf 11879702701) (lf 134156258156770) (lf 6420241642551826022428) (lf 7674638246268285353998)) (node (lf 139101174472885) (lf 111830139851395718072385586) (lf 9150368781461153497132) (lf 140749300564016))) (node (node (lf 29139004465171) (lf 7449731143) (lf 70927023841377) (lf 1466404)) (node (lf 12416589993) (lf 68725987057749) (lf 3490145) (lf 14898937868)) (node (lf 516153) (lf 7449976939) (lf 9150368772665060474908) (lf 15838576660)) (node (lf 70922862567473) (lf 8389599349) (lf 9150449846254446313516) (lf 15972810820))) (node (node (lf 102265185861787) (lf 6510223433) (lf 3178765) (lf 15838576691)) (node (lf 59926403964941) (lf 1826911) (lf 3252619) (lf 140746078633996)) (node (lf 12953526453) (lf 16980484331) (lf 9298113862040845713436) (lf 936833390257455130)) (node (lf 11953940561512800755778) (lf 1040503) (lf 9371909854331165917228) (lf 15571058780))) (node (node (lf 14765236378) (lf 12618104422856248672278) (lf 3195179) (lf 98418102403120)) (node (lf 61026184060971) (lf 1585337444088905808) (lf 6420178592157042720796) (lf 84671925010446)) (node (lf 35738222026805) (lf 16040927441) (lf 9371720695450234617886) (lf 557098)) (node (lf 15638077641) (lf 17114833147) (lf 9298113871936450363438) (lf 108856349114404))))))
set_option maxRecDepth 524288 in
private def p13257 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x37607780df0ff903560c180dd01b61b4c06a86dc81b7036c075880281bb060c07680dd01e21b220c1c1830b8216ac0bf85b48307060c2d681870b45060e0c1818f0b4108161aa820506b91a8637480370d411aae233801c87b70f6c09e469d8d3a00dc35546a58e421b9435280370de11c86392882d006a1c82392c03900661c92012c00704820092391c0330e4522161e288849157022c41d42dd81d20d6202bc071054a015a16bc2d7041a0b72454c24f04cd0bae21582ea907f08ac41f801c881f0a94207449989320b32453c1f704cd229622f801c9147080400748a183ba1264164489f84360772423c30704cd100e12d802c86eb0f041f6432f86ea02bc1974401876a0eac057884683cf10042018216835b06b40f3489d878a0fc244dc7b708261ef244cc7ef0fe6104c3ef437386e610da440c2a31101095e1578257042d10e60de8438912b0bf413044898612225223dc47b0911225e1598064858f104416c42098412213c163489588360b4a050c097014111f623e848291270ad4049440d881a085a448c0e3067e223c43a484990920282046c4d5011a00aa447c40b0915223612c802a91170c540f048898406003a443c1fb07c122160ad83dc82ab0554089488388fa077a141c28311060cbc0f641f983f2094a441c1f907c111b6083846c90f3213c1044875862a20da436c30105a5134e05e84d290bb014c028815690af090c22d44d58056135401642d586020b5226ac1b909a91036032840d02ed21160a2809081930d1406444df8112137a41bc33f06ad0cae055811284a7094c19544db810a1d12265c25b09950eee1a58349077510b601e806b085912ee06b8345012e136a251c4a3097513be11084ee900f095401644ef84e6077223ac475041113b618a809706b621fc064440f807a01b402b4179881e05e2236c02508da0322275c097019112ae25580c889bb0d5c42d84ce8957121425544db820e032226cc0750039133e13981e08997043401644c185561d12195c32b03d512de05d80bf02ad12a612a802a891f089442b442f8022132a216c01510e905ce067817287df01ac40343e184a22172065c01701950c9e1f0832683bb075c0ee43e3802e21120f0c1d703c1077e0eb81de84d30f8c13443dd87ba0fba1f8c3dd07e10f7e1ef842e83cf0f7c21641e583b2079209bc1d903cd015e00a8056825704ac09b40258026009200ec011003910160988404847b08f411a8836890b123c24244a389da128a156c4c1055911be26c846e8943136425044a789de136a22dc4eb08b500162758004894b13ac267439f89ba0e7a156c4b705590826253820889471294104448b8952082222dc4a3041105062458140800b116c002442587ce1092229c3e708a505ee098817a88730f9c21c443387ce10ca1fac3e507e910de1f38436865f0fa4197428787d60a1a273c25b09cd0ebe1d788789077093c015445588aa21b23a2c01100d600f43a2801c906b082c10882d489ab04240ab44bd897a1352419c0110682037c265468f88560dba346c85b06ad139e087802c89bf021c0ab423d906608f411f883a89a7030c0ab4061856a022c030446189da118225cc68d0d1e055a24cc4b909a61262204c409086911f6273847c82f304c40da817882ef04c40bb44db89b60e7a238c4df08e1139e2758492896b139c25a4833906e20d41218832906f08e411b8836880b10140bb41cd82d20732440c2f9059521fe42c84c488d3123c234487d87aa108a43dc3eb07ce0bb243cc14d07720cba23ac4d308e920fe41f8358899708ac00e883f06ad102e25e84ca836f0f9c0db840a886b0f9c21a44ab8956082243bc495095921a613782d289eb21a427a44c789da131a228c1b308a2074a27bc4f709e921d6155808500ad125627684948e8b015c239845e8df711a4247849c891b13dc24644878df61d1401a86a8866b1c2401a87b486330cd418c4139890e04e2430c3e502da2182439c3e510c121c60a881d290df0804133427784ee0eea1e9c3d306c61082436c3e502da0f3c19c83f488630f5c09e4139825604e21ffc3e707fe10c2435c6b90d6e07c435d40a7814e02e2434c4f709c102e60ae83dd017111ee26c847a89cb139c27240b981720fc4271c47b09b213a2037c72900de1cca243c48709c5219e01a873890cb01b4356431987a60d8c18c83b10841218e1f283d102ca0fd2243c4ef090d102e205843490c30f3c1fa4819876a055a1ecc3d90279201e038873a827b04bc09e47fb82e6206407786d682e7035c06c86e4825b04b40b944b3900e1b2c06f87fa884f13dc259442587fe10ca190c2b300c104ee097813a863b109c1d1842482eb04c40ba41d5863a0e9419041d183aa05140e8485f8b7611142f3445388a606cc21a485d850607a242dc4c9092f137c24b40c9802e032242cc4eb08f9215e0eb845f09260774137801d10ab01a416d485385962146232884f89a612e2241c1d704460c540ef445d88ba120a426c347042d212e0eb81df0146212624d8479897a11e2423c1b902ad11fe276847e88db11b423f4845868a03fc064449f89d6127a421c34106ad210623e84eb08bd11ae275846a88e713ac239446d89da11b241fc4cb097a119a23bc4df08ed12fe127802c84ff130425f426984d209fa056c3e9015a055a1f6c3dd07d9) (ReplayFast.packedGroup 6 0x19243a4807b00ca066416d82910ff100fe00284cb09ce089401f81df11a2126c24b877908ba12bc086802d072a08cc12c82fd04c100fe06080050996139c11281d7022a0c54189863f0ef2190419f872d0fd61dc4101800f00a60e54046877b0ee610ac32480a90e92008603d81a4800b208c273822500221b9c0ef849d08d20074389877503be124c0eb87850e7a094c04b8021109600fc00247898d1a0d0419f878890470e5c41187d5006a1c4a411c4e7069e08940eb801110461c343b7878102221ce42418253012e124c24e8021109611a4002803f0039208e2738381006a1c0c36b871689cf037c27345f1806a1e020e4c1c90251139e0778764882b037c3c2410d81f6043446a8788866f1fac3b8415f825e057a0bcc823067e139a050c31511aa05e40504331882a100a0c9c15d032502a62c685cf06620cdc2f885f5015202e242bc2fb04c11bee11284d90df6133a427c31506ad0826121820888eb104c201442d863e0cf2166c84f05990d4e00882ab08ea10b2104c413067e089400881d705f20a8c0db8209098a076c1a943b3876610821a9c33f06a51c061a0868c8dfb1c0403586fc834304bc09881a086b70cfc20a8073107d0b4e039801c857b004424d8493093a102c22d846906b60af400e427785a609e413b47f985a60b6413780690ff11d7e159807b05b1192603588b9114904463eb83150edd043e088810f0f25139e40f88b90ebd10de03a8155882620fa087c111086e043c3ec876f118a1e02087c1110caa194c12d8155021e00b20aac25b0222055421b87d50406195432980e9044a192400e84e70056003c39c80c300d6137c3aa46498222055421b876f062a089442b8466886f04443eb434386860aa422d4111822207bc21b88dd04aa07a414281eb03da1e6419684a9100e191c0dc84d2886f04440f888dd0f2109b6136828682bf057c0ab411182aa23743cd81110f3a0cfc3b3831501de1a32088c25b044a139c01686490c8e1df408880df10ba1e64101800f0ece02cc21b48dd80720552401c0e101a2200a46dc06b0e7d22e612188b890ef098443b889e91af03fc1a280970955234e05580c4919f06fc3ed4857919e1e02378c33f047e116a1cfc30905b10ab6156839e8db31f7c277873c8d9f005c42b4403867e0d620aac40302aa1e4a23ec8cf093510de04b843684a711f446a415588061b3c0aa82530906126c1118315119e1b620aac4030de1054e0a98154886f0c5421b46e7862a1dd226dc34109b51b5e18a88d08d970c54071868c88071b0c12988d30d960c5420186e7067e1a340b986d68807120c24d845d11ae100a46cc04b02ad235e07d86d711ab0d0406c84ea91a7094c10d86af09060c5424d88cf0d61234619f868c83db09540f648cf8816210a466c08b00cd210e0698842919703fc1b7410f8222043c42e48c981c60d04464489183ae2242464c8c91059094e129886a918b03fc06988c4919321fc27548c788160d6a45cc01511712316064887f10e9094e12986c0905b0c54071835684a709540f781eb065a094c254882d100d134e42e84d3001d1bbe45f87d48dd71bbc0f886ea8eaf1294262472980e61ce231ec21104160b6c14782d887df0fbc31e80750ead18f61f787288597089403882cb10a2007231ac66f01ae19da165c2a500e20b2a0c0c069030218d4035863c83db0fa41f581ec918708c42d083669183230403c80750e6523063d380730e751fe600e86fb03b91fb6006800e8fd713bc37d84d885fb1fe417d87ea815b0bdc17e87ec809b1f7c03a873c801b201c08584a904aa132c06080bf001a07ac0f483af009a02b245fc1f10f9119a6333866910b922f63b887830fc6032604b80c88c8b1914321885c91771dd406b878491730aac22d485785460d1442b408d84b2023245bc13100c922d6202806491670964045802a90d30bd443448b1841a22be10a83669113082c10983668d570fac0268156834f068c02c81a68d1f090c34744ed88ba1aaa26ec0c11111136e06c84ec86bb089c26e41a587fe069216ec24306b9060e11582dc8303060c0c042838556136a128c2510505037607880dc90eb088c43a418d83620632374c1ab0dd1061e11281869117088c445489d82b6227226cc22909b11a36111868d03bd0f6e0b183da915b0d1406548a7845a0c1c454487581c621d244ac231083e2124048886d855e21b2424c2b300f60b6a244c22d091120b60dc811282f311dc240405d80ba05e221bc84903bd06de1518856834b10dc0db81b3034920061fc84188ffb0b9402443dd82ba0f72392c4f109ca0fb2390c0d70f0d1bde06c86c28dbf03bc06f88008dab1b7c37b80d90da90fde0dd843687bf0fdc1ef46e987fa0f7a372c22b003918261a0883e87c7025c1f14303855e092c18182f08b6b058c09d44d784aa1352242c36d0493121426b41f7849207dc0f545ad82c204ea1aec34506b916ae11c821b09de21dc44a4189860a06222d0c231042a0d7c16d448984920c1c45342678606099a1f8c3a504f509a6118848880930124134435d88560daa1aac0730f59064e05a84e307e1064612a81e8831b05a40e741898496099a0c2c1bd086d060e0c88193031218220bfc183030214840bf85248303060c0c081850b45036e07880da830f088c10d86f08307148c2d0818d0b59)) (q (ReplayFast.packedGroup 6 0x98403480ad0c7a04363ee88570fc9041600080d500aa00b412c80450faa03cc1088233044a040c15b804f003a0d9406e4103844a230400e846301f3125c36c40dd80d218f446040db8096024206ac203000101be037805980d601cc3a74045800a080c3f740438e820324397400180b2042c084800100aa132c021812101f6003c022865d10b9016600088bb0002016405d80bf008600b412c8211046600a402a87d50197032c39e82250fd601ac027801c8197197432d84df0eb1016600088bb00b1022620f875e80b3000439e8043001e00b412c8211041608cc014800100aa08943f587d5009e0074035807300961f7c3ac87ab0112107c44a82910ebd013e2318461092e12b40ee826f0fce1f7c13488570fe5010e00080550e5100060608055000a0004084810b0716010a022c2250022075c31986450cd2194c31f8345012e08e406b84eb09561fac22e88590542195c2338231091e007420f80730c95010e00780a90cc22172000c38b00aa00141698055000a00b412c82110416132c39f80010b3203e43f582250022075c3c387770fea1fa43f083450192192442c875b091e01ec0cc8064800303040548055000a00b412c8211041608cc0148807001e014c02784cb0fd6089400881d70cc21e1c3e587770fea198c32f87e90fc20d1404b8105020619243ad84df01620c8c000806906aa01940b880cb0902216424b848f03ba10c40cc80430b490006112801103ae007422f8463093e0d0c22d8471092e079409b82a703be077413e800107960c4402284a70266050202ac1ef00aa0e5c1c888a70fde1cf43ef88bb0dce1bea02ac05503de132c06a81090216016437740d580aa201c45f80550fa901660f682550fda07ac1d7885c80ab01640f780c1001e014c028805503da0954254880703d60f8426a81b9080202441c583a9025e0e5408f8123034e068403d842080ab0e2c0f780c1001e016426580550212042c054885d025e04c408f81230342068c034841101b607c406a40db82221a4c304867481ab18d406a40a987ca0fa41d083ad085901560f780c1001e014402c84cb005a00a4105821104b201540e281cb012202a406e810d01b607c4088c2fd01de037c3ff40dd839601940cb82d902ea044406dc6df0e0102a6186829100f621240cb806480ab07bc02c802d04b2084410582330182003c11284cb025203341ca80dd00aa01a40544055819a05dc02a81f101b61db202ac11105b2104402a80d482ef033403281990ebe04440bac1f10f961f3c3e387cd04121f12088c1110ef10376066830d05220374086c06901a9037606682db0822066403280d500aa07c406dc75300d61cda02ac2250022075c06d876f062a081426284c9081621640bc8477092e0d0404b888b0916032c051805500861caa06dc8db0ec5035611280a9803a12e43c0811110661f5a02cc1ef0182003c265838b00b207b412a84a9100e07a40f580db02120ca402581b901f20944029828d0512035442e813b08020ea421c83950246108c3c44059871607bc060800f0996014c02880dd021a042408580db072a0164015820b04220354033807d02ea02a43d441758756206206ac13102ee0eac42e4059821a132c0f780c1001e042c1c580f902460e5406e805302760144013818f00b201a406a81750302024404682af10f5035615982ce80b3036c07c8059011605d403e817f0a56097c3d24059844a036c00e80f901220acc0c6805905a2035425c87a485a30b440f3821708460d361d2834c831b063429583670f49063e265830101220acc0c78069059f019445b8177075613520c7c2b301b603e4112801d09721e940c682cf00b203520c6c52100ca1494202818f0a6104360f780c1001e0e2c0148395031a03e409440a9821a02a40f887a300e61cda3d4c211041620d443e82d8821b089400e846708160a4416d841109721f5c0868315040912e6233840b044a12e206ec38b03de030400782250996037401488c1072a063409480cd003a119c205876d0fae1e94086831506ae081419f841710711db6112801d08ce102c25cc1f10f9607c425c83150ed912e60f887cb106e1f3206ec1ef010203040078053027601441c58109021603e44608395024612e406dc0dd01b512e618e85210a4a14c40c787b10f4a12e40f88413105d1e2606a87b10f4a0d9c42f85e28ef31ce437d87d08ee7224c03240db81b6206c06b880a8e03204406b882086ab0d5439f44838ef21dcc38084828ef31c0438947738e021ca600287ee8e030e2c1cb87008e4300d43eb4701800a1f5c01a80050e29120e1c882ea86cf1ec417d87a886630e443f74313904a035c40b42fd903a035c40642eb806a1f52169c7210eed069620f823106cd021612382ab010a0baa01fc41f1185001601f81a5000a1eac11286e703be1274234801d00e61cf20dac1b50125069641184cb007e001411281a509060c5424e88d108d21ebc1698740834b208c265803f000a1da43bc872d06b60e543bd410d872e0e5440987a506622052054c7290f4900fe06e8005807e001426584e70dce23443f8403f89ce00fc05483970e021e02054c34f072e044201fc0050996139c01f83150f1100fe01f80c1000a132c273822503ae18fc3bc8641067e1cb43f587710406003c0298051011a13543b9820b0422) (ReplayFast.packedGroup 6 0x74a106c889041a22bc178412788b2074a05ec5b5033e066c44480ab005a02f4093815102c6074c1c6828a851b15bc2ad82bf0acd062e0c58800835313fc29a81a90519082e2a485050ae2156c2b6856705ce0a3c10542a787820f2c2ae428d8a6e13fc29a85430a8214f429d83cb05ce10fc1ef820b09f214fc25a87fd051a14e2105c443041503ce29885290a66148c28f852f0a160f2421e80f309c20f72147c3c3079215ca011c507004614fa145c7990e2600dc3ea428785ee1e4a13ec5690a8e15ac105c3ed09ea1ba2051c20b014509e613c82c10586183a13cc60d058a1842134c7950fa200dc38742678b1e0b142c9420d84160834178425783620242013c5590aba144c2af8449004d094e38982eb0d81094622b8862814f14a429783c30a5e147c053850a80930ba4024423d8a22155404d8526840b15442ab82bf0aa5023e0d8808e83f70f9c0d9815e83eb06bc1f480af02bd023e04781eb8ee6017a013c027077e138c1f641e983d207ac2b082e90ad507ae17382e50ac907a6281850105c614220f2c69d0d5107860f086a100721c8a0f0c6e1105200d438e41df8a5614c415f8528835b0a2c0f5828681e70ff424684f701e603fc0d641cf85460bdc0e741dd882622020e7c075043e07c413988a083930e343d6408d862a0232002c1f10009070e12d884c83830d1423641b58dce1fba0d5c3a307620c7a0d2c09d0ee9068e041883a83430d7c10b408d81de02320ccc2010209065e13c886c831f06c4049413f838604fc0e0418d8afa17d417485dc827304e444241878ff612ca0c1c1830bb615ec17485e68307060c2bc82e30afd060e17282e70bbd0236112808c8303087441b417f819e0f8a079c1ab01e50416116810482f7088426741798162194a0bbc407042d05d614482f282e30764378415d83ea0f820a2c33f030505060da8320827703a4401413788260b2a099c07510a61362096c0e101d2205a095c0e102530c5437d411182221ef2046c08d0039044607780e9100904363de86e101c61b32085c62f0d0e00cc31041098242234a02bc41b073d00f6041803d00ad041612582668207033c46b41018002120a05bc12b08f602da025c04b005503e601681b90055013602686c081e70ff409640dd84aa07aa06ac1070ce502ee1a3823104ad02d6000810e816702cc07f81010c5502ce31880fd0cf902c605880390c2902c60588627006a1852058c0010c8d02a615a88cc8147084416d408d8176118a044c231011101f607587ea80df089c23a402782ba02d2000c0270002193a013c027099600043df4027800219340134065868a1214064402780021eec00086b700021cd40608203001e014c02884d5011a01bc000807d072a1dac0778255042208ac19f876b0f661ee43e081d9086e19243db875100f601941908171004e137c3bf80b1012e22b4191847f09a20b7203ec06f000201f41ca87a106b61f0203ec0f101de2022037c00107161ef2006c1350145000600680010d5d003600684cb00021b12006c06f0002003411182210152061a006c00d097e0e5c07d80d501ba01f40f78001001e02cc36d80a181b2028203ec83b0096093c000805300f9037603780010de9035600684bf01f60e5c037800101f102a602186f2801b0004054800d01821bac03780f28153000435d80dd03de003c0298051000202a4375825500f902a606e81f103de003c029805100de00040548103062a041407d81090216035406c88d510fe20da082c0dd0002201c435410380de000431284d70dd903e637a82530db503ce07986f481bb000406e80f3862a0cfc34680d90d610376000806f0d85035630f861d02ad01f6310807c817f220c06440bb892e078203ec62309a901be000805587161b02022c5b5001d00060008055000a0e5c3f783910001010e10088a68003010c00080550089016633d80d70ce1013e330866502ad010e02180d51175010e05d80fb00aa0894265804f04b200ac045805900de010c1f784ec80df015402ec22504620abc20f83010ff1016602782590056022c05d80fb00aa089426580bf00fa016411882af03ba09bc16a404f817603ec0008055099603543ea805d03f608f4027804301f21202027c0f30216015420f804f0422085415982b100560694048817b024605241ec81a2809f08c415b8225009e1fe400e828f10a901762658055017603ec06a87d50216000405f806f005607ec11e811f01ba0174159809100fa052409d87ab024605fa06ec0bf04620adc112804f003a01a406e85a1042d0376112826f03ba103402c406f81f602fc15b82250faa08cc1088027009e007403480dd080a018c0374043826622f43f58042817f08944608133003a119c231845d092e22f4277804280b3126c24e845d08d2007402c80430e5902ee05f80bb00aa001416940cb903e035c40740bf81760e2c45d40bb805a09641088233005201540028103017e02ec06087d501961fba081c00101aa01540168259008a00a40828149028a024408180f30391040e1088233044a043400e87d502060adc027410d842201a445a80dc820b000406a8055005a09640228029020a04a41c781b1039e1f541098233044a04440d2810d095a125436c4133866e1cb2086c261015a0432088c233044a0c3c1b181df093a125c23484af003a))) (q (q (ReplayFast.packedGroup 6 0x19c181863b054a1a0a051c47f019219ca04dc071011f05e41c4868680e3042c01f86670c7e05e41c4864d009e2314321406381661a2c06a862c809f05340a58143029e013a02fc6e70d2100fe01f865a80930804423403f86fe05e2004c16307b20022013c0230d6d002e1f7809b0d7900261ed804900121af400581630b6a06740cd80270012067c01f806300be104c2e685d7018e17b202fc05f03961b1a01fc163004e16d40ce819f007e06c4038808f06a2049c065408f8016058c01f8071036204b42da819d0012067c35980b905320fac05140718b6a06740ca8001011d00fe0058163025a16d40138009033e01c401f8115014e02e40d781170c0a045c2ff85fb018f076c35b40b9822a049a053c41300bf049c0e386c6807f058c2da800b0012009c096807100be104c01f81c7038a1e7a01fc5b502c6002401f812703961b5202fc6b3027a0e840e2815f014a06740ca819f025e12dc09e83bd00be026c2b980b90a35026e43286a680e306740cf812f0532032c1f5835101461acc0e284b700e2026c35740a38236045c03880a3035e02ac0af40a381e61502014c18701c6028a013c009007e1b0a011c7b700ea1cd2004c02700460bd40968049007e16d40cd819d032a067c0b18009005204540e581c5000207ac1f780c7006a04a41cb81230e421dbc07780a682531eec44c81b50add00a60948127036206bc0144129825600cc3b387310f3604a43c7412b8e061c1c37c870902561c52094c0ef0251031e38187090e2a1c6437f80ef026d02a60638794804f008c09d812d009200fc2da819b033a06540b1812f027a0e841de8027022a071425b800102be07ac05283ef0a5e02e428540278ee21edc3f08795062a00cc01c852d0e1e1f441f780a9061605d441d40238b6a06740cd819f0046018c096800b032a009c2e485ed0ba616cc2f585e10a5a11241e4825f03160bfc13f84f2804f16d40ce819b033e008c031812d001606540be80270b8e16bc2e285cd0b960fe41e584490e4a1062013c5b5033a066c0cf802300c604b40ca802703b601243db402780c617442eb85b10baa11241e3837509ca14a4278818a804716d40cf819d0276032c011809b001201c2011c5b5033a067c09d800b0032081409680cb054e00fc0ca80bd022a071400080090c82023c038815f014a048c01381930046076c38d413b809200fc09d80ef062504ee0248770825b0f4409d40f381e6180416085fe81e70b1416185fc819709e4146406383be032c03185e481970b1416185d080e3032c03882c3057e144a065c5910b260b0428d40c1825a0302063c0330e1d030637980e30da1028e06986c880e3099c28b40638582175a024c06305660abc12b80cb0b6a067c0ce80710522028c14b829500120cf40fa802f02c616d40cd8071052a032c14b8195033e067414880630612002418382b3055e095c19e81f5027a0ef41588453051200fc06080a502a2074c08a8049035a031c0c640c183ea0fa40cd819d032a067c0be815f038a063c05e81e1044a03ca031c0710b6a06740ca81630182018c184830102e903060388301018106b638285f10d6103062da819f00e20a440ce82db0196066c01f819504ae0a5414b8289061206b408a81c50002030419e812307d20dcc09d815f077a029402480c703671ac40c6c6f70d5d031e0248019018e02e42b9856d0a0e158c2ba802306a20ba439340c78a3a143c28d85190a1a13f428a80c706a20ba441340498092063405c858d087a162a0c6c5d50b9606342f581db0f71012602485d50b9606342f581db106101261f680b909c215dc2c1858d0b0a109c02441ad80e20c2412b85b5033e067414880a302c606b40e98031835e00c20d6c22d00e216d40cd8219033e0674148803f032a05f40b18295052e0c240e981b3035e00240c780bd01e70ad4079882b090e1d84141871e81e703cc01986fc831f078435286b1031e034c0c3418f8d66063c2ce859903b6166a0c7c0fd0d3d05d60d8818f0002074a09dc1630279032e2da80710522067c0ce80a302c60c2418380cb03a606c40d7802f0515032e0388307035902f609d818680e316d40ce819f07b60b5a01fc12f02c616d40cf819d033602f40fd88b1111201c422c8291007e032c0ba81b110ba0e8409e40cb8722058c2da819f033601c409381b1111206bc0178389019506a6122835281971b04049c79900661c4a038c1630b6a02f40cf819b012606c444481af005e07140c1807106f20a2a038c5b5033e066c4448163032a067405e81fb0306024c0d881af005e08344588063038a071c1ce820303c20f6c09e83d1007e09a406586b1035201c435641a98352082c10281df018e076c2a240cb82c604f41e883db056a0fbc0d4820b040a077c08b81db01960a1c2ac4183845e21ba049c19d03f6067c0cd88b11112057c43d8183012600040e9802d06f6044a0c1c3eb0c32060c0f4865883070fac00c81830cb105d60ba830c817b02f41c881e5871606b60008252817b0f6c0b18151017a0dec0e9407180e201b40f240bd82c6054405e838d03a502f62da819b033a00fc0a88163033e0a3c1288127017a22240ca845100160a6409e83a7077a06b40fa802d051506b61ce843b111206b43ba804d05be08f413e825f0fa90ad601c80350e0d0a3e0b18151070e) (ReplayFast.packedGroup 6 0x128c0424133867e223c0c0413181da213a097c49302f504ae1a2812a825b1afc17d86c68257041c3474129882e088418a888b024e126c10388c6824f088424c888a8207040c44541259082136207fc42b01fd048e11d82370d45048603a841309b210dc23282070599034e06983d50765045618a847d1115040619f811481ff03fc08040fd80ea136442880fc82030d140bf824906dd03f61108122816f056c05b40578462015a00bc231002d03ae0da87ba819b091c0e040ad8bce16ec22085e4807b00f405680cd0fa500f601e87da819b0be43e840ad815a0bec3ee40cb8a9e153421e854a813f06f408f4067806e019a023c04703f2027c3ea406580ca00aa05dc0010f31027e04f800503f20004092406780ce1c3204fc04703f2094a023c047011300143e1404780e60de43ea400384e604d4001804680e7078c002406780ce1e4a02ec27104ea129a02cc7a5119e1e4a022c345119500861578259042d005e20e8196800b001435c8017000200d43854017800a1ae401c8790800b005c010825d008a00140934045869e097402f4021802e097443586c10d6e008402283810d8901161a786af00b21b5a010c25d069e048200bc0450042005c12e8126808b00840958016807b02b43f24021802e097402f8017043e00dc07e8039007a08c4010825b0176070c3be802b0f2e0acc0418063008a1304398404581ae1d9a010c045002e03f401e80390f321d9c10187310f3a107c11881f1043e08d40ec8021019a01743be8797068a1924031808910920bd4137887680430e1c3ce821f0f3e1df41a280d700ba1e5c21586490b9e0084031403d806e00e43ca873103e213bc0e784930f2e11cc459888d007a018a00bc0450d86015412e886b0d5e005c1bc86c0802f1adc35986c500e608c420f86b1043608d40ec817f002e120422e82a1092e12c444f886904c101ce36286c10d7a1a9c2d583870d8d011612e8045025201140f8810104ba0794361404581fa0974022812d00e602d403ec0350e2901ce03e81f1043600e43c6873101d601cc00e846308c2125c2568799113e09bc01b8231070e027c0658797055e09640d0886c80fb07c401c878d0e6201f43ca412d80721d9a022c6c303e21b041c386b50d5e1a9c09a86b3013e07440df82030c1616b4022412b83e20402094c6b7024f000419a41258f3200e436040fd8d6e00e43c74037856a1acc01b869e81c303f4070412384e60b22087c0ef01da1ad2045c0830116103c031405f80be00e401987b5021e1c3202fc79300be1e3a090c6bb0d6e1acc01b80b50d3d047e20481770869046e035801c813b056404e41178446100a08ac88b10b6038a073c0e70121019e01986ba805b019c0164111844e0772086c22309b5040e11382bc802f005c081410b84462242079c229026503c6078835a81c7088c41640e18446232206cc12106550356088810c81a70f5413d40d1837a109204fc09f0e3200043cf80390d8d027e01a86c68007000c04f40cb846e215a059c16b0165031e46080c70d4e01dc35e40c9889611142cb40c791821ad2018c1b1006102fe3ab8358816f0f142218138813b0f3404e80b6815f0fa40578156817b00cc3cd40b980661e42014c029017a1b740b986d2805302f401440a181460282059c0ab009d01261168048814f05ac0b6829c8147028c2e0843d0b7d028e22284410be502862fb85c3089617d204dc11d014101ae035806280b301640d9409180e21b0a047c62903da1942038c0d101c21d92033c0f90225018e3a5806300ce1d3406886ac80c7018c3ac406581f20242031c74900e21d6c032875d00c60df43aa406380ce018c3a6406580ce1d343a8809b0eaa08e4051875303fa1d2c07f80650646037404740a380ce1d3431b86390e9607c410d823903ae005c07f817f068a019408180bf0902117423f8325062e125c25884d1113e09841b7826b05720b841fd82ac813701c41c4875a80e301c4356408f806e1bfa038c0670e9a01c4047875d067e1b2c3a8407183de01c43ae808f811e0dfc3aa408f80ce00e43a640718ea208ac033874d10ea13342348039003a00cc3aa86ff114e0fba033c0710eaa000403386fe80e30e5c3ac4067806a1ab2031c0390d59017e08782b480b3139c169404f8372236201fc3d102ca04f2012c03f009e19b4027803f00b21a2401280d90ce5016601f808f009f009402780b100b2033c33c83890ced016602780b10eea0e24337404f804a013c07180d30cd500fe0128179072200fc02c862501b2187202cc02502f20e4401f80ef00b100fe0bc83910ce2009430d80df0cd50096012800100c6009401f83b9076a0ea40a5814302f20e5c1c88399075e10cc1fa806706361a5c34d805f0bd217bc2f58369088a167409185bc80cf05e4012839707221a5c0338063004a05e41cb862f020e19e2033c025024a047c0bc803f072e052c1da839908660e441dc83a90636017c0a183a907ea17e43018607088a1a6a031c03f00c602c434a4063804a0e5c01f8698804b00fc0bc814b004a053408984be804b00fc031803f00e21a2c04d8689067e18b4123814b02f20ed434383930866009434081f706460db426880a30cd900963cf8689067e19fc1118025098a0d5c18a866c804b076419f8013026211ac25286f1004a1a3c15080830d0a)) (q (ReplayFast.packedGroup 6 0x13a030c007015612fa028c043028e21c2024c007013e04440174029808603d200fc0430d6500560a488448023001c043802a8003001c0008007060a09640c18007002203ac0ea804900c2002c01480f50a590046003805100920184031815d071207fc1c9837f0312086400580110fc2007c3f14011854a00543de87350f661adc3df87c101aa226c00880f2802b00543bd87770e5a047c3574015854a005403387370e7e1d0411f810a80cf0a941398067011a04043624067800e1b0c04881a30e890146003804900c2018c3b387310f2a1e3c139806d054a1e641c483930f3604843cf404980fe22ac00340438002001a019c043000f012401980bd000e01441c480f0800f001c11480ef00a20384139812d01c6019c1cb8088809301240288397017901260708089020e04ac08d800701e2012407780bd044a075c05f80cd067e19240318051060e0acc06680bf00a208b403784d1025a0304071412d87260142060c24308560114060412b800e01c404440498092014208dc19900a1037e06f811a822b089c08a40a7829209b405341258856170a091c24f042d04561398114823f09cc033411b86820552074c3cf084101be0748461098e1b940a28069058d004619f841304520044037883f098a0aec0b8411784b2092c02840ad815a170422385f6822306ec08f4065849e019425f410780a20e2405e410587aa040a07fc3b707e1025e04b8050800f001c34f40f1800e1c52077c0070df100ee003803a81c7001c38c40e1800e1c22066c0070e2d03060038704817f001c38840bd800e1c4a05cc22500e20072054c24301fd003602880010019025e05a8094812701d40474051800e0142042c06b01090226003870680d701ac03bc795000200ca035c07b003e1f7c1c487e0803f001c03d87df0e1e0cfc1a784bf01f6030435e87b70ee2038c18a873b098a10bc1c984a500d61f94455801f0fb900ce003870e80270e4c3ef4007800e00d401980070d6600cc003801300ee1ac407086ae803308541a4834b06be09da009c0070d8600641c4801280bf040c0f3834c806f0e343634033800e0e5c360401f867e1a3a00dc073070e01f200cc0070069004e36080078026001c433401380260e5c003873c8027001c0198730800f017c01b8007002600cc1cb879c802700dc0038397003200dc04480330026091c00f80a90036048a044c007072e02f2009c0070912004a01bc01900261fc43f780370f76022444387e68113001c009808909121f7a044c01f0906001c10483990fe50066003801f00320e4404940198712001a009c0070066004c05c805f04020764120879d0246089400c879b067e1e641c9879f01e21e3400d8795045a0c1c08287970352018c3af8411025a045c26284a502561df200dc27301de1d9a00cc01f000e0e240494013800e0e6400983970fe5004e00382010732025c18383050112004c00c8397000d00663e487e70fbe076411484d908be1b3c3c24013800e08041cc8097060e0c1404480190036004c1cb83308027091c0038013067e0e5c3e481d90fce1f7c15188790221025e044800707220e5c3f787c90fe60cfc0ec80970fbe105421b4097800e0e5c1c887ef01e21eac19f822b045a04143f381a900c61d7c3c2841101be02fc0954089800e0e141cb87f0802f005c1dd40078066017c06e800d012e001c044805d110e026400f8107068a015425d847f09a2094c1ca868f00f9025e04a822500ba015409284bb01ae025c03d845d019a119c041801d023601a419041278392043a02fc12900bd0486209812680cf03a4090405f80be019c1c2801f06fe024a02fc06700be019c1c082ea80cf019c1bf86c0825f0fcc14f4049849a0122033c067070201ca096c0df0ef901de09186b680cf007c033400380ee000a02cc059038504a61be80468207079c21040ef83ae0cfc07783150205049606b81250975048e019878e80b308bc023403980720bba002c00500b1043e00287a481bb00143ec40d1800a195205dc0050fad02c600281f2813300143e94095800a1ed2047c0050e710216002883880fb00143ed407b800a1f42039c0050fa90176002878080ab00143b7403b800a00ea028c0050e1900e606882ec806b001435d400d8f26001601c8203001a00d40398005011e0142006c25d00ce00341c5803880a3095406e8191065a0a1401c8203016203e426940398d8200e405d8134806f00cc3cc4035806a014400f803680a30154006c05104ba02d402e800d00f9017600686c280a31ef4006c00d04ba017c006807b04ba02d402e8703000a1c4c0fc8717067e1be4443871103ae0874077831506ba1924217870f00c601a4028407b801a097403d800100bd01ee384805d806a003612e86b7016a019c09c800503f21b1419f825d0d6e02d434f8013026e1afc0eb821d0d5e0c54353800d0d7a06dc097400d8d6e04dc12e80b5024604e435f800503f21b1434f801303ae08740068395025a1b1c02e806300f6014626e80510282225a02ec2ab0109003600281f90d8a1a9c3578315067e184c30b807303ae087435a810f026204cc26284c90552129423b8497001a222c04c809500ba130c193836b08560e5436340ed81da09cc03b812882731eec12e80b5026904de4438004826b0974129406582a60192042c013067e) (q (ReplayFast.packedGroup 6 0x440038031006600e400d801300020052007c00700621b02003c02b000e00b400f802700420454017803700490036007800c803300640064005800a01aa01dc065001900e6043800c80270804006401180260042000c001001900de1c4800c806b0e0c0064023800a008a003c00701f100ce00980f680630e4c0064003800616f2017c0070fed00b600380050fc900ae00387c0804f001c3a14025800e1fca010c0070f15007e003877a8037004c015401786160032009c06d0019003e0028201010e228c084816d01de0a7c0fb80a68007000c006c095000e006c05a4003800e005c0028003001a01c404380fb001e1edc3de87350ed61364233845d11aa1dfa007c007000a00340018071001e1fdc3f080130e7d003e006800300e2003c00380050ef61dc439680138df60e4c0da400f801a000c038808701f60c5404d80050f061bec397400d800a000c35e86b7003e1b0c35386af022a1ac2001c007000605f409f849108de00ea001c0070006003407c838d01120014071810700ee105c08880d5021a027a001c005001e000c0108025002601e403680f7010e039c055802701b2020408e850a804f001c010838306fe1fca009c007000a008400987e4804b001435e86a70d861adc07686ae8043025c001c01f0032001403d8071011e1364231847108ce11e4007809500aa0474001401f800e00dc01a4019800e005e1c4838d0fe5003e00387b1024e001435a87a10f4e031c3998273011a1da2003c0070017002c00f809f01ae0222005c0710d62033c3574001800a0002003c0050876005c0058019005a01b407b802b0402021c0138029045e0e240948065000e030406c82f506c201440078217052e0a8402d804d00d6032c3dd802f00421104012402f819a03f4037402d80da01241178028804f002c1b28028804b047428e4021823a03242ca4019800a000400b400b802e01b421d8021000a005c036843b0016021c0008377005d002e0028019004a14cc00b80c70b8601b4015843b001600b4002820100ea04742c680270b9e0c642f781db009a17641c480d2801700140054025800a005c0008005002e01b4015808100fe016c0168005002e10ec00c80250bce021c131810b06be0dc402f402d814200fc0d34025800a170c226802500ee0be407040258bee170c227811d0bea11542c640198032005c036843b004300c40b480c51145006600b843b003200cc01c80a3007a1114010804304c600940368087005600b432e80b2805b0014030806d063200e42f585cb09f602440b085a90082040c094802c80830f542ea81db00821cd2021c00504c60c6401c85eb0b960184012806d0712041408185d50742076c06a81190b3e030c01580ff009e0a6a01ec0050032005c21d803901460c64019842900da16dc2df84430b7a217c131803d0712041408185b907ae076c2d1889d09d21284058403d84c60184182800500da021c01580f700b2005402d804d0a4900e6030833902da0242019c43b0676099401085bb088610fc2df88610b8100862208447088a179422a85e28033005c1008019088e110400b800f08760084149816f052e17942c385c70ba221cc08e833301aa076c2f04021800a1114223806d0876172c05185890bc6047413180d503ce0a441e985d503b617aa00cc005002e01b4007804b0852009421d8581010e03dc00c80a30b7e110c42f826303ce014c1e980af086216f419e81a50b450066002801700da00ac0438429004a10ec033803f014a168c14b85bb01e610fc11780ad01d20c740d5817d013a16f200bc043003200d404784d9002e117c07a8473011500660028019008e021200cc00500f602ec01a809301be017200bc0050876005c04c8035011e01ec15180fd0129005e01e80058066025c00283070042026409480dd061201f4006805d01520152002c231000a01940684005800a08c40324005800a00e404780430566018c1508211012a08943a28083005500160128019004204a4118810b002e015c16c83ff0009005e01c82310216025410b8021013204a406e8233001a01a405c8467097a01cc1c3807d0856011402e4005801a00e420f810f01ca0d94094807d002e001405f812501b90086012823100420abc1808113003100e611881170069005606d80150212003a00bc047083608c40bc80d10132008415780390502005a018c031017903fe012806d01ee1aac01540c580620312077c32f01de03fc097406b80d620f208bc30700c90166085805906e203ba03ac01f00ea01da02fc21300bd006610780188073045c01c406787ca019a021c0430019044e08b887a8223003407d8086818b059c05e407580ea0312017c18507ee00ba032c20101e5016603680590059010e0388034800f010c0328006805b010c01680068217048c00340218042001a002c0430009022e0458006806300c4003405980b2001a083c0430f19040602181cc81f3010c3cf404b8096001a07bc0f9000d03d64468006816b02d400340f39152001a078c04308a103be021839a81c7010c3cd40e180861e5a06ac0430f1d03360218746818b010c39840c18086044a05fc04303a102f602181d28157010c07b409f80861df2048c043018902260218766805f00bc003402b8056001a043c4bf000d01be02186e280db093c003406782de) (ReplayFast.packedGroup 3 0xb004200640018001001200840058003001a004c016801f000e00140be8027004a00ac05b4009801603540078029003a119c2058019002e1dfa002c01b002a0012000c00100220022007c023001d006600a801901d500b60198101000100ae37d800e802f005c421402980321ef200fc01f01e1001e22b8006801b00342d34027801a17ba001c00d0005009600685ea8027004c00685e080430064014401d801e005c00e401f80a60002006c019002a0752000c0190002006c00a80130019005e10c8016803700d40034017802600ea00ac031000d004e00b80068023)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13257 : (runProg 6 (evenMask 217) (s13257,get4 s13257 0) p13257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  intro h8 h16 h52 h66 h68 h80 h85 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s13257 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7493 u82 82) u85 85),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u108 (R u68 Z1862 68) 108),(R u121 Z3136 121),Z5570⟩,⟨(R (R (R Z723 u70 70) u74 74) u80 80),(R u108 Z2197 108),Z3521,Z6458⟩,⟨Z1158,(R u108 Z2462 108),Z5065,Z7060⟩,⟨Z1503,(R u120 Z2892 120),Z5316,(R (R (R Z7415 u16 16) u80 80) u85 85)⟩⟩,⟨⟨⟨(R u8 Z306 8),(R Z7609 u85 85),(R u8 Z306 8),(R u8 Z306 8)⟩,(R u37 Z1910 37),Z3205,(R (R Z6086 u52 52) u70 70)⟩,⟨(R Z906 u2 2),Z2276,Z3656,(R (R Z6891 u70 70) u98 98)⟩,⟨(R u120 Z1234 120),(R (R Z2593 u82 82) u98 98),Z5089,Z7115⟩,⟨Z1547,(R u121 Z2930 121),Z5431,(R (R (R Z7434 u16 16) u80 80) u98 98)⟩⟩,⟨⟨Z475,(R u37 Z1971 37),Z3268,(R (R (R Z6296 u16 16) u80 80) u82 82)⟩,⟨(R u68 Z1034 68),Z2342,Z3763,(R (R (R (R Z6942 u16 16) u52 52) u70 70) u80 80)⟩,⟨(R u27 Z1377 27),(R u37 Z2710 37),Z5113,(R (R (R Z7200 u16 16) u74 74) u80 80)⟩,⟨(R Z1630 u16 16),(R u57 Z2948 57),Z5462,(R (R (R Z7452 u16 16) u80 80) u98 98)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z2032 u56 56),Z3373,(R (R Z6338 u16 16) u80 80)⟩,⟨Z1107,Z2385,Z3858,(R (R Z6972 u70 70) u98 98)⟩,⟨(R u91 Z1422 91),(R u120 Z2783 120),Z5165,Z7335⟩,⟨(R Z1737 u2 2),(R u57 (R u27 Z3014 27) 57),Z5488,(R (R Z7476 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z181 66) 68),(R (R Z7512 u82 82) u98 98),(R u68 (R u66 Z181 66) 68),(R u68 (R u66 Z181 66) 68)⟩,(R u37 Z1888 37),(R u121 Z3143 121),Z5587⟩,⟨Z764,(R u108 Z2256 108),Z3568,Z6482⟩,⟨Z1180,(R u108 Z2473 108),Z5072,(R (R (R Z7072 u16 16) u80 80) u98 98)⟩,⟨Z1508,(R u120 Z2897 120),Z5324,(R (R (R Z7421 u16 16) u80 80) u85 85)⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),(R Z7644 u98 98),(R (R (R Z347 u67 67) u69 69) u72 72),(R (R (R Z347 u67 67) u69 69) u72 72)⟩,(R u37 Z1914 37),Z3211,(R (R Z6112 u16 16) u80 80)⟩,⟨(R u27 Z945 27),(R u37 Z2290 37),Z3668,(R (R Z6905 u70 70) u74 74)⟩,⟨(R Z1248 u72 72),Z2623,Z5093,(R (R (R Z7173 u16 16) u74 74) u80 80)⟩,⟨(R u27 Z1565 27),(R u121 Z2934 121),Z5440,(R (R Z7439 u16 16) u80 80)⟩⟩,⟨⟨(R u27 Z531 27),(R u101 Z1985 101),Z3276,(R (R Z6304 u16 16) u80 80)⟩,⟨Z1065,Z2351,Z3813,(R (R (R Z6946 u70 70) u82 82) u85 85)⟩,⟨(R u91 Z1381 91),(R u101 Z2732 101),Z5132,(R (R (R Z7293 u16 16) u80 80) u82 82)⟩,⟨Z1643,(R u57 Z2952 57),Z5467,(R (R (R Z7457 u16 16) u52 52) u80 80)⟩⟩,⟨⟨Z671,(R u57 Z2067 57),Z3380,(R (R Z6344 u16 16) u80 80)⟩,⟨Z1111,Z2401,Z3862,(R (R Z6993 u70 70) u98 98)⟩,⟨(R u91 Z1426 91),Z2824,Z5175,(R (R (R Z7400 u16 16) u80 80) u82 82)⟩,⟨(R (R Z1813 u67 67) u97 97),(R u121 (R u91 Z3040 91) 121),Z5494,(R (R Z7480 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z7543 u82 82),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u101 Z1895 101),Z3158,Z5841⟩,⟨(R Z773 u80 80),(R u108 Z2262 108),Z3617,(R (R Z6554 u52 52) u98 98)⟩,⟨Z1194,Z2551,Z5078,(R (R Z7077 u16 16) u80 80)⟩,⟨Z1514,(R u120 Z2901 120),Z5388,(R (R Z7425 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z7762 u98 98),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u101 Z1939 101),Z3258,Z6162⟩,⟨(R (R Z985 u67 67) u81 81),(R u101 Z2310 101),Z3694,(R (R (R (R Z6933 u16 16) u70 70) u80 80) u85 85)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u120 Z2679 120),Z5100,(R (R (R Z7190 u16 16) u74 74) u80 80)⟩,⟨(R u91 Z1585 91),(R u121 Z2939 121),Z5445,(R (R Z7443 u16 16) u80 80)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),(R u101 Z1995 101),(R u120 Z3299 120),(R (R Z6316 u16 16) u80 80)⟩,⟨Z1098,Z2375,Z3820,(R (R Z6953 u70 70) u82 82)⟩,⟨(R u91 Z1387 91),Z2771,Z5148,(R (R (R Z7297 u16 16) u80 80) u98 98)⟩,⟨(R Z1656 u80 80),(R u121 Z2976 121),Z5474,(R (R Z7462 u16 16) u80 80)⟩⟩,⟨⟨Z680,Z2126,Z3415,(R Z6390 u82 82)⟩,⟨Z1115,Z2432,Z3876,(R Z7013 u70 70)⟩,⟨Z1447,(R u120 Z2836 120),Z5182,(R (R (R Z7405 u16 16) u80 80) u82 82)⟩,⟨Z1819,(R (R Z3076 u44 44) u52 52),Z5502,(R (R (R Z7484 u16 16) u52 52) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u8 Z261 8),(R Z7575 u85 85),(R u8 Z261 8),(R u8 Z261 8)⟩,Z1905,Z3181,(R (R (R Z6044 u16 16) u70 70) u80 80)⟩,⟨(R u1 Z840 1),(R u108 Z2270 108),Z3637,(R Z6694 u52 52)⟩,⟨(R u8 Z1209 8),(R Z2588 u98 98),Z5082,(R (R Z7081 u16 16) u80 80)⟩,⟨Z1535,(R u120 Z2905 120),Z5421,(R (R (R Z7430 u16 16) u52 52) u80 80)⟩⟩,⟨⟨⟨(R u8 Z369 8),Z7806,(R u8 Z369 8),(R u8 Z369 8)⟩,(R u37 Z1961 37),Z3263,(R (R Z6235 u16 16) u80 80)⟩,⟨(R (R Z1014 u4 4) u52 52),Z2330,Z3746,(R (R (R Z6937 u16 16) u70 70) u80 80)⟩,⟨Z1330,(R u120 Z2691 120),Z5107,(R (R (R Z7194 u16 16) u74 74) u80 80)⟩,⟨(R u91 Z1596 91),(R u121 Z2943 121),Z5455,(R (R (R Z7448 u16 16) u80 80) u98 98)⟩⟩,⟨⟨Z647,(R u101 Z1999 101),(R u120 Z3310 120),(R (R Z6332 u16 16) u80 80)⟩,⟨Z1102,Z2379,Z3830,(R (R Z6963 u70 70) u85 85)⟩,⟨(R u27 Z1396 27),(R Z2777 u56 56),Z5158,(R (R (R Z7303 u16 16) u52 52) u80 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u121 Z2981 121),Z5480,(R (R Z7466 u16 16) u80 80)⟩⟩,⟨⟨Z691,(R u108 Z2155 108),Z3495,(R (R Z6434 u52 52) u85 85)⟩,⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z2438,Z3883,(R (R (R Z7038 u16 16) u74 74) u80 80)⟩,⟨Z1496,(R u120 Z2886 120),Z5214,(R (R (R Z7409 u16 16) u80 80) u82 82)⟩,⟨(R u108 Z1852 108),(R u57 Z3112 57),Z5536,(R (R Z7488 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z7498 u82 82) u85 85),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u108 (R u68 Z1864 68) 108),(R u121 Z3137 121),Z5574⟩,⟨Z724,(R u108 Z2201 108),Z3524,Z6470⟩,⟨Z1161,Z2463,Z5066,(R (R (R Z7068 u16 16) u80 80) u82 82)⟩,⟨Z1504,(R u120 Z2893 120),Z5318,(R (R (R Z7417 u16 16) u80 80) u85 85)⟩⟩,⟨⟨⟨(R u8 Z308 8),(R Z7610 u85 85),(R u8 Z308 8),(R u8 Z308 8)⟩,(R u37 Z1911 37),Z3206,(R (R Z6088 u52 52) u70 70)⟩,⟨(R Z908 u2 2),(R u37 Z2278 37),Z3661,(R Z6896 u70 70)⟩,⟨(R u120 Z1236 120),Z2594,Z5090,(R Z7129 u98 98)⟩,⟨Z1548,(R u121 Z2931 121),Z5432,(R (R Z7435 u16 16) u80 80)⟩⟩,⟨⟨Z478,(R u37 Z1972 37),Z3270,(R (R (R Z6298 u16 16) u80 80) u85 85)⟩,⟨(R u68 Z1035 68),Z2345,Z3786,(R (R (R Z6943 u16 16) u70 70) u80 80)⟩,⟨(R u91 Z1378 91),(R u37 Z2714 37),Z5114,(R (R (R Z7201 u16 16) u74 74) u80 80)⟩,⟨(R Z1632 u16 16),(R u57 Z2949 57),Z5463,(R (R Z7453 u16 16) u80 80)⟩⟩,⟨⟨(R Z668 u69 69),(R u120 Z2051 120),Z3375,(R (R Z6339 u16 16) u80 80)⟩,⟨Z1108,Z2388,Z3859,(R (R Z6978 u52 52) u70 70)⟩,⟨(R u91 Z1423 91),(R u120 Z2790 120),Z5169,Z7374⟩,⟨Z1765,(R u57 (R u27 Z3015 27) 57),Z5491,(R (R Z7477 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z182 66) 68),(R Z7519 u82 82),(R u68 (R u66 Z182 66) 68),(R u68 (R u66 Z182 66) 68)⟩,(R u101 Z1889 101),(R u121 Z3144 121),Z5598⟩,⟨Z765,(R u108 Z2258 108),Z3574,Z6486⟩,⟨Z1182,(R u108 Z2478 108),Z5073,(R (R Z7073 u16 16) u80 80)⟩,⟨Z1510,(R u120 Z2898 120),Z5325,(R (R (R Z7422 u16 16) u80 80) u85 85)⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),Z7662,(R (R (R Z348 u67 67) u69 69) u72 72),(R (R (R Z348 u67 67) u69 69) u72 72)⟩,(R u37 Z1915 37),Z3219,(R Z6118 u85 85)⟩,⟨(R u91 Z967 91),(R u37 Z2291 37),Z3670,(R (R Z6909 u70 70) u74 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2626,Z5095,(R Z7180 u74 74)⟩,⟨(R u27 Z1566 27),(R u121 Z2935 121),Z5441,(R (R (R Z7440 u16 16) u52 52) u80 80)⟩⟩,⟨⟨(R u91 Z544 91),(R u101 Z1986 101),Z3277,(R (R Z6306 u16 16) u80 80)⟩,⟨Z1067,Z2353,Z3816,(R (R Z6947 u70 70) u82 82)⟩,⟨(R u91 Z1383 91),(R u101 Z2734 101),Z5145,(R (R (R Z7294 u16 16) u80 80) u85 85)⟩,⟨Z1647,(R u57 Z2954 57),Z5470,(R (R Z7458 u16 16) u80 80)⟩⟩,⟨⟨Z676,(R u57 Z2070 57),Z3382,(R (R Z6350 u82 82) u85 85)⟩,⟨Z1112,Z2406,Z3866,(R (R Z7005 u52 52) u70 70)⟩,⟨(R u91 Z1428 91),(R Z2827 u56 56),Z5177,(R (R (R (R Z7401 u16 16) u80 80) u82 82) u98 98)⟩,⟨(R (R Z1814 u67 67) u97 97),(R u121 (R u91 Z3041 91) 121),Z5496,(R (R Z7481 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z7544 u82 82),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u101 Z1896 101),Z3172,(R (R (R Z6041 u16 16) u70 70) u80 80)⟩,⟨(R Z775 u80 80),(R u108 Z2265 108),Z3632,Z6590⟩,⟨(R Z1196 u85 85),Z2558,Z5079,(R (R (R Z7078 u16 16) u52 52) u80 80)⟩,⟨Z1517,(R u120 Z2902 120),Z5401,(R (R Z7426 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u8 Z356 8),Z7771,(R u8 Z356 8),(R u8 Z356 8)⟩,Z1958,Z3259,(R (R (R Z6174 u16 16) u74 74) u80 80)⟩,⟨Z989,(R u101 Z2311 101),Z3716,(R (R (R Z6934 u16 16) u70 70) u80 80)⟩,⟨Z1321,(R u120 Z2684 120),Z5101,(R (R (R Z7191 u16 16) u74 74) u80 80)⟩,⟨(R u91 Z1586 91),(R u121 Z2940 121),Z5448,(R (R (R Z7444 u16 16) u80 80) u98 98)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),(R u101 Z1996 101),Z3300,(R (R Z6318 u16 16) u80 80)⟩,⟨Z1099,Z2376,Z3823,(R (R Z6956 u70 70) u82 82)⟩,⟨(R u91 Z1388 91),(R Z2774 u56 56),Z5150,(R (R Z7298 u16 16) u80 80)⟩,⟨(R Z1657 u80 80),(R u121 Z2977 121),Z5475,(R (R Z7463 u16 16) u80 80)⟩⟩,⟨⟨Z688,Z2135,Z3441,(R Z6402 u85 85)⟩,⟨Z1136,Z2434,Z3878,(R Z7024 u70 70)⟩,⟨Z1469,(R u120 Z2837 120),Z5190,(R (R (R Z7406 u16 16) u80 80) u82 82)⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),(R u108 Z3097 108),Z5506,(R (R (R Z7485 u16 16) u52 52) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u8 Z263 8),(R Z7585 u85 85),(R u8 Z263 8),(R u8 Z263 8)⟩,(R u37 Z1906 37),Z3198,(R (R Z6046 u70 70) u82 82)⟩,⟨Z896,(R u108 Z2273 108),Z3639,(R Z6698 u52 52)⟩,⟨(R u8 Z1213 8),(R Z2589 u82 82),Z5086,(R (R Z7085 u82 82) u98 98)⟩,⟨Z1537,(R u120 Z2907 120),Z5422,(R (R Z7431 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R u8 (R Z378 u4 4) 8) u16 16),Z7810,(R (R u8 (R Z378 u4 4) 8) u16 16),(R (R u8 (R Z378 u4 4) 8) u16 16)⟩,(R u37 Z1962 37),Z3264,Z6246⟩,⟨(R u68 Z1021 68),Z2333,Z3752,(R (R (R Z6938 u16 16) u70 70) u80 80)⟩,⟨(R (R Z1354 u74 74) u82 82),(R u120 Z2692 120),Z5108,(R (R (R Z7196 u16 16) u74 74) u80 80)⟩,⟨(R u91 Z1597 91),(R u121 Z2945 121),Z5457,(R (R (R (R Z7449 u16 16) u52 52) u80 80) u98 98)⟩⟩,⟨⟨Z648,(R u101 Z2000 101),Z3317,(R (R (R Z6334 u16 16) u52 52) u80 80)⟩,⟨Z1103,Z2380,Z3835,(R (R (R Z6967 u52 52) u70 70) u85 85)⟩,⟨(R u27 Z1398 27),Z2778,Z5159,(R (R Z7304 u16 16) u80 80)⟩,⟨Z1726,(R u121 Z2982 121),Z5481,(R (R Z7467 u16 16) u80 80)⟩⟩,⟨⟨Z707,(R (R Z2168 u74 74) u98 98),Z3512,(R Z6438 u85 85)⟩,⟨Z1148,Z2443,Z4963,(R Z7041 u74 74)⟩,⟨(R Z1499 u85 85),(R u120 Z2887 120),Z5215,(R (R (R Z7410 u16 16) u80 80) u82 82)⟩,⟨(R u108 (R u68 Z1853 68) 108),(R u57 Z3117 57),Z5549,(R (R Z7489 u82 82) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z7502 u82 82) u98 98),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u37 Z1876 37),(R u121 Z3138 121),Z5575⟩,⟨Z739,(R u108 Z2205 108),Z3525,Z6474⟩,⟨Z1163,(R u108 Z2466 108),Z5067,(R (R (R Z7069 u16 16) u80 80) u85 85)⟩,⟨Z1506,(R u120 Z2895 120),Z5319,(R (R (R (R Z7419 u16 16) u52 52) u80 80) u85 85)⟩⟩,⟨⟨⟨Z326,(R Z7620 u85 85),Z326,Z326⟩,(R u37 Z1912 37),Z3208,(R Z6090 u70 70)⟩,⟨Z936,(R u37 Z2285 37),Z3663,(R Z6898 u70 70)⟩,⟨(R u120 Z1242 120),Z2606,Z5091,Z7149⟩,⟨Z1550,(R u121 Z2932 121),Z5433,(R (R Z7436 u16 16) u80 80)⟩⟩,⟨⟨(R Z480 u2 2),(R u37 Z1973 37),Z3271,(R (R (R Z6300 u16 16) u80 80) u85 85)⟩,⟨(R Z1037 u82 82),Z2348,Z3810,(R (R (R Z6944 u16 16) u70 70) u80 80)⟩,⟨(R u91 Z1379 91),(R u37 Z2716 37),Z5129,(R Z7230 u74 74)⟩,⟨Z1634,(R u57 Z2950 57),Z5464,(R (R Z7455 u16 16) u80 80)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R u120 Z2054 120),Z3376,(R (R Z6340 u16 16) u80 80)⟩,⟨Z1109,Z2389,Z3860,(R Z6979 u70 70)⟩,⟨(R u91 Z1424 91),(R u120 Z2794 120),Z5171,(R (R (R (R Z7398 u16 16) u80 80) u82 82) u85 85)⟩,⟨Z1786,(R u121 (R u91 Z3029 91) 121),Z5492,(R (R Z7478 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z183 66) 68),(R Z7536 u82 82),(R u68 (R u66 Z183 66) 68),(R u68 (R u66 Z183 66) 68)⟩,(R u101 Z1891 101),(R u121 Z3149 121),Z5796⟩,⟨Z768,(R u108 Z2259 108),Z3589,Z6510⟩,⟨Z1184,(R Z2485 u80 80),Z5074,(R (R Z7074 u16 16) u80 80)⟩,⟨Z1512,(R u120 Z2899 120),Z5326,(R (R Z7423 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),Z7664,(R (R (R Z349 u67 67) u69 69) u72 72),(R (R (R Z349 u67 67) u69 69) u72 72)⟩,(R u101 Z1933 101),Z3233,Z6122⟩,⟨(R u91 Z971 91),Z2299,Z3690,(R (R (R Z6917 u16 16) u70 70) u80 80)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z2630,Z5096,(R (R (R (R Z7188 u16 16) u74 74) u80 80) u82 82)⟩,⟨(R u27 Z1571 27),(R u121 Z2936 121),Z5443,(R (R Z7441 u16 16) u80 80)⟩⟩,⟨⟨(R u91 Z557 91),(R u101 Z1987 101),Z3280,(R (R (R Z6310 u16 16) u80 80) u98 98)⟩,⟨Z1095,Z2354,Z3817,(R (R (R Z6949 u70 70) u82 82) u98 98)⟩,⟨(R u91 Z1384 91),(R Z2748 u85 85),Z5146,(R (R Z7295 u16 16) u80 80)⟩,⟨(R Z1653 u80 80),(R u57 Z2955 57),Z5471,(R (R Z7459 u16 16) u80 80)⟩⟩,⟨⟨Z678,(R u121 Z2093 121),Z3384,(R Z6354 u82 82)⟩,⟨Z1113,Z2429,Z3868,(R Z7006 u70 70)⟩,⟨(R u91 Z1429 91),(R Z2829 u56 56),Z5180,(R (R (R Z7402 u16 16) u80 80) u82 82)⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z3073 u44 44) u52 52),Z5497,(R (R Z7482 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z7545 u82 82),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u101 Z1901 101),Z3173,(R (R (R Z6042 u16 16) u70 70) u80 80)⟩,⟨(R u1 Z833 1),(R u108 Z2267 108),Z3633,Z6622⟩,⟨Z1201,Z2560,Z5080,(R (R Z7079 u16 16) u80 80)⟩,⟨Z1527,(R u120 Z2903 120),Z5415,(R (R Z7428 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u8 Z357 8),Z7774,(R u8 Z357 8),(R u8 Z357 8)⟩,(R u37 Z1959 37),Z3260,(R Z6190 u74 74)⟩,⟨(R Z1011 u52 52),(R u101 Z2317 101),Z3719,(R (R (R Z6935 u16 16) u70 70) u80 80)⟩,⟨Z1324,(R u120 Z2686 120),Z5103,(R (R (R (R Z7192 u16 16) u74 74) u80 80) u98 98)⟩,⟨(R u91 Z1591 91),(R u121 Z2941 121),Z5452,(R (R (R Z7445 u16 16) u80 80) u98 98)⟩⟩,⟨⟨Z628,(R u101 Z1997 101),(R u120 Z3301 120),(R (R Z6320 u16 16) u80 80)⟩,⟨Z1100,Z2377,Z3824,(R (R Z6958 u70 70) u82 82)⟩,⟨(R u91 Z1390 91),(R Z2775 u56 56),Z5151,(R (R Z7299 u16 16) u80 80)⟩,⟨(R Z1658 u80 80),(R u121 Z2978 121),Z5478,(R (R (R Z7464 u16 16) u52 52) u80 80)⟩⟩,⟨⟨Z689,Z2137,Z3446,(R Z6414 u85 85)⟩,⟨(R (R (R Z1144 u70 70) u82 82) u85 85),Z2435,Z3880,(R (R Z7031 u52 52) u70 70)⟩,⟨(R Z1494 u85 85),(R u120 Z2839 120),Z5191,(R (R (R (R Z7407 u16 16) u52 52) u80 80) u82 82)⟩,⟨(R u108 Z1849 108),Z3100,Z5507,(R (R Z7486 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R Z272 u2 2),(R Z7602 u85 85),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u37 Z1908 37),Z3201,(R (R Z6050 u70 70) u85 85)⟩,⟨Z898,(R u108 Z2274 108),Z3641,(R (R Z6884 u70 70) u74 74)⟩,⟨(R u8 Z1218 8),(R (R Z2590 u82 82) u98 98),Z5087,(R Z7108 u98 98)⟩,⟨Z1538,(R u120 Z2910 120),Z5425,(R (R Z7432 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z7838 u52 52),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u37 Z1969 37),Z3265,Z6250⟩,⟨(R u68 Z1025 68),Z2339,Z3756,(R (R (R Z6940 u16 16) u70 70) u80 80)⟩,⟨(R (R Z1357 u74 74) u82 82),Z2697,Z5109,(R (R (R (R Z7198 u16 16) u52 52) u74 74) u80 80)⟩,⟨(R u91 Z1598 91),Z2946,Z5458,(R (R (R Z7450 u16 16) u80 80) u98 98)⟩⟩,⟨⟨Z660,Z2011,Z3326,(R (R (R Z6336 u16 16) u52 52) u80 80)⟩,⟨Z1104,Z2381,Z3840,(R (R Z6968 u70 70) u85 85)⟩,⟨(R u27 Z1403 27),(R Z2779 u56 56),Z5162,(R (R Z7305 u16 16) u80 80)⟩,⟨(R Z1734 u2 2),(R u57 (R u27 Z3003 27) 57),Z5485,(R (R Z7474 u16 16) u80 80)⟩⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u80 80),Z2188,Z3517,(R Z6442 u85 85)⟩,⟨Z1151,Z2449,Z5057,(R Z7045 u74 74)⟩,⟨Z1500,(R u120 Z2888 120),Z5219,(R (R (R Z7411 u16 16) u80 80) u85 85)⟩,⟨(R u68 Z1854 68),(R u57 Z3118 57),Z5552,(R (R Z7490 u82 82) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z101 1),(R Z7509 u82 82),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u37 Z1885 37),(R u121 Z3142 121),Z5576⟩,⟨Z761,Z2222,Z3564,(R Z6478 u52 52)⟩,⟨Z1164,(R u108 Z2472 108),Z5070,(R (R Z7070 u16 16) u80 80)⟩,⟨Z1507,(R u120 Z2896 120),Z5320,(R (R (R Z7420 u16 16) u80 80) u85 85)⟩⟩,⟨⟨⟨Z346,(R Z7624 u85 85),Z346,Z346⟩,(R u37 Z1913 37),Z3210,(R (R Z6110 u16 16) u80 80)⟩,⟨(R u27 Z941 27),(R u37 Z2287 37),Z3666,(R (R (R (R Z6902 u16 16) u70 70) u74 74) u80 80)⟩,⟨(R u120 Z1245 120),(R Z2618 u52 52),Z5092,Z7164⟩,⟨Z1552,(R u121 Z2933 121),Z5437,(R (R Z7438 u16 16) u80 80)⟩⟩,⟨⟨(R Z484 u2 2),(R u37 Z1974 37),Z3274,(R (R Z6302 u16 16) u80 80)⟩,⟨Z1044,Z2350,Z3811,(R (R (R Z6945 u16 16) u70 70) u80 80)⟩,⟨(R u91 Z1380 91),(R u101 Z2729 101),Z5131,(R (R Z7234 u52 52) u74 74)⟩,⟨Z1636,(R u57 Z2951 57),Z5466,(R (R Z7456 u16 16) u80 80)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z2059 u72 72),Z3378,(R (R Z6342 u16 16) u80 80)⟩,⟨Z1110,Z2392,Z3861,(R Z6980 u70 70)⟩,⟨(R u91 Z1425 91),Z2804,Z5172,(R (R (R Z7399 u16 16) u80 80) u82 82)⟩,⟨Z1788,(R u121 (R u91 Z3038 91) 121),Z5493,(R (R (R Z7479 u16 16) u52 52) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u72 72),(R Z7541 u82 82),(R (R u68 (R Z192 u67 67) 68) u72 72),(R (R u68 (R Z192 u67 67) 68) u72 72)⟩,(R u101 Z1892 101),(R u121 Z3150 121),Z5805⟩,⟨(R Z771 u80 80),(R u108 Z2260 108),Z3613,Z6512⟩,⟨Z1193,Z2541,Z5076,(R (R Z7076 u16 16) u80 80)⟩,⟨Z1513,(R u120 Z2900 120),Z5383,(R (R (R Z7424 u16 16) u80 80) u98 98)⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z7702,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,(R u101 Z1934 101),Z3234,(R Z6154 u52 52)⟩,⟨(R u91 Z980 91),(R u101 Z2304 101),Z3691,(R (R (R (R Z6932 u16 16) u70 70) u80 80) u82 82)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2642,Z5099,(R (R (R (R Z7189 u16 16) u74 74) u80 80) u85 85)⟩,⟨(R u91 Z1584 91),(R u121 Z2938 121),Z5444,(R (R Z7442 u16 16) u80 80)⟩⟩,⟨⟨Z565,(R u101 Z1988 101),Z3283,(R (R (R Z6312 u16 16) u80 80) u98 98)⟩,⟨Z1096,Z2371,Z3818,(R (R Z6951 u70 70) u82 82)⟩,⟨(R u91 Z1385 91),Z2753,Z5147,(R (R Z7296 u16 16) u80 80)⟩,⟨(R Z1655 u80 80),(R u121 Z2973 121),Z5472,(R (R Z7460 u16 16) u80 80)⟩⟩,⟨⟨Z679,Z2117,Z3395,(R Z6370 u82 82)⟩,⟨Z1114,Z2430,Z3875,(R (R Z7012 u52 52) u70 70)⟩,⟨(R u91 Z1430 91),(R Z2830 u56 56),Z5181,(R (R (R Z7403 u16 16) u80 80) u82 82)⟩,⟨Z1818,(R Z3074 u52 52),Z5498,(R (R (R Z7483 u16 16) u52 52) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R Z7554 u82 82),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3178,(R (R (R Z6043 u16 16) u70 70) u80 80)⟩,⟨(R u1 Z836 1),(R u108 Z2268 108),Z3635,(R Z6690 u52 52)⟩,⟨(R u8 Z1204 8),Z2561,Z5081,(R (R Z7080 u16 16) u80 80)⟩,⟨Z1530,(R u120 Z2904 120),Z5417,(R (R Z7429 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u8 Z363 8),Z7789,(R u8 Z363 8),(R u8 Z363 8)⟩,(R u37 Z1960 37),Z3262,(R (R Z6233 u16 16) u80 80)⟩,⟨(R (R Z1013 u4 4) u52 52),Z2329,Z3739,(R (R (R (R Z6936 u16 16) u70 70) u80 80) u98 98)⟩,⟨Z1329,(R u120 Z2690 120),Z5106,(R (R (R Z7193 u16 16) u74 74) u80 80)⟩,⟨(R u91 Z1592 91),(R u121 Z2942 121),Z5454,(R (R (R Z7447 u16 16) u80 80) u98 98)⟩⟩,⟨⟨Z640,(R u101 Z1998 101),(R u120 Z3308 120),(R (R Z6326 u16 16) u80 80)⟩,⟨Z1101,Z2378,Z3825,(R (R Z6959 u70 70) u85 85)⟩,⟨(R u91 Z1393 91),(R Z2776 u56 56),Z5155,(R (R Z7301 u16 16) u80 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u121 Z2979 121),Z5479,(R (R Z7465 u16 16) u80 80)⟩⟩,⟨⟨Z690,(R u108 Z2144 108),Z3491,(R Z6418 u85 85)⟩,⟨(R (R Z1145 u70 70) u85 85),Z2437,Z3881,(R Z7035 u70 70)⟩,⟨(R Z1495 u85 85),(R u120 Z2841 120),Z5193,(R (R (R Z7408 u16 16) u80 80) u82 82)⟩,⟨(R u68 Z1851 68),(R u57 Z3106 57),Z5508,(R (R Z7487 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨Z300,(R Z7607 u85 85),Z300,Z300⟩,(R u37 Z1909 37),Z3204,(R (R Z6052 u70 70) u85 85)⟩,⟨(R Z904 u2 2),(R u108 Z2275 108),Z3642,(R (R (R Z6886 u16 16) u70 70) u80 80)⟩,⟨(R u120 Z1231 120),(R (R Z2592 u82 82) u98 98),Z5088,Z7110⟩,⟨Z1539,(R u57 Z2929 57),Z5428,(R (R Z7433 u16 16) u80 80)⟩⟩,⟨⟨Z465,(R u37 Z1970 37),Z3267,(R (R (R Z6294 u16 16) u80 80) u82 82)⟩,⟨(R u68 Z1032 68),Z2341,Z3762,(R (R (R Z6941 u16 16) u70 70) u80 80)⟩,⟨(R u27 Z1363 27),(R u37 Z2703 37),Z5112,(R (R (R Z7199 u16 16) u74 74) u80 80)⟩,⟨Z1621,(R u57 Z2947 57),Z5461,(R (R (R Z7451 u16 16) u80 80) u98 98)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R u8 Z2029 8),Z3372,(R (R Z6337 u16 16) u80 80)⟩,⟨Z1105,Z2382,Z3854,(R (R Z6970 u70 70) u85 85)⟩,⟨(R u91 Z1421 91),(R u120 Z2781 120),Z5163,(R Z7324 u85 85)⟩,⟨(R Z1735 u2 2),(R u57 (R u27 Z3012 27) 57),Z5487,(R (R (R Z7475 u16 16) u52 52) u80 80)⟩⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u80 80),(R Z2193 u44 44),Z3519,(R Z6454 u98 98)⟩,⟨Z1152,(R (R Z2461 u16 16) u44 44),Z5059,(R (R Z7053 u16 16) u80 80)⟩,⟨Z1501,(R u120 Z2891 120),Z5221,(R (R (R (R Z7413 u16 16) u80 80) u85 85) u98 98)⟩,⟨(R u108 Z1861 108),(R u121 Z3132 121),Z5557,(R (R Z7492 u82 82) u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13257 ok13257)
