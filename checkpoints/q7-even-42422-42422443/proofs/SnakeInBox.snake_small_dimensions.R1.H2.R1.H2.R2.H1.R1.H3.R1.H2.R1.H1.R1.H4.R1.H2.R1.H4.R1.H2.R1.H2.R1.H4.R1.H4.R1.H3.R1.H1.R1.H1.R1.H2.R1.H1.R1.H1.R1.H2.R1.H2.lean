import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s33188 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522869) (lf 57349) (lf 57349)) (node (lf 55528894308389) (lf 1135014320561684532) (lf 55528894308389) (lf 55528894308389)) (node (lf 963880284776317062) (lf 9150593952646429409308) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 61029808136231) (lf 8191345238716696985614) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 900803497552822404) (lf 3359079) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11879686285) (lf 1144030866671910996) (lf 11879686285) (lf 11879686285)) (node (lf 1080987069898653896) (lf 9372026978707803340900) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 140203907735727) (lf 107762877497376) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429642899) (lf 15301959780) (lf 14429642899) (lf 14429642899)) (node (lf 1515701) (lf 102265050841116) (lf 1515701) (lf 1515701)) (node (lf 15101239449) (lf 8191237149027105013768) (lf 15101239449) (lf 15101239449)) (node (lf 206716307144760) (lf 8707854084876131860516) (lf 206716307144760) (lf 206716307144760))) (node (node (lf 18144022454287) (lf 1080950781316562974) (lf 18144022454287) (lf 18144022454287)) (node (lf 1135012671697354924) (lf 117661166649416) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 140202833862871) (lf 96766418878476) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162371) (lf 8781713125362212110384) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597575) (lf 3440961) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 900827140743299136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 936859236700815496) (lf 8855446048566051340318) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040960235) (lf 6493992588950267789338) (lf 16040960235) (lf 16040960235))) (node (node (lf 774704907278172292) (lf 3482023) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97318524477583) (lf 1080987065200279648) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132995625029) (lf 8781280757807751200776) (lf 51132995625029) (lf 51132995625029)) (node (lf 7584194641) (lf 8191237162221244547104) (lf 7584194641) (lf 7584194641))) (node (node (lf 12416458905) (lf 878297595049787416) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 131951999451166) (lf 1515577) (lf 1515577)) (node (lf 6241869907) (lf 130851011411976) (lf 6241869907) (lf 6241869907)) (node (lf 9372081034554964132026) (lf 114362363281476) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122608365609119) (lf 1026913083346157608) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114341567) (lf 125359358771296) (lf 17114341567) (lf 17114341567)) (node (lf 6510321745) (lf 8191345237617185357836) (lf 6510321745) (lf 6510321745)) (node (lf 3293453) (lf 8707863109667572662340) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074084997) (lf 3178833) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 954873081494143048) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832771277) (lf 9298239972726016966702) (lf 14832771277) (lf 14832771277)) (node (lf 139104396091627) (lf 8191147086930162090010) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1234031379621265427) (lf 3539325) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 62125695688745) (lf 1144039662764933220) (lf 62125695688745) (lf 62125695688745)) (node (lf 2007253) (lf 7231844327605877866504) (lf 2007253) (lf 2007253)) (node (lf 1007699) (lf 129753110380576) (lf 1007699) (lf 1007699))) (node (node (lf 6862900449933387776138) (lf 1116999920173121560) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526425) (lf 139649252048936) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029675162) (lf 84671790792716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093884496544365527102) (lf 1802332) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 53328528793629) (lf 1080958477897957420) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953526449) (lf 8855446045267516456984) (lf 12953526449) (lf 12953526449)) (node (lf 6913040483) (lf 7305631307199385174030) (lf 6913040483) (lf 6913040483)) (node (lf 3195163) (lf 129755660517446) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11208302727) (lf 3178845) (lf 11208302727) (lf 11208302727)) (node (lf 101716705222793) (lf 1144024265844047944) (lf 101716705222793) (lf 101716705222793)) (node (lf 5302181903) (lf 9298167929425630068808) (lf 5302181903) (lf 5302181903)) (node (lf 62129856929895) (lf 8707800036183045177370) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 954848893111255172) (lf 11678081070) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 132503030833321) (lf 1144050654123114616) (lf 132503030833321) (lf 132503030833321)) (node (lf 122609976631495) (lf 114358336749576) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566549) (lf 8781442902787499622436) (lf 8389566549) (lf 8389566549))) (node (node (lf 10537361549) (lf 1134992877333479452) (lf 10537361549) (lf 10537361549)) (node (lf 16980123835) (lf 131953073193006) (lf 16980123835) (lf 16980123835)) (node (lf 9298167940976811344028) (lf 7231862344203410636812) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8523751521) (lf 108863462883376) (lf 8523751521) (lf 8523751521))) (node (node (lf 123708011454617) (lf 1080971124630487086) (lf 123708011454617) (lf 123708011454617)) (node (lf 11953940565910645915652) (lf 7379481341585722294300) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13134604253569890156580) (lf 8117360104038119899150) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3424553) (lf 129757136912476) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 286727) (lf 3473719) (lf 286727) (lf 286727)) (node (lf 99517145063587) (lf 900822189384204346) (lf 99517145063587) (lf 99517145063587)) (node (lf 1646665) (lf 9150666010240467468316) (lf 1646665) (lf 1646665)) (node (lf 131407143526599) (lf 122055320911886) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 900812294652502148) (lf 3506535) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 15906218149) (lf 1026938375871692886) (lf 15906218149) (lf 15906218149)) (node (lf 131956429430984) (lf 9372063014101892137072) (lf 131956429430984) (lf 131956429430984)) (node (lf 1144046262788374758) (lf 122056528871456) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7895918115861830975622) (lf 16107044875) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2007221) (lf 125354795368476) (lf 2007221) (lf 2007221)) (node (lf 16711950537) (lf 108860778528776) (lf 16711950537) (lf 16711950537)) (node (lf 8389615707) (lf 129753378816036) (lf 8389615707) (lf 8389615707))) (node (node (lf 52228882882575) (lf 1144001176099864606) (lf 52228882882575) (lf 52228882882575)) (node (lf 1135012671294636188) (lf 136352864600136) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 1144037465621479638) (lf 7674728317161321299980) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3449251) (lf 108864805060676) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 3227973) (lf 1335443) (lf 1335443)) (node (lf 6912548903) (lf 1008911878976176192) (lf 6912548903) (lf 6912548903)) (node (lf 12175328519692063621130) (lf 9372026945722454507560) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16846282987) (lf 96767358402586) (lf 16846282987) (lf 16846282987))) (node (node (lf 7527046286980775231620) (lf 3506547) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403519221903) (lf 1135030260728823904) (lf 131403519221903) (lf 131403519221903)) (node (lf 1531287651155091538) (lf 78074452492296) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 132507192107217) (lf 8191246169420499304480) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1515673) (lf 900803497686532120) (lf 1515673) (lf 1515673)) (node (lf 8120639541) (lf 94569274638376) (lf 8120639541) (lf 8120639541)) (node (lf 6376087579) (lf 7231763265011608305676) (lf 6376087579) (lf 6376087579)) (node (lf 68727329366109) (lf 129755526299716) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 122608365592731) (lf 1080971124227833896) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819226783) (lf 139653010145376) (lf 12819226783) (lf 12819226783)) (node (lf 12986944728738600452128) (lf 122055186694156) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244303) (lf 8781713136357328388164) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221601413) (lf 3293521) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 1008916277022687304) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906480325) (lf 8855446067257749012544) (lf 15906480325) (lf 15906480325)) (node (lf 132507057823917) (lf 7674728324857902694426) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10403111059) (lf 3309953) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446957) (lf 1135033559263707238) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761367) (lf 87970057289736) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 108862657576996) (lf 2007267) (lf 2007267))) (node (node (lf 8043618172539877081226) (lf 1144021517937393688) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622809) (lf 109962706092076) (lf 16711622809) (lf 16711622809)) (node (lf 53332555767837) (lf 87970325725196) (lf 53332555767837) (lf 53332555767837)) (node (lf 140204511707358) (lf 129757271130206) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 53328528777241) (lf 810743599766863918) (lf 53328528777241) (lf 53328528777241)) (node (lf 869299194036617376) (lf 8412426952121298173980) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772459235) (lf 90169483231246) (lf 15772459235) (lf 15772459235)) (node (lf 3391773) (lf 120960238452816) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3162463) (lf 13355835527) (lf 13355835527)) (node (lf 828755251310133384) (lf 1008922874092453972) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1712209) (lf 8855446078252865290324) (lf 1712209) (lf 1712209)) (node (lf 69826572574767) (lf 122056126218266) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 954862087519273092) (lf 12483387450) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 8855301943827497320616) (lf 85772107743256) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15101255893) (lf 129751499767816) (lf 15101255893) (lf 15101255893)) (node (lf 7852433461) (lf 107763145932836) (lf 7852433461) (lf 7852433461))) (node (node (lf 14832345243) (lf 810734803673841694) (lf 14832345243) (lf 14832345243)) (node (lf 16980074653) (lf 131953475846196) (lf 16980074653) (lf 16980074653)) (node (lf 1826911) (lf 8781388846397831544844) (lf 1826911) (lf 1826911)) (node (lf 8389599329) (lf 8191291214212866113584) (lf 8389599329) (lf 8389599329))) (node (node (lf 1008911880453079196) (lf 900818890849321012) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8412634141899923931268) (lf 9150368772665060474908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134706081079493) (lf 8781442890692871716878) (lf 134706081079493) (lf 134706081079493)) (node (lf 3359023) (lf 130857722298476) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 1106053) (lf 1106053)) (node (lf 125905692598437) (lf 1008908580441292858) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120437257) (lf 9372062967922403770396) (lf 44535120437257) (lf 44535120437257)) (node (lf 127008761233574) (lf 6051252716781923729434) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 1155211) (lf 3244397) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 1135024763170685014) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 5903588682303826657288) (lf 14430150867) (lf 14430150867)) (node (lf 1144045712696983726) (lf 7231916398394055458848) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1261038684137005078) (lf 16644595832) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1396149973103722518) (lf 139648446742556) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1117015867253227720) (lf 8707800026287440527368) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16980599019) (lf 108863462883376) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521357615255) (lf 810740301231980584) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592287) (lf 125358553464916) (lf 4362592287) (lf 4362592287)) (node (lf 1144036915530088606) (lf 8707745985290935238668) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3178761) (lf 8191291225207982391364) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3162439) (lf 872488965) (lf 872488965)) (node (lf 11342766215) (lf 1035933476740448320) (lf 11342766215) (lf 11342766215)) (node (lf 1679499) (lf 7896161321232462676012) (lf 1679499) (lf 1679499)) (node (lf 59930565189677) (lf 120956614574106) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 9961593105863866925062) (lf 3424633) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1071961176731410598) (lf 1035953271707844708) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295916741) (lf 6493947543058389352456) (lf 14295916741) (lf 14295916741)) (node (lf 132507124990160) (lf 8191291205416773091360) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12416393353) (lf 963853892469833752) (lf 12416393353) (lf 12416393353)) (node (lf 3825541145) (lf 109962437656616) (lf 3825541145) (lf 3825541145)) (node (lf 14832853203) (lf 5903651734897633214476) (lf 14832853203) (lf 14832853203)) (node (lf 16980599005) (lf 129755660517446) (lf 16980599005) (lf 16980599005))) (node (node (lf 8191075032088930599054) (lf 1144021519011135528) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592305) (lf 136354877866086) (lf 4362592305) (lf 4362592305)) (node (lf 15101321377) (lf 130851279847436) (lf 15101321377) (lf 15101321377)) (node (lf 3358995) (lf 8707800060372300988486) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1105927) (lf 3424597) (lf 1105927) (lf 1105927)) (node (lf 10920724715757726105608) (lf 1035937874786959432) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15906480269) (lf 9298185939426093072448) (lf 15906480269) (lf 15906480269)) (node (lf 139104127590573) (lf 8707745992987516633114) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12147957907) (lf 13087506460) (lf 12147957907) (lf 12147957907)) (node (lf 11216124835161333678120) (lf 1117024658312331376) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1540282755446358038) (lf 7674584199774221926408) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 1859795) (lf 1343524) (lf 1859795) (lf 1859795))) (node (node (lf 51129237069837) (lf 900805696709787676) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325083) (lf 125355869110316) (lf 12819325083) (lf 12819325083)) (node (lf 12839366271999406669852) (lf 7674566187574735667212) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1148555359906676926) (lf 7305793455477668479024) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10625756967207516209176) (lf 900827139535339566) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1630403) (lf 8264898035527627112476) (lf 1630403) (lf 1630403)) (node (lf 8634112179769926238370) (lf 96766553096206) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3178785) (lf 8707863116264642429008) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1122313) (lf 3342687) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 1035944471856726100) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513262256791076936) (lf 9372026971011221946454) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 69826438291503) (lf 90170691190816) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2080563219) (lf 13422911560) (lf 2080563219) (lf 2080563219)) (node (lf 1080969475564863656) (lf 123155503644696) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 15101255881) (lf 7674638242969750470664) (lf 15101255881) (lf 15101255881)) (node (lf 16712114357) (lf 8707755005684329529380) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805813389) (lf 954849991749959710) (lf 10805813389) (lf 10805813389)) (node (lf 12953428125) (lf 139650460008506) (lf 12953428125) (lf 12953428125)) (node (lf 52232909938719) (lf 114358605185036) (lf 52232909938719) (lf 52232909938719)) (node (lf 8389402689) (lf 120958090969136) (lf 8389402689) (lf 8389402689))) (node (node (lf 15235063971) (lf 1008905281906409524) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 8855337961075482624028) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099008066820260036) (lf 107761669537806) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3178801)))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 1080971125435793466) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512009) (lf 7822203200455068467230) (lf 13490512009) (lf 13490512009)) (node (lf 7449976939) (lf 7674566195271317061658) (lf 7449976939) (lf 7449976939))) (node (node (lf 1206980094170578948) (lf 3162479) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 61026049777679) (lf 1026943869671735392) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 7674476113383164837896) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946225) (lf 8781442900588476366880) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1253527) (lf 17047249022) (lf 1253527) (lf 1253527)) (node (lf 1564839) (lf 116558836432926) (lf 1564839) (lf 1564839)) (node (lf 1117015867253129368) (lf 122054918258696) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17114816731) (lf 1441840) (lf 17114816731) (lf 17114816731))) (node (node (lf 88521357582479) (lf 900827139132686376) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341855) (lf 123159664394326) (lf 8523341855) (lf 8523341855)) (node (lf 53332690051105) (lf 8117504218126684389388) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178765) (lf 120959433146436) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 4630618117) (lf 4630618117)) (node (lf 11745419399) (lf 1135012668542779456) (lf 11745419399) (lf 11745419399)) (node (lf 1794187) (lf 9371954890327439704108) (lf 1794187) (lf 1794187)) (node (lf 13429734148749317144620) (lf 130852219371546) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 95667109314694) (lf 3539321) (lf 95667109314694) (lf 95667109314694)) (node (lf 1450033) (lf 1117018065000661092) (lf 1450033) (lf 1450033)) (node (lf 16443482325) (lf 84671522357256) (lf 16443482325) (lf 16443482325)) (node (lf 132507124760752) (lf 8707854082677108604960) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 85232590831888008332066826) (lf 1026927927625547800) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622761) (lf 126455112319016) (lf 12416622761) (lf 12416622761)) (node (lf 16846151899) (lf 7231817308207136849932) (lf 16846151899) (lf 16846151899)) (node (lf 16980484317) (lf 1704016) (lf 16980484317) (lf 16980484317))) (node (node (lf 8191210140077751713934) (lf 1008900883859898412) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806208975238511067168) (lf 139654083887216) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 123709890896033) (lf 7231817309306648477710) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424537) (lf 8781641079862801956934) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3408215) (lf 2617368583) (lf 2617368583)) (node (lf 97318121824393) (lf 1117002668079775816) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449747535) (lf 9298276011418640646208) (lf 7449747535) (lf 7449747535)) (node (lf 9298240007368015970476) (lf 108861986488346) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14295474329) (lf 13087604776) (lf 14295474329) (lf 14295474329)) (node (lf 132503030849709) (lf 1144046256076603504) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134471) (lf 8781388844198808289288) (lf 14430134471) (lf 14430134471)) (node (lf 8121131109) (lf 7305703376888051138596) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805813403) (lf 1026906486276390940) (lf 10805813403) (lf 10805813403)) (node (lf 137451705688218) (lf 138550008840236) (lf 137451705688218) (lf 137451705688218)) (node (lf 139103322218709) (lf 8707583855704349605900) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523849793) (lf 8707746005082144538672) (lf 8523849793) (lf 8523849793))) (node (node (lf 123705863954585) (lf 1026927929101942830) (lf 123705863954585) (lf 123705863954585)) (node (lf 55531042054213) (lf 7822194192156302082076) (lf 55531042054213) (lf 55531042054213)) (node (lf 64328745918533) (lf 122055320911886) (lf 64328745918533) (lf 64328745918533)) (node (lf 3227941) (lf 8781713142954398154832) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205152083657170950) (lf 3391845) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1351139265060642852) (lf 1117009265149542484) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 123709085556937) (lf 9372026976508780085344) (lf 123709085556937) (lf 123709085556937)) (node (lf 110621361578709332299202606) (lf 8117306070738196004896) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10671562903) (lf 14362435670) (lf 10671562903) (lf 10671562903)) (node (lf 169332575764533) (lf 139648178307096) (lf 169332575764533) (lf 169332575764533)) (node (lf 14430052505) (lf 8781442887394336833544) (lf 14430052505) (lf 14430052505)) (node (lf 16443547861) (lf 114360215797796) (lf 16443547861) (lf 16443547861))) (node (node (lf 14832345229) (lf 1008913529518686238) (lf 14832345229) (lf 14832345229)) (node (lf 16980025517) (lf 136352327729216) (lf 16980025517) (lf 16980025517)) (node (lf 105784551419033653416149022) (lf 129751768203276) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 7584096321) (lf 8707863098672456384560) (lf 7584096321) (lf 7584096321))) (node (node (lf 55528088969251) (lf 1035926879670681652) (lf 55528088969251) (lf 55528088969251)) (node (lf 127008023060679) (lf 8855401011470265925660) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074083391570215076) (lf 8117459183229922230286) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391797))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 90117) (lf 90117)) (node (lf 55528894341157) (lf 1144013270727770164) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035937878814244998) (lf 9298167905236374257692) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1612349146651181094) (lf 120955809267726) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 900812293645844612) (lf 3408231) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 15906250925) (lf 1008923973604081750) (lf 15906250925) (lf 15906250925)) (node (lf 123159329734856) (lf 9298276031209849946212) (lf 123159329734856) (lf 123159329734856)) (node (lf 140203773485287) (lf 108862389141536) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10671546503) (lf 15302418532) (lf 10671546503) (lf 10671546503)) (node (lf 12416622757) (lf 109961632350236) (lf 12416622757) (lf 12416622757)) (node (lf 16711852233) (lf 107761266884616) (lf 16711852233) (lf 16711852233)) (node (lf 16712114361) (lf 8781641061171104284708) (lf 16712114361) (lf 16712114361))) (node (node (lf 52229017165851) (lf 1080971123556745246) (lf 52229017165851) (lf 52229017165851)) (node (lf 1135012671697354908) (lf 123158724870216) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 140202833862815) (lf 8707655913298387664908) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195139) (lf 7674737355146901635140) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204363) (lf 3547567) (lf 1204363) (lf 1204363)) (node (lf 8412526040113757855876) (lf 954868683447631936) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 745551) (lf 9298185920734395400222) (lf 745551) (lf 745551)) (node (lf 15906726115) (lf 7674584209669826576410) (lf 15906726115) (lf 15906726115))) (node (node (lf 918820095354028164) (lf 3359091) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 131403519221927) (lf 1080987068958376032) (lf 131403519221927) (lf 131403519221927)) (node (lf 64327672045637) (lf 5903597689503081414664) (lf 64327672045637) (lf 64327672045637)) (node (lf 7584194609) (lf 107762877497376) (lf 7584194609) (lf 7584194609))) (node (node (lf 1319065) (lf 810731505138958360) (lf 1319065) (lf 1319065)) (node (lf 4362543157) (lf 136350046027806) (lf 4362543157) (lf 4362543157)) (node (lf 8255152219) (lf 6051171644292049518604) (lf 8255152219) (lf 8255152219)) (node (lf 2072701) (lf 120959433146436) (lf 2072701) (lf 2072701))) (node (node (lf 87421577519247) (lf 1026927928699289640) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325103) (lf 131956428636256) (lf 12819325103) (lf 12819325103)) (node (lf 53332555735073) (lf 120955675049996) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326221) (lf 8781650085962545086532) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221568645) (lf 3211601) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 954873085252239432) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906513101) (lf 9372026952319524274228) (lf 15906513101) (lf 15906513101)) (node (lf 139104127639781) (lf 96767358402586) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1237139) (lf 3383707) (lf 1237139) (lf 1237139)) (node (lf 62126769446959) (lf 1080990363735162982) (lf 62126769446959) (lf 62126769446959)) (node (lf 134705007206597) (lf 7674566185375712411656) (lf 134705007206597) (lf 134705007206597)) (node (lf 811091) (lf 130852622024736) (lf 811091) (lf 811091))) (node (node (lf 8043492070650799079562) (lf 1134990678310223896) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711688377) (lf 95669054717996) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 8707556834106585333772) (lf 1810525) (lf 1810525)) (node (lf 140204578824415) (lf 129757136912476) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 35736342749209) (lf 1080971124496269356) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953526433) (lf 9372026936926361485336) (lf 12953526433) (lf 12953526433)) (node (lf 7181475939) (lf 7674566188674247294990) (lf 7181475939) (lf 7181475939)) (node (lf 3277083) (lf 130855172161606) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13355786375) (lf 3195229) (lf 13355786375) (lf 13355786375)) (node (lf 6789194545579406164104) (lf 1144024269602144328) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7449862223) (lf 9298185943824139583560) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574827) (lf 8781587012478017601562) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 954862087519273106) (lf 13087653934) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 132504104607917) (lf 1144050657881211000) (lf 132504104607917) (lf 132504104607917)) (node (lf 118211661586583) (lf 120955406614536) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566517) (lf 7305793448880598712356) (lf 8389566517) (lf 8389566517))) (node (node (lf 1286299) (lf 1144000076588236828) (lf 1286299) (lf 1286299)) (node (lf 12550840493) (lf 136351119769646) (lf 12550840493) (lf 12550840493)) (node (lf 9298167940976811278492) (lf 7305649320498383061004) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8523751489) (lf 8707755012281399296048) (lf 8523751489) (lf 8523751489))) (node (node (lf 864779649745649816) (lf 1135002772938129454) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 125908377215173) (lf 7822203199355556839452) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307497681093) (lf 8191147080333092323342) (lf 130307497681093) (lf 130307497681093)) (node (lf 3457321) (lf 130856648556636) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 548871) (lf 3506487) (lf 548871) (lf 548871)) (node (lf 125905424130211) (lf 900827140340645946) (lf 125905424130211) (lf 125905424130211)) (node (lf 44535120453701) (lf 9298239962830412316700) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143297191) (lf 8781650056275731136526) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 106507) (lf 3539303) (lf 106507) (lf 106507)) (node (lf 130303739076749) (lf 1080981567642140758) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 9372081028500401651824) (lf 5839167571) (lf 5839167571)) (node (lf 1080995317913796782) (lf 1310752) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1253401) (lf 16107266160) (lf 1253401) (lf 1253401)) (node (lf 16443154597) (lf 131951865233436) (lf 16443154597) (lf 16443154597)) (node (lf 15101141145) (lf 8117504215927661133832) (lf 15101141145) (lf 15101141145)) (node (lf 8389615675) (lf 130852890460196) (lf 8389615675) (lf 8389615675))) (node (node (lf 52231030431759) (lf 1144001175226966046) (lf 52231030431759) (lf 52231030431759)) (node (lf 1564735) (lf 138551887888456) (lf 1564735) (lf 1564735)) (node (lf 1008928926708973726) (lf 8117450174931155845132) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3514795) (lf 8707755023276515573828) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3260741) (lf 1597587) (lf 1597587)) (node (lf 6912598055) (lf 1008913531800387648) (lf 6912598055) (lf 6912598055)) (node (lf 1679555) (lf 7822257251347178405932) (lf 1679555) (lf 1679555)) (node (lf 1941613) (lf 107762474844186) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 1135030264486920288) (lf 131403384938639) (lf 131403384938639)) (node (lf 1531287650685304900) (lf 8707502788712033533960) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 132507192107185) (lf 108862389141536) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 101715631349897) (lf 900827138058944536) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543145) (lf 95668786282536) (lf 4362543145) (lf 4362543145)) (node (lf 6107586587) (lf 8190993956846249820172) (lf 6107586587) (lf 6107586587)) (node (lf 14020088513050675347548) (lf 130855037943876) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 122606218043535) (lf 1134999474403246120) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325167) (lf 131956697071716) (lf 17114325167) (lf 17114325167)) (node (lf 15101321437) (lf 8707863078881247084556) (lf 15101321437) (lf 15101321437)) (node (lf 3260687) (lf 8117504250012521594950) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1351813) (lf 3342673) (lf 1351813) (lf 1351813)) (node (lf 31338833158153) (lf 1008916280780783688) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758931085) (lf 9150593972437638709312) (lf 13758931085) (lf 13758931085)) (node (lf 139104396091597) (lf 8117450182627737239578) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14161207443) (lf 10201686040) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446953) (lf 1135033563021803622) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232641470535) (lf 8707583853505326350344) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007251) (lf 114360215797796) (lf 2007251) (lf 2007251))) (node (node (lf 1286173) (lf 711654512359882780) (lf 1286173) (lf 1286173)) (node (lf 9150449853405299277976) (lf 116559775957036) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725987057693) (lf 6493974566855176880140) (lf 68725987057693) (lf 68725987057693)) (node (lf 140204511707326) (lf 130856782774366) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 53330676293657) (lf 878300895061114926) (lf 53330676293657) (lf 53330676293657)) (node (lf 565315) (lf 8855148809891132719132) (lf 565315) (lf 565315)) (node (lf 15369789603) (lf 6493992582353198022670) (lf 15369789603) (lf 15369789603)) (node (lf 3359007) (lf 8707854109065387671632) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355901063) (lf 3211615) (lf 13355901063) (lf 13355901063)) (node (lf 828759099802173576) (lf 1008922877850550356) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 53331750412361) (lf 9298185950421209350228) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438324327) (lf 8707863086577828479002) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1237015) (lf 13087752250) (lf 1237015) (lf 1237015)) (node (lf 1080961229026328744) (lf 94568200896536) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430150857) (lf 130851011411976) (lf 14430150857) (lf 14430150857)) (node (lf 16980582645) (lf 8707745998485074772004) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805813389) (lf 864777999202385950) (lf 10805813389) (lf 10805813389)) (node (lf 12953493677) (lf 123157785346106) (lf 12953493677) (lf 12953493677)) (node (lf 69825498701911) (lf 96766418878476) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389599297) (lf 114361021104176) (lf 8389599297) (lf 8389599297))) (node (node (lf 1008911880453079192) (lf 900827139937992756) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8412670170696942895236) (lf 9297942725255005323292) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 134706081079461) (lf 7305793436785970806798) (lf 134706081079461) (lf 134706081079461)) (lf 3440943)))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 1138821) (lf 1138821)) (node (lf 125906229469349) (lf 1026922978950807610) (lf 125906229469349) (lf 125906229469349)) (node (lf 13490512069) (lf 9372080982320913285148) (lf 13490512069) (lf 13490512069)) (node (lf 130857387475110) (lf 87971265249306) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 1171595) (lf 3260781) (lf 1171595) (lf 1171595)) (node (lf 26941189316623) (lf 1135024766928781398) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698586323) (lf 76974940848136) (lf 14698586323) (lf 14698586323)) (node (lf 1974385) (lf 8117360113933724549152) (lf 1974385) (lf 1974385))) (node (node (lf 1261038683667218440) (lf 16912572540) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1564857) (lf 92369580261406) (lf 1564857) (lf 1564857)) (node (lf 1008923978503880856) (lf 8191345235418162102280) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980599003) (lf 114361021104176) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521357615247) (lf 878300894658461736) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228341807) (lf 131955623329876) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 8781532961585907662860) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 114362363281476) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 2483101701) (lf 2483101701)) (node (lf 15503532199) (lf 1080969473014235200) (lf 15503532199) (lf 15503532199)) (node (lf 1794243) (lf 9150539918246993887276) (lf 1794243) (lf 1794243)) (node (lf 62129722662957) (lf 122056126218266) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9961593105864873598986) (lf 3449251) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1071953480082833550) (lf 1080989264223535204) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1745107) (lf 7231817306008113594376) (lf 1745107) (lf 1745107)) (node (lf 132507124990128) (lf 114359947362336) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1269787) (lf 1008889888743620632) (lf 1269787) (lf 1269787)) (node (lf 8120639529) (lf 117659019165736) (lf 8120639529) (lf 8120639529)) (node (lf 16846135515) (lf 6051225687487578062860) (lf 16846135515) (lf 16846135515)) (node (lf 139104664527069) (lf 130855172161606) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8191210140627843104918) (lf 878297596391964716) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592289) (lf 138553901154406) (lf 4362592289) (lf 4362592289)) (node (lf 123710025113761) (lf 8781713105571002810380) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391763) (lf 8781587036667273412678) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1006706695) (lf 3473749) (lf 1006706695) (lf 1006706695)) (node (lf 10920724719606218145800) (lf 1035937878545055816) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8707854109071898083468) (lf 9150666030031676768320) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368016167116) (lf 8781532969282489057306) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12147990675) (lf 10604339230) (lf 12147990675) (lf 12147990675)) (node (lf 11216124835161333661736) (lf 1117024662070427760) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1540278906820018198) (lf 8117306057544056471560) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 137455329886418) (lf 129753378816036) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 51129505521677) (lf 954848892238331932) (lf 51129505521677) (lf 51129505521677)) (node (lf 16845889723) (lf 126455380754476) (lf 16845889723) (lf 16845889723)) (node (lf 12839492374438441861148) (lf 8117288045344570212364) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8523849849) (lf 8117450194722365145136) (lf 8523849849) (lf 8523849849))) (node (node (lf 106113677910173) (lf 954870335063883822) (lf 106113677910173) (lf 106113677910173)) (node (lf 1728707) (lf 8855193845887406506012) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 107761669537806) (lf 1876069) (lf 1876069)) (node (lf 3211553) (lf 8781650092559614853200) (lf 3211553) (lf 3211553)))) (node (node (node (lf 40134926082057) (lf 3408225) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926672416805) (lf 1035944475614822484) (lf 59926672416805) (lf 59926672416805)) (node (lf 1513271052884099144) (lf 9298185957018279116896) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 110621361578709332567834702) (lf 6493992592248802672672) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 5838659603) (lf 13423370312) (lf 5838659603) (lf 5838659603)) (node (lf 1482805) (lf 131951596797976) (lf 1482805) (lf 1482805)) (node (lf 16711950551) (lf 8117360100739585015816) (lf 16711950551) (lf 16711950551)) (node (lf 16980549861) (lf 8781541981979301953572) (lf 16980549861) (lf 16980549861))) (node (node (lf 121506840682637) (lf 954870333990141982) (lf 121506840682637) (lf 121506840682637)) (node (lf 16980123821) (lf 109964048269376) (lf 16980123821) (lf 16980123821)) (node (lf 69825364451359) (lf 120955675049996) (lf 69825364451359) (lf 69825364451359)) (node (lf 8121098337) (lf 8707854091473201627184) (lf 8121098337) (lf 8121098337))) (node (node (lf 124255955353763) (lf 1008913530995081268) (lf 124255955353763) (lf 124255955353763)) (node (lf 98530627489893313900199942) (lf 8412670146501176623132) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099008066820260004) (lf 8707745986390446866446) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3211569)))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (node (lf 8412526040113757855906) (lf 1116994971498381370) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14027399365) (lf 8855220868584682405918) (lf 14027399365) (lf 14027399365)) (node (lf 8255283307) (lf 87971265249306) (lf 8255283307) (lf 8255283307))) (node (node (lf 1206988890263601156) (lf 3260783) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 61027123585039) (lf 1026943873429831776) (lf 61027123585039) (lf 61027123585039)) (node (lf 14698569875) (lf 8117197971152999383048) (lf 14698569875) (lf 14698569875)) (node (lf 7584211025) (lf 7305793446681575456800) (lf 7584211025) (lf 7584211025))) (node (node (lf 88520954929289) (lf 711652313336627224) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564823) (lf 117658348077086) (lf 1564823) (lf 1564823)) (node (lf 1117015867118911640) (lf 8707863076682223829000) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17114816699) (lf 129754184122416) (lf 17114816699) (lf 17114816699))) (node (node (lf 122606352326807) (lf 954870334661230632) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953575611) (lf 131955757547606) (lf 12953575611) (lf 12953575611)) (node (lf 6510338129) (lf 8191291194421656813580) (lf 6510338129) (lf 6510338129)) (node (lf 3195149) (lf 8707854102468317904964) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 4630814725) (lf 4630814725)) (node (lf 15503581351) (lf 1135014321366990912) (lf 15503581351) (lf 15503581351)) (node (lf 1925259) (lf 9372062976718496792620) (lf 1925259) (lf 1925259)) (node (lf 13429788193594314407980) (lf 7231916395095520575514) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 95668115988618) (lf 3187075) (lf 95668115988618) (lf 95668115988618)) (node (lf 26941189365801) (lf 1135032459752079460) (lf 26941189365801) (lf 26941189365801)) (node (lf 1810645) (lf 8707556831907562078216) (lf 1810645) (lf 1810645)) (node (lf 132506990543024) (lf 8781641058972081029152) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 102815008792731) (lf 1035911486507892760) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622745) (lf 131952670539816) (lf 12416622745) (lf 12416622745)) (node (lf 14967070875) (lf 7674539165976971395084) (lf 14967070875) (lf 14967070875)) (node (lf 1139548161054703836) (lf 129756331606096) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1318945) (lf 1008913530458210348) (lf 1318945) (lf 1318945)) (node (lf 12953575601) (lf 138555109113976) (lf 12953575601) (lf 12953575601)) (node (lf 15101206689) (lf 8117261024846317568014) (lf 15101206689) (lf 15101206689)) (node (lf 3490073) (lf 122059079008326) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764852231) (lf 3424599) (lf 4764852231) (lf 4764852231)) (node (lf 101716705222821) (lf 1117002671837872200) (lf 101716705222821) (lf 101716705222821)) (node (lf 5436465167) (lf 9372062987713613070400) (lf 5436465167) (lf 5436465167)) (node (lf 9298226494919463764140) (lf 8117504225823265783834) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12147957893) (lf 11543863340) (lf 12147957893) (lf 12147957893)) (node (lf 106114751783081) (lf 1144046259834699888) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967038151) (lf 96766150443016) (lf 14967038151) (lf 14967038151)) (node (lf 8121131093) (lf 7674638258362913259556) (lf 8121131093) (lf 8121131093))) (node (node (lf 88521223397517) (lf 1035913685531148316) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953542837) (lf 139649520484396) (lf 12953542837) (lf 12953542837)) (node (lf 139103322218653) (lf 8781370831999322030092) (lf 139103322218653) (lf 139103322218653)) (node (lf 8523817073) (lf 8781532981377116962864) (lf 8523817073) (lf 8523817073))) (node (node (lf 123708011454623) (lf 1035923581135798318) (lf 123708011454623) (lf 123708011454623)) (node (lf 11953940565910847266882) (lf 8264916049926136627228) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 59930162274341) (lf 1163278) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309861) (lf 122060555403356) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205152083657170948) (lf 3424613) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11879686309) (lf 1135023663659057236) (lf 11879686309) (lf 11879686309)) (node (lf 132505178579145) (lf 9298276029010826690656) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735787) (lf 90170691190816) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268893319) (lf 14362894422) (lf 10268893319) (lf 10268893319)) (node (lf 1387172460663054372) (lf 86871887822876) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 16711868569) (lf 7305793433487435923464) (lf 16711868569) (lf 16711868569)) (node (lf 16443547829) (lf 8707800041680603316260) (lf 16443547829) (lf 16443547829))) (node (node (lf 1810589) (lf 1026907585788018718) (lf 1810589) (lf 1810589)) (node (lf 16980025501) (lf 138551351017536) (lf 16980025501) (lf 16980025501)) (node (lf 105785658228184424664121374) (lf 130851279847436) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 14167666970339222224960) (lf 8781650074967428808752) (lf 14167666970339222224960) (lf 14167666970339222224960))) (node (node (lf 55528357404707) (lf 1080962875944468532) (lf 55528357404707) (lf 55528357404707)) (node (lf 127007083520135) (lf 9298122869240100470812) (lf 127007083520135) (lf 127007083520135)) (node (lf 1099008066820014244) (lf 8191246159524894654478) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3424565))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 155653) (lf 155653)) (node (lf 88253503491431971867082756) (lf 1144021519816441908) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 9371954881531346681884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1612345298024710182) (lf 8707854072781503954958) (lf 1612345298024710182) (lf 1612345298024710182))) (node (node (lf 7379454317793297612932) (lf 3424615) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304007577741) (lf 1008923977362178134) (lf 130304007577741) (lf 130304007577741)) (node (lf 131955422757064) (lf 9372081021903331885156) (lf 131955422757064) (lf 131955422757064)) (node (lf 140203773485231) (lf 114359947362336) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429708439) (lf 15436177510) (lf 14429708439) (lf 14429708439)) (node (lf 16443187381) (lf 116558702215196) (lf 16443187381) (lf 16443187381)) (node (lf 14295834777) (lf 8707745983091911983112) (lf 14295834777) (lf 14295834777)) (node (lf 16712106168) (lf 122056797306916) (lf 16712106168) (lf 16712106168))) (node (node (lf 52229017165839) (lf 1116979578335592478) (lf 52229017165839) (lf 52229017165839)) (node (lf 1135012671697289372) (lf 125357748158536) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 140202699612319) (lf 8781442889593360089100) (lf 140202699612319) (lf 140202699612319)) (node (lf 3252619) (lf 8117459212916736180292) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 3178821) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 954870336271843392) (lf 1368103) (lf 1368103)) (node (lf 876623) (lf 7822194198753371848744) (lf 876623) (lf 876623)) (node (lf 16846266603) (lf 8117306067439661121562) (lf 16846266603) (lf 16846266603))) (node (node (lf 918828891447050372) (lf 3391859) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015240155279) (lf 1117015862219309152) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544308438262509879364) (lf 6493893499862860808200) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129722499121) (lf 8707745996286051516448) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12416393353) (lf 837753102903230488) (lf 12416393353) (lf 12416393353)) (node (lf 3825639465) (lf 138549069316126) (lf 3825639465) (lf 3825639465)) (node (lf 6241869851) (lf 78074720927756) (lf 6241869851) (lf 6241869851)) (node (lf 8389615709) (lf 122058944790596) (lf 8389615709) (lf 8389615709))) (node (node (lf 105014032031887) (lf 1035920282600914984) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325087) (lf 136354475212896) (lf 12819325087) (lf 12819325087)) (node (lf 6510321697) (lf 8707854071681992327180) (lf 6510321697) (lf 6510321697)) (node (lf 3162383) (lf 129755526299716) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1155205) (lf 3244369) (lf 1155205) (lf 1155205)) (node (lf 26940786663433) (lf 963880280748900424) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027432077) (lf 8855446063959214129210) (lf 14027432077) (lf 14027432077)) (node (lf 139104396091621) (lf 8707655920994969059354) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1269907) (lf 3408255) (lf 1269907) (lf 1269907)) (node (lf 35737416605737) (lf 1080990367493259366) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832804037) (lf 8117288043145546956808) (lf 14832804037) (lf 14832804037)) (node (lf 1666398940121808978) (lf 96768029491236) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 8043618172539944263818) (lf 1135014318682636312) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416524441) (lf 102266124582956) (lf 12416524441) (lf 12416524441)) (node (lf 51133398294557) (lf 8781343810401557757964) (lf 51133398294557) (lf 51133398294557)) (node (lf 140204578824383) (lf 130856648556636) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 53328528793625) (lf 1144008872681259052) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953460897) (lf 6198817663272125448220) (lf 12953460897) (lf 12953460897)) (node (lf 7181492323) (lf 87970459942926) (lf 7181492323) (lf 7181492323)) (node (lf 3326235) (lf 8781713137456840015942) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10134610055) (lf 3277149) (lf 10134610055) (lf 10134610055)) (node (lf 828759099802173604) (lf 963886877818667092) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 6375989263) (lf 9372026963314640552008) (lf 6375989263) (lf 6375989263)) (node (lf 62129856929839) (lf 120956614574106) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 954862087250788484) (lf 12080734260) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 132504104607913) (lf 1144052853146370172) (lf 132504104607913) (lf 132504104607913)) (node (lf 122609976533143) (lf 122054918258696) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564565) (lf 7674728330355460833316) (lf 7852564565) (lf 7852564565))) (node (node (lf 14832345243) (lf 756691608145297438) (lf 14832345243) (lf 14832345243)) (node (lf 16980074677) (lf 139649654702126) (lf 16980074677) (lf 16980074677)) (node (lf 9298154428528259072156) (lf 8117306059743079727116) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8523620417) (lf 8781541988576371720240) (lf 8523620417) (lf 8523620417))) (node (node (lf 1008894837821505688) (lf 1144021519413788718) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8412670172896167502018) (lf 7895990175650529263644) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307497681061) (lf 96766553096206) (lf 130307497681061) (lf 130307497681061)) (node (lf 3506473) (lf 129757271130206) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 548883) (lf 3522871) (lf 548883) (lf 548883)) (node (lf 125906229436579) (lf 954865384912748602) (lf 125906229436579) (lf 125906229436579)) (node (lf 40136939708425) (lf 9372026939125384740892) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857387704518) (lf 129751902421006) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 122891) (lf 3178861) (lf 122891) (lf 122891)) (node (lf 15906218125) (lf 1080981571400237142) (lf 15906218125) (lf 15906218125)) (node (lf 6107603027) (lf 9372081032898448162936) (lf 6107603027) (lf 6107603027)) (node (lf 1144046262788374702) (lf 129753110380576) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 18143619768329) (lf 16107724912) (lf 18143619768329) (lf 18143619768329)) (node (lf 516119) (lf 136349911810076) (lf 516119) (lf 516119)) (node (lf 16711950489) (lf 8191291192222633558024) (lf 16711950489) (lf 16711950489)) (node (lf 8523833403) (lf 8781713118765142343716) (lf 8523833403) (lf 8523833403))) (node (node (lf 86441664369572614550798358) (lf 1144021518340046878) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362592315) (lf 139651399532616) (lf 4362592315) (lf 4362592315)) (node (lf 1144037465621479582) (lf 8191237151226128269324) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3547567) (lf 8781541999571487998020) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3293509) (lf 1597603) (lf 1597603)) (node (lf 11342766243) (lf 1026926277485690944) (lf 11342766243) (lf 11342766243)) (node (lf 1794253) (lf 8265006130714777223212) (lf 1794253) (lf 1794253)) (node (lf 68727060930667) (lf 108861986488346) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9961448981879698046982) (lf 3375481) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131404458745999) (lf 1144037459983581280) (lf 131404458745999) (lf 131404458745999)) (node (lf 1531287651155091524) (lf 5903651732698609958920) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 132507191877809) (lf 8781541979780278698016) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805780617) (lf 954846693215076376) (lf 10805780617) (lf 10805780617)) (node (lf 4362543129) (lf 102265856147496) (lf 4362543129) (lf 4362543129)) (node (lf 8255135771) (lf 78074720927756) (lf 8255135771) (lf 8255135771)) (node (lf 139105067180253) (lf 120959567364166) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122608365592719) (lf 1135014319756378152) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325151) (lf 136354743648356) (lf 17114325151) (lf 17114325151)) (node (lf 123710025212113) (lf 8781650055176219508748) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293455) (lf 8191291226307494019142) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1613957) (lf 3375445) (lf 1613957) (lf 1613957)) (node (lf 31339370061833) (lf 1026930675532202056) (lf 31339370061833) (lf 31339370061833)) (node (lf 15906611405) (lf 9298167925027583557696) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091565) (lf 8191237158922709663770) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161240211) (lf 13087473688) (lf 14161240211) (lf 14161240211)) (node (lf 11216124826914795126824) (lf 1144040758518464614) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 52232641372183) (lf 8781370829800298774536) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056419) (lf 120957285662756) (lf 2056419) (lf 2056419))) (node (node (lf 18143888236557) (lf 756690508633669660) (lf 18143888236557) (lf 18143888236557)) (node (lf 172631513350203) (lf 117659287601196) (lf 172631513350203) (lf 172631513350203)) (node (lf 68725718556701) (lf 7231844329804901122060) (lf 68725718556701) (lf 68725718556701)) (node (lf 140204511576254) (lf 1933420) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 10625756950164884652056) (lf 864786795295408174) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 581699) (lf 9297870667660967264284) (lf 581699) (lf 581699)) (node (lf 15772475619) (lf 7231862345302922264590) (lf 15772475619) (lf 15772475619)) (node (lf 3440927) (lf 8781641085360360095824) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3277151) (lf 13356032135) (lf 13356032135)) (node (lf 828759099802157192) (lf 1026937272601968724) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 62128917192783) (lf 9372026969911710318676) (lf 62128917192783) (lf 62128917192783)) (node (lf 61030076833839) (lf 129752707727386) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 2080579607) (lf 12886040640) (lf 2080579607) (lf 2080579607)) (node (lf 1080969475564880044) (lf 105563317338136) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16711868629) (lf 7231916385199915925512) (lf 16711868629) (lf 16711868629)) (node (lf 16712114405) (lf 8781532974780047196196) (lf 16712114405) (lf 16712114405))) (node (node (lf 1319069) (lf 900806796221415454) (lf 1319069) (lf 1319069)) (node (lf 12953493661) (lf 136351925076026) (lf 12953493661) (lf 12953493661)) (node (lf 53332690001951) (lf 107761535320076) (lf 53332690001951) (lf 53332690001951)) (node (lf 8389533793) (lf 8707800048277673082928) (lf 8389533793) (lf 8389533793))) (node (node (lf 1008911880453062808) (lf 954862086377865268) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8412670172895966150788) (lf 9371729701549977747484) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307497435301) (lf 8117450176030667472910) (lf 130307497435301) (lf 130307497435301)) (lf 3457327)))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 1204357) (lf 1204357)) (node (lf 125905424130181) (lf 1035930178205564986) (lf 125905424130181) (lf 125905424130181)) (node (lf 14027399367) (lf 8412471989217083588638) (lf 14027399367) (lf 14027399367)) (node (lf 1071983720075411622) (lf 7231844337501482516506) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1269899) (lf 3309933) (lf 1269899) (lf 1269899)) (node (lf 34637904994319) (lf 1144031962425442390) (lf 34637904994319) (lf 34637904994319)) (node (lf 14295916691) (lf 7231754255613330292744) (lf 14295916691) (lf 14295916691)) (node (lf 7584211053) (lf 96767761055776) (lf 7584211053) (lf 7584211053))) (node (node (lf 10330428900450345598984) (lf 16913031292) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515687) (lf 94568603549726) (lf 1515687) (lf 1515687)) (node (lf 1117015867253227672) (lf 120955406614536) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980598971) (lf 120958090969136) (lf 16980598971) (lf 16980598971))) (node (node (lf 105014166282395) (lf 837761898996252712) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228341791) (lf 136353669906516) (lf 4228341791) (lf 4228341791)) (node (lf 53332690051153) (lf 108861046964236) (lf 53332690051153) (lf 53332690051153)) (node (lf 3227913) (lf 8781587035567761784900) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 4630585349) (lf 4630585349)) (node (lf 11745419427) (lf 1080971125838446656) (lf 11745419427) (lf 11745419427)) (node (lf 1925315) (lf 9371900847131911159852) (lf 1925315) (lf 1925315)) (node (lf 68726792429613) (lf 1261594) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 783713206178758790) (lf 3473785) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071961176731410574) (lf 1080989267981631588) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14832804051) (lf 7674539163777948139528) (lf 14832804051) (lf 14832804051)) (node (lf 1085498367919390896) (lf 8781587015776552484896) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 17044376608787) (lf 1008913529116033048) (lf 17044376608787) (lf 17044376608787)) (node (lf 8120639513) (lf 123156577386536) (lf 8120639513) (lf 8120639513)) (node (lf 14832853147) (lf 84671790792716) (lf 14832853147) (lf 14832853147)) (node (lf 16980549869) (lf 120960238452816) (lf 16980549869) (lf 16980549869))) (node (node (lf 8191210140627843104910) (lf 878300894926897196) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35737953509409) (lf 136355548954736) (lf 35737953509409) (lf 35737953509409)) (node (lf 15101305041) (lf 6051225688587089690638) (lf 15101305041) (lf 15101305041)) (node (lf 3375385) (lf 8191345269503022563398) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764803079) (lf 3490133) (lf 4764803079) (lf 4764803079)) (node (lf 97318121824421) (lf 1080973871060746312) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436465223) (lf 9298239982621621616704) (lf 5436465223) (lf 5436465223)) (node (lf 9298240007368016167084) (lf 7674737332057157451802) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14295474323) (lf 13087522846) (lf 14295474323) (lf 14295474323)) (node (lf 97318524526761) (lf 1135039056821846128) (lf 97318524526761) (lf 97318524526761)) (node (lf 1540282755446259734) (lf 90169080578056) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 2007157) (lf 130852890460196) (lf 2007157) (lf 2007157))) (node (node (lf 1279072873855819802) (lf 963856091493089308) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 16845856923) (lf 131952938975276) (lf 16845856923) (lf 16845856923)) (node (lf 12839492372788973043740) (lf 8191075021639542636556) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8523849841) (lf 8191237171017337569328) (lf 8523849841) (lf 8523849841))) (node (node (lf 123705863954589) (lf 963865987097739310) (lf 123705863954589) (lf 123705863954589)) (node (lf 1859779) (lf 9297915703657241051164) (lf 1859779) (lf 1859779)) (node (lf 59930162520133) (lf 114358739402766) (lf 59930162520133) (lf 59930162520133)) (node (lf 3277089) (lf 129756331606096) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9740205143286557491204) (lf 3514795) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926672416781) (lf 1080980468130512980) (lf 59926672416781) (lf 59926672416781)) (node (lf 1513271053890756686) (lf 9150666047623862812768) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 110620845065368920025317422) (lf 7231862355198526914592) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5838725143) (lf 14228217940) (lf 5838725143) (lf 5838725143)) (node (lf 169328549208100) (lf 136349643374616) (lf 169328549208100) (lf 169328549208100)) (node (lf 15101255833) (lf 8191147077034557440008) (lf 15101255833) (lf 15101255833)) (node (lf 16980549845) (lf 8117504231320823922724) (lf 16980549845) (lf 16980549845))) (node (node (lf 14832378013) (lf 963857191004717086) (lf 14832378013) (lf 14832378013)) (node (lf 16980123805) (lf 123158187999296) (lf 16980123805) (lf 16980123805)) (node (lf 69825364418591) (lf 122055186694156) (lf 69825364418591) (lf 69825364418591)) (node (lf 8121098305) (lf 8781641067768174051376) (lf 8121098305) (lf 8121098305))) (node (node (lf 1351717) (lf 1026919680415924276) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 8855392004271011168284) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1062975421309026468) (lf 8781532962685419290638) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3309873)))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 1144021520219095098) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490495625) (lf 9150485867354883948574) (lf 13490495625) (lf 13490495625)) (node (lf 7449960547) (lf 8707583863400931000346) (lf 7449960547) (lf 7449960547))) (node (node (lf 1206988891270258698) (lf 3285391) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11142328850567662002214) (lf 1035951068926492768) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8043744303020015894674) (lf 8190984947447971807240) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584210993) (lf 7674728328156437577760) (lf 7584210993) (lf 7584210993))) (node (node (lf 10268893321) (lf 756688309610414104) (lf 10268893321) (lf 10268893321)) (node (lf 1368215) (lf 123155906297886) (lf 1368215) (lf 1368215)) (node (lf 1794139) (lf 8781650052977196253192) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 130853695766576) (lf 16846250171) (lf 16846250171))) (node (node (lf 105014166282383) (lf 1008898684836642856) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575599) (lf 138552827412566) (lf 12953575599) (lf 12953575599)) (node (lf 53332689952801) (lf 114358605185036) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244301) (lf 8781641078763290329156) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3260747) (lf 9463472261) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 1144019867797536832) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173263921290) (lf 9372080991117006307372) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 13429788193594314358828) (lf 7674638252865355120666) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 783713206178758790) (lf 3219847) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 62125695688749) (lf 1135032463510175844) (lf 62125695688749) (lf 62125695688749)) (node (lf 16443416773) (lf 6051252706886319079432) (lf 16443416773) (lf 16443416773)) (node (lf 958563) (lf 122056528871456) (lf 958563) (lf 958563))) (node (node (lf 120407194837147) (lf 1080947482781679640) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 136350717116456) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 8117261023746805940236) (lf 14698569883) (lf 14698569883)) (node (lf 2089087) (lf 130855843250256) (lf 2089087) (lf 2089087))) (node (node (lf 18144022470681) (lf 1026927928967725100) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575585) (lf 139654620758136) (lf 12953575585) (lf 12953575585)) (node (lf 1013431976714698912) (lf 84671925010446) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522841) (lf 8707863110767084290118) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9597689991) (lf 3473751) (lf 9597689991) (lf 9597689991)) (node (lf 97318121808009) (lf 1135017066589290568) (lf 97318121808009) (lf 97318121808009)) (node (lf 6375989319) (lf 9372081002112122585152) (lf 6375989319) (lf 6375989319)) (node (lf 9298240007367613317292) (lf 8191291202118238208026) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14295670937) (lf 11543273516) (lf 14295670937) (lf 14295670937)) (node (lf 132503030849705) (lf 1135043454868357240) (lf 132503030849705) (lf 132503030849705)) (node (lf 14967038103) (lf 107761266884616) (lf 14967038103) (lf 14967038103)) (node (lf 8121131061) (lf 8117360116132747804708) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805813403) (lf 1080949681804935196) (lf 10805813403) (lf 10805813403)) (node (lf 12953542829) (lf 105564793733166) (lf 12953542829) (lf 12953542829)) (node (lf 9298167940976811344076) (lf 90169349013516) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8523817057) (lf 7674737344151785357360) (lf 8523817057) (lf 8523817057))) (node (node (lf 123705863938201) (lf 1035935128356700206) (lf 123705863938201) (lf 123705863938201)) (node (lf 11953868501719538221060) (lf 9297933718055750565916) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 64328208785445) (lf 130851414065166) (lf 64328208785445) (lf 64328208785445)) (node (lf 3375401) (lf 8707863122861712195676) (lf 3375401) (lf 3375401)))) (node (node (node (lf 110512261111941) (lf 3457381) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318390243469) (lf 1135023667417153620) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353741) (lf 9372063005305799114848) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735783) (lf 8781388857392947822624) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14429659287) (lf 15033524320) (lf 14429659287) (lf 14429659287)) (node (lf 169332575739940) (lf 92369446043676) (lf 169332575739940) (lf 169332575739940)) (node (lf 15101239497) (lf 7674728314962298044424) (lf 15101239497) (lf 15101239497)) (node (lf 16443416757) (lf 8191345250811324891172) (lf 16443416757) (lf 16443416757))) (node (node (lf 14832345229) (lf 1026927928028200990) (lf 14832345229) (lf 14832345229)) (node (lf 16979959965) (lf 139650862661696) (lf 16979959965) (lf 16979959965)) (node (lf 105785658228184424395685918) (lf 7231916387398939181068) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 14167666968140198969408) (lf 129754184122416) (lf 14167666968140198969408) (lf 14167666968140198969408))) (node (node (lf 29140078370853) (lf 1080971125033140276) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023044231) (lf 8412724189696705167388) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892455) (lf 108861181181966) (lf 1892455) (lf 1892455)) (lf 3473717))))) (node (node (node (node (node (lf 155655) (lf 3424567) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 864793392365174842) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575395639430) (lf 9298185919634883772444) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1612349146650951718) (lf 8781641049076476379150) (lf 1612349146650951718) (lf 1612349146650951718))) (node (node (lf 900812294652502150) (lf 3457383) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11611185293) (lf 1026938372113596502) (lf 11611185293) (lf 11611185293)) (node (lf 131956429430988) (lf 9298276037806919712880) (lf 131956429430988) (lf 131956429430988)) (node (lf 140203773452463) (lf 120957017227296) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429642887) (lf 15436636262) (lf 14429642887) (lf 14429642887)) (node (lf 1482917) (lf 123155772080156) (lf 1482917) (lf 1482917)) (node (lf 16711852185) (lf 8781532959386884407304) (lf 16711852185) (lf 16711852185)) (node (lf 2056315) (lf 8781650068370359042084) (lf 2056315) (lf 2056315))) (node (node (lf 52228882915343) (lf 1134993976845107230) (lf 52228882915343) (lf 52228882915343)) (node (lf 1135009372759752860) (lf 131954818023496) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 140202699579551) (lf 7305793435686459179020) (lf 140202699579551) (lf 140202699579551)) (node (lf 3416479) (lf 8191246189211708604484) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 3195205) (lf 1597579) (lf 1597579)) (node (lf 3154452519) (lf 963875882702389312) (lf 3154452519) (lf 3154452519)) (node (lf 876635) (lf 8855211866882985787432) (lf 876635) (lf 876635)) (node (lf 16040943843) (lf 8191093043734633545754) (lf 16040943843) (lf 16040943843))) (node (node (lf 918828892453707914) (lf 3473779) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 131404458762415) (lf 1117015865977405536) (lf 131404458762415) (lf 131404458762415)) (node (lf 1531274456545771588) (lf 7231763262812585050120) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 7583965233) (lf 8781532972581023940640) (lf 7583965233) (lf 7583965233))) (node (node (lf 1253513) (lf 864774700667502616) (lf 1253513) (lf 1253513)) (node (lf 3825639449) (lf 139648580960286) (lf 3825639449) (lf 3825639449)) (node (lf 8255168603) (lf 6493893502061884063756) (lf 8255168603) (lf 8255168603)) (node (lf 8389501021) (lf 1605700) (lf 8389501021) (lf 8389501021))) (node (node (lf 122606218076303) (lf 1080956278874701864) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325179) (lf 138553498501216) (lf 17114325179) (lf 17114325179)) (node (lf 6510223393) (lf 8781641047976964751372) (lf 6510223393) (lf 6510223393)) (node (lf 3211535) (lf 130855037943876) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074117765) (lf 3260753) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061861) (lf 963880284506996808) (lf 31339370061861) (lf 31339370061861)) (node (lf 14832738501) (lf 9298185936127558189114) (lf 14832738501) (lf 14832738501)) (node (lf 132507057823949) (lf 8781442897289941483546) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1728659) (lf 3277185) (lf 1728659) (lf 1728659)) (node (lf 62125695672361) (lf 1117019160754192486) (lf 62125695672361) (lf 62125695672361)) (node (lf 16443482325) (lf 8191075019440519381000) (lf 16443482325) (lf 16443482325)) (node (lf 2056437) (lf 107763145932836) (lf 2056437) (lf 2056437))) (node (node (lf 8043618171440365453450) (lf 1143997877564981272) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622825) (lf 105564659515436) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057749) (lf 6051252709085342334988) (lf 68725987057749) (lf 68725987057749)) (node (lf 140203773386943) (lf 1818718) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 35736342732825) (lf 1144021519279570988) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288670369) (lf 6420178592157042720796) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023779) (lf 8781370833098833657870) (lf 15504023779) (lf 15504023779)) (node (lf 3375389) (lf 8191345275000580702288) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3342685) (lf 11208351879) (lf 11208351879)) (node (lf 792726454291169416) (lf 963886881576763476) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449731087) (lf 8412724220483030745172) (lf 7449731087) (lf 7449731087)) (node (lf 62129856897071) (lf 8707854079378573721626) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 954862087519223940) (lf 13087703092) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 864788446912544936) (lf 1144052856904466556) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 999917328870719638) (lf 1114120) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7852564533) (lf 8117450188125295378468) (lf 7852564533) (lf 7852564533))) (node (node (lf 10537361549) (lf 783713205909569566) (lf 10537361549) (lf 10537361549)) (node (lf 12550774941) (lf 123157382692916) (lf 12550774941) (lf 12550774941)) (node (lf 9298167940976408625308) (lf 90169349013516) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8389599345) (lf 8117504237917893689392) (lf 8389599345) (lf 8389599345))) (node (node (lf 8265006124671624773784) (lf 864790093830291508) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 7822338331541218279556) (lf 8855220867485170778140) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 125909316706469) (lf 8707655914397899292686) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440941) (lf 130856782774366) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 963872584167505978) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453641) (lf 9298275991627431346204) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857387704486) (lf 130851414065166) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 221195) (lf 3195245) (lf 221195) (lf 221195)) (node (lf 1062946280693858444) (lf 1117010364661170262) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5704933395) (lf 5682227753418909384712) (lf 5704933395) (lf 5704933395)) (node (lf 1144046262788341934) (lf 130852622024736) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 31338296188937) (lf 16644137080) (lf 31338296188937) (lf 31338296188937)) (node (lf 319511) (lf 138548935098396) (lf 319511) (lf 319511)) (node (lf 16711753881) (lf 114358336749576) (lf 16711753881) (lf 16711753881)) (node (lf 17114833147) (lf 107763951239216) (lf 17114833147) (lf 17114833147))) (node (node (lf 86441664369572614550765582) (lf 783718703467708456) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362592303) (lf 123159530176596) (lf 4362592303) (lf 4362592303)) (node (lf 1144037465621446814) (lf 107761535320076) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3383707) (lf 8117504248913009967172) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745435815) (lf 1026927930309902400) (lf 11745435815) (lf 11745435815)) (node (lf 1925325) (lf 9298023798844391161900) (lf 1925325) (lf 1925325)) (node (lf 68726792478821) (lf 114359544709146) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 9961593097067773902854) (lf 3408249) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 855780697969049742) (lf 1144037463741677664) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832804051) (lf 84671522357256) (lf 14832804051) (lf 14832804051)) (node (lf 132507057660081) (lf 8117504229121800667168) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416458905) (lf 954870333587488792) (lf 12416458905) (lf 12416458905)) (node (lf 8120705081) (lf 105564391079976) (lf 8120705081) (lf 8120705081)) (node (lf 14967087323) (lf 8781289767206029213708) (lf 14967087323) (lf 14967087323)) (node (lf 16980599021) (lf 1622086) (lf 16980599021) (lf 16980599021))) (node (node (lf 7010483411371519295630) (lf 1144006673658003496) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1581121) (lf 138553766936676) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 129751768203276) (lf 15101321425) (lf 15101321425)) (node (lf 3326223) (lf 114362497499206) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (node (lf 10920724719606218145828) (lf 1026930679290298440) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14832738445) (lf 9371954901322555981888) (lf 14832738445) (lf 14832738445)) (node (lf 139104127590605) (lf 107762474844186) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10537345171) (lf 10470121500) (lf 10537345171) (lf 10537345171)) (node (lf 11216124835161333678124) (lf 1144040762276560998) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1540282755446358086) (lf 90169080578056) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 2056403) (lf 122056797306916) (lf 2056403) (lf 2056403))) (node (node (lf 51129505521691) (lf 864776899690758172) (lf 51129505521691) (lf 51129505521691)) (node (lf 1414197357364863002) (lf 123156845821996) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 12839492374438441861204) (lf 7305631306099873546252) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 140203706269886) (lf 1949806) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10625756967207516225564) (lf 900815592314437678) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1614019) (lf 6420223628153316507676) (lf 1614019) (lf 1614019)) (node (lf 15504007331) (lf 8781388847497343172622) (lf 15504007331) (lf 15504007331)) (node (lf 3490079) (lf 122059750096976) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1417261) (lf 1026937276360065108) (lf 1417261) (lf 1417261)) (node (lf 12396716473473078771784) (lf 8855446079352376918102) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 69826438324271) (lf 130852219371546) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5838675991) (lf 13087801408) (lf 5838675991) (lf 5838675991)) (node (lf 1080969475564880040) (lf 109961363914776) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14430150809) (lf 7305703361494888349704) (lf 14430150809) (lf 14430150809)) (node (lf 16712114389) (lf 108862657576996) (lf 16712114389) (lf 16712114389))) (node (node (lf 14832378013) (lf 900827138461597726) (lf 14832378013) (lf 14832378013)) (node (lf 16980123829) (lf 138550948364346) (lf 16980123829) (lf 16980123829)) (node (lf 69825498701855) (lf 108861046964236) (lf 69825498701855) (lf 69825498701855)) (node (lf 8389533761) (lf 8191345257408394657840) (lf 8389533761) (lf 8389533761))) (node (node (lf 11208532131) (lf 963869285632622644) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 8412616103305648078876) (lf 1630279) (lf 1630279)) (node (lf 134705543946405) (lf 8191237152325639897102) (lf 134705543946405) (lf 134705543946405)) (lf 3506479)))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 1080966174479351866) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455614601) (lf 7822194193255813709854) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925227) (lf 7305631313796454940698) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 3342701) (lf 1155085) (lf 1155085)) (node (lf 61026184060943) (lf 1144031966183538774) (lf 61026184060943) (lf 61026184060943)) (node (lf 14698602707) (lf 7305541231908302716936) (lf 14698602707) (lf 14698602707)) (node (lf 62129856946257) (lf 8707655924293503942688) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10805780631) (lf 17046790270) (lf 10805780631) (lf 10805780631)) (node (lf 1515671) (lf 98966650126366) (lf 1515671) (lf 1515671)) (node (lf 1117010369560772760) (lf 8707854069482969071624) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17114816747) (lf 122057602613296) (lf 17114816747) (lf 17114816747))) (node (node (lf 122606352326811) (lf 864783496760524840) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228243487) (lf 138552693194836) (lf 4228243487) (lf 4228243487)) (node (lf 6510338141) (lf 8781541968785162420236) (lf 6510338141) (lf 6510338141)) (node (lf 3326217) (lf 8191345268403510935620) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 2483134469) (lf 2483134469)) (node (lf 15503515811) (lf 1116998270033264704) (lf 15503515811) (lf 15503515811)) (node (lf 1925339) (lf 9298167914032467279916) (lf 1925339) (lf 1925339)) (node (lf 13429788193594314408036) (lf 129752707727386) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 86871016292486) (lf 3506553) (lf 86871016292486) (lf 86871016292486)) (node (lf 1071961176664227982) (lf 1117018061242564708) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832804037) (lf 8117261021547782684680) (lf 14832804037) (lf 14832804037)) (node (lf 1085498367919390896) (lf 120957017227296) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 32437673631771) (lf 1026904287253135384) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526453) (lf 125355600674856) (lf 12953526453) (lf 12953526453)) (node (lf 14967070931) (lf 6493947545257412608012) (lf 14967070931) (lf 14967070931)) (node (lf 16980549853) (lf 122059750096976) (lf 16980549853) (lf 16980549853))) (node (node (lf 8191210140627843072142) (lf 864785695783780396) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362477601) (lf 138554572243056) (lf 4362477601) (lf 4362477601)) (node (lf 15101304993) (lf 6493947546356924235790) (lf 15101304993) (lf 15101304993)) (node (lf 3408153) (lf 120959567364166) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1543626759) (lf 3359063) (lf 1543626759) (lf 1543626759)) (node (lf 92919941079177) (lf 1080973874818842696) (lf 92919941079177) (lf 92919941079177)) (node (lf 6376005711) (lf 9372026958916594040896) (lf 6376005711) (lf 6376005711)) (node (lf 8855504637150434525356) (lf 8117459189826991996954) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12147990681) (lf 11275427880) (lf 12147990681) (lf 12147990681)) (node (lf 106114751783085) (lf 1135039060579942512) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967038163) (lf 8707601867903835865096) (lf 14967038163) (lf 14967038163)) (node (lf 8389599349) (lf 7231916400593078714404) (lf 8389599349) (lf 8389599349))) (node (node (lf 10478164982626875817996) (lf 1008892087766876188) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 138001528610971) (lf 136350985551916) (lf 138001528610971) (lf 138001528610971)) (node (lf 12839492374438441811996) (lf 87970325725196) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8523849825) (lf 107763951239216) (lf 8523849825) (lf 8523849825))) (node (node (lf 106113677910169) (lf 1008913530592428078) (lf 106113677910169) (lf 106113677910169)) (node (lf 1613893) (lf 9371702679952213475356) (lf 1613893) (lf 1613893)) (node (lf 59930162520101) (lf 120955809267726) (lf 59930162520101) (lf 59930162520101)) (node (lf 3326241) (lf 130855843250256) (lf 3326241) (lf 3326241)))) (node (node (node (lf 9740205152082650513412) (lf 3375461) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59926403915789) (lf 1080980471888609364) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513271053890756680) (lf 9298240000213807661152) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 110621361578709332567638062) (lf 7305649331493499338784) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10268893331) (lf 14228676692) (lf 10268893331) (lf 10268893331)) (node (lf 1387172460663054372) (lf 138548666662936) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 16711868617) (lf 96766150443016) (lf 16711868617) (lf 16711868617)) (node (lf 16980549813) (lf 8191291207615796346916) (lf 16980549813) (lf 16980549813))) (node (node (lf 1286285) (lf 1008893187278503966) (lf 1286285) (lf 1286285)) (node (lf 12148121757) (lf 131954281152576) (lf 12148121757) (lf 12148121757)) (node (lf 105785658228184424664186958) (lf 1146892) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8120967233) (lf 122057602613296) (lf 8120967233) (lf 8120967233))) (node (node (lf 24741763391523) (lf 1026927929504596020) (lf 24741763391523) (lf 24741763391523)) (node (lf 98531217821735768159698950) (lf 9298113862040845713436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099004218327990436) (lf 7674737325460087685134) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375413)))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 900825487919087680) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399305) (lf 9298059819944828796958) (lf 14027399305) (lf 14027399305)) (node (lf 8255299691) (lf 90170288537626) (lf 8255299691) (lf 8255299691))) (node (node (lf 9887652997285959254020) (lf 3309935) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 91277957943850287122137102) (lf 1035951072684589152) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1744981) (lf 76974940848136) (lf 1744981) (lf 1744981)) (node (lf 62129856716849) (lf 8117450185926272122912) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805780617) (lf 783709907374686232) (lf 10805780617) (lf 10805780617)) (node (lf 104465954029718) (lf 125354929586206) (lf 104465954029718) (lf 104465954029718)) (node (lf 6376104027) (lf 129751499767816) (lf 6376104027) (lf 6376104027)) (node (lf 16846119099) (lf 108864805060676) (lf 16846119099) (lf 16846119099))) (node (node (lf 122606352326799) (lf 1008913530189774888) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953575583) (lf 139652339056726) (lf 12953575583) (lf 12953575583)) (node (lf 6510338081) (lf 8781587004781436207116) (lf 6510338081) (lf 6510338081)) (node (lf 3260685) (lf 122058944790596) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1122437) (lf 3342667) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 1144021520621748288) (lf 1384489) (lf 1384489)) (node (lf 14027432133) (lf 9371954891426951331886) (lf 14027432133) (lf 14027432133)) (node (lf 132507057873125) (lf 8117360110635189665818) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (node (lf 35737416622121) (lf 1144039659006836836) (lf 35737416622121) (lf 35737416622121)) (node (lf 1745093) (lf 87970057289736) (lf 1745093) (lf 1745093)) (node (lf 958547) (lf 8707863089876363362336) (lf 958547) (lf 958547))) (node (node (lf 120409073901723) (lf 1080971123154092056) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526441) (lf 138549740404776) (lf 12953526441) (lf 12953526441)) (node (lf 16846119067) (lf 8191048000041778364428) (lf 16846119067) (lf 16846119067)) (node (lf 8523735135) (lf 122060555403356) (lf 8523735135) (lf 8523735135))) (node (node (lf 35736342749213) (lf 1035935128222482476) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691323553) (lf 139654889193596) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859683) (lf 7231844330904412749838) (lf 1859683) (lf 1859683)) (node (lf 3162395) (lf 8781650087062056714310) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10134560903) (lf 3490135) (lf 10134560903) (lf 10134560903)) (node (lf 101716168319113) (lf 1135017070347386952) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449731143) (lf 8412670170690432434248) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 114359544709146) (lf 1957999) (lf 1957999))) (node (node (lf 810733705035399300) (lf 13087637548) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 132504104607919) (lf 1135043458626453624) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430036119) (lf 108860778528776) (lf 14430036119) (lf 14430036119)) (node (lf 8389566565) (lf 8191147092427720228900) (lf 8389566565) (lf 8389566565))) (node (node (lf 121506840682651) (lf 1116978478823964700) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953542813) (lf 123156980039726) (lf 12953542813) (lf 12953542813)) (node (lf 8265136760400524181660) (lf 6493992581253686394892) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8523817025) (lf 8191246178216592326704) (lf 8523817025) (lf 8523817025))) (node (node (lf 123708011454621) (lf 1080959577409585198) (lf 123708011454621) (lf 123708011454621)) (node (lf 11953940559313576148996) (lf 6862972507520915324956) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13134604257418382426148) (lf 7231916388498450808846) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3408169) (lf 8781650099156684619868) (lf 3408169) (lf 3408169)))) (node (node (node (lf 756688309476966532) (lf 3539301) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130304007577765) (lf 1144030862913814612) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353737) (lf 9372081019704308629600) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192058031) (lf 96767761055776) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10671546515) (lf 15033983072) (lf 10671546515) (lf 10671546515)) (node (lf 12416622757) (lf 94568469331996) (lf 12416622757) (lf 12416622757)) (node (lf 16711950549) (lf 8117450172732132589576) (lf 16711950549) (lf 16711950549)) (node (lf 2039929) (lf 120957285662756) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 1035914785042776094) (lf 1302559) (lf 1302559)) (node (lf 864793395117523100) (lf 116561655005256) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 140202833862875) (lf 7305703363693911605260) (lf 140202833862875) (lf 140202833862875)) (node (lf 14167657960940944228416) (lf 130853695766576) (lf 14167657960940944228416) (lf 14167657960940944228416))) (node (node (lf 55528357437477) (lf 1135006071473012788) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035945575462789314) (lf 8855446047466539712540) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 61029808365639) (lf 114358739402766) (lf 61029808365639) (lf 61029808365639)) (lf 3506485))))))
set_option maxRecDepth 524288 in
private def p33188 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c1207bc02300260bcc40f87050dde425c01282f30026207c38286ed043e1bbc37586d50d8e235c192830d14d2292407b8a7b14da1db43ab820114ea29fc1d0874b0cbe19f453882f704521e363c6880081ef235c186881f0e0a1b5437686eb0dde00941798013043e29245348431004e0fb436384c90046297455d8757157e0e843a680f701c92976264820115862a1c2878a5d0eae29841d0908c950f0bcc85249d58f1e2752524c431004e004c1f682f300462922534c0270862004c1f682f300462a1c524ca69153208045618a5114912a1e54380270862004c1f683250ee2428455d8201153a41ec2878a5d15870f647744a9d81de072c17d893b02212a2e45f87b6950f10c421c855d004e004c1f682f30046288c5148a2d147208042a38ee707b2287c528c50f01c9207e179802300260d2440f8a098a060392451c78f11461b124eac8571ff11ed683387b4939f10e421881750abd24ee3f087b692530c54189874b0d9a183a40fc34906860c5418982f3061a132446b8027004a006c00980850802207c27f892901de24ec0398947139e28c452a821f13aa28b24e7c0730036009c2008317062a0c4c21c8095012628244e785890372294452a8a9d0eca2b3252ac5c70c21294617980250026087c04a8093195232e468c8cd5030e08044bd4a098862009c009848114121de454e8d091a1e184420585c707d2340a504c2f3004a004c56186110b8e087c55989d5840233524e7c31506260c9404a89cf153a072c3b8811515921ed4387878f06b21d2c4018a150d020e3484d89da939f19f4309494787e2342249dc325012a287c52487710ef21d940e58a5d14aa298438783590e96282433e8681071a29444e78229057e0c4482e83b89253132400d80270802249c83d893312521de43b2893d128e1c3c3a5867d12760fc483c8d08903f004c1a482f3004603923f0c8bf0ff11ee618b8313012a024c0d785b103710c8638d874c861f1e3c4018310861b008c0098a870e0a0d2419e830d09fe0392186ca870e0a1ee4186833d06920d0c190831311ae0c3c28184f714ca27bc513893115061ba43b887790eca072c5488a8b152a0be438787f90e961e1c340881f21390c3e54387050f720c3c186834906860c8418988d7213213b45138931150629143b887790eca072c0398a9115162a54387874b0d02275415f83b904a6208445987e0a133426438250a58046004c07250a391862202850ca7b0ee2288a84fc9ff0ee2279a543c8d7087210c400d80130dd61bbc3788a8713da27bc4ff84f709e613ec04289e913e2157449180730a8e3452543c6f100261bbc0118a8709f60392841c02500361d2c3a686810cfa13748414a87804a1bc400986ed043e1bbc37588d7087210c45328a871522080484f8a830aba151c77f509f8dde1bc40098023212f143407247b991ae0c4c19083430692426428184ed09fe29145138931212e2a0c039838d0ef21dc43b281cb15162a4454a81150e1e1ee43a587890d02208484ec9d5057e0ee284dc227062142660118013067a0d2407250978626025450783590e361c5454a8759152142560888311201e1ed2849c7b911662082848c6eb0e09423e1d0870f211b03dc3a6478d9fd61e3444540f7887202540498027004a006c009858b01ee075c0d74ca39946061c656481d903a0ee2845c3ab0e9e0a8c18f5089835e162a843c70f05061cea842ca370ef22a92841c23d063d181e1f88606a103161c0dc507f8e361b4a83eca2d03fe26da83dc93312861dc4493507980e6232a83bca8707b2299283ac127010941ce7628f1b04ee35aa838c3930e160d327f9c71b1fe541be3b88adca0db220446187b4a0d707fc12750699102230c3ee50679186215a64bc70f0e950ad664c8c950816325a159c2b306320ad2832c5b7024605bc0f6506383de08f2830c5350285417e188905da01e20722fdc2370b9e183a2fac5f50d9217ea82dc313063209a2644cc53190e1d646445059898a157a82bc0c50285415637c85f0a0a70e843a65051868a09aa827c16b209b024402280a2a097136c200504981220a2c2288047014922464488829915620a2823c44f008a05e4051429f853e0c443f588b3100d100e1e88402a08b0244024844b0149410e5708aa50eca28da820c33f068a07aa81fc27d01491fb645087eca07b08cc309426784ce0c5413640f781f203dc2c58439005d40ee04980b8a07308ec81bc5c70c1d40d601b827101361fce166879b117a1fca819c093016e02e40418081020a0ea41a28ff48fb302443ec478581361e743c2882907bd40c63cf902f913a2192816c3cb0bb600ec1ef502b8c4210f2814c6af090d1f6e43787daa04f14dc36950258d52188432b5023852e406a810c53b0879081e01b82070137022c04d501f80760924206901d80aa01da80dc08d0161406626890178d8a216480ac8bf114920c645d8830a0271a6431c501186221fdc807c8c310054036148869305d5402e12e8082a013016c058500788861aa42425005875a1c3c7fb50038f32400645d87a48237046c18f4fff91761efa7fec89510de1e823ecc4450149081e103879d11561f627fdc42f09053fe624584d09fef160c3a64ff584660c7a7f9c3a706b13fc61058215005d185611d86149fdf08cc3074fed8b82177a7f5c5c10c05) (ReplayFast.packedGroup 6 0x8c0098943123603dc2df8943031e208414f909b132d0a7e07b85bf1286063c14f85b10b06208484d8801124e025448e89e706f60d944a78a07037a1bfa48ec02300260bcc56180df06fa26da410c77512150a7e38790530e9a1d241c583ad0756197c4008821053e249c3ba893c9043265c3ba89a6853f03b419a809510421bcc39d865105d224743ba89df044e0afc14f8e29030e3c5a48ec9cd136e4274561894f06f6279a410c91d0eea27344108a2c923b277c5598821844e1b644e4480192d61dd44c0418f8e1e008c009818f037616dc2d890530e9a1d241c583ab0cfa2494400891d124e247c4968333057e1b6c4104801a12e249421d84390862009c01280230036004c39d864507da1744369849d09e2021447888d711ea24040398800924b009c00d801309fa13a4042840111e223e446b88cb120a01cc4a3418f8e1e025400d80131532283c0c786d50db21b6c36e89250e76191451689a112f624dc53689f5038613f41bd8365010a29344ac8a1300e604dc656492595321c3c04a85ab0ab615643a68a23125a25c44a983a703861bfc506418f8046004c0c7891b8ab6156407047cb826e06fc70d46ff826e384a0c7ca0f15321c3c37f892507160eac4d287490ad2160448d891d132e263c4b283351356070c4dc87cb1006063c18882991d1d246e38786ff124a26943a4858107560e2c54c83330e0222b43c78803132a246c48f8931044e03d418849958e1e1d242c08a99135626524d2c31b0e1e006c3a3867d0b7a11fc35484030e761b2c37a84e70a2d265619983ab07161c04456878f10060c4411388e0924b283c54c870f15061d2c3a6865f0cfa1a042b48581124a0cd44d589db132e26544c78965134a0e340e1822b2129283e54c870f20a616ac56a88d720a6160483d83a1150615a43a5867d124a26ac19a865f13b7283c4ed90a11429283e1148701115a1e3c401885711020c4430186c309a2283c1ca8974a143089c1c989c8a127230c4564ad58daa1b6436e873b06de19144fa4925923a246c48f892512620ccc113839301ea0c44401880b0f1e1e2c456885f0e021afc26849439286424a564cac90ed61d9c5194ac995aa1dd451c49e38126089411482271592278c33e83ab056d4176199905ca12703dc556c9130ed623b23f1c8a10fc5250e07b8943155a41ec470507d87920c541574aad81ee232c1d08a83066a244c47486d70e160e4c1a689b9101d2a6604a80930b0606c2541c09514231c6c1ac49ff9a9235cc0a78d3493e325843b3895c93930c4440189b98f1e22b438049ab81de03b44ba499d8dba1c024a1c9130ece242a2dfc8fd01ee1da448989430b7e0dcc46d494381ee1ddc2df802300262a744db837d1372037a2dfc0f7128642242df8957947a1ddc55645bf81ee250c54e90930e1e16fc4ce893314521dd455082c506662b0c4f886f70e760d941bd86451422255c54c838d038e1b6441048b1916622c22dfc0f7153a09bc3b987771466265c2df8ac313cd16fe199870f08721bdc39d862b0c8a41f451686d90e0222bc3c388790bbe16fc2e086d3146219f43a58749075a135c2c54943a12603dc84d8aa913561da44e4836d128625824d5c0f7213626ac84989ff15520db44a1895692ef03bc0768a83124625da554d0a1155a1d4c55450a18ed21d74572494393f226ac04a809111fa1da44a181c920f6278c84e83c51d0e384c84fc1511a9141ee04982df20f5427604a809105763c5471481511ad527ee012801b0cfa1a0411e49f993f22a843b48ad493f31d9c3b98aa8939327fc4d547e98026008c06f46bd9586197c19989f10ee627ec33e868113f2272411482bb07260a743f487eb0f1e1e2445688850e021af4301509b8026008c84cc37506de037a84bc6f701c9424e21c8431097642360bd855e90430ee4410878911621c02844c75d0ebe28a2840c3290dba3ba283dc6810565417612987010fc6228445a4ee985f21fe43c38e71915e1c024dcc36f06f226dc3bb89b8959b39c474682771a9126ae4ce8769135527fe56189f10ed227fa561c3330dba07f455dc70105ee1f844574a9d953a2aa43b58a28953b1da43bb8a38836b0eb40d741b183620c6c0da4a87839a29ee3cd8a75917a1f4a538c6f30c8a17c4366873a92470eb44914a5d9cca368c0a68eb6949316d42af49e98b8e17c208ac3b9212604524e7c1511a29248e04a8093020a420207bc0f7121d0c3603f842081ef235c013801b00260c3426480f70de2273c28185070dde13fc20089e91246021438289f100e60c541a1894713ce27e43bc87650c2627ec33e8a02939f1bc407b830d0992235c21c8095012629244f88a5d0dda1c1418983170686279c84f87790eca27ec50186450e1e1cec3a689cf2111297637889f113da132401380230872127421d802513ea2974287892301de29c438283130686279c84f87790eca27ec501870f0da61d2c33e85d094e31b1c375909f13fe1db43ab89fb14060e843a5874d0cbe19f42b489f914d33fe41148feb10bb2174443c8a1110d297637889f5004e10c400983ed13e227b421c851313d20d241ec87050dd627fc2ae85471f31292637889ed099210c4013801b00261434284808508020f9c49189e900e6251c4fc881f100227d240fc6ed14aa0c54382480187b2340a378c6f1067a)) (q (ReplayFast.packedGroup 6 0xc644af83e9129a28b42ad8559129e288c09b83d91c9d26162d585b1130a253c1bd908113cd261604a8091026e386c6a087cb82a63992136c18f01ee1dd413687cb12ef13f44aec50b053d253638789770e751f2e4c7870f087610c44a682330f9616dc2d8874d06260eb44c2895d0e76257c4bbc6570512421c132495f804e006c2e38a550da61364200495d94b210c404a8093004e004c37a86f314f20f9c55b83d91c9e37c40c38f9e8f9725344988a1b0e1e009c011801b00262a644c287cb209610044c384e909ea136430490970da51f2e04a861114aa1b244ae87cb12bd257621d84310ab61cec1be8656929b251c2d885810b06006c2018095012629645638a8f130a0fc47558e59030237f24a3c70f08762572499c5810e9a0c6c273426d8ec61dd407b898f15c1063e07b826d031e263c4a64873845e0b6c157418f84da063c07b45a9825a02020c7c33f121642440c7890e84db03dc0128013128e0cfc172837306de16a435986b90c8a08844e6826c8b53251c1b7837506e603dc172833f004a004c2d486450442099418c8995079116a64a3836f06ea0dcc07b82e5067e268421d84390862009400986bb08d227040dd83bd139a099c13581f5044208bc11986f30d221c3c3a6873b0ad2150c2af89db0a0a239419486dd05ee1fe43c387b710e616a449989770221276e2188482932f1b744cb49cd8862271620f8482938303dc4a382e50d760dbc1b9833f087610c4013802500260f2418c83a1073a099413586910442107c37985c70be212fc1f349b989b6162a4dbc6d30c8a17424a3c947134126be25786d28d831b0426849a78de6191439d49a1934203da4d2c39f079126864c7890e932f0ca455d49958046004c09180de93230eac340822f056d263e1a3909092bb1d344c3895787561a2a4a6c94d15422b443bb8a32929b42144a68773145125363ba87771541252e18c831304d5251e4ab88fc924b008c00980e68dff253482146bd8632099215ac3470e09063e3b988fc81ef03dc0c7895712b9063e07b895d0eba1dcc4a382b5031e269c56c83a10e1e2a0c3a58a1706e60dbc35e89c0831f03dc4ae894b128e0ad40c786ff06de1d744d78a0306e62492491c6db1ff21c0484988568dff0dd41a084390862423c1d0870f09de248c3a583c90dfe157c4c0c6ab0e7525861278311201e1f724aec2b511f9255e3bb88ec92a303d47fc494da112255a4a5c123031d251e15a818f01ee2a7455483410742046418f82b501ee27e4554818f153a0e844a581d720f610e4012801b128d252e0c780f7056a046454e89f915520e8483d8341087202540498025003606bc18f8947847a27ec3a7874b0b161b3426d860c928710c4013801309de13e41f349378b8e183237fc4390d8e1d34841858a856b063c07b86ff056924c61d38a828dff140406b86ff0db61b744f646ff8dfe3ba44724927915e20863c388038ff20be237fc3330652264215ac18f09ea140407b82b5129a254c4aa83330db61c04456878f10ae1bfc2b485b11ff2250c07a894a8dff063c28082b512a613d44aa848b01ee1b6c4a683330a16254438088ad0f1e215c0918947126225844f886ff07e21d4c4ad89630cfa181e1d0874e856b063c27a850b0a0203dc15a85b103b20784556860711ae234c47c88ed11ea23c419980f509161d7c36d89170e02261c456867d0f1e241442b83f109a5181e41088ec856b063c27a850b0a0203dc01180131006249c09380e70dee181c15a89370b6a26044ae49878e1e1d224c0c6f7037e24f448b85751d792576513875f152a24f63878749200e1cea49bc5bd0a8606fc47c80130862009c1f388f511e2200607a809501261b6c24584a9109a1e3c42b84d3126e24f470a840b1c310ad6013801b080215a42d788f9056a235a0dfc1bf11d90ad60098431004e0f9c47882b511e9181e0c780f70a02142c27a8127002610c401383e70c0e16bc4ae88d30b0625944008a270ebe2a524b2ca7f0ebe288a4aec965132e160c3af89ae900315a400d80270802234c2c182b514c21d7c50f42b58666122c36d809501221c0445688af0f1e1e1c42b884f099e12ac206840b056a32d40a68cc28c0f025404981b112ca25c44b6897512d6200419986db0ebe1c044c488ad0e1e1e3c3a6874911020eac32f867d12ce25fc1138606924f063c40185010026008c48fc36f01cd200e0c78501087210c42b288f501ee063c46b833309ea1b6c48f88030ed615344ae8a2690072b2436d8333152228e43af8701130222b454c89e30f1e261c40180f507220c4248fc0f7031e235c27a8927123e260636d833315ca2a542a6895d89161c0425488af12b322fc4274927831e140409380130862009c28583e709ea006c20083a115062a6404a891311a623a42a68137124e32da4a3c48b12620fc44ad8943129603d47fc85690aea258c387874920a619f44a7877512b9250e04a8093036203e42c181af12c60e7c3af894e927b03d40c38ff8926f370c2058dbe9263025404984d3099e03d42b481b1129524b66a78d4d08163542493c0951c96395c20688f08dff25843b5894e831f063c37f8916924b2b0c4e246ff81ee1bfc48fc7531225247636d87008dff426c37f491b8eb6245a37fc8ed031e03dc2dfc75f122d0a7e011801301c20dec072418f8b7e) (q (ReplayFast.packedGroup 6 0x162a4aac84b10ce11c4211855084db00e41364953809a111c26283e6929f06640ce831e928f08a47f5493d8b4611da498cffd0c7124b64378894924f112c0544925886e162a48fc67b08790c861d383209237010c20e83ea922f0d1c13549018246079a47ccac9146e2b743b78ad08f4b1e9445d879091eb048c0f647878f0e2a748378aa491d3352c0a88e9291cb10e421884bb0ac9233e18b8313037120fe41f84289197133c42148b78072220604d885788e2209e3d1881b109520862db85628f2b22ac3ca480f921e1da447e48038f4e200645e888e8ff71bbc15a47f987420f223ddc4f50b211ee6049839d20f91e3e0a98e3e8f1704dc1a74789862e0c4c0d74787953a28da36ec529030e04e236ac31b07911b06119809a8b7f1e9c267c8bd104d09b61368098853f12ec2af426d87ba08ce3d1881b105d076641a88ab0f5106fe0938080831f230c4074115837e23c407b818f04da1b040ec829f0b6216dc0dd898f0872009c011850b09e2127426785bf05c20ae401280130e1e40144c3867d0f721d3411986f30716088482d8071119623b419689ab0229133e3608027004610e40c784f1093a09b407b81d90b7616c42db802500261ae435d86450c9a133c387867d0e9a08cc189831904420992267c1d901ee1b04267829f86ea246a0ecc1bf04da063c0ec847f11e10766360892501ee06fc360898f031e07642b4829f12ba287c52c8a410ebe0cbc5308581148a156e07a8922853f257450f8a5912da1d7c8028a6083b3063c2de855b037e1b04011801311e2142c07041bf8d8209b40c780f7086202540498027002610241f381d90b6e16d42d5855b03621b740df86d5053e234a36ac18f03b2156c04a85b7012616ac0d880f704da16d436e81bf0d82150c36a41bf837e233a36ec2e50e721aea0dfc1bf11a51b5604a80930362004c218802708120f9c01186dd12e20f644bd86d505e6039a36ec8f5131e243c0098431004e10241f3802301c2039c40084f505e641dc36ac6450bea084c472429f8f163a820ecc0f7131e243c36080130046076419788ed06ea247a0ecc18f03b213d4360829e899f263c2df41d98d8203dc136898f0046004c0ec84cf123e16fa267c4090036009c200802308721274009870f0f76039c119c43b004e009437b89b70e75076607b818f04da1b044c784090a2e07640dd809501260dd41bd8369023208cc36e9005035e25941c586db099e1d7c4f38a0705f21c343fd834d0f12204a267c6db06f61b544938a0284670dec47c82330ebe1b5447a88e5115e1b6c410423381ea0dec51189e70db6200c3c38859115e3fe42ba86d483b3102436080f704da263c28b818f03b20dd40ee837b024e1e3c36e8233144e299426789ee8f1f40142df46dd86f625ac4b88969099f1d7c36d89270da908ce204801b004e1004009843107ce10e40bf80f5099e08cc2c8873d0daa22bc491878713da1fe436e82f8899f025404984cf0f16103470b81871b811e2e04a80931b7e061c70a44cf812a024c65142339d423aa42068cc683b31b040118013123e102400d802708021b0407b898f0a2e004c21883e7031e1e3c513894f14461b6c1198a310e020fc445b878b10be122c04a809312ee133c4b5856903b206c2119c095012208cc52a891714591e3e204801b004e100436080f704da263c28b801308620f9c0c78095012602443af86d5115a22bc3c7878710ae2204427890111d229fc54a896313121b6c24581d9036215a42d784ab0952049c267892d081a24760a88cac91d3102400d80270802008c21c849d01261c3c4c890050f76259c4ba88e912fe1cec1f8822b0de618142e0897a9203215c204801b004e1004480895312aa258c4bb87bb07e2256a36ac91d0e1e1c0436a86d90db61cec3228a6c923b247453f4901802610c4013840907ce0254048890114fe29c455f891787b224167cc8e4f02a2363a480c8570812006c01384010f7623d447c890507e225da474c70f0026009c21d8025004619142e886d30dee039a3ddc67d20791b0607b826d131e063c21d802700361bd4280855909fa13a420086c1037616ec4a3890f11f2232c480833501de1b6438088b70f161eec08847b98e1e26044c346c1831e13f42ac85010dea03dc36085bd127a263c0118013121e245c3af909911d91b060c784e90036009c27e84010ab2140437a80f704da263c21d85690b5e251c3dc8931200a243c48088f911a6232c47486d901de0e5419a8701115a1e3c40788570d820d323dcc0f704da063c274898f087216443dc895f05ca16fe47685bf121d257e48789170ebe2694476494d846618424a3c6450e761aec358870f05ba2534348426d84da242a48dc0230026048c070426d831e03dc21d84310126009c00d826d128e13fc37a855909fa13a4200895f123521ce1ce887292bf1c3c1d0873b10e6325c1b986570d1625361198a54928f09b4492c36f06ea249248dc91b121d09b6136818f01ee008c009898f146e1d6c51e870f200a25ac4a686c90daa1bd437b8a2313ce0ca438088ad0f1e215c4af874d128e0c6430883ef12ee289c27a80e492ef03d424584d292bf15a42c08951144d2536802896b1262281c387898f146e253418989850e9925364988a070e1e263c51b843b08620254013801312ee287c4c2874d128e) (ReplayFast.packedGroup 6 0x22ee30c82970ced22ce12c8261063d22ae03480b691530f1c51848a780a61e64800901a914b00c44b048a180ba40ca136c08b04d91e1601c8784913b1154559489988aa2a9243dc3cb15911b7604786dc90eb024481f43dd87960f721f0c3cb07c10f6e1e583da87bf0f2c1ef43f7879a0fda1fac3cd07e904e604781388167023405940ad811a02b2057c08d015d0fce1e683f28133022c04c409d8116027204fc08b013d208e4f8845513dd206641188188f7b208c3de48079166201a428c8b310f5206e45988508f8b206c3e247af90361eba404c8bd1011003e45e800e90bf21d442f485590ea215243ec8a110f921e645f88a48f0722fc3c1486f917e21e2408c8bf10211f2645f87c88183230c060486990de232241ec89d118d20d64558834900b22ec402478191761e0241dc8bb113120e645d88688d8b22a4362480b914e1b12214c83d0851202641d8428900b20e4214431190160c423d9c80906211ec6402831081831ec406047838f660302007c783001d1e063c0800e9c2b056c051842d0285381e230808d201137e602183e892370f3c48d49cd8b762732493c091124d37ae04a9060828b02540a24141812a05020a3c095028d052604a8148880f0f4420343ff87a20ffa05ec0930179050e04a8142893b0f4c24e40a78122029a054c0910151028604880a087cf0f3c1f3440587a21012200c3d1080117461ea85d087cb0f3c1f243ed879e0fb21f5c3cf07d50fa61e783e8816f024c05b40a581220292051c0910145130e1e784c292a70f3c4a94dd3893e157a44dc6770af6226c436c89d10d9370e305823c9b83018c08f803f1b0f10640404d4f863e048418180de998f133c3c944c3809e111c26185ef07d9330e2db8ca2953314cc54c4cad87a2104c4a94ca3888e416205ac11f14ca098412c894f016a078a572c2a120c52b86150831e913f21bc44f4add879e12dc1f64ad98e7e19da05ac94f01260efc16d831f00ca02d256ac043088e0f3c25b841d07cd2b461e38ac28163016c04683cd0f261e9c419807500ee02bc05883f301de0e5c1138960959300e413b85db0f092b1e04687930f4e01d4057810b02fe0792561c05f15852ace0458ab29587018418f4abf8c3219da4b0c97f00ea0cc44b04abba0d2093a55bc8910c71276e048844f02e6276a554c40b00722aa42394ab380622aca3cbc81b0f2d2ace5528aa990861e6c04c4aa5881e11ca044c59b08e9021e043801101112a861e78447096e013c1f342ab80aa25fa111c3110d8a4054402421b8446005c10d40b98126019c15580b8953b068c18f4a998a621b4a4f8c9f108ba117c7e9480d8622208c40647c1917a1f0253ac02901c9218e53a8862952b0f3c21f83e694c3024c29d8a6095231e4c3cdc8bd0f3508461088266951f0f4c21e4a8b8b5e1202541c3cf009e0fa24b3c09512cd2196222904e9057219444e882a94ff14bc2af4a798e321d32536c43f0836120a236c03108d9299602e803f00fd29860d3905694b32df45ba875d16f102ee05d86810b1929362d28552948b1b4c50183d5087929060489046947b12ec2ae4a39825a07aa51bc16b1467048c0f24a31825e07aa442c8b31109287e0088a1e945b1244369429f8b560a7a452c8a50d8928a60228161144f03140734a23803e087250fc01f04311f3e43a87ce94371d0c3694a1796ee11fc5b94a158aa2223e4c8884280f7223c45e884280f301ec000807894271e7c507c7d503a1216e459885a941b08bc1584a0780ba00f404147d790361f5a501c6290c4e1b4a4fdc093017527e610f89f586060c7a4f8c9ef1f66118c7d649ef88b2115c7df484f9516213a4f6c4410b72120a4f3c10b01c1278e3a3858c93bf0f5436949db807a028a4e0c5970aa526de18180e49357017481d47a390361e8a4d2c10b00e9268622b8fba932b073c3eac89d0fa9264645e8862900f201c1884989825e0c7a4c2c52f0b1925b6048896c93030254062906092f7024c4b6c05d016d259e062853b0285256e227809302e6028a44ac03101351efe212896488db02643cc879b117622f43df87930272001c03b446b92f6256c2d0889508da11ac22c845b0b2610b4215898112da259a4c0c97b12b62254034842b12e125ee4ad84470b42115c7ed495b8b4222544ad845708b2116c23485a71f3e164c4c0897b00d2374a4c0c42d09b6162c4c0819f1d3e113c6a649819bda113c694497b8b26025c229897b085a136c2c5819f1be125ee216842b1b7e3a9c26d858b0b12101c0d581ad0e861824305831f12f61b4c25c8703025214524bdc42d085612bc063849c92e3104c825496d89b6104c2c483ff0cfa2e1a44ac5a112e2256c22a845708da11ac22c84250b2610b4218896d1f163e1c7c68f850b4e113c74d8d87033e16342c5874709ba02dc008801f00a201740338cfb063e04bc44a8f51078e07aa44ac03104ea026c3d0879b10de22f444a87930c7201dc2e9823f049225ec771497f806201da4bdc2ff043d25d621880b692e3115422d8deb088e16846fc496d888e11547db47c3913a1f0a4b5c4bb02f615824b4c4db0b11259e6fa84471c0d25964ae809a92c712fc070495f84f60b9a4aecffd0c75256e226844908aa115c22d8593085a25742d08ded1f0a169c4ad8e9e92bb16847cb47f590de1fd24adc4db033e)))) (q (q (ReplayFast.packedGroup 6 0x47ce01b91f184ee026a8f7c001013147b6355868aa3d7165423751e9a34e22628d2c153234a46b28f3c6170e4619628f2c8310f2a40628f1c55f0ace14743918805111a18ea43ac04710e92216442885b23c3180c36184d0924b24948efc589075a1d2a8eed033128d406602a851f20311ff63f187fca2cb459470c51db849e1f7c2ef410d80aa00d41e587931066210c03a83f308e204342ce81c9013209b43ce885910521b941ef51d9833e07aa8ebc52f0b1521be21b86568fbf21bc3ef51d5886e157a8e9c04502f202a28e8c4af097243828e7c53b239b058470c51cba392209c8d651c98062471e0a98098a38b46ac23851c3a0f61e428e0c429205e153a8dfc159032e386286fc65d0cae1c4486f51bd833e02da8ddc19f03d146e683d8840a36f168c0c0845b236211c28dac7af109546ce4028840a36321048008ab2a35f060405751ad8b4611c28d5c797109546a600787830f61469e41a8844a1b3188435582a90172436432b51a5904e02628d1c88f0aad46865648067232d467e7fe809aa33b209c04d519b8a4a20228ccc19f1461465e51882a9129e0f1c12d82e68fe340043f8519588ca06140595193a00245da8c8c01d0109463e29d81b6a31b1884346518b8f5e20fa2dfc03508c2103455985bf07bd46262858ca2a30f030c18f5185824e29928c1c23f05d546063cb8076a2ff2b840d5c1ab016d45f626783dea2f714e429b915ca2f300ec2ed83e0a2ef016c23080ae93cf00d41ee89e700e940662918521006a10341f9807501de40624f3c49f13cd40661ee83df07e60fd425185c120310a7e2978179053d453625f914ca2eb25b41d489aaa2e706b44b651718af21324200516f852e02ca8b6c82b07b945ae0318403114210028b4c06307a21064825502388ce408a415c82b2149459e2b1855f0dea1c4436943a78e360e9c3a55165874a051a8b1c1a712d9458614280a4a2bf183c1ff5115830a166488a515d8bc617a4369515ba05e10a28acd0a5221e455e3d78866a2ab19d444f87aca2a711848a8c1811565453e25b914d88260f9a8a5c2370b9e07ca8a4c5db0261404e02e8ae11166404a8a3c5ab0ab945160bf8e18a027049453241318c32404a08ec131023a0c7a8a1c6f30be54506231880495c302dc570903aa27f1274369513d896a438289dc05d1cad44e60d581ad063d2b861d48ae0a26f010402e900aa14b1664852513582ca44ce0628146a26314bc2ae512f8f261e6c70b420d841a00ba896c1ef063d44ae0c18529027126de09489b6a253137c18f512780ca019c18f4a9d834a2a72362c8550d89449624585c10952177c43e8852a24708a455d894690b3122c26884a912b221622f7cadd0bce130c54c8447079e12ec04985ab087a157438885ef018e4422890c04d223f112425f83e68f8714940c087c30271447600f821e84a70c3c3ee8252a237280c81051198252046418f511787a240aa88ad10f039a1f543d55075807e41d24b0c16512c1444e0208080a22301b418f510f88ca0614057510d818a442e01f84bb024e0382884c4d70939441e02d846103020534882c0af20060262881c44d0e66131c2b251018c42408604a9020a1ff014c03a50fda1ca02620ecc3f503b202ba87dc5970a9d43e601e80a2a1ef11441458047015143d6138809aa1e7438c70350f188ca061c05950ef81be1bf407050ed833e25ea875c0b921d3253c4bd50e78136439611983dea1c71e9c3cd809aa1c3189486fc6230da543761fa82910bfa1a2a86dc3cf089210f286cca550d15258e02689629507112454150d789b24356063849ca1a7099c5984a838bda2a0a861c2710492430c15540e987ea076470340e381d2005407150d184e20924867c895152225fa103c009040d433639686d2a19711242f185e907c62a642b286430879432629e86d2a18f170411486030dca220c43785dea18b11343298a8f8e661cb454c8a8f0da542ae310827f2155407e138901f21872a4444a50c1899e1e5484bd097112942fe1f483e7087a178c2f48493217b14e436950bba006381a85cc7a70f36027285bc04f0bda0fb23a8c3a70e361d4285ac5df101721f440547b3910e1eca859c94f016e27ec03282a5063d42c605b8065063d42be25f83eca15b1884855c6ab0cad40fe233903ea153189431190a7896212f436950a58a3e154208dc12b023513962728108a14320bc84ec7a30131426e3cc8098a133137c084509780721034155909383fe0f7a847c4190105422602184bf20d1421641990838f360262840c04704fa028283ec0ff020600ba83dd001015d1f0e3e187ab015d41de39386a30c7941be00e8080a0d310741f350638e4e1a8c31d506189de100282dc4db07fd416666383dea0af10341ee5047825a021a821c44b0092028a81fc053204540ce43c8882a02b056470c43f789920fda807c51f107d40260f7802e9f1705644b045ef8bce17bc3694ee983122032771c6ed0b8e17ca6a7c04b1a9d3aa67ff8525027200344024e578082097403f4e19818a050a568c3bf15a1385e018809895bb111c0268adc95930aa481d4ab380a602ba552c2751129262608b898894630aa44fd49f180a6406a4f7c0690179258606280e0919314c429985e70da5231e04d80012035230e14b8e068dbb061c36e88bf800e02ba45ec02901bd) (ReplayFast.packedGroup 6 0x1b4804536f8bee11242f9536d8e9e0c841d083848d0b1a1421e46e78dce0be29b5c56d12a14da60388268a6cf16ec24353658a0e037a9b1c3a3055d4d86113824ea6bf1b8c17c535d81f206ba9adc2771d954c961d5874ea0f741ec70b51f188ce4c92119c03923e208cc8bc5359875647e29abc56526ab174c24f83e0a25f00c4029912f00ed4a0e3559282a1bb174c87e4e1588c243723f5c8070fd60a724bac7390cb123f647f88fd005d056e0c9815b1c2a028c00e8974a6a71054244523f875248fa09cc00502714d4625d8512837f00fc0df531ba63615e2438c7af10e14d3e1a2831ea69b054c04e534b859a0cac167534982fa4cda87ac03721e94d1e39b86d2a68b053404c42d3849209c4169534389be182c18f534182c2413299fd03f052e1fc2947c465251d1fc63f882cca66f011c99b533d8b4611d299dc047050e029299cc4350d214cde14380a8a66b19fc35a530580aa103c982533380d222ac200817f099215e2998c5bb09054c562d98482a60b4c5444c467380d22124982889f084e19ca992d32520354cbe26d92bca65b132420352b993e2089c02980af006201d4076839725714cae154920ca36746cc2375329824e021a8e1d1c300e9289e02584bb060e289a993c3492121288e0088a22a64b1eb444f8676a647007c2fd8402a643117c96d531f882e4c760318402a63721c43d780aea63316ec0f6531788b6014c2399315a35601da989c40f113246ac1555311807a1f62987c17101414c361838218a617058c530530984ba0bc2983c5eb0bca1b4a44dc0b7207605fc148889aa60b2124420889f107215ec2bb817f099202f420382910bfa19e20eac1d511554c0e2ca930188ae11d2235c47308d611da97fc45908ae3e8a086c455021921be216886ea5fb010c1f552fb872a203297cc2290b82181297bc0690c12100a97ac4590d2e11d2972c46125c928e62dd8a38a5e7116423950b58c32187c85a50dd80b6400441890dd20354bc6228828d014d4bbe2d78482a5db14940a78138a0d300f42259068a5d701ec31c52e9806a10441ee52e7935645d491f503380720f7230dc5c10c3640cc7f551718a3e20e48008599221e06140289170a5cb20c4800805b246a02bc2649258a5c711042da8480a5c3113421b86410ac94b7e2da92dd882a120a96dc05507e94b663918636a5af16b424152d584ea026a6e9c14b1ba54b4e13a87bea5a34044905509d8aa6427443340cd819a1272967c19f115525c61e88970a49322ac81d84db2492101a825c0690d7f0f4482544ad8782096c17844a7895a1afc25352cd864e0442965c5470dc212b2964c44521f14b1e01892b4a22301ac88852c588960f9a961c31d04d54b0636e8798917322e438052bf9faa102c7e052bd8a5e162295dc41100a6116c3cc879d20021e5480d80af00ee49fc0768397044e4ae61989094a56f01241f652b580a6116c8e2d1c500e94ace093851aa56301542068074a55f117c1f952ad8052005c0724a75809629d411052ab881243f2954c48b0951211e423847090af215c04c52a787a210f24e4c2451391088e2e08222a54b053490e52a380d21002950c4111a3d4a7e20983e4a53b1044238511d8022447294dc4590d3e11ca94cc04b01ca4a5e014821ea52b118491a529388b611c2948c00904094a3e0c38ab2a51b2c0c58283d916112e865c18b8f07b22e82945c44f02e6029a944c17b01c515662ac86f50e754a1e2c19285875a1d3a19ac33501da201a941c27f23f54a0602991c300ed416601a905924ff104401a8074a4fb00e404d527b88b6406a36ecfff2002119436e52798f36210c23950fd807243f2080c101005d49de3048406a4eb03fc01752739ace176c6d740ad80a602b2938c45b08e549be46584728d8300e436083dca4db11542394cef80b6014c677526b80a601da934c04b01bd499e06180de8f0b0f2c3c25265a002381a8c3c04b230e0382931c01500220422930c4e707f2146a92fc61908b2201292ec6a508e941ee029907b0f3115f60bf84c90af9496e13a86990c7549660bf858aa4af22fc09c5255834e02da929c0630801494628f84571011493e2768400a49b1e743cd882910860f74238849f0b261582925c45b1565159e02d83f48ac315842168566a49308ec923c3a9056149160a682750139490e08180f90101490601c91c6a47f0204041822f023948f601e9160a4771cfc2bd495d92ba027a91cc3c505d948de0d0819b116548d602d83f2a46706840f55231832602da917c82708e948b6018805313e202bc4bf8075072e03b415d8227114948ae20591aca4530494913c30101bd48963d087ad01360004057522380aa0fca910c8cb07b9487e0a8921d807202628b0c45122c1486e20c808509f6100232ec6f10431195632a842f0cb9486633f823b0c1d485e039905c8b031c3c2c090528e2708bc1324235805e08d418f47118e221c4c21e511f809a104c88f52158022007c1105213855a06744fd5211881611c2907c4410b72121a906c0692075482e370832d05f14826031840109ea0202903cec10e4e3ada902c3ab0d02325a901c67d0e9d247e48f874aa40310944228472a3ff1a9444c51fd88b611cc8da901aa3f7188432c51f98e1e1d328fbc4430901270628f89c0a31702340c38529231602ba8fac52f0879)) (q (ReplayFast.packedGroup 6 0x826104820f005e10ac0524125824a0c04944548384be095c18f548182c6051aa3fc6192859480607c831e956f40b401d85db04e620a49008ab6a8fb186455b547b9aee10646b354798d2e3dfaa3bc69f1fd15166020825f28b151d60148218a8e70c1c9445471855a27ba4fac09302ca260406280e7034606944fa455587b21552a35c52528d551be0348411081250e468f8cc919ee1a94980546d85224832a35c14f0aa151a607c80c91bd5519e1db859f039d5196062816301c1518e0478525267a518692f8840a8bf0a1c9e55459860608623d8c8110f6150c6062816324d150b60479430a6f714ec9bd52478bb609cc31c5167a2ce10f28b5c8ab248e4832450c8a1081245ac6ce8d6725cf3ebc2068d0ea2d71024208840b1a1236546b3c05d007a4b9a450c40900d210042018d6722d6367445081f504ce0f5c2fa8fd51ed6343c2ed8249166d45ae204841119ce01a42018401114235da6b3d45922d61024034920d11560ea420081051b3a3be46b38047285a02840b381b2a2d71024a2d8d6780d2100c200916b114201046b3545b8822339aa2cc40928be5164208945b193d5166a2c8d9ca8bf01a4201840122d62284020828ea8bb515c2af87371531516e1438cd4a8b30a1c77c54578ac6158425c8a98a26b14d489a420d842e0832a2ac30702da514e1e28388a8a310b421b8658a16742cc10d921504aa096ca22894ea1670c0c859944f863a51360338ae0a8970a944fd544980d222ac0cc8ae0a5c3113432a92e10cb5511e91f8fc3288710640969442a88b0a940ce80bca88701f404341038d56040aa20c2830e721952a1fc039287b46742394ccd8d363332a0bc5830b0e14520d5c065035549d62268739282e50ea03ed20d054a22ac02e826124ea01f42018401020a3fd293ac261241a0a9415088ab07a248fc02e916b2802101c2fd9274a8770a0c4ba54398d7e3462852c153214950de2268653086e1572a1ac45f244550ce9f1937ca86314a4402542f860e29d410d810b047e01e2a16c4091a1e10348258faea2ff096ca034fb988b211547dc4a65824e2994130805d22fd50ae2a9855708460f6423854298b46167479f4e7981fe03e49344e119cf205447084cc78822012c10d8221047e00a493480e70216127c03c8cc725d1509e2058472a84b102c936542384be01faa10c4092661507e1ac83a3207545160b19144a83703140b1941aa83b0314a0dc04b060e039a864c53f2191506602e85a8a82f10dc2b153018b3a4c02465c3dd119611daa0ac2210052048c9345413885a504621b865aa81f102435f540da45e0262a05c4d90da550260cf89faa80f0bfc10d54058702500e0ae8358a7df1b1c36685f6a1630d641bf494f929e42c2081c2a90c424fbc564868d05d60bb44fd8103075a0cfc7fa5401820a0c7a09dc38102760e229ffc2eb05da0cfc13453fd8f021e4241dc83b10812b662318ad8a4eb017404988b300fa49d29fdc3c105e14fe639f8bb8a7ef00e420593e324d94fd61ef88cb27314fce20f93aea7e30c1c10d518b88ca462a3e1c14f0f85228601e88a08177024c05d4ea9811e3aa29b6c98726d9231e22d88c6a457115491550598822416290dc0632435482620c920891771a6445d523588c248d2914c03f24511c4e1a38712a7df0aa48f644e580d613929d9c4512765159e2308566814f1114053499d86522672884c53722110a7e227829ea29b01348a64ab7956e0f7a8e9c44f23a54d262279348a58b012496252b788964ada9f6c6ed05694fae2c98562a7d32ef45be876b177d4f9e9f1847292eb11344ba53e5878a0bc29f1c8cb07bd44360b2910ca7c303e40db415f8a6a057c2b153df8e724ee29eec6990ce915e628f85788cdf19bc2bd46698cd215ea9edc17f14654f662cb923a946716ec51953d78e9a1a329eac129244d4f4e0ac819526e20e6c0f3495792ae1a229e8c5c71fdd4f3e4c49226a79b106483a53cb80964c329e4c5a108e94f1e4c492689ba740cc6e9921ca78b0f2c13653c3889621d2493c049124d26060b28980a783015493f53bf88aa103c96d53bd88824eee2da8482a29309cc8a451478a5e451a9dcc53502d215929dbc15d06a206540a04197832e14ec9dac15d02854ece14680a4a5bf110496f53b18b5a121a9d7c4430d5e12122d4c03f0b51402e020900aa75b1ab49b943f78bfa0fdc2c553ab852e40d29d4d33d104e4d329d3c05d0b514e9608f8a6504be43aa9d1c8b110254e86205902ca053110c814539fa0064a3a9ceca9100f12b1e0298ac6a7370344017539988ae1654238537d88ae4df24fad00913e94e5e029910ea72b147c2a953938b6a121a4efc3d313bd4e4606289e6a71f0a2c32d4a6182c22982975d2eb113121f643e85e0a71b01a44b8538b88b21a5c23951838522460a9c4c6ad09094e1e1e6851f08ba20129c2c68b0d1e0eb43148ff6a15f013485751bf8a7646fa9c1c53502be330a423c55108ae40bc423538188ca45c285bc449216d453e223914ea363116c8d891aca6ff2094417882920021e5c422901b00ee0b04239537d8b3a11c291ac40d24694c6e0c284650b32147c98d537b818a05229bcc4db0a254dde22d91aca6eb11940575181a30220ba9b9c5bb0911450628f9140a47f0174564497b80ba25ec91f89aaa6e303140a0500987a2) (q (ReplayFast.packedGroup 6 0x49b43d087f512d648341488771059d25ae391896a946f1a1c2c449db866e0c7a4d2c2771d8926862e9878492d7164c22b8fbb1f6e14bc4b5495b8b4e11da317c2711da51336023930e876b01a4201920d047645aa185c30101c505ce02093a682b705cc0ad42d188c650b203cc0791e7103ae260830b01c901e60758d7700f2104420482d1007a339a168d3a719cd01e60758d77076a01143178079099a256c22b815b07960b4483694791341256e0ad862f00f213348368f1d0d2e11644ad846f0b263c5c0cf91bd2812019c158839d02d607a24adc3cb108245cc720819f0b6228da317c079156e1a9426683cb0c5e15a422b84731082256c02381731c3d256e352845708e621042b48ab70796056c17a8e1e8c5f01e455b862f0022011c8de8ece8c5f01e426683cb02b6256c31789a51fce4a6c42091731c65269687480788c5f1a9479f819f259e16c48de94091f7201440338473056221141ce879503d6042c93f407980f23df22e1c4c902fe15e203cc4cd28ee18bc0b984cd002246f47f280790b8505ce008923080f313343178047002246f47f2845708e6210c26792e9093e21143ca928b0b6e05cc2b080b720760dcc0ce86b703da0ac45c3810b09f208ec20380788c5f13340ad895b0c5e51dc2e1c45708e6210441c8f430b2a170c03489a48b87147c71b8f31011e170a4d2c8ab241a45ac0bf823b265a15e2317c4cd006a3d24a3b819f259e16c48de9409290e014403382b108e60e7442281eb0f2a2692266c04513b6133487586a10172484c4ad815b0c5e3dc2875c6a123d601a4028865f21d63c42534c03514d147ae0ad80b9242646f47bb906d0d4218be2ca8457079626842378843099e18bc4c4894f205a127ca5c8ec4a0db256c7b844cd93b613340239498899b276c55b86a50172484c32f8035037652f4874906d003a019403491eb2732210c26783df0baa1334764816b1a9d13369cc88411062115c2669222a3d7197c8f58fbaa0db2adc35280b92426197c01a81bb016e05fca5f84570b2a147c9cc88cb1086210424f84cf10720f7c2bc85d5099a048c0b580e329763b24181894e899b4e644228795108220c401a9305277e4f04266824d048a41b430154bfa1d22adc17a8f04a3d701548f550e98d4a067c2d891bd00a243a42d08476a1d300d4422879521d152f64ad8f40a3d71a94875c03508aa29a644c88431082211426788310f2a4ba453483de93b7011478d86a713b543a603a810b02d607924edc65f006a276c87490eb1fca115c2ca851f23d6232c4208845093e20e43ca94bd016e05fc2bc94bb1e6152f600e805100ea042c0b580e0a977132405b817f0af640ec99984070cfe2e8c0ed850916ee1d7c5da54b982d652de18180e2a1d74b3c79850e992b63f824edc035260a226412490c6876b03ac6bb90e919b603ac6bb90e91efa43ac876803d13b6056c9d38419076a51e41e582d11ee23ddc4d0d1eb13422102875d0eb19ed4c3e143930ea84702e49098337129d43a67a68ce700ba04b401e807f21d600f40ad89db21da017435283cb1e8e3d048f588431082133c8168e1f2846095c87454afa2e638d2875c05d025a00f403f93a721d60cfc19c816b295d20ee41d8abea96b048ca59c16d060e038aa58c94720db41b4088542980aa29a601a8a6900ed42d69549429128d3fe60778ff894d3488c1fa93c101de29a22e1c457006a0f2c23993051086210412484cf101220c486392e907be170c91186e5099642d230ec61d216947ae22b91eaa84701040959422a95f07b427e80e280f701ec31e54ad873a0ac2075c0eb1e7152ae1e5883120322012a2fc177060e517ca54c02924d1529e30c845f1009529630c845f1011528e42f8950a8ff01d403b810b047e4a629a4c4b328fd27d625d94729143012c4fa477f8d4616943bf40eb81d622849a48d76a94349bc816549f908624f255dc9470452043c55d5349a6923c62a4ec1830a5215eaa4dc60b080d431e02a8455006a210c4208845099e20c43ca92e907be4b6c8638076a6934d24745547f818e44229a4d34929323d323bfc3b70e4e1dfa70fcecf1daa387c22b947ea9332adc7684ef186f2038a03cd3c100f20924778549783e217429a4cf4d19ce4d243529497127a3d02a4bc287006a210c26783df0ba621143ca92e9093e50baa4ac2451fd90bd602382f4a2e7023c8b95493876e1cfc3bd549180d2523e26d84068d8b122c36292a8a91b186431d462f884e133c4c883db0c5e153aa45c7430e41522610f802901cd51ee07391338052088245ac1612265221e44388b4956f1a9455b542990aa222292fc6e51fdb3fb47f590a310ed03ae0758f38a2e7149492f40eb914251ec6bb80eb1e993d7e2ed8e7a81d703ac74549a1a85a38a21dac45508ae3d7a075c0eb1e310bd6143948485a3186478e4209800a4bb2075d17301d611544d040eba30a52248b986a508e6210c267902d10921fd411f805d012645d44b689ab05220b3416883b51da200f413780a1029605fc2398843099e40b442587d700e2520c07580ff041250a40e681130f6e1f8417a86bb16d145ce352803d13560a448c2823f291245cc22a8fb7127a21243fa82cd04de52128b9c6a508e6210c267902d22e63b42a44c44f02fa43e2a43c45908aa3f128b9d1730356520aa42c1770141) (ReplayFast.packedGroup 6 0x1b343a643a387463d3a246c15929910e8e1d1848d007251f42e9808904f642ca246cf4f07460224246903b13f6019c0ce894f04b620ea246c26f01120a84152894f078a45fc17f85d311221c8c393838902ea3d021d1d46f1e9e00e4a69947c83333ce4044862b07ae1a840cc84090816516c02e90ed247e510c89b9447288a1ac47dd85f509ba32020ccc1990d4202241d182a9241a5024416943f08aa3eea1d1c3a30d42022441683c71fcd0e8e35090c08333022413b8199025a44ec768419984ee09bc0448199074633ac8d08cce8747066413b826f0d42022415c862b07ae12341d18421170e1ac405c91971d910e8e90682a91e9d0666315865f0d6209bc350808907ae2e1c21088ab00d20e8c0cc84ad15c124c613d917e878f46f42d8940900ce0a944c4894f078e4762448c03907be2244a6c483b878a257a416c457287d0e8e13b92cf241a3b2c76a8ecf05221cfc41d408997561c9c1d18409126252e404485bb09121ab43498eef007220b4690861905c2257468c8cd582a23352416ceef112a1e844968bab0e4e02241d184090b7612243568eef10592eae7a083a3081227b4044493181120e8c20485bb09121ab43498eef17560e8c2048eef011216ec24486ad13da1a4c01c8931025a411c17281ed0296027c3d0892d1fc63bfc30c85db0c7124c61d184091dde02242dd84890d5a27b43498d151fc624c477f4cd5a37e32e25d5c72719aa18645d58f05a33e18f266ac72729812eae2ed8f0a9263225430c89309343119440242e188c64702044cf390746104404484092919022679c8eef0746102431583d7081610442fa808909ba342409686a116a2021c1708baa81133bbc01c89a101361e6c421879d10521e84496845b0746104404485db22f2127c6e086a10c7a1c8c39394cd1a29022666a91690d42022478249a18746102c2048dfd13424cb2498c5db1261320639f874f19013bbe13b83a31dde52f480586ad1da2339c12e92a0a01752f42048f3908163b44673900b1e5d52f62048411275a3ce2a46d4b919cd10160318404a3831c9c30c808b0796165c28f91412382223498cc3d929b14c26367873a9ddf0f140b68637074609bc13b83c50c561ac4777930928b63ce2777c4091df2102c2088eef19aa268603185a891eb521c79c4559847e4a821d1d431074615646ed482da91a3d3a2acc62b00720f1413d816d060e514c1bf8715105a53142ac8f38905b00e44d081f5057252647a7825d297a339a31bc5bb11e9156635682ed241e0a9c39d83590dea50721d1c16d078a376c1379431007215641ef8825105e20a48008797108a0e8ca6b8f390d5a4c249458ce6874700e4a188ddb0ab20f7c4148845105a24b426783c504de05b4183837f28a61c8c0fa94d7263218dc34992a105da09541d182b6a633109430c922d2631536630c86950c6d535e35092708ab30f14137816d060e0dfca298715009618ac2e9821b04420954014926901ce26242ac83a503d14a2e02990ff12fe042c11f81e325160b9a8e1c05323854c666908fd7023e4c62a6ac51f0a9d534e2ed8ed0a9a31ab49b35461811651849c554a9860e52a2a67c029002e039a916c7930f4e48b2a66c5b712d5532e2168484a99303146a754a9a9524f2aa63c52f25c953163509486a98716cc24454c180722592a46c69529194f1e1d193c6a8fb1a54a3e54bf912a2a4487f54bd914a2252950c3c52541439e2e990e6a017018c80544dd8bb61374a5dc40b1ddd52e612e9046a93309ec9f8548788b650f2a37c2771da150c643d8ed0914b119c02987990f3a40043ca80af2036229403a519f8072467aa16d111268710049a18402a73b444435f539584f651529c3c841108a40043ca922ca65b1044654530f8c321a5c31d4149a1920522910d22108e54a8613d82f090774e2c22c869710754a2e0bf82910159229607683970532229293fc79b099e374a937c1290982146a4d7c4b9135d498e0a98a4ca3d705348ebc18328cd29363938a4ca33b14d40b4856292f700fc4bd516b860e50c251ec4410b6a28f2898c4410b5a44c2891c69708b249ba875c69708b250f2874c249273a43d2863c59927293c260bd85608fc7214c08787e3049d26de2db84bb0ac118c609185b702de15840f3836f01c5187e20682aa8a4f012c4db44dd8bb63be203cc0791e7111de30f8527100905ce26e926280f33c6403c86a51e9901e603c84770816104420480390c6205cc78490c725aa1e6c421840900d21afc68c84570111431e204840b02e64a82784c07908ee1044204840b0c6234240b9c03902e604b4043823f218e483414890351e1209d43f9c7f325a9431e11f805d00723f0413a92d50f421fd41668291207518c603c847700723d3496a879b108618c4a37863108ee3ee620584111a1118c6745807900723d3496a879b10864c0431891691e8d29a609389f48fcb049c25d851a8c6311dc2058f2e891b21ec04583cb08aa01549fb926d14d217647dc8631108621044229387206620244188795091a1f92860c459287d41b68ce926c9f73209441788310f2e4efc15593c1066207fc8914e419086211486090c688ef11dc78c47e5a6264efc9e083310452093c25488550fc9387e26d91d692d705d42b0447780f23d34352803925aa1e6c421847704ea1b0423992d30a8e))))) (q (q (q (ReplayFast.packedGroup 6 0x3f266ed800f19ce331479c48f580721a4c47a4f0b850650ba75cc5ad298d39ee01c926b0662014c230923525b645dc70380ef04520e5c4658311221e528a15bc313056d232e198805313e202bc11388ca9ccf0a0c32a873521bd38760b68e19878a07b23dec7bd022137fe2d8937899d349b422a93bf28521984a554cd7886e1592247c03901361e7441483df0f36210c3cc883120021b04a43848f2525334e8008831091d331644a803915c24aea5d5c5af1371232e07688a5872e425242ec84f022109b623291c2801f273c00793f304d91c560a590dc84db232c007826f00720f2c15c89cf0d5e110c6ed871504da43f404c849f0ba61e643ce90ad0f2a21745d5917e90bb339c01c912f03fe2294785471584de00e41eb814b029a054c669804b10ba20bc3cb8cc50e2921761ef885d0ba651047324cd384de3d04667c739288250eca288623220617da53fc5ad14fd331e0a68e66944f03140ac80de9197003c4658a2704b23a2c0b6826f023e0f140f181ed139e1abc22182ed07520adc2428621215a47ec20b8a55200a1a22513c26f1d1605b408f83c527ca021c23f81ec9197232c0a5816d1992371489790fd047e174c0ff94991cf5232e0078e8b0c6f0f1431b40ad9d72054470e400f801e376c05689cf11963ce24adc18125d9232e01c91a11196052c0b1817b013239943cc91070dba3edc480d1691fb5232e13788cb23423d02465c0391196174c1ef8829108a4a4c93885930d2649d242ec0c507be0f742e9849f10de19540a3836501cd1f1e093916a815b376c056800e891f44dc42e40ad9e7202b474540c1860e4f2c014812701bd02b60b6811f078a078c0f6817f0b264a4c420900122ee3704797400f801e376c79c826f015a030424747159972289c68a448f88b600e487e80990ba61e643ce879b20021e54421937724e21a4ca2089011a2903060608ce6815b116c86080391a3e02b406081f5210648b2060c45b007206f40e4929c815b4304674845b04de430401c895b037a1a4c94980ad07be072404c912f0f3607fc06041c9838207248e140ad904a20bc80087971201003e1378039001e07d418380ad1b8a3acc664845b245a1e6c267809907be052c2e98cc6815b0c1c13790c1007205b4a2a83c506fe02b439c848f0e2a32a46ff8cc70c8a4c1c17882ed018e09549e3448f891e343c7e48ccf198a08fc3c9912f099e05441ee8e5f093e5072247c16d060e00e43e385d307be20bc4148797108a4a4c2478cc58072333c11f926a8f8f012ca0a40ad83ea09bc01c8d1f1faa3834663845b0ba645f4916400f84de00e44e78ddb001e0f7c87e8825105e20a48008797108a02b475987c7199105569388693120102b64178797104a40040a5826f00720f14056928b1a1d003e0078e8a815b20a4422816d078a4a4c93885930d2649d40aa400f9e72273c2e983c502da09bc01c88cb001e02643cd8843252649c434986550e4602b40ff912f091d003e01c826f02da174c4e788cb19ce116c2e9826f00723b440fd81ff001e4c5c940869302fe21bc70c48cb8e721134a20891d285e1a4c21b849f27d6232a4e7d0c11e99247639c844d0cb52406935918313e11f1e029926b08b649c480d823f201905564148845105e1e5c13780392526055414882e9047e49ac247c5a119c5055641488452526164c22d8825200202cc0bf890081833bec22d80c0826b247466240c1a45a335a056c03901321e6c42180ad19a2334c2d09292815b00e404c879b10861e7c817879d0f2a1e64800912f21fe02b411f810b02fe0ba40f382910b2627c494984230aa63bd2007c9cf00720f2c045805300ee1e4c3ca84cf001e21141ee848f018205442a492931c5d030679a845b018102b602980ad00ee0a4411f82e881e340044f840c180a601dc3c9800f250204d4078815501821f1a9fec7910555273e4e78caea5e71a6c979523b88ce14a40c3923a826b014c9408077026a4ff2a17c73925c14eee220841f27754f3612e9328a6d7018c9e6485d8ace4a548bb8e0704563fac42e936aa7630e8434653ad874a06da8ecc2a123830a9408e42a385464702860d1d9218250c412e87850ba652629c9c1631c314cb61dd8ac2a653107c99452a1883e4bba8ecd0c128de0974137862b07ae52642e990fd0296257a8e0c2a7063d46869bb919f904e49028cbc6ad190143b61ef83dd0ba6127c876517f84f60c1ca0d92151972441c36e8d09082a50e289bce070cce159a876c04b04f60c1c0bd947aa183257467349f98096007c03289f8a16716bc2445055882a4b8a805c0ef10b13bbe22093b092bb00e41e5895d28623bbc04c90fd04da1e742e9849f0f2a2eaa777c14b029a054c71a8a271e81333e01c9499060e4f2c2e9802907be49a4417810b0f2e43fa640c44127252eae13d942e95cb01a412a860b15c92b8604d879b10861e64800845b297e27b655981c52525257e025830729324f2c01481f120aa039a4aec0891d15256e0de9270912320c43cc41bd88b6210c42088450f3640043ca8e17156606f487f483b8d42256a1d1c73d14b21d7c3b28ba4833305740f1408983320e8c20493ad01123d3a416cce70d6310347974089811206641d1840913da3d0417083c71e8d0e8e044819907460aa405c92130d5a4834a0494d1085e1a2c346861109bb) (ReplayFast.packedGroup 6 0x52c9264cc58822331255bc40b156d507601e80a496d32ed44cb8b68a82b1a9498253fb897e4b129f9d00324394fae205800e82ab116c018840f037a055423881c91c2d18b64c8845b011a168c0a78525267a20243168552a78f464c3cc41558062116c3cc879d0f3640043ca884302a94c3e208800ea5d71e6c2678797212d4b662269116a57714a40c1859d08ae053470b87990f3e1e6c41c87d5108615ec0e78763260147b6154862123d94626070833b01cd0b460a682d0a30b1044860512b8fa20732168cfff05a200348955173818a0d54a405161809e453a857c5cd0c1d40f6987892d1092226277fc2791d153b4e01890ea90b345cc420427984f246122fdd03d126e17ec10e427990b201148b0827908964114857826f0ba63ce47a6895d8c323b4a13cc2791e4d216679c88591aee2574207845f23963d024aec95d1037024c40d495d881e117c8e5803112ba3f849c5869721d6432c422889d04de3bfc3ca814b0fc52576026840f079a254c2628add088e174c4ae814b029a4aec73685352312258295dc61927161a5ca3088430a3a200496c8564a19709dc8754ed38d2e4baa42ccf39081e09e422f88591b1e472c7cc84bb089a25740a693df1c9d257634d889c90b3103c22f8d8f23963e9442c8f98917b0534725485982f600c4207938b21d6211413782770f2a1f8c76348518216258240dc3cf02f6254c8658adc8fcf17b422490ae8fc700c4183804b00aa0aac03a823f021612a645e93ca84f309e402291611e7212a47a6840d1aaa3b42254c055081a00d479c845f057209e4520804522c212a48d688450f2a01dc9e0810f108220c49df85ff0c02210c26783df25d21b941e681f521020584a5791da89531f8c7a14279806a103415c8f3912ba18ac6bb857910b24de40868279099e1f9c97483df10a2206c37285df0d8612a24aed3c7081a4aec42c895d1da54aee9e3840d257635729e3c27b1aee15e49e347e3881a355401a840d0d2e4e2c98288431082211426788310f2a4ba41ef93bf0fc650d242bc04510ad4f1e2068055021a133c183803507be0f748bf85d3093e052ca3f8a9124394de601a840d01361e6c086534785024112999c49f2589135e2d584d71249331e663879c8fc74f0437286010fc64aa28f2c8431082211440284cf23c94c4639c9082a5db211444c52e18e46155a95dcd551b5d21662bc808b081600ec1e68055021a1e6c267809b212e4ba41ef87910f2a17740fd8831108a1e04a1a937d01e703cc42c52758ba650da91fc5a70d3611d28ecc40f1f2547062649434a33f069c9bd51859df2339a8bac0c5290145b6292814f149944ee5dc92871641448e021841d274d442e2049332a1bb10740df50ad8b4e11d277cd0ad1356017415082a50086107477c50ad80fa3c9a77cc11d010129964da82011379281e14193fa90af0a04a4242d5a9763be203ec07d05aa3b4489d89ab22ea215a16ac2d5247e3d3a16ac07d007a017416a84090106096404091c113550b5603e8a65262226ac16a841f140d29965328d551e7129965328f4c9aab448c8164ccf884e15ea663c82907c12bc62d185951aa901f603e8d7695df116422b8dac94cb01f491e8d7680fb4aec860807d1e99273e0a98cc6816b054c708407da7e601f40b680b48333064c0cc41cb8b6e31e20e3c17b221501f603e92bb139d01f65778ccf1d1626ac15282a100fa4aec1eb805d247e1064093918504c20b7457881c7016e05fca008a651e6a054c137803910463cdc2cc916d0b7a127c28a81cb131e19520e3d2bb13563a2c09383d700fa461416e8af105b6106401c923f14ca071a3e5c14d0f95071e41185bd0b4e2dd40e38470a10700e43cd84cf01320f7c1ee814b21b9404e0bd9274999f26ac66781ab054a404a578c28315e1333e745807d257648fc20c88231e72169c45b4af182f6333a577d13b23b226aa42bc2a1023915e68cf922a8397174c9f683df0a2a209426488390af1071e5788843038e420a03ed419257626ac856807d1d160b6c15282a100723ce408e8f2f08aa2bbc5b981c70396215a856c9ab054a0a8485652bb881225ea398c731268d4a2e79882771d914a062d28fc6a4db48bc04d522d82da0c1c1bf5211896a031c070517f860e45fa09ac13502a6053465b517f809645fa8e1c16d0e7226da8c7c4150a762eac35f81a922213ae68c7814686ef0ddc0724dd388823ae42d68799104a374a8c1c25b04aa0c7a45fc181117e4bb28bfc3df07ba174c24f947aa2fb110429a8a498976292231bc16d0c6d437e2cd8ebca1bb174c24f92e0a15b04740434e7b88aa4842174c23504720c7a15bc2e9062a0ada38ac44d0caa514438a85629c83115494e84550072022c4218841108a1e6c2678795212e39041ef83dd295623d637284a10c39003e01c800f139e376c73d90e727e623d27e4c41f25c5105e03184170b5124060a886dc91eb3f2447a8f390072026c3cd8843091e24049bb93991d5645a475e49019d6e3edc9be890091eb3f2447a8f390d82127c01f845b091e22dc2c994370e66049c84a85a71d5542560318419010a403615a851a9f93370479c848f1e5d39ee6ed89cf001e3f246738039297e22543cc879d0d82400441887951cf61abc221900d00a63cbc20a84810b5e3a2c8878f46a01b1abc2dd93531e5d)) (q (ReplayFast.packedGroup 6 0x30743a98c1e92a315d44a85557a4e6363a5cccba9173215d458e55559816303c3ad8c12aaa7303c3b98c02aa83169450951d99f7255048ec8f88aaa320b4007554fa012183a75cc39f1d7155364fd83ff00dd552e24e87210da555261e795478c8a17c2aa2c3a113b53ae60d78eb90281550e0078df0aa833ee468154bf806252fa5c7c54d0a962e3aa9fc067016d0a8603382a1017954f6a9d8b070a8e2c12a9dcb0f172e15245d34bdb81ea248e19989228ccf199c7f64bd997b62f742a38bd8a73713e420184e68463036c9cd422d846208b2999c409266554e60c391b8a57300d4232912f01321e743ca879920024ae2a93c1512a4d361e031812d1b0d44ae0c086dd225506f601881bcaa6f1a04158533d8c5210f2334c1850a3e116c2d187a7108621ac05986692679270639389c0a4b302348008805015e147492c426d830a09b2871c03921c6443a6e9c52f1ba5198633092daa1cb00d48728894a3db188405c82a923da29544fd868d200a194a074c05b08c203a2509d1c902a6284a316c45b03021f0c057800d0f4e4004420862ca69f061481c52bd80ba02e40408083295603ec9a752b388b620944149001106221148bb92950ada11c2116c22d005d48de38b8748a17f05eca1750af92e2104c85f806d215e416a8d1c4bf2565027e2ed809ea0571aa48fb4ad188164302459c09320550efe2d191a3235906d62d5852f09b61afc4dc92bd00d606d20b9d047246e411c09681eb15a20efc04081731165475621791d4aa6b3b447b882491a2954ce0c18b1e9ebf3d7c76055318d8e1b342fc552f830a0604734420184023b42a96c3190626098aa95c445254122fe22d88bf26ed549e22a803901162b84669d3c521fa2aa43cd8cd32a4d54a68bb91b51cf5549e4218e7aaa4b14ec9c95085806242142b350db8c42436aa91c4c922e311940a99170a75b4e043cc91c88193260489a816501924eb2a90c14d0dba1e64952551f80b65442a8ec53b1371546e3498e14aa3310fc20d92eea38b01548e254d98886536204fc277013d334e6698798897312e48a35517810e020c030811caa2b0ab405e55138b16163c29c94f2a0d7089c15d906a99170ce418f4c89873e076c0db4c57998e32246458c56aa234df48da910eaa1f443c8da9300a1f3112c87c501d8066092480e547984923b42663c73d198d28e63af8a38a4df1c0c93740eb809603aa4d2c275134918c625d8630a8ef1a94a3b52e78d4a51e27dccfb925cd12b613d84ac9177119c45d54fb8bca53ea96bc3430e094596062916485f71ba417d49b788824b5a44dc16f136d02c623080b08c37118c44d45d98bb2186a236c08f08d919ce2318672821b15e4086550d8e2e10f29a8d3530cfa16228f7c5b526a145c68b8931b0f3247baa85c49f10cd5426225914ca9cb1154a7288c2aa0f10640df51b988b6014c8dc929c81d31a3434482910bfa03a2a82c465011a4004402800b221d540e05c9213129d540630c846327b9529e1e694a6a9ff10548254ea982a2119c0c08ea90f32471c00080050f85123e205848ea0db00e4205906ca9fb4124a2348bf908622fc42054fb83e252ee30494baa6f352349bc54f98f9a06328d5c473235643faa7bc16b21014366564806921b1424e01a87951052424c9355415849250528e2c455081e4712a5cc68912ae29e292dc61924b545ce13b86950c3252e254ac04d152945be21f9172a073119c8b74deb8cfe40e2064c06b019210040828deaa0df0054837462f84ea18baa7ad2e50f3153ce34094f187561d2aa77c6192315005e00f8017010553b6a5582b0a9d7322c6448c8d99163232663d4eb1912322c66354eb8eb61d8c3aa8c58991b1dbc6464c8b8eea1d7c6454cc78eb61d4c62a4c8b8ed6322a51cc7530eba313216ec41f283216ec20f812d010e122416e822f14720aba04fc039198e027a850c03921420f8251cc39d075228e23f8c7f120352a5620d8a94a66305dc978517388364cc254ac4bf152945662e9891ca14b0f0c0f6455f8a6a05942af4867a14a054c8ac886700021e8c8e350658a7e45ca6fcd06502de51fc1b789b68be7010c6fc83e70df217242f954e98d761a2a85fc3cf0022006c85f54e78a76025495354e58d3e4004420933c917f1f0480088bea9c700e41e5808b0a4a538a846c5ad2119538e402879915c141360bb904ca9c325c4008914ea9bf069c2c654dd824637fa831c275269a1e843cf892d205e418c2139262a9b7105424254d98d52121aa6bc1511c2d534634f845908e95326018809ea66f059c99b45cf80ba02f211bc2370b9e184297dc18122ed22e607692fb11710bee19382faa3bb17048ee54c7a98e5324625876318f953263b0877918b5531e3ba87730eb6313aa62c04b060e088207dc0f901f602daa60c75316f552f61d18ba8a977188c2e8524f8a06493aa5cc72712c952be1e7844723e952ae81d83a9016d528e0b590f895c3054404c41558062103c0aa826f15c152662d79352a91b103c22a91caa6eb014c9ba42c396762cbc1618b2aa90b00dca4351e9a3d24efaa40c069080551fe0b7812328dd51f60b890f6a8f7116c4f8546f8976038a03ec07d001d25ae39c896aa8c305c4978545b88224a6c8da903ea8ab188422691f4a88f3be403c544380d2503aa1bc4232679493601c90fd0136) (q (ReplayFast.packedGroup 6 0x307c5a5454786da07041b78b09172215345d742698a8e09a406d836b06da02840e0854b07d60c1c05a806f06de35344e78d51024e32442088bef18be1534631454786da07041b78a0e84d3036c1b5836d014207042a583eb060e02d4037836f04d2151c4e78a0f83c2319a4e7cd591a9a176c6a3454786760dbc1ad836d06d601bc2a580b5060e036c1f581c1014209a4633859301a22d3408585470776276c60185af24e634e46948d8d029e44aa2a3c5471ac234e46c88d7d029e09cc3938bdc8a8f4a340a78d430bb634ca134c0db06d60db405081c10a960fac06880b500de0d6c1b7833b0a8e07842d78269139e2d34aaf49cfa6e2273c6a18d390e4e27124e7c14f180e2f240c187271b5509a66ac8b4d0e4e557c6988c23180e04dc62341c18a96036c1f580d1016a09a41b5836d06b60cec4e780a11b16048c6a98a0f03822d369b891751d722a742198c6a838302841f58d8b1a7a0704aaf8eb922724bbc033842b17f507060e08ba10b5e54cc6d04a0f9b32049c64d84111709273e2a580db07d60c1c05a826900de0dac1b680a11b4a362c2ed8d6483832c7c0e08b08909b41cc1398d5c815b273c05644a584ee3b3205ac54b04d201bc1b5836d06b60dbc1d7810b109a164c0f084a51696049c27a80db01a20c1c1f58a0f02a602d49b88eb925463a3413a82771ce639d465e85d71ced283e5878b09251a283c31a80371dd5283e5878b09251a026431a879f141e3a9205ac153016a09dc0564b4b96b22bfc2a68b4a91470e7c1ce85ce8baf103486044a5909a175c2a5836b06de0cec5fb81e116ae2d245a88b5916961b641ec87530ece2d6c5aa84f50ff22d34172848b1652129419989591ce121362eb836b06de2f6c1b6836f18ce152c134884d01b60fac791484d8bae152c1b78ba1138a213431a876917592136134806f1e85175e1b7836d0a96143463384fb04d201bc1b5835b01b60c1c1f58bf716922d345a88b59168a2d2c5a7848b0dbe1c2c1ec92cb1dce3e6c42685d711452fde134806f1e8609dc5fb454b8a1e0db41b7850b18ce152a601ccd70541152e06d850b17ee0dac1b6826900de0dbc0508bdb0a9635ca5fbc30704d23b325edcb5916ae1da45a74bd9888a02a25ebc45b23552f4603c8f58972f3b342a5c2771e85151e2a5854696471da43ab8c3a942710e4219802e938b2e5c5d783d9171509a609382688c5f18bc83948e5886210e42b2426986de0db436881e10b260dac1ad833b0216142c06d80d1060e2b7489a91d309ea16d42d588e52abe09a450983c9073a27ec4e24a5d9532552a509c36f06da0dac36881e10676142c56e835b226a474c2da85ab2abe036c068830709ea239413483bb0b26042c4ed82a1138b3b446028a13193e36746c78d2d00662712509c037142605346e28ea319923af4a9c8eb2942732e472f8e4f1b7a271620892b484d31eec1dd8ff507fe09a48ec88f304591eeea9683c88da30db41b780dd0ac115be52e856b8ad635040a98e1a80df049c037456b98e62972169c443138901be509806f077a276a0f9cc13164501be1b7836b06da03740688309217e01bc6338a132a8a0dbc1b5941309ea12744ed941305a501be03780dd06d642fc18480d1142655141b7941309ea12740f982d3873e438413184430cb507ce50989da80df01bc1b7836b01ba42fc1838a132a8a276c00f839f17ee07cc8a586d1273615aa131c7bb0b7901be509833b060e2f5c131836f06d6300c5fe823106b6504c8ba80dd217e0c2499880d12a8a1954349836d075e042c76889db073e0e7403784430cb64384884849d09ea15bc1698d768adf54d47ed8a5d0ade2f42169c2d31d2a550467b42d384e243d45ec87a1026a1fd4169406f8d7227ec310806f0d221c841fe8609227d2f5e5098b278776276a509c30706d60db406e942f06de2f6c97883c517ae504c1ad83af0216049c8ba8ed1180a29745938c730b2632e46a08a131c3522f645e8e9ea13f09c46c74c73829e427a5edcbd706de0dac1b6833b0de2049c06e942f060e2f6a635c06717f52f6e18c8bdb18ce54d459f8b3d0ed22cd2633cb272a79304e6098c67026e2c1c3b48b0e98cf2dbc3b48b6a98272c743b48b2496472c345b681371645304658387691619301657e8b0903fe2bfa601c4310876196a5fdc31917f52ff621584350cb52fee049823520752fde2b694110b192f5e06e836b06da50bc5eb8f408ad715ac7ed4bf3882250fa5ebc36b06da0cec1b7865506320b945ed8bd72a792f6e0f083c897af0dbc1b5865505ca0c6419d83c906de07845934547980e2fcc2a38bfc979b10c4215822c978b10ec21a822c8f170e543c54b058a160f9a36dcb050db62c325cfcbcd173e3014600456f97ae15bc5e24bcd9826300c3ae8c0e96232c3c588875316192e7e3b4875718212e666078bcd17aa2fec5ed8bf6971f1144329454b971e15242a58c6a971f319c2a68c72964f052c5c7953a8adb10b42c6456b973215b4593856b163515b62b6856f173d558605b82aeaabf075caaac39f036508e61ce823913b53ae60eb8eb8980b1d4c602549b80da526a606d5550ece1d4c6064c0b8ed2302aaa9c7672aa555760078d76aab73be4696807d1be155660f7821ca89b4dc466bc1d7289a3ae260fc635161d30762178cd692a34aa4426906712a2) (ReplayFast.packedGroup 6 0x119414b873f0cf12d2ea5581b2968b110c812460b80da182c2014a15883a359a237ca1508dd2ce6029926b0f4a408a599c699267d2cc631086ab28752cb613b88948d1f06cc1d6868f0b9b1a342e68610964f1abc2219029055248348f649a1811a26823dac39120221ed2592c3a114f12c56183804b291124ee1d492008f6b1b8c17b42fb85f624ec96641078a721622080c1070201044e077811289a703bc24584d30f6a044a582d237130e1962580c17d25e12a4618380e494bb103400749db881a4b6a4acd3810f3120fe30c8467107d254620f90b291cb16cc24348c18a3e165484e48ada0064dd2453c14d03022bea451ccc729d6317240cc1db016d205601889648fdb229c44a47cb856227ea3ddc2b128111ec620a94808d7b00c435e809a8e572d7c5b1875d16c91bee44a8ffd02611b6e0dc81e28da30a5c23387f08d7b2a4430f467188224c5a31fd4a70f3118ce48c856b8ebe24422adc1712085152e2c383ad020a1d3436784e684d3104401a805308b618cc23991fd17ae4c5c42082270662400483580af0fba07ce1cb80ed061d03762088bd681b7014c82c40d18b42169474e406f8a9601bc134836b06da0d6c1b7833b01b6037406880a10ad60eec6338b4d13b6156c66b81f31a79172e5d28ba70ea62ea22adc33b06de0d6c1b6826900de152c09180db01a203746338b4d0ab61f2c743455b86da0dbc2ad456b86d60db406d80a1060e03742a5806f04d20dbc6338b0917b5156e6088b0e8a9701bc36845479e1e09d46b644a5894a3004aa98bfe894b1294607876d181112963b98c0a84733be445183c8846322c43fc818f8d221aca05ac72113bd01be09380b500de063c06880db0a16084c2808231179a152a118c33b031e01bc10981e1164e1eea05ac36f06da0dac0f08501067601bc0c78213044a08d4a2880d101b608c42218bcd016a276a118c36f06da0dac0f08501067601bc0c78213044a08d4a2880d101b6142c32c8485016a2f144ed422585ca1af41e4418f86da0d6c19d80db01a2142c5a6833b0a0208e406d823126620c1c0378647031e1bec1f382250bee07843fc863f1162171c2b786910b6a1ae2112c0db047201bc118864703c214041f3833b06de0db4458830701a208940c782690df60d6c1dd88ad0bee1abc4ed867109ea171c2e58cd7047a44448ec8b8b171a2dfc5c086d70a9a2542118c0db06d60db419d81e101420c1c0688231031e1ec41ad8b4d0a8d0ffe29d917484630cec0f08239116208941188333031e1ec4280806f0df60dac1b6835b06de307418391d3226a142c27a85ab12a6557c2fc95310b8e414c1ff8691094a4a2c2ad8b8b17660fc45ce44a58ab62dbc5df8b25026e12922adc6d70ea61c045b28b1516e108c61188238894b34fc39f8d4484730dac1b7836d03c21404183818f0f620d6c2ad82388463063c03786fb06b60c1c28584f50462254c89a85ab0bee557c2e383ff165a2c4c5988b33167204dc1f88e2c846308c41dd81e10676142c06d836b06da028418380d1044a063c3d8806f06b62c9ca2684a50ce2151e2b585468ce31aac89093ef0e9512961b78b3f07271d4c5a0423183c20cec09384f50a16036c1b5836d0a0222c4050830701a2063c3d8835b07921fe418c839f169a08c42b58b088463034403786fb06da0d6c1b78c1d11ca29741ea85c70b9655341184225844a09a459e42258a0201bc37d82250b8e036c183936f160a17da112c50b044a063c3d8850104d201bc1ad836f04720c1c36d8b9516c62ec45dd8b6d0dc2089c2a6870b072641c440a88190fda230414e872b0cbe19c431584a5177a254c1d095310e95156e04b8ed10ab609dc7a648ad8776545a36dc2bb16c508e6037836b06da0c1c11c8d768ab751448ba856f046b30744ba422584d2243c4888234831f063c1b682691619063e1b6833b03c2063c458836f044a2f543b38bd2844b0dbc1b6826903c2140419d818f1162089460681e1073a0f2427a8b4b211615a45cc422586660dbc1b6826903c2140419d839d079222c460684f51696422c2b4876717ea2fe42ad8bca831f0db436d8bcf031e142c5f0418f86de0db45f5835b17be1c2c1348be90dae078419d8b91115a063c11282b907920e2c1a642258a020db45f1826917d20dbc5f586d7172222bc4ac88ad20ce089482e84f517ca122c255840d12ee2f1c5a58b00844b0dbc1b68beb044a5514580c75317d91b6e280826906da0d6c1b78afd161e1b6c5868b0117222c569d1907095ff22b45c847b186d60db43d88afe91630e7416f83c88f630dac1b78b590f6209a41b58b568f630dac1ad8b450f620dac594870b0dc22c543c5881311622e461998700962b0dac58a875316b52c561b58b4b16291ec6280826906d60d6c6128c3318560ccc38587b10ea630d23d8c50106b60dac615954509ea2d2c1128c31182e0e543c580f50f612d2e1d085830e9a4194aaf42358676036c0688234961335cc507cf1504e23b324e7c153138b054470948bd917a362a2a5c3e70be9151e5cb8d7284d301bc37d92d684734cc449385f4846b0e7411c823484c709d478a406f81ba01ba0e0c047014102d61cf83a104c501be0e0854b01b60fac06880b500de0dac1b6835b06de0cec05082690a8e2d344e78b4b138a4a3431a814f1a85273e69c8d91029e)))) (q (q (ReplayFast.packedGroup 6 0x29ac11583d91496143c17d893483fb34f41d78ce907aa0f44255850912e609bc2fb8bfd09fe07f4378894d0a1a207431a838104060f6495f8a810b5e0c82101c9d112de294c4f5892b04560c8c10180ed0f69207653789d912fa2ac44fb8939071e08ac19182fba41603b480841fd895625cc1378d3d0bee14241d78ce90856006401083d10a1a1bc427f808503fa0e0417d83d91f722a04977832085f726644e889eb06560bda0feca6f12fa24e44d189f7038603b40fe82fa895734f43b789e1130613fc1c78a771c262ad49f689a90a1a0cac11382bf127e070c255881c9c271dbc67483d91b43142452b49739a7a142447984ff19d2237c47b83d91206192632485f08fdf25f41ec89728f9f1f3c3f74d91875a3fda6c6c3d9153528fe55a83d914ed28ae6a28a3f14761d5c5154d8ba6ca039a6bec6eb13bd2b9e5738ad70ef22aaa573c76f0ee22a8a56fcadf0ed61d7c5734197832e0c826b3c3b71d4517c61ea83cf0be134a601680191a5208822fcc3d5079e17e22f8c6ed0be117e637685f89acb1bac387873a8a8f151c7944aa7803200ac06f80e703c2141c5534d61886a0e761ce93b09ab3006401580df0a02039a306c3d507a218326a6cfa50d423e4a6a3c9ad157a080450048198042206230ac3d507a219fc30a4a6594ca07f40ff89f69a8b35145738765155535163b88759155d2b7e571875915bd17de9f685f69a7b1dac4884d398b5e3e7a306c67d0c19277e38789de9a6710d4698cc11067e22c4348465d8842142c03f45f787aa0f3c01680190cba1bb42fb4d29a7da0862674c3cf1e4d32f60bf910481a303447c785a71d3d2b4e65e890c954f2b4c5538aab0ece2a8a569cad315ae1dcc56f4ad38eda1da45694cd79496297c3b68a5699a7334c3b1876f15cd334e56d875915ad32f648887671229326e0c2910498ff00b400c8021005623f263ec69f287931de8008831226d31d62158019014931ce2158019014a0dc40514c6b848a093401a8b7f07ba0f7c02d845b0d4a47fc8f491fd108221144a38295200220c43ca942911163ba45594c678d3e509a0f9c1f30fba093a631c40b08c2022c669921c98bf1a4c2e993e6979f10d42158283179d317611f810b00fd313e13a90031129311e37985f09877024c29c933c986b00fc0b080a08dab0c5c36a45f3885e17ca619c447096e4a7a618c6a528f24c12615c0950a6a4b62254c04b060e0a240b684a8984b4fb432e4bdd824612ec0b78bdc984719a452a8688983f14dc9834c178a724c1a609c9af221124de3088669126d2f56aa18de496872d5459482c116851fce5ea844907d11b4634c82750da20a5c00087f292770d1449d4c11867e0b943fc4c01875e1a4c16582c2909f14eca6f47fd873e0e744fd44ab81da0e4418741138916044c42784aa8dc70e7416d83c885ef1b8c0fe82f70ffa3002333c22b0ccd300615d9360949349e404e491fa222101a26ac6ef25ad0c46188885f09a9205ea86891e826f04dc40b40bda24e02f2522c32726bd19a6344823b0d19199622485ed0cad0f9e22483e6846f08dc30883d5005d198e28f845b011a168c33492510cca198c05988710af5094e1c782270656094a426c6a50e4e168460044c782ca45f225ac4b5098e2912248c44114910c6e225904c85bb40fc14b846722a90b4e3d2926a831f105c2dd812d031e107c0439041063621320c7c5bb083e04b404387fb0b76107c2448ffb025a021c16e810509221b2c36482d3182237040c74c118b76107c244812d010e05cc35684e71fde4c7a0c7c4e7129a161c0c749cd90ca35da0f6c16d03d9213656185a88c5f18bc4268dae892304142dd841f025a021c83789cd056a146c2488dc10906139c21581a1007e08b4645816d01bd0c6e2dd8c0f063607ac1d087fb18221b2c248900c9823163427347fb8a261fec28c4c0f885a120a0dad04b0369303600786af08124dca605c0970add30262da9012927708bc49d4c0780724b5211ac73912ea2d7c11a4c05860e533c5e54c0388b649b2600d2d3104d2ffe63a8c770ed631225fdc4190c124c725fcd22f21e92fde22b859b104f4b54413925c97eb400430c88050016408a5f7c94f13124292257d45728ba12bc3984bed9532459a5f5c7390d652fa696a900320452f9663e8c7f0ed6313a5f1c317062606da5f0c345068e14625efc6430c9e10f25eeca99089a4844866856497b71ce411a437786ee03825ead17b21b52f4e19b833f043d2f3e5e48658979b1b1c2f84bcb851253125e4c72f0e6a277a5e3c51f0e4e43ea59cc24900662ce25e2c45126812ece22a840f23590a060b38281124d2ec62cf923a975f00e439c89750ca609bc8734817872a0d3c0c687cf102d19e61cf81b6880b1cfc56c8679084e17f42bb84c908092eb6a7d90d70da52e8622d80af236a4dda4d0c9911012479c2a948978a3e2682446c5950a3e46ca423c5af205105ce2d8817281af165428f8846802f097400b808701ae0862098c2750262223444b90010f46408c00092d4973b1e6ca4f4b9984e222da5cbc1650a6a26048b281b6972b15ec1488b918e7a1a32599c27304922cca5c0c40f21852dfe029845b006a10449bf4b7188224e644188ce896df12642034b6d818e012c0bd8307096a039a5b2c53708792d8e92181b696bf10dc881913c969b) (ReplayFast.packedGroup 6 0x11449c74391883a468a112c7630449080e2978202871f00e41ef438d86861fe21b6c5ab1c3d0cd62208a7e86671bac96b43258742325a187c42320310c362058e40816300c405842fb849a272217bc69728c50b8e30c85d8847b1b3c26b423180ce27e2113c455155108963498c8c84071104846420188b248fa0fec037219504de2318476816b0f34a52407f922a01fc05a802d0032008401589110ed223f205ac0b50a16080448c81fd040604dc05a8c1108fe0f3c00c802107a20c3205ac0b5040701fc56940b580fe07f409b820119d210d41ea83d1044e0cfc1728c11129a1b8c1e48ae3159e27941cf839b04061b5c115898d143a089419186fd140a0ca445c80b4844b0b9419f82250bd608c2113c07f03fa04dc19a88d911e618341d08ce9005a0084113834109ea22c43fc823d05720c7c07c89110dae14041ca82e320ce2bfa171d05d081a23ec46a897711ed089e30689110dae0ccc171822705ee1fe419b88cd0e0222bc3f08a4511cd0bde15c921711990b8e36b82e305720b7c49089dd0452485a171c3330dae1fe419b82e31396248438088af0fc22912171c7f9062a0e84a9b40b58a02252203fcce900fe13fc05a82d585f6142405240b580fe142403f84ff03fa080467483d1016a0c3c5c68323150228149f6881f09e614344d88acf152e25241928390816b04dc0fe807f06861fe46748bcf09fe17c4052c90311e60f6447b407f83fa135403f80a519ae04dc0fe834304020e3c3fc8bcf005a02d42fc827b27da4f2a05acce9147e1db46c68a6a814b143c281807f014a1bc44f9876d13f90296179838c80ff07f409b8201003200ac05a80a505e601fc5c6850f141101fe1a187f9182223cc1d083cf003200841e8850f00fe4b5c21086c70d5a1d2a052c1fd068604dc17d820105ee0b54052820105c50bde60882e38de2281216ac6f1132502d60fe8343026e0bec20482d5016a304405288d8816b0bec0fe820119d210d42198323140a1bbc1ad80b4814b08fc0fe8137086610ac0168019004200ac3fc82e317fa087405288fd11ce240c46f836d03fe18d456685630b4a3c0216ac40903fa0d0c09b88b105f6080467482d5093e0f6419189d90ff2304417189a3137a0c9417b42d583fa04dc10083f105e6102417d834319d200b400c83d10d8e1bbc19183a10ff230443a582e30d5a087c4cd8a6505a90fc696b81fc872b089c11489dc84a7061c70d4197a55221543ff413783fa04dc1298196866b080448c425383be13fc015801903c203820cbc137003200ac19a819706e20dac6c5419782da080409b83c505f62ff40cb86f1070d065e63a802b06b634a431789c7032e094a19ac3c5026e0e5463a83f1086a10ac32c83350c5d0fc64dd876d13850e561b8836b154d0e3e56d876d155d0cd63788d2883fb07f4477413783fa23bc4888769040200b400c8021005623f43b4838f029606ec219802b03b607840a188d51232233409b825311d504de07683a10ece243438583950f1604dc4098569066a181c9018681120e08ac471438f98fe077c468425387422842100c201122a1d4c4884203886a10cc1cd80b48403080c100825309fe0e3c18783f1140233a41e884f30a1214345498a5f128a0f641938abd27da207c4d6839115950c3e27f830e87e31d54100825309fe0e3c67483d113fa13cc284850d151a295c49f8a3f064e4fb440f89a9158a0e4603983f109a50e3e53e875514ed094e12987550eae2a8a129cad70ec22aaa100c01900560e4417d82530402297a129c2fb04061d5c129838f1535094e00c802b04a60e4628785030445094e3ab820304a60e4426a8a6a8723080c1c7c4ff061e143427f838d803200ac07242538eae33a41ec825314950c3e00c802b0a1a0db40704253893e0064015850d04471bc407242038e7a07f46748a3b14561d5427f8a35144a0bec2848a2f07b228820fecce9075e07f439e875914562b7c669850909fe0bec52f8a7d07b22af20fec1fd122908063788abd19d200b400c83d914fa1bbc15a821f1a8d07f63b88d3d03fa080c6a28ae729e61b1c15a8200840707f469e8ce909fe080c12985090c2a0c8c27983ab0d0253cc943874f0d8e1c1c38d85690a1a0ad411187ef07220e344cd8a73125e0c3c533438d87b2268c558893915120c3e195822901de0fc418842239332290c527892b148e282c529832b04521b84077848b071a088a129c2030ede33a451f8da084071dbc1ea83d307a24fb4376881f0a1a0bec6698a77135224fc56284f320fe1b841958229151a2864077838d061e1fdc17c86f113f907f669e8ce903fa080c27f838f04a6334c28482fb0645094e3b78ce9086a0f4427992871b221c1c286850904a6207c17d868a84a7197c1298a571332290c5278a470cfa1b8424591dd14a5094e25583d913b2268c49c8253151112ae4e9899b125e299c129c2bf00e603bc129438f99d24fb428483231b221b1c15a432394c62b041ec8a8084071dc467483d507a235144eb854b071e2a1410193ed0de20ad44a68a9b13e61bbc54f832314d608ac1ec8a4b0a1e24d407792d08407080457341fd9a7a1dc40fe8ae713ae25e4101820184022a6c17dc6490bed08062e9899f005a0064378821f040227ca101c38f0ee233a41ea83d127da1bc415a894d153627cc3778a9f0646)) (q (ReplayFast.packedGroup 6 0x2f1472748d1917e2f1465c48cd8e2222ca45cc451050a436245ac035081611544218841108a133c418879525d20f7c91193c10bba402a459d027087922be39183be91274cc46bb4891a6623282447c40b00aa47149df8077021e17041148fed0d3e476a446c08f2335187630e880881e703cc3c0487f883a010c43f48878d560a0c39791fa8ddf1a842d0940c8537186434b805b011a11541e6938b0f1e47f4446884310820a6c05a9001106214848bb86ef07e521fe25f81271236021c837821301c921de20e812720de258a439c7110a81006600c8c3a90b300645ef485580322fb240bc019102d20ee00c907c85d30064174410180320402116c019045920de00c88b2903f0064880481d80325152106c01904191a1600c86848e2300643884819803247d2403c01922351ffe00c90208fef00647f8443d803210f2017c019005d1fbe20e8a828fd71a94a1e47158e721c52060c03f01811c5622a871504de41b436088b7249a1a4c24f859324e91c568418843284a39ec34985930e291f86267838e8f7b052c4d0478d8d3e1e323dac27d18691e3e42c938a8f17116c3c5478d852e47f2324c28b0bda19223c5c8c3236a319a385c49b260d1c0641992eb106d1be65788d528cdb02340198455081e0f344218841200220c463b8e0722ee4efc9119305053219b414d80f5049620248a086f8861f023422a83cd1086210442284cf200220c43ca8e07277e0c3c33688048dfb0234019805508aa103c1e688431082211480088310f2a381c8bb93bf244601dc115839701ea092c403880d0f9a222c30185c510124944292818c8df3201c29294f883e747a4115840f260a2f5c19881f28def44e405e46ef81ea06343e6885b09a11b9e22a840f27ce4884a1291e9260a1704372884504521e548ed833108551b8e09b86c48daf4f9c92f92208cc7115420783cd271618648f2465da9624f9a324d2b7093e1144493865b02964b822efc03508aa103ca12930527ce48848f48841108a1b942e088310f2a177c911842b10fe03bc19887bc8c6b1154207942527ce48848f48841108a1b942e0822910621e542ef8fed286a10ac43b80ef13a9088607683970fd507c600c90f7051642dc2f6844b009e188461d8395214e0dec0f882208c6705649b84615830e11940a891048c1b125c24c91172a9d17e637c8a2c8bef05e48e9853501f1153e01a83e080f71c9c350807b093e17dc31d8425084e11d4447854e8bef224c496902f109250dc2a7407b8d424b1495b84090ba601ec41d40f9818a011445a814322ca06dc07c836301bd17c63ac875f17750b7630c869905b917661bc92888b03016c23087c3000a441a2b5c6cd1799141600c83ab05d110d600c8a792a1a1d321fac40f20390f5637684bd25f90f4e0a690b925f50f461e8814d0f1d0f464748e1a879f51e47bb432f882a4a8a194d3bf11222252192c0e70a0a037a191c15319350be6a8781850cc50b9622a8e7b234e0fd216dcfc11d8238347f2951f1fa9037601a80dc85ab08bc34540a59ee21a647f1407f9976345c66588bf195500b6635930480570a5c013c03921e5008602d827521c5006601080190056009c47b807f0dea277c31982e4805713fc16a4027893e33a401380190056143401680a48057009c00c802b09e60b6c016849f05ca33a4481832307b21d7c52d42db803201fc1e983d10e1e24ca016c2e50ad601fc37982f88057009c24f802100320b5428b402785ca0064284850b004e0cb41978940804f01fc01580270de6240a013c2e5004201fc1ea83cf004e1d7caa38ab8804f01fc4ef8027158100ae03f802b122200b419289de805b0b943af8918805724443728701115e1f843734027804201fc1ea95488043009c03f88ef121a00843ba8d7d1221008601388ef121a1d8c48c4019804e23bc0168019004200ac47e807f05b61ddc21a43258dee239a172c02711dd0b6e01388ef00fe1d9417c402780fe009c37a89df12320b9416d88fe85f3277c48c42db85b601fc1b78d5885b70dd403f402791ee009c03f83d5005a00641e9802100560b6c387832505f223f4194890d0ee61b4c21ac6eb12210ca632f807f0e1e0f541e9867d0da6241c37986eb0dee240c48888e7128e221c4ce42f980fe0b6c80288d50b0223ec07a83a123f215a4387802707aa0f4c36986eb1246244216dc07f12320be4486875b05b50be603f83d5079e0be4379954685f3127c17288ff19d2009c11f83cf003200841e880a508fe197216ac2d519d10b9603f875d05b70ccc4884027893e01fc46c8027064a246416d890d00fe1d6c4c7891085b701fc192891905ca263c1948ce9122202943ae88ff08fe1ae2013c8d900fe0f541e88027129a263c699891105b60be44ef42db92324ce43ae8873103223fa013c8d9004e358416d833f00fe10d41ea802107a247e41e491bd10e6176216dc43507aa0f4417282db0bb10ca632286b285f301fc37b86f305ca0f541e8894d005a006419292050cbe31cc1b98bc9044218bc4df89b5136626f4194822b0f1a0be211bd47725ce3df2013c4350032009c010802b07a219a411b86888bb32534345454b862e4b0a26bc10509cd12ae117903a847b14c411e4477886e2492086c40d0219089e045822688670eaca9b442b806a4ac217cc6e905f10fc61e98b64872b) (q (ReplayFast.packedGroup 6 0x2d42f0852b0a5a202a0e0c40f271621143ca8843099e015404b83ef000605ac0dd8045079a011c3c78123053607046db93911bbd07061e6840f0f1e4e2c42287951086133c34b8055008a23cc0e0803513ce4c14062823f28be36d20e0cdcd22d636e2023c40f08aa4e2c4208831244621143ca8843099e1a5c0238de11bda00d41ee83df27824c1437292a901de093442e4047881e4e2c4209001207e07cc7a9401785124fc2001c03d000635dc22a8e8b008e3d042d181c106ae09f40f89081029621d421781d1235a102400b41d184ba210442590010fae381c14882e7075e07440858e57003e017c0308a2304322954aa2869083e33d0474581f10382016c3168ce71c6a103c8d8951102fe473c7a343579e823a2c0f881c11e32016c31685a30c56115423486a51c6a4974424884110d240047038291266e1c9c1db842f0d762e443bd41c19e823a2c0e08357072b3be46ed4357a7860ae42d1865f03ea115423491d9235a210c4208845099e20c43ca8ce711c63c9a0e0c1c103e218ac793846905b701e46ed402d9e463c540168ce2850f36ec03c8e4a83e33a2c25e81f108aa0a1c7a641f19d1607c425e85a3015611a48248fa508160b6ca9488bf02fe473c736428b8a7218a421e42878c4243dc2f68a83216e22bc1ca41f183e2376a139c4a3292907c674581f10b4611541398f4d0896188441b828b21ee2a0c85b86650a3a052c204849f0d2611ba139ce8b03e211a413994fd0c9109ce74585a30cbe07d422a846923b246b44218841108a133c418879504e622e47d289031a3d09ce824846900f23e920f8ce0304e6112c0488fe10c4220dc2f690b703e20e542498711266e1502139cfe108a20a2ca0e81f51a2a3e642d3827280ff01e47cd4003807a000c03f82871aed0bde1ab86d2850f3a2c143844b05ee016c7a0862d266e38d217bc44b08aa0f347078e0305ee4cdc6de42879bb6023402d8f410b4618b414392f51086210405a90010a3a45dc0bf91cd1c690a1e2d1805b1f4e223c737840b2a5254440bf89671fcd01fe01e80031aee3a2c03f84bd050e3fa470694e527863df2143c45521ee17b454190b70296102424f83bf0e4642a41ca407f88d201fc8248fa508160b6a03fce8b050e12c44688fe91f4a01fc706840b29ca22fc7be87b51cd9234674590f7111e234491e88d51be253947ab48d5a47a43dc2058ddb29ca22fc0b08e4291a33a2c2348ca923b22342447cfa71c1e102c45f81611cdd01fe2d18cab1a0a54a4205817f239e01fa258c2871c063f847f18d151f3248f43c58f70850f15a40fa8e8b081e015414385a3111e23544738df2850f15a414381f51f321a6c31a428783ea3a2c7f185a3111e3e9a001c03d096235dc7458f411242000c0e0c44b2675000e31585a3079a11a400181c10d2e186477f92f511d6210c79292510d6a24220e0c46912462454315846900f23d6c47b82871ca6059c0e049239f4653f468e40038c56168c1e684691766210c49186970c3223ac792925100064714982810b047e517a491cbb3108a1e5442088311086133c31585a303ea3cac481c469120601e2490d0491e99246601a9432922300d42078455260a08a436b44bda0923f82258c03d1aee3a2c23484b10c564cec2258911123201e425e491988d23bfc48acef919d5244699d844b096218ac0fa8e8b08d224442d18bb31086210442284cf10621e5448a807911d6240a48ac455079a3e9c17b8a611c9d24467f188eb1f3112f622a83cd1f4e3e6468182f722c6393a258c9111d1612f425886492092285468f4649a0923e9225ec45108963e92258c0931e4e12c45d9884313223d342d190b721521922258c0471fc20a2c85b85ed0bf612c485484bd292e42f421e49119d1611a4a7e856903ea24542d18910922b11a468a8fe30c6a3bfc34f8f70922311a4a7e856903ea339c447ce7b108a1e5442088311086133c205803504e618d497483df0946223a486c093096e111c8a394af0c4e450c56e4907889a207408a914692070ae447148ff9b1e2b5464f403d807a35da47dc0791c1918d601a8635260907ce3c5840b1aaa00d40f948f38066505201eca41007923ae77f807891b31d645dc48b5850a474a449cf2709732b5467342e580660154207845505ca39ec4218841108a22d426788310f2a50cc974922300ee177485a42818e6612e211ec23d21c109ce02a840f08aa00d473d82e510862104267883125d20f7c1f986e5224901ee09380c502c6258a01ec8931aee3a2c7a08f4d11b200f476888eb00f60a0478c407b8b4609cc03d48eb9d1623cc71a403d91b23d347458f4111d63b4401e816721f100f601e8ddb1df23c6201ec2730b46115492e884b0fae21243fa86a51bb638d40a7803c91b33d347a08e8b1da22364793403d807a01744d5896d052205fc1668c5d039923de22a85a324ba212c3eb814f23ad23ce2d188bf26664bec8ab946a91cf22fc5d0817f11cd23be22a840b294123ae7a08ed111d6339a46cd4d311b123ae7458bb31086133c7a693a11e4e168c822826f00f523a61eb94d30bea10845c248e79ca2473c7d048e38816015401a91c5277e01dc55d83de83e7016c9c58697108247f480081f322ed00b601a86a50059237e00a9190915f052c24f8409115d2366205922b00764f8a46acdf1236e) (ReplayFast.packedGroup 6 0x31dc97640438d362e8a01ec52b1da200f4021840b001e00e4045845508d20f340b5857904f2055402a93790e02043417283f30f36133c2ce9033071e425c2ee81fb01e61e420b5ce8b02aa010c205803d001e37e47a08ad1078e3d1c2ca830c82ab00f4021840b00fa339a021c0431da1044620784550f36210c2d38470811f093c04787dc808700f422a803703fa3c9c088815504ee3d040a985a3238e50343cf879b0d2640bc42184710812010c0fb415583fa00f4793811102d605540b98ce70f1e00dc04d879b108611548d6840927521a4c0a9803d0f3e40bc021c0430b463d3422483e7093e155c3918283215219620b9c1fd1e8105ae01e8111006e05ac04d879b108611548d68409291a074438a84bf02e5074601b809b0f36210c22a81d082e73be402183e71c1905ae22a816b081e1992088ce8b006e00f422a8f41044205cc0888ce7081e199c1df41f788aa1e6c4218ce7081e0efa088ce8b02221c4c7a34111806e3a2c7a08173011611541e685950d422b84673840f00aa47149cc8841108a20c43ca922312fe03bc265824b03ee04443c087830f6d05ce20e81731e8e0e5437e8098872b115437e8550844300f47a08e8b05720e54110878b19cd1e3e01b866c8f1700dc04d8455083a05cc37e8f470aa31074823812d0aa11bf60a588768aa31e6c42193030a3e165420e879f205e1e6441c88c10aa21d5424f8577123613249f68516872b00dc04d803d1e823a2c22a83950dfa1a863cd88432732102420786a10e2b448468f46a18f36210c35093028dfb1bf420785a111011c4e1e38dda8dfb32a41e38d188daf0a0c91c4221881e0882336c5a10d42300a1fbc3f70d15199e33686fc83fb00f46fc8e8b03fa055444941fd83fa3c9c40d8dda8ccb169c44041fd807a37e47938e8b006e11a456a84b703fa383468f8eff1fd201344868fe50b3a4aec8e288511cd907f66fc8e8b23e61e6c4218f271126103c0fe937d1e9e376c4868f468cc34004465422180b600dc22a809b287a52fc867879918ee092c12190011c0e08848bb42e7879a0b9a01ec03d1e3118b620587148be716dc5c1403d800635dc01e8ed08973102c22a9425108240044188e070ace0a4c36b403d88aa00f4205803907eb09c4353943c807b00f478c42e7900a20c4330403d9e4e14ac7688b81007a12e41388455006e31f4204869f21ea1e6480088c31702339c1fa82e71d150fd69d48f4085cf010c173403d807a3d3a1c8c5a302a6503201ec03d1e4d074635090ac807b14ac01e8ed103a218b478c41d19e323b4487a879f205e07441fa8043083a0e4474585f3083a010c95e45f39c1a380c1f385a302a6127c2a8946b0a3a36f404a90da8723107489191211c190746768803708aa11a4315882706ae164c20483f50be6074474585a31c06017425f839120ea4bf4771871329d107460e883f587ea3b42324c6a7279118a60a886ee8bbf1154207803106ad00f676885df007a18a47ab862d9702224a314c03d1da2177c02d8ad504ce18b43148cf71efa103c3248f770cbb03dc40e4649aa2237e4745462d8bbe2b54768803d08aa47cc3cd88430c5a33dc20786a108e518b6768862995aa0fd65c08ce6807b3b442ef8003007a23fc6c08d8f07ea00cc61884b727061e446d789071a8240049478da88bbf3d0478c852b1da216a613880370d4e1684601452d84e21a9c601452b800635da266c2c1217512c6a468e8b0062103c02d8455096212f426684710b262b1c3cd8ae1112a00b416393fc899b210c422879b0f2a2254163897e897b4e642ca88411102400415e901a896300c4207845526262264a1e8841057649921dfc5a108e102d605a8e8a86af09d43f5407f80fe3812187c40b1e4d0b9e9d38dda805b4004418802c853716dc5f742379ba201e4787422b97a2379a0e8d1231bb50706160926a82d7074470140f5a73200b2047d0a320ce4782016d1771c0e159c94a8397045603d40c688850f99000e520809707de01140168409000605ac047811f0b52021c837806127aa133442b8264811f102423483ef27f64762023c49b142500b604b83ef000600b4827844b1e4d00b67a0808f08d200b402394471bb5023e0168047012e0fbc001808f099a3b42047d4a3085e047c0b5808f0382164c70c41c1823e54a40bf83c503c5023e0478f7d03824e844778f7f2a362092047c78b156e3fa42d0845508d211c442086bb1c29011e016809707de1144a518002805b025c1f78003011e0b9c23483ef1fc200b4a7b88e8805b023c1738fe11a2a06ec1eb846900f2011c0168e0283e752dc8c3408f90ae06ec17383d708d201e411b8e0d19523794352808f03e508de0b581bb05ce11a41eb83ef084211541e6808d19ce00d41ab86b5046e2fc4a12931723d24f9c9108545045212842a491b305c60c3c14d43579e32197c0dd86a703e50b9e1f7809728c2000a14dc0351086210437e84cf200220c42ef92e907be381c2b384a30ccd0a1e652807919d907ce22a8473108220c491191e9108a1e5401a93c1260a03bc126865c83e314e421e41d19df2338a0e0c1bb053502d62c98ac6811f103c04b83ef000605ac0228469079a1a5c0e080ab02b601e4050826f12ba40f436f808f0f1e38ec47984cd1d8d023e34b91e90bfe103c9c5884308d20a1c7a9808f11e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x103c047807d1c2e00c4016847103923a2c06080f4811f000c295806101e600c4207803d08aa03d40608e8b011e044476988811c1e16742f78fe6811f00f4001852b00c203cc2ef80f501823a2c0188055081e07d422a865f02222254867832911021e643ce82290b3a20c43ca922300ea0cc4077808e822300f400180f515ba179c261811104de0c1c5b6817b13ea0b94094811904aa0bda088c52b00c203cc2ef8f1881eb04847a040f3800600f407a844712a6131456e85e70222052c0799472822300f400180f501823a2c030852b0222385a060c16f018103d607a8fe10243018420784550a56472c7458003007a0436091827881eb000c3f3803c81e7142c25740c189862b744648cc2816b054465c400380063c9a03ec52b00aa103c01e81f508aa1e643ce879b20021e544218e0712fe11cc16080b0805b14ac44a840f007a07d422a9386800714ac030840f007a07d400185df005a14ac0018ad100f9000e295800318c6052c0308031081e11540608843021a02d473d40c18a56018420784cf0f3649f4137800318c6052c018917f007902f6353869b1e39000e2958061006200f40fa80bd05721b9c3498003105e133c3cb810d0c3e1564745400380c214ac018803d0006103c87640bd8a56000c31680610a8611a411586a70bb901fe2e994c48007000c7a0402d891e02c413487e08007030420780030a5600f422a91cb00fe052c0a8802d04f61f8c3c8879501e64004418884501e900b600180c100fe052c016840f08aa14ac8e58e8b00b600f40e8878d096101fe207852b1c2e227411384cd225d00b620784550a56472c0458c632a4e11bc03f80bd0cc609a437e802c80ff102c2958825108240cc2a48e7a800701fc7cc852b0182103c03f8003057200f422a91cb1d16089c0a881210c6a36e2090c52b00060ae40608227081e11548e58e8b00fe048411b424f84de08fc08594a8846f05440a584712732164c1e291bb03d2064c72641218006030429582b9044e210c422879b0f2a22541378120844f14ac0188055081e022c01e81f508aa385c44e87990f3a1e6c41887951086488c96d897f00ea4e64114833101de093c3ee90a320ce1344361852105ce180a090c14b0182103c29587e30079030625c807f80fe3d0205ec5a1061901fe2bc82f900c30184673400380c214ac01e800300fe0484060815302a23a2c05e85df03a3048c11340c18a56000c03f862b08d203042ef823682433d4c2ef8cfe81830184295845508d20fbc67691d9018101fe001862b00c214ac22a8469081600e403c8357050e37842bc82f880070c3c03f8f2302960184295803d000611540a981511d1602f42078031024219947d0854703a10486207852b007a115414487e30f2a21141df40bd8096329c6598093032603148b593b7022e048417480bc80ff0c3c0a580610a5600f4234840b007215e403f828922fe20bc3cb87e31a2915e629580390816052c030803d08aa15e40a8846f1d1609bc8bf882f0f2e1f8c65c8635824645aa2eec0550a5600e4205808b007a07d422a83cd08e648849fb91e910821b9448885c1106218d437192ae861b0c34295446f8d82152445b430f861e3e6401e830700c214ac22a83ef0bba048c0b6916b01c6127c237840f1c2e1e8c2d0895488df11a46768cb30a4a1a9c2d091d908dd17762958e8b291a12e60308d02861f14ac01e840b278a487424f879b108639ec2d394b51d150be6205852b243a1e643cd88430f3a20a43ca90fd278a022c5b842f78e621b4c18f8353070d018601e887f00c10b9626282e481d709ec4af40618a5601840758ad11e4d089e0a885dc81d703ac43f803c82930c1c0b69268823f0d4c39040eb9e4e01842958455081600e41ab8f1880fb1154205807c81831a9413a8a4880fb18ac234803900f20d5c5ea40619e9a199c01e807d08122a0c205811f04fe0974060852b00060f3438a8f9900b6049c823907511be3a2c00f806100be288c075858105f2516418f85e51c9e3e7c0d4814926920bda03ec03d0fde047c03e8f26823f00f45348713061e089c25c803d0a563c8c0a981511d16047c71544b9807a14ac25c8f7102a605443808e8a897314ac01c814b018200f422a869f24424fdc24f85d31809089e0608f270a56318c113921d0d3e1e6c7b88de5108648ac9cc805d1d1646f47bb407d80fa14aa172c27b0971030601e887f0a560b9477c80c127d63e92060c03d0fde1e0401e814b04fe097406047818a561e046318f268f03000c38acef92ab6102c6f842e585ca3d34389c7ef00791a86a76903a8ccb054c0a88e8b237e3942172cf2705ca1992333ca6900790b961728f188ccb199423486670c5a14aa332cf270cca3a2c350852b081600f41728f712a4e1c06721811f823e45aa172c52b007200f40fa82e48dfb4acc1c746a18cca3a2c7a78ddb274a00f2333c8fb1f491996793852b0af23d0230ec14b243917768b58e3a8aaf304c3694551889a4f7a25cd3cb02f60c1ca6743f3812a14d421e43e7851224721caca8309fa42da083d0a70e86041a172c6a709710a762ca94d484f312fca5942218e5e0e220fec015252d07c631281f083f7188ca4b41f799423be4697418d853a1f3c0c641d18b2a22020b9ce3b19da44347a9416ba1ea3c3a0aac4a10c3903ce20787910f2a) (ReplayFast.packedGroup 6 0x1a321b3c06906ce52022c7cbb5176e1dac5bb42af8cd20abc346457987462ee206bc579278a3e7c06b8f988af336a406b8da286af3dc46c08f5706ae379216ac54b05aa09aa1d4c3ad07521a322b2c4e90ab313f420042d59fea0b521edd0fd07b636646cd882b1aa1155e6cc85971b35154e25993068a6744442049342897b44a4200448f804a0862237c04b054e037c192860b131111b6025913308d90fe634483f90b210a9e025801d0052030c8c1821906060c7c1518dc284ff002413f82a682130c7c88884df22320422236c04b24d2485407384ef064a1002207c25b05e10fd627e86be844b331c4518c57044a1d9c62d425b84b644443fb42a78d560a9c8c683a105d90f8ea0091110801040e0818008872f014c232926b0f4a406a1b3c4eb080d0c2e39a865a80134cc400442f980a65442121c069290213c4203420783421d1c2c74205a8f23c62057c3ad23f100ce0b693ce80133ce4768846f011e0024684846f0012327c0578c2b001211bc0198205040e090c68182e78812254a121cca9197254848e18cc8840f024c0198409015e113431092f7151e20dc2999481040a15a4615820708da194a103c409254601a42fc94cd09be1342102c46f006602bc00484091a320b9ca1c4033815e00242378033040a0be41038d19103a23c468182430d2632a4185948484871ce440e80230a5e1134310824312ea0f8c2f485e30aca155c1b3948a840f00dc22b82070d2650f4185c27119b5081e22b80370c4225d4137820685f3113431082f91a322074297802300360a042d584db0b1249dc3a1855685f300dc2268457091d081659880ae806702bc004846f01264cac40e8d1908ae00dc1fa8cf6801335dc18680af08de2cc410280091856099c019840908220be496c801b11ae1004124907912863d5a17cc30b05f24a3c3d3879b21ea254c7ab42f98a6214cc17c8e4e861714c429982f91be100ce207803306164b62019c5310a6618841cb84570066081e2cd8880801302bc598846f04ce0024103830b91ae092478c4207889a188421e881d0a6614c4185400988de099c32e83cf0011081604980af089a18845988205040e102497b9481082220dc298853308da43148ae8f2688db19fc906420788ae103c22688370a6214cc3108207072f09bc13883971ead081e22688370a6214cc0198621287a1a4c10387390ca5081e2e9915d040e09247ab440f88ae00cc310840f04de25d462f891c881f115c2cd88b6872f457448e4205815e2cc4049881d089a20dc2998531079e0814185cf9f05f34574619420581262074004c41100663ddc87a827121d243443d086c1021600243ed849f040a0bcc9444207840e433a121c81d004a008c310844d0ca61ccc39694bb0aad06f622d805300620c8c2ca8411253a12f496388410cc24c5a057ced11e8202bc2378ce6831b116c20740af815e165422b8d7708da0c340c681bd05f2447c12142f99bca43d43cd88430c9106f601b8411253a22044228271212637920c6d30f223e3c9a057c5a108da11bc0c68d77061a06f4133865f015e0be42a985210b523dda057c1bb07ae1044185841108b62e64057430b97aa382412485b1166906f66bb846d031a06f417c846f061a148413383cf06150be66f882438b523d5a0dec1bd1d2a37141388cc4837b10441eb91a109ca1a9c5ea418d8b420c342368d77037a06342088f270a423d1a0c6c1bb0572197c0078553015f00dc22d8053256a4a4c4218841108a1e6c800879515c202bc80d926b01da0e5c121818c837b0c346bb846d037a104417c82910aa6116c4f887a70f36472474542f9861a35dc23681bd0822447c355918d08123e7c3a382f9273906f66ed8e8b037a4a4a2a9cdf10a423822261cba30ece2e92236cd77061a11b42a9846f006e4cac28f859508ae33dc87a82710f32130c4404553861a35dc995920d05223c6412486a7206911b62378ce7061a35dc995846d1e8d15262c3840688db22ac0bf806924aa510c78c8e3504920544292846c8a5713242bb430b8b7a2cd2125c16d061507e612581f88a4325c4209801100361fca250c0530645092e0c38595237107e620883cb0066014c0468595273246e442188450312062c267879525d20f7c93584a10496090c0fc91a889cb2e7492044d1969602da266c409273113168859398898720e488544b98fa61f443e0900124ad12c620c8400895f106498e448f975e1a4ca1e93e704de4562238c271180511be186845580c6541a207d1c7234a1e642049380877f066c27243579c863ddc198c15106534b0490f430f9b820c360478f2e860b115c22d8dfa85f30a0c1e082ec822f012c183816d022e499a081c27f02050bdea02945285d34fbc016874d18450b9e00d881c845b08b413242e58512501a143c12304d109ee146897484a7061412942798b4a1c942a94273a78a44bc87e8273210909a614481490052531212ac4c1060a039211bc1a113c508ae14588b2844f0edc2d281ce842300dc88341d195c2471c70d41c985120c1c53a412184e23b2a088c38f105e1e8c74592411e6903d608a80f7042247ea079c3790ca503be06380c50a81030604a80c5005d023e0018f3880fb343ca3c8f6a80c351e46c04019906e006460f403d806a46041ef402d863229544ab4003807a000c295806108aa)) (q (ReplayFast.packedGroup 6 0xef41e1816d03aa10d411781dd860e1eda0eac023060e1e92077c0c70012035ca7d888721564a0c1dd83c10bd6012c1ba836f0a661cc436940c780120a2406b8621018e087407785bd03aa195c32d82430e5e0c2c2a08497293648b41b483650436252c2a590510db5075600485eb018e03bc14480d70b7a41241ca821d29f6188421c872f0096191408a91170da652e424d84970926077403481d50dfa083485841dd822a16f42a981dd0a160fec10680e483bb10045c38b73003e1dd40ee84ef17121bc41bf45538b7a1024200801f03ba13bc1bf82130de2154c2f144ef86ca0c8410c898f0bc510e600485eb0512035c10e80f7222e0c1c1c083210e5617c207bc0f7155a1ed2185c62100124a9c0128bca81df035c077821d80120a24a7d8621012a445c29e853f21924c1c18540ef818e002414480d70c4203bc32b865b0e6a1cbc348821d222e150424b949b0e26414451184070cfa0e8e52c83a3297a1ddc5de421d8026009437f821d129647e2077c0c70012035c31080ef0e5e012c32280f5260e445c24d94b9201210e403486fd041a44643c644e38b3e165c75744398c8a002402585ed051218849d9843921220c4c8fc82ae8873178c8fc8687129613ba077c43900120a2406b837b222e012c18383810e3e0c842a080ef09c617c42498a508e571bc4382838106261c7c1ac44e397162e0c3b88b728873002406380d708721cbc322930701ea445c24b849308121cac9938512887300242f5828901ae0dec88b830707021c7c190930701de17c424985270e090dee0098025184a1e1a0eec37b03ba08644c78516818f002406b90ab110e4c1c06386ab00120a2413f82f1081e460c21c84e301f9103e3558009051209fc207472b8812144237cd3ed05e11a4637882b50435180e39582bb16462d62117c94b0a9609ac7fa822f0d2115662ac85970b423da225ec4bd168517765878b0d0ece2c2a2accf6f0b363d9a2a9c68709df0d5c1618b4305760b1c5b044bd8fba2cec15d8b6088db156424e43db87b611b2237cbb517721d4c5db43fd96ea2e8c3b18ba887b70bdc5dc8757176d0bde3b98761177904261e282f68207444425e40d780120a24183810302da035c35586470c9616f400b94c50e4a152c4a581ef063e0cfc1c083210c05035e004842d051253ec06b87350e5e193ca6280290da6136407ec4b30939035e310810302da052c0048307009611242288431051207d432a85d301fa10241ed80d7073a1e043c793cb2012007c88c92ad093e493c27e810881af040c0b683db00120a2407e84090caa17ac0a58431085a13bc183862107020ff42a5894b05aa06cc18a812901ae1884183804b01ca2eb400e871b0bb90ff6004830705120e04228810302da012c22480fd081219542f585d3029610b421881f50f1e4f2c804801f07fa127c92785bd0213042426143fd860e4ab45d6835322310f6e07e840900120a2432a8103029610c4183804b04fe0a9c804825b22324f2c95680d7893e035a084c0d121fa0f6c2d386f881af174c22484511aee035c87e8f9281fb002414486550c420c1c305810907fa0e743c093cb003e100423792ad068203f418f446f80120a243108431085a13bc081816d0caa04241fe87812796007c201840106be0c1c0fa84ed0aa61c8426f868709a211bc5a18b690fbb0b1c15e8b2a89872e944cb8b6688df1144224835688db130c5d343fd820605b400482890caa042430583070c420e04236854b12960b5448b905107fa007406380d50802100c2de926087fb002421886210fee16f4190868907fa2f82236c009060e0a241c0810302da10c421684ef0caa042430586210f1e4f2c00f840108da03f4268832126c61a32236c30700962a44276855306960d4c89441098c160024218828904fe0a9c12d93cb003e100417883c107c60c7c07e909882070024183828902120e1c1c4839b02061aac3238017298a152c19f912c82070024144830702120e1c218842d09de012ca7d86210caa040c2f586692012031c83f410980120c1c144864f08d9040e3108009060e0a241c481030f021eda081c00905120c1c1c48387073611bc15383c1020606c408444ef860e012c8b580c502c64e4ca0d916520120c9473c84ef07c6353c9518be28f9f00240208d868e17018c020802f0e16445a08ec11d00c60104042840104160404a4147cd91b63c6446b82bb11c11ede3c187a48f6b4fb448747a58096039c19292690c16414410c801f20c11e3e06987828f1b002402586210bd653ec3278859119a1c44077855301c91e2e5bb88d9176d1e0e00a94748f03252c19f82d48e63031c0738325092623c442c472d80c6106404084fb24a5178e2f1872d0eea1d8c5de472d976a1d7c5dc4725922e526c27b860a8e2b018c0048041211d0f8e30583e28e27125c24985148e031dcc3bc8c588dfb0ea4a38424380d240ec33f82428dcf2ffc3738c7b0eea3132373c76f0eda1d9c62546e3901e244a2f8d3e90be253045bc4393967e0e4c59e46c3880e13c42014667875a10d2332c5392915198e2d08fda8a9319f42a4466197121d4c5c6465d8982038a246c04b012a0314804848c8c930694a8a462d97ca28e463d87591895180e1d193e88bdf166c7cf45e7970e1d8c5c645e396ee2de43ad8b7c8bbf169c86f45ddaac2) (q (ReplayFast.packedGroup 6 0x1b6417d41fd8b8e24da0eec17b0469075619384d283731a745a6419b811a20fa095cf5f1d45047e1828fad08ca37da08ec2c116b904462f38b72820320ec0dc40ff8966435207bc5a10b363ed206bc1fd24d1033e61c8c2d0eb230da009c49900250026004830c818f19845c5401997162e243b38b86802f4b5c37c40138202139a004c4550012005c00980c7166218841448975019e188459883e70bd60a244ba94fb1532006496c88b10f99033e36a894b067e3fd469840cb9c36061c74440c7802e0024a7d862107ce1ce42f58a9901ee4b62009c01700261ccc44d4013801253ec0094019a9f60cdc54c811125b1004e54c92d900262f7200bc01922d2032c00480c70032197c2de811b019e03fc11c801704ba1b541e4867907160e6c1d08b1d16d62ea4386834d102223143a08e8b030a376a067c0190832002406380cb023616f400c8063023a0a24a7d931d0802035c067411d80120064020872c81af1cd4397940a819f195433e862c81971f3c00c40c7803245a4065800900320a2431085bd018e035c12e821304be082c1e4839b07420e7432283870bd6018c02086210832100426c93070e42284c06780d52129046e2ef84e325023ac207ac0f51bde3a840c08e4c81eb094c6df81831b71031e0048289018e032c2de801900c6010406b821304164fb407a811b0e16008c47e88ed0eee243a08dc72f06a60e0207ac00904ae097c08d40d78e2a0062065c0090032032c06b8009077a03d412b811b8832040a07ac3bd0012010420c80f481af002400c80412412035a07ac0630c16046c04240d7801200642f5806300820a24a7d8419025a4254200830702da08842fc40cb8082097c90d825f05fe0f0c095834a818f002400c80c700c6193c21686210832182c081840109b24c1c3a2811e818f00640048313062a10c420c811c8033002406580d7018e006426d949b04d6005a00cc00901ae006406580c705120c5417282ff20a248541fa81c881af006406580c70012035c07a819b0b621fe41e4839f09b603f42c8419b851218841e1833f01fa4a9c3dc87cc81eb031c06580d7001217aca7d862101ea1c140cd864501ee03f488b419b8456242c4768775121d03d61448621062a0bfc07e92a7002600944768219122e243c55687750c8a242a06bc0190196031c310864701ae0e7407a85b1079103d6310800901961e0400c80c705120bfc3c193cb0a4e007c1fa40d78c8e002432785eb01ae1c1400d40ef87521d1c2c840d78196193c004828905fe0e0418986210c8e17ac00c80c729f6136c9a4907f055e4a8c284801b8b1e006c3b787751775006e5bc876716f500660638009051253ec31080d70032195c32d87350e5e1b4c27085370b164a9c2c4801b0a91006600480d70196031c077819b003203d41e4839f01fa278a07ac009018e032c06b80ef033603d400cc019103e0a2431083c3067e1e2407e858d254e1a043e6419b8bd60a24a7d86210f021964115836f0223012c24740ef818e035c0048289019603ba07ac00901fa08dc0cd40ef801253ec31080ef0c8a03d407ec537182d03d61bd92a681df17ac31080f50455035e06580c7001210b406b80ef01fa03fc1e4839f13c503fe19f82e481fb03bc06b80090196031c216828901fa192c07f819b1296005a07fc31706260bfc90a948f0cfe19f4906856d027606ba07ec0cb00120a2406b80c7085a53ec31086550e6a1cbc36984e10b160ea407e82d5002d03f6063842d0012032c06b82890caa1cd4a7d872f0da61384a4d80ff05ca414428a849501f903be06b80c7085a03bc11b81110337444426d858b0a921622088c00905120b9417f9041242a15244b440ff8de21c9410d40ef8012035c063842d051253ec0fa86550e6a1cbc34886d309c2526c2c5820703360c7c17f83c301de2e8c5da877716ed03be26187790ee62de206bc009018e10b406b85890e864d2498340d789b6031a068c76d0e01032e063800929f6188406880cb110e42ac98385eb09c214dc1158023003611b2065c009018e0344355828929f610b406b865512621cd439786d309c2526c13f9111063e0fd4065849c81af10c400480c701a209fc06b83c122224e7426d83f50a16526c18f80ef0e86160c98380cb213103be1e086210d56526c18f864f085a0fe407f849d260e19941af81f281af09fc0048289054e103a068c0c70c420024a7d80d1110e42ac98385eb09c214dc115802301f9034600480c704fe10b4355828929f6034432a89310e6a1cbc36984e12936162c18f80ff01f9034600480c70d5603441e0827f085a10c414482a704b6136c1758a37123d0346004827f085a10c4355828905e2103c10a820b230603fc080858a818f03bc0638009051203442de83c3077a50b4278949b04d6077c0ee40d18012412407780c700120a2406b862101a2196c397836f20a6044410d40d1801203bc063828901ae53ec31085eb25ae0344397804b0c8a0dbc829839d0f02086433486890da60abc012860d106e124c28a834113120f22068c0090512035c06380ef0c4203440ea9117164a0c1c3db8111867e08ba068c21d01de002414480d723f6031c2f592d70bda174c0a586e3222e2c942e5855901a2177c2ab81112142102424f860b0a360d0482888b10c060e4a10ec0ef00120a2406b80c70c42) (ReplayFast.packedGroup 6 0x1b5c2d08ce5264a00ea0a1c0091e9502f605e8f38823b01a434d859b08c61cfc42488410ce6227c41c85fd15b2101c213852a817b050c084869b0b36005c00480bd0e9e48dc4c39325023a06744f781450006337a0a2c9ef08c600d4208800327ce174c5c7865504de03dc6b74143802e002405e874f264a06744f780031e3d02f605e8108823b1d3c992819d0b9d04465828bb8821300247a740f7882222da01dc4110222178a00cc0091f4d005e01d8f3728c200ec6ea803b01ee005c08480191ae20a5c34e84630e7e09c487a93ab004e1e843cc824704821fd444f9001059e06e433b90390762171430281890f65006600c8eca821300ec7904017802e00ec78940f78076042202cd1d117b500ee99880591b52005c00c803b00b200247f38f171bb2116434d8009052e3b3c13890f517f21e843fa82cf0ee21ce41598c4080b300ec00c80170012166c22b8143023a03dc02c814482af31e43038c48828b1a6c0c540598b36115c34d8bf90a8606ec14b800308ea2124420889f200206e456c902321e2171402c860511061f240ab817505662f9a07bc009002e006401d8143089a03dc693873f0d36115c2cd8475108220e491d8d370b6e31e44c3815e81ef04740048017003200ec0a1873f0b36374401b869b089a03da08ec009002e006401d81430e7e1a6c22b859b037605140b58d23023a0a5c23a8003109221046b1889f1072072a0b5cdc908ae1a6c2cd847510824004424889f10861e6c14b88c715b209bc30b8974828b050c39f869b0b36113476b8d5f1b9600e407bc0f71805050e22b859b1daa06f42cd8f7f0d4e36c401b84708077006400b80090076050c34d84591d9e05146f18d2b1c0216845fc41459e2e35d42d48f3e82873dec7838dad1fbe16a4705403b8b36115c00b80190286051434d816b007637440c5cbf91a4900ee0b581430076005c00c81450e7e1a6c22b859b03b60a5c238800308ea210c42488411322133c3fa889f200220e40dc8ad92072408c2e284270316062402c85770c0a2224445885f1ae6000c4bb829d07c21c8c2e9880d0caa09bc9a541db82d6050c01d80170032051439f869b0b3600240ed8d6a82d700646e480170032050c0a2873f0d36115c2cd81bb001204740b584751082400481180011aba166c34d873f03b7115ca068c03029609bc9b68bb883971064115416b8006370476c411d97462ee43a78607264a4a1c1c5952d16ee2d845908b3b023a0cac1dc82990312417a0a2c4570b3600240a2816b037b37a469786a717f105ae004816b1b6200ec2cd852d000637047b2416b8076166c0b586a708e2369c0fc8ca082d73dd40fc8cf8828b3b846b48f031b9e06f466c80031b823bca0a1c1450012005c00c81430d364bfc23a88430f363b1c00b816b1ad9050e7ad8d931bea3e742d48eec825b22b444a410980123f5a07bc26f160a072a00bc017089a1ce40ba828328a2208205ec69b27f1005e0048017130e0f142f183c50506005c004820a802f00240848607002e02f40ef801901ee04b4237823525ad04b6133807d167503de004860703be000c237800903be112496b84d50bd20f94284841301ee2e8a084c009002e02f400d800903be04043c540bd88920a0c1e28655160a19642f482250c4a1c1437883130211005e00c8017001202f400d860703be11ba05ec019017a005c00481010de2050c0ef878b09aa0dc409680e282871bc432a93ef0dda1c1496b83130702500c1c440bd802e0024133820d0036181c0ed83930bba01f4a9a80bd176e050c2a68b92841b099c0048101041a077c3c58bb702862cec5c983712a6a1534585420d8012195437692d703be1e2a00bc00905060f1432a93ef0e920894376801683c3531c2bc41df817a3ce2088c3fd0a12044200cc019050e00244c3820d0666096c0ef81e10bd6179439783070292038c24a86d2841b178c4c7820c842b1bac3484213847e0e5a08ac1150879083609184a88417263c15b9090828b16842cd8f9682872edc5dc87530eae2ed427f8ba2823b0b0c0a18c010239050e5bb82bf16c104063a7874906261b1c382401982020a2400c8145077a048c0a19483018605220edc1df07b5051614486550426050e1448101003204b425440198caa17ac2f691d908422e2c5c3876f16e64b5c00c4101a8fa0a2432a85eb28a20024080844d12ea05d460e8b05087643843128563092a13fc11283c3077a076c9da911106b208341c34101851219542f585e50012040421d90e1272a0acc12f83c3077a44440a18fef16de1fda080c009051219549ca825f077a0acc1e191110c0e196421885eb0bca51440a1820b1fde08543fb840708061b0c24c84f90da61c841af8355020207920a1c0090c0e0a2432a85eb25ae17b4a2884bd07b6076c0ef8357028605141ad878284bf4e5414486550bd6179400482790632183c159825f095e252a12fc25f0ea248b213cc2890caa17ac2f280090e9e0acc12f8213842605b41c4425f897a08942ac870507fa0c54279850922bd03de07b8fab0b2e3eb212dc25b05ee2ed43ae8bb884b72ea45d2875b1745095e29182788487104448c4239812e0f4200ac45918f9004e00a8012846f11341404235883a0f520fdc5e503f508be25d8f088457118c2024221811a2fd210ec04b1521086e29090ae8433)))) (q (q (ReplayFast.packedGroup 6 0xc7dd8e5908ae18a210dc003265611a416040ef9e4e086c7a780ef08d20a9e0048f4c81df03bc15380311da209dc33640ef821a03ba153c2a71aed086e79380ef054e0abc70780031a5a37f401881071c12115c0268123097e3e2c3148dbc820f104c30585b109b6416c10386091312041c6ff40ef854e0b5415782b701de116c00182c30312472c204821b22423f1210dcfe90892086a161c0031b2e447c6d940ef88d200242d1805308b6000c17280310312054c8e59105281a10240bf81810d263f04004860b05863f948a6853b009a12fc9bd934909b6416c21780ef07d61644304911920fe1bb428b42e588d200246d742d5854e376c6bb8e8b0062116c0a986ee8587002473642c180123f0215bcec308d20024760421b9fd2086c7f342af88d2383c0048e0c854f54240ad429d80d2137c26d84d085333e24a078f9e851b147ca82428580123e920e1c64903850a0638f843c83bb4524401903881ab07749c9402f81aa00ba04dc27500ae026a13fd003207109ee35d80090d7109e62e990a084bf00dc13b91f30f7e48ba123c59b24b9090e832873a8483000c7e14235a2d23d8a0f4c3c3077a0c7a0aec15d03d1015e3d080570f3108ae184865c84434f1c04e420d80c612c20f6c12303d9082e9cf8aa480af1fd444f900100ad07de0b4853503ed0166294818700b107e601a867083ef26040eed16527c245aa0edd16516c5075635e81cb8582009a0e1d11922d500661e58019207d06f61e58019269d05f60be82208373534c59b419d88ca06220c6c15903c9062e1ba8140831300c4250417d917615cc81c416b800635ba0afd2a30b8627ba0adc0031e5d050e1338b288213099c59d41018a3e18fa009c0290025015e13a86990c320a5c23381310da2408c45d88c320724d2c33a822925f2015c1cc87b280b340e400cc7af0335005e084873f0b361a6c0048017130e2ee200bc69b00122e8c0018017089200645dc86070035006608086f10a1a13fc284801909e6310c5e18c6d18ca4fb46388c2900e6075200cc4ff0a120f9200bc0191e6e02f402c8016817b006479b8009003202f47a580170e72056c10088430f36133c0a18d7482b700647cf411b88ce4542021c03508224f9a00bc019002e046c2de800900863f9a0a2d1eb14f64a9200cc0191e7100ee3cd92408033006401d86a70b36005c5d18b010b79044691b87490e3210f205ec0171d1500ee00c86a70572166c00b803b1d160edc00180bd02224c0442188490f36133c4348109023a524c3918d6f0287113401c927d243a09bc0a5865528a24d5a088c01700320ae4353803b00123a2c1db80bd0222000c3539301023a3c7a088c0930006113435384570b36364c7c68bf926023bb442587d723d6394c29a816511422d7c21e40bd8b3600245d18b770daa181c644873908de2ee459084f30aea2e6a01dc0190d4e166c00b85bd1745006600b80190076050c0888b01001236146a5873f017a051422b859b000611d408e8d7e828b352c0af8d268223044401d40bd8b3602f202cc27b02fa0a3402c41438076006400481df116a002434d8db08077005c2de803b0b362e8a05ecc7902ae1d3c3a886070e92261c1d983ad188a1c1c3738c210306070c1a780031782204c27d850710b631bc4bb8c688077005c2de801900121a6c01d80bd02861a6c74780ab028a4cc40fb41458506166c12185d30caa261c6d892f106ea0ff205ec69b1e5500ee34d803b017a050e9988d84817b1a6c2cd80bd0d36166c0a18891247a36c20a1c457253a21048009397266234ba05ec3cb08ae356c75d8dc708a248f4142851f011a33340fc929d1cfa210c3de90f680774cc46c9401988ae166c01d8019017a11d4421879b028649f208ec0690e7e115c2cd8144817b006405e803b08ae166c00481111eb61cfc00184751ea22104034811c828b210408ec11d0ce620e414885fd13de15f420341118506077200cc0bd0076005c004801903be1a6c0048e8f1df20024a2085d30486348205ec03b089a115c2cd8017001202f40a2873f02b611d4421879b24fa09bc088415b802e00ec05e81450e7e166c004815b1bbe3a445d1815f830a44ea0adc73f089a00241418110828b166c004815b0072057c0a28de882bf00e422b859b08ea5034421814b0f36133c93e826f28824d545ed415b9d4e37d4a878001028b300c0a1c26f03b902f600481df00321a6c01d801700123b0c34d8009287618943118e0f2a4226bc2a88e6e80331a6c00c403b8b36005c00485bd00761cfc34d8c790c0e261c08086e68077115c2cd8017001200ec05e81430072115c2cd8ec3281a054c7a241439d4e3d6c7ce8ef902a6341c018940c817b00247d381df1df200247618fe30072115c8d284111a4100ee00b85bd0b36002401d80091f4e02f47ba8e9902a6058c58340bd801e102c7e180391c1e3f8c0c68ec280773e9c04b856f243a1e6470786dd1cdd005e8e180bd1f9e005c0a180bd0076056c6d4403b817a3cfc0a18009017a168401d86a71e9611645fc86351d9d050e05e8f37017a51846d48017017a00ec35381450072050c22c815f0cc62fe4a068e2702a23bf20afc6a70512198c22c803929a25034421814b099e45fc2048411283233920a2cf971c9a05440b68b0a8077005c05e80091e2e3c9479f8ef9078a) (ReplayFast.packedGroup 6 0xae40e08b3b1916245c5b441c180e62bcc1a4833b16d103c606e8015005e03b431580f0820f041c7a3416b802a00bc07686a508e624f422d8e0281bb056ca8480dc823b01a400a802f000603b408e829882ab01cc574411d88b21a9408e824681db056c076911f02a903b60768d1e82ab03b400a8cdc8287458407840ed81da3d32084c0f716c103b600a802f057203b42348009056603742098a8328f2099c59580f79bb60a5c7a740ed81da3d32078c2b90c5e0a3ca3c814281db005401782b901ba11a4004820881bb00547934017857251e4084401599ce005400b80f702d6055452080f108d20ae403c841104be03c401a841116fe0f7c029845b1b5e1a948fe81f901ba11cc14a82bf109221044349001156605fc07685ab04322614745873d038a1df20aac017002a05ac07b81c100a61a9c0aa950f1e8d070601a841116fe0f7c029845b08d20ae400185690d4e07e406e8473048a0934424884110d2400493d8ab3052a03b4188821903860704745877f1e59070e00184691e62070626d827b173505ae00b80f70d4e06ec0aac0dd08b61044239884120022acc076805324f607e41268245114903c60788cc481ef0054234801705720b6a077d2a5030209fa021c535012a0594062804b22ca40248c4896128d20c7a00acce7266235dc00b80ef000611a40048f33000600d420884590d3e4a6c00a80432442210c13885d3093e1e6c70b814b180a3b22077c01708d2002407780f702aa08042088035112a1e64800879d0f2a07040aa816a81ef03bc00b84690012070c1258f4b08ae086c07b8e8a843700d420885b70d4e488424f896a81ef167407b41c381de005c0aac03508224a6c10d801481df005c234800901de05540e182019bba03c601a841108b6080493881f910820aec0784201857a0b1c16989f08387104444a80350f3240043ce879502d60706a4381c128f505ae23480091c1d0556a2d8dd708220552077c01708d218ac0e18201046e22ac0bf816b1d1603bc20891c90b4613940a9879f059226520b5c035082211a4004816a846f0804315846901de08040e1801708d208dc1378271047a00240b68123060e52a414380e327a20d9a11ec46900123b5211bc411006a11a400490e5112a1b042e987a10f36127c3ed8843273205b40918c0501c63c1c179824925224342100cf410822005c0aad29b10861e6c70b869f08b2010c01a9221002a09c404584590dca0f2c2a2815482d705ac7f341c388d2005c15c8069001249220b5c457110216547f141038d7e01b4008801d07fe058c1a893d50205057e4988ed0814301140b09341014210b407c4017802e3c62024c2392439005e0248a41002d036e11b90e0817b534c31e401781b601240178035082211a40af8009038602f400b88230b4e4a74421879b099e0f741ef849f0ba605ac90e814b1e15005e05e81c308d2002400b82010b4e08f407bc41101ee086c94e4201882208044218283262108f622b8fe6802f02f40e18469001236c4234800915de169c94e8017023a36a205ec1c308d2002420883d7017a3a2c6bb8003084208f47df859b0be508f620884690012208c34d847317e6086e421826f262102f623480091bf23b0c0e18df9082202f497941c3889a11a400480930a5e10f411b823c82bf00bc1508f4c81b7376c15b8049116a014c0af82b7009200bc20881c32a223f948e9827d01b5070e15b804905023a2a0afc049053e0ada077cf4300123d12024c8570091036e768845b0822176c81680db104a20a4800884513d90126017841108d201240048d77230a003c15480ef04360a6c15781c32392057c7f241c3882211a4004800f230a0abc03482a9006a0f5c75f93f502be04ac0e88ae503850abe0018e8b1f7a115c8e5429b88d2012401780091aee000c8c28fc108d200bc0248d7701de1044004800f04360aa48c2803513de05fc0d380ad03a243f43cf879b0faa40bc4218e8d0b4613940e7876f285503be8c2829a80930adc157802f1aee3d047a68f4f082211648e580491d1502f634d811d1d1101260018411017a0f1c07788430f36535c0248e2c81df000c9cc8fba817b1164208803508d24b3c05e86932442127c07740bd87ae02f215bc02f08225572157c02f054346146bb40c18096030214dc46900123f82140c44f209d00be793802f1e8232b40ad425f9a5a36a417c8d5684971134125417582ea0a6a125c0930a5e07c421e85ab09b611da120c5ab265d005e3498469002e36a20f2c25326e9078e0ac81230c6607940f1835b144e038c00885648413104c1da41a188260fa2017c02f1e3104363cd87c10412471a017c02f19cd028e083810c805f3c9c051802e83331c7414040efa89204bc12540a3a68e03bc0518d7708b21a5c01883911d1503be05180ef1aed0436209897109b616c482d801100da40dc30783e90d9a10b44dc858903421d2a077c6970b421c9c12f810d1da1028e0ad911f1e9901261e2819303320a844c49445003a4eda017cf2701de0b04120802f055e3b0c8e4938d1fce1e6c421879910720ada017c4131b6252040348093089601249e192c50146452c017424184820b06077932b02b5057e2ca84570f321e6c41c8843099a057a157c2af1e9d0ade22b85950a3e1312157c21b0ab635da10dca3103264664995821b0062)) (q (ReplayFast.packedGroup 6 0x43bc06f83bd2192171c07983b281c30914070814f888a4132070c3f904b2324c6a480e100fa0ffc6d28d831a8636ac28f814f08ca12e411343ff81c201f46b98d6b07fe34d2070cd79018a049c01f916b02c6419487780e1093e12cc6ba81851aba1b4c8bc8bfb104a464c6b74259848a327c356841f024e4e24a658087037e10bc12c826104ba017c18f82a324e617d41d4868d064245d46ab807d163d08b619c822c87f32904055849506ca06c42da844119021a4c9dd8c9d1922120c129859f07f11256520815a88db0024235c5af07390fde23683f7086e11aa249cf97272e3a7a247c40d1f81113620a84db089911d6356848888e71494931447181123ada237c6ad001e1024971445b88b626da236c5af25ca10241fb446b881238521eccbc707b241da234c465030a166428f8b952329116e2048dd287ef16bc545842d085e0fda22cc18f1d810fde02d8461200220c48bb8e0702fe0a441fb44579dbe54847104451830a519a175c5f50006099c59b429985320baa227cf771d2a5484721444da0b6303c9a8444b8b764b72016cc23005a10d2224c3990c421a244ab91f88067004400e8033222110ee23083cd011a201430b8e1488731b2c9844427861e07e2173c30f05cd093e127882f006a014c03b912f0f26052c3cd84271129093e3d1861d049d109e137917e849f00d43d18797112a49ac12790fe87b702541ed885888330a24a5444118012110c1cc862107660df432942e98732188420882e905120d62209c87308791046611802d23f102ce2328399200220e4059857b05221cf48c6440fa9a63e7a205c8a71971101e0c083fe880b39ac2c08fbc83b7058c01f94cb03b64e4a1ffc14f22da218c11343fd9cca54847ed43f9963a11fc590436587f20d921e9c3d3056d0fee0a68294810b2b0c1168084850345dc14043658882025429a8165130244d48b2835527c212d40718365277103b612e80ec87f316b42208095051614d404a84b50abd02fe05f821c87eb00c488343eb950e02721f4c17f22ee3c421bdc33b00720dea1f3ca4104010f960a78153064d0a660c0829887c3025c0a988bc87bf0adca90824687bb400c8f943db8a7a14fc983886e87ab22343d391ae87a316e4220848086bf0d7c19d43c58c324f7200ac4670029005e038801681ab058c06a40f982c203e21dfc03722e50e5e2cf8396877b10dca5c43bb862a513a1acc35923f5033629e80cc8027008c00943b9964e00221d9cb4500110ec61ac8836873f40ac004439da9b200221cdd00700110e663548008872f1a74a4943958e221cea1c8c9870e921c642ae438b84ea0c121c4c42d09010926124805308ce0a5c1388b390fe21024349848086f707e404d831086d305fc4c0825286cf000c86942eb84a60baa1afc31101120b921adc24b01120c121acc44300110a660c2829880fb06140c08d3e8007000c03e4121800604821abc00326b50d4e0018fd8869f000c6cf434d80063ad219dc00319310cae0018d50864f000c69d431180063442186c0031df50c2e0018fb0860b000c79d42ff80063f4217dc0031ed90be60018f6685ef000c6cc42f380063f2a178c0031f8d0bae0018eb085cf000c68642e5800633f216dc0031f050b560018f8e85a7000c7c842c980063a72163c0031f290b0e0018fd28583000c7e642bf80063da215ec0031d5d0aee0018e48856f000c71742af80063982150c0031cc50a6e0018e228533000c72e42958006396a143c00319690a060018e5484ff000c71e427d8006338212fc0031e2509360018f348497000c790424780063cda122c0031e7108f60018e848477000c79e423780063eca10dc0031f5d08660018faa8413000c7ae42018006342a0fcc00319e107160018ee48387000c77b41c180063b6a0d0c00319a105f60018ef482d7000c6c4415b80063672075c16301d5050e7f2803f024e5484736910d02c603147f0950b01c104762d89232821310640939112820f48a411640f1875615b2076c17b01d503761df831e8007056c22a800280d30f04996402fa98a4f449e54015a00205f2001cce7002a000c0348f89002a00bc06e80ed01e200c413a80690d4a37c460185ef002a00bc07680f1154a1e6480080dd00d237c4925817f00620db408440dd81da005401780f1006201a406e8bf71f3d037608380ed002a00bc078803100d20374084c84d1f31041e00a80691f4e03c40188015005e03b413a8069023a43aa06ed20d29221a1c120406982b6037400a802f01da18ac0a18f41021203c40768015005e2a943cd884300d21a949818106821311a400a802f01da18ac352810902d6005401780ed0d4a03c413a8031154a50f43d0879b084a24b4421863908d6174c0e0804f034105ae173816a838303b400a802f0d4a51e4768946d206905ae0768015005e03c4018938d109a2fdc7ed40f181ba35da034c0f1009e453c03481c101ba005401780ed1d1605ac421879b154a35da0e0c0691d16070406e8015005e03b43528da304ea00c4a1e8457271a3f6a0e0c0dd002a00bc07686a5127a210c3cd91c91aed01a607881f5002a00bc07686a50c5611a403480dd038200c46bb41c19bb63d04745845b01ba005401780ed0d4a0e446bb410985721ad4159810880d3102415c8069115648349519481295608ec0829401266a) (q (ReplayFast.packedGroup 6 0x9ca013c46100720f2c046827525aa1b043c280270f321b942ea829310624a542b3848b1fd60b8c4418965100a1c2443c40e992c204645cb40cb81fa0eca02fc05f001211ac02f839b073a142c27e80090886188417483b30ca61044778409fa4823a2a030c05b08c23a547b883231eed017e793805f00060184065809f01d23d32048c0d7012103a60748f2e8283155483b40e98b7603a46038799200220c41fb9177028210ec94a85711e8d05060bf8409081a120468c842d030e405465c40e981d204967b88cf7081a21ec76880b10f36487c31a8e4281d316ec091816f28fe12ec44d80d707a2475420480e906de02bc0f340cb8006027c64080cb1f82000c01c81070b5e0fdc2448799104a102490e927d029609bc760917f2482283a083c05b08c200e407040cb820e032c1fb8799180e3c6204fc003084247641b38b8704360c1413e825f049e09d40e5406180c202160c7830e80c3000c02f8061048a027c4a88084820f3aac7db90631ec10216055808501d9041641c9001112e185c23440ed9d563eeca908e5881c33f847f283231d81027e04f80e107ee1e64075c1051d81038604f805b08c200e40558085037202b41299104819700e40108e8b00b611841918f46813f049c04f83f70f32012460391f322d63b1204fc05b08c200e404b80ab010a15bc882952f0195021620f8127007e0254062803502c603849148141010900867b88fdb00423ada034c16322d6041a030cc810006086c886806880bf017c31b835b0005017e001805f00c2027c07580ed022e1e641fb8f88822f3c8c74091c919b903b602f809f014203ae00180ab0249027e030805f12a2092a030c0030156003c41680ab0006017c030809712a2114c4a88127022e086c034c039047a441c15b4061801e10242d584bb08de476401f81270fca1bc483780e480bf000c076805f00c2000c0cb8ea31f3e016c001910f0f4e1e6c66e91c91e450186055955080bf049c01f80ed000602ac075841f279a018499481bf20de098402f82a300d20bb41378377093e027c0bb81f5015603d4110409f812e3b442b7809f02861162075c0eb05920b6c16982d50b02219c15d849f28c903ae075821b0072016c123823d06460932076c003015605ec076812508de0d9424892e301ea0ef420485fd1f12118402d81d8824b10848ec800f1a9a2e1a076c17b097602ac0938fc901da44340e381250456004c38285170812003c16482db038a084415d41f5812e22f41f089c483d309d413b8ed883b700e460391f31c423b7430a8ede809300e496a804883733afc2028fdc836f3a947d08f9b031234120cbce9b1f0e3e140ce8cfa82ef3a6c7c388671f0905061a883a90281047e25d8543009607d4055830703ee05ec0d8829901ce2c6458b80130dd22c6c0cb82fc822f4d240b1822b100d04169208f4281d702ac230811e81af05bc25d8334812305b42dd812328fe12ec24886310de214c428a851b020a105427340778246052400e8117060e45ac0b6822b0b76063c20a84030c1627a40f480d703ce233c135400380062734122400380063c9a030c41f03b500d6062804b02c60c1c8b5941b01aa0c9428083888007000c236800300ee01840598071048a0bd42fa8267040606e4a3c8091088a0a2c0758035008a05dc0db848f24d61e448008e6d1d82454c79841b9a8f206e2101cf7d29a60244222828b01d601140bb81b71d2a390c0c085bf1ec102ce0598244836f4d2420a84db0802416c00e86090da6130418480e681d71114022934902c2031429d87ff17b2051c5018363098228a2059d52b19cd01f6a6982ea80c301dc001807d02b601840598d571b5e028407540ff8b5e113201ec5d3047e00f2030c07124e617d41338061166d02ce001815b0b5e01f402580b3036e365429d80c500a64b943c8882502c6279a03ecdaf000601dc03e815b0142355c075cda31ad6101c69a40a18976080a03ec07700fa49cc2fa828f0c5e2d4203ec7c7192501de42b80030142056c03b8d570d5a52643568d9507ee218407f8da280ef000c0ad807d1b5e02cc03b8d94816714ec2d79349082a02ca03bc6ad036e00d402983f70f22209403b902d047e03ac76841b78a7616bc9a48409081a3654059c4db231e416c2c4926f0c12286a050c00302b61ab4777407d8006056c3568951193d000e0019331000600242218399016602ac0db81b129b6355c00484430732188403e88d3087a0ef42fe80a0836f02cc001800908860e643108095087a536c1de85fd1aae02866d48465272e1ea441a89db1b29000e7458d770166215c0018445008a0244055817726762f642fa81b7036202847f283cf00e2099c207952f182902861378185040a028401a84bb0b6a124411791d50a621cdc2ec837910aa042ca6785d104da1824247420580e2099ca698205182906de6bb80450166215c001817717b209bc222933b015617dc7a380a1a72e1e9c7a6880129a63c6483b8f40800701c405580a1053206c417a826700062c4a07fcd4122da36ba079c3cb201d03860b18437272645940db93e1020a08ac07f8a028167038499880e1193e3524004841f275e36046ba80f300fa002420f839f0b260e647e482590a3e02cc3e889ff08a1096600483991f9235ca079c127007e00243108399088602540628163087a) (ReplayFast.packedGroup 6 0xa02010c185052a14a436e80210f32086492291f326d60be412e817c80d301ec001404980061074a91820c8087000c56a824c806b056c18d80028067044c98d4021a2ee1e9c3e09107029a04e2001c021000603fc0214003806600d40108003008610542dd839f012201a4029803100d63e847cd861500923942035c0331f3e01ac00180690062014c01a80430b76008420a8475012200cc03b86151c9d01de7a9820b1c9501ae01a804300920082034c0350086008420b803319b9010e12580338042010c07f8009060a000c01080350086002403485b109b6081ca4d9169237e048c044807d1bf2093412f8c07056e1e740a88829006610241c793c5225e174c24f823f253207cc069830301b900ce01986be80d345a413e4043800600d40108043082a16ec1cf8069009201ac03b8053007239b430a8fe480ef10542dd839f01223f82035cf47000601a40358021006a010c02480530072185471a406b8006008401a8043012201a4024806b180e1e648008fdb251e38c2035c003004200d402180ab082a16ec1cf8475012201a402480531c7e3dbc94787a70f3601dc0ed4069806a010c01084150b760e7c0488417000601240348d1b1a2e32ec05a832880d3000c0108035008601a420b8d1880d3012420b84150b7611d4048806b00d2301c3cc8901195d01ae20b8ce280d333d4658833119e501262dd812327a610540ac942d062e123423a860b082e00cc1e1830101c6099c927834a8087000c01c8035004200240218053009237e403482ff05f60bcc30a82af03c605fc0ca8191025a1234138830c80d3091c0018043009200d46fc802100d201ac02980390c2a0ada035c2f105f2082c14a406983c605fc0ca819100d2225409687a10f320afc4969001091a1a8c55981c3084a491a034c27504ee18d40e04049800600241ad80348087002401a80210006025c021842705ce0c3c1888df9180e08043cc8901050e078c0ca8191091a01f2021cdc106bd00d60108035008603fc1254043800601a401a8021008601ac024841525be0e6c0588fa108ca06da058c003006a010c010806900d6012496f8415073602f40588ea120c63d52058c003006a010c010806900d6012496f8415073602c405ecf530926313c7cd406b85ca33b4660841525be0e6c67f90631a09010e01a8f9f000601ac01080350086012420a80b1a75a3a8a035c043006a008400180490d5a4154791404981560b241698285030a11949cb907b03121e9c0a682d50f360aec44a81f706ad010e0018069006a00841728cc11a021054356818520aa33fc0a9859910ce45c49c087d110c2073c0e6803ba18e0cb43708112806b01a401080030086105407f803525be0e6c01d80491fca00ec9d68e8c8093014c01c8fdd08ca038201dcd171996346c4ac809e806b010c0108003006a0124745841525be01ac920879920c600ea035c05304c6438c7ed404980860084034803525be32fc01084150006338c92087992702418c67a40358086000c01c8069004202ac23780350092386c65f805308e2185475e4049815611bc20a8097009215bc02f921d275a1e7c734902f22d90126055846f0d5a0f2c09a921d0f3201ac6899521196d00d6745802100861054055800308de1ab40248035275a3d1a047d2410f3e40bc0a98a4d084614748a2907a806b02ac7ed8185025a09dc01a8ed08093000c02186ad079601a402492410f3201ae0828d188093000c02180ab08de01a468a4043854e000c03480ab0042010c0358409001e50c4025808f01620124126879904be3ffc13a827d056e52fc085823d02a64f1424f80bf12b502c626d84bb0b5609041b6874726ba06bc28a80c3044501ae021800300d600e412681d10f3e40bc15b916d0479023e1ef823c80d708f40018043004206d41ef4043800601a40558021008601ac204800f049a097c831823c80d70024001809701560084034804308a6182c047853b09b6539c82d86bf0d060044035859103524d240628807063e446412a408f847a000c055802100d2010c12692410f324e041234043801212ec0478409001e010c03e408f82ca14d48b289810976182c06483e322320904a0b833d28dd01a622a802080c3031404a803f00d1017e1fe8eb680773a549c08f7680433c9c797805f011e0084001803b237e0e643568091031e197c0588f7d00c23f8468f80fd1cd902c68df86930006197c01c8125004e09d496a840d0f421e7c68a8cb9016a24b481787270a4a050201dc3990d5a02440c7865f00763df402d80391fc23f9468f8615203e39b431a8ed08077063c3498039024a009c13a92d5081a1e843cf8d191a2a24b481783d88043017c04786ad00061a4c32f80bd0042116c01d814280c3103468f403b80c2009c43d8e9519ee3dc401d80b080c310346648cf720c63452010c0030d5a00e41cc86930cbe0464083802100c2009c20690631991046635680ab07321a4c1b285b50882120c204811900723b048838e6c82ef391474b95211ef1046632f8027089d02f602f808f000602f408c814387323d3208cc0030d5a028478c8f4120c63a2a05ec1190d260e64356812700b6118401c80e100c209d496a80210f421e64496900122ee418c75e920704a645ac05e4119883e049c01f84bb0b6a1f948f786f10026039207ed01f02a2))))) (q (q (q (ReplayFast.packedGroup 6 0xf149a586df0f3208a42e091f304a21f7c2f04069952a024202fca951d0100de01b804d952a3a4201bc00500e22a5401b8f5b0a521864a828ea90f323d4c8f98a691dad00de0028a9502e638ec7ad810710ce00dc24f941b1dad00f602f8077007a013430c807f048a339c233808f098e02541e58e69098e023403481e520f61e9c0a588090a3a124204ac07f048a023c263809e811f023c79f808f00fe38c4047807719ce00f40268619048a2a540298467011a02ac74380eb272e438c1e587a704ee2024766851d01a9023e03b8ce7007a01341228a95011e067404a8e80811f01dc6738245152a03ac03f8e33009a01dc673808f1d11025617090c080ef01341228a9501c201dc04480f480ef025403f8e29048a025403b80e181c2025478b80f38c6e0912070c245009a0254673803d0c6e048c2dd8a951e1e05b428f861908ce02341e580f308521ebc41e8ab302fe079c1d7873f0d2a1c9c2cb877a809b013404a8f1b048a18dc026807f1cda339c02682450062014c01e8467098e0382026c245152a013402f4077898e3c5202fc0951e3101360898245015630346738f471d1606741228113009a131c7a0404d812a01fc714807f1c660a0c12286af19ce00c402f804d00ee4f9420482910425017e03f8ce71c36067412286af1812017a089c07f1c56025412284c7022618dc787411399ce03ae7928f23033a3a0204ac07f048a339c01e903f0f4e1e6c0898095013e2a5426390f51e4606747458123018a0524763409f952a393a04acce7007a40fc3d3879b00a600c45f482b9048a025c44a811f098e0254317863501d5025601e8ce7048a044c08f84c7012a40fc3d3879b0f521e54267829700a602ac092844321ea0ae432f82b31d9a027c08885bb0e7e165c61f4125818a48740a5804b13ce10248b5941b0c6a04b208fc07f1c69044e673803d207e1e9c3cd807f048a044c71984c721ea3cfc7678635013d044e1228a951e4903d66fc8f9880ff03d4673803d00fe1e64800811b251e091431b8e8881eb339c01e807f0f324004947903f1e2d01fe1228113088216d403f8ce7006200f432f8a95097608bc31b83910e724d1405581330362339c029803d023e3a8407a8ea50e7e18644c5918a823f339c029803d07963b04a778ebc822701fc673803115c2091408992a50c6e3a1a089c245152a339c0188ae11f3101fe01e8ce700622b8408981350f4e133c08f824500fe2a547cc407f8246339c44a812504de52d40a4849f005201fc2a74135a07e4a3c7b7412599ce283c44a411f8226339c0188ae1048a2a5474592a51e45044e122803d0cbe11042da822f17d6121a07ec51f27b1026e68f809b19ed00f60028113007a3caa064c739045d00f6002803d1fc6001411d80051fce00142638df91c725484747406982fe0da40b78a32807b001411d8005023e38e403480050226047c064803d01fa00c409a8139024616ec0928141011247cc96a8ee082833c3487a8e1d1f0104e6029846500620c8c747413580d2001409a80c8824b056409240fd80a61194018832301fa3ea472981390c6a3bb209cc159165a04963cc900127b64dd201ec03d00d203240028124825b03542808c0e824b014c232803106463b0c221844a807b00147e1806900a6032423280310646047c0898005024a04b420681351c364ae4091814b04d200f420c413580a6119401883230c6a3a3a096c0fd0c6a394a092cfa71daa02ac80f8a5d1efd047e03480050062014c30a8fe6823300c4570879d0f2a1e64800846108561604465861e8227001454a823a82172a541504107a38e03a43cc4105882a110c24140ff800a3ab207ec0031d4d03a641c900108ce166428f8185051a19bc8ca40dd800a0d4c81f82970622465470382ff22d20c2a069c0051e9d03260028fe6817f0f2c0cd40bd800a3f8a05ac0891fd102c622192ee812300147d3407d881a374a007c0ab001e3c6203bc6af0dad01ae002823a80d30014690404d8d5e4dca024d3f31185010e34c82cf0eb22afa002c003000a00d68b7824480432c2c1be8bb6800b000c0109519047a01340248035001200840018043000a0abc17d830b03020534a7082f3021a1f4c113400580d201dc0024069808601a2002c035008601340248021000609fc10494e1000a0be2021c009060a01340218049006a01ac13a83d280d709fc1fa81f880d300840348002809b08f40048305006a0134831806a809b0084001804d0499010e11e8009060a01ac0218077a0c600d2035c04904bd00d601080032a3200d2034c21b29c20932002c52502a616943939263213a21840028fff12b5013629d85ab02d2328a024c0030042091421f841b0d5a2a2a010c003152a0082019c1672591008611e8247006a002400180ab030a008402481b1009a00cc0a5814d08160abc14a9397195a1e9c08f879b23e60a6a019c46515f605ec019404d833a09f2024c4bf009a02ac06280e90092052c0a980e704020bcc183939707ba05f2024c0c5030a119425f8033033a166418881632836258c0d0810b04ee0faa019d07b0401008601a809700062b54034803300420f941fd403380062b5400482af05e61604024830a8043000c56a8071030a0f5c010859910ce012403587990fa221840e881cd039e431c000832d0e5200ca035d0011202) (ReplayFast.packedGroup 6 0x9e001803d0002009c015802f1f7200a2017c5ab097614bc26d86bf13720904289806d075a4462015c4090053430412f4027804a008c233829704ea1fb409885d30572000c01e80010a5e025c56e802706f60b92013c275092228f40a58723013a3ff492d40258002000c01e80a106090006011800100a600c40128be91fc2000c01e802300020094018805317d240fc3d3879b23922b8476091bf1cd900960128f188003009c0118003152a00a401580010072408c68287a70f5a20043fa889f008500ae01280230006026a014c003004a33da013c00304f900967a08003004a09f401180270c32000c014802b1d5232ba015c027152a000c01580891a0500ae01180270c3200a454a84670006386ca718cc0805300a454a83ef000602acaa88cdc8053000c01e802f00523354015402f952a00e40018cdc805300a4001803d0b5e008c23384150d7e54740288cbc8057054c65f40298006337a013c0031a3d009601283050c6e00940188023004e07443cc90011cda046c7604025804a0224001803d004600c404691bf0052092c051802b0f320adc29294a7043500ae57082b6805318dc012c0230c3200c4001803d004a16bc54a802703a21e640148e811d5238aa014c0230c32014c2338003007a02ac1e594e314ba496426d8e2c804f000c01e853b018a2a5401184670cbe02aca92817f20f6052c0a981471d020d5452e80271d050096011861908ce000c01e823d02a63aa483d8025056d008e00280231f86000c035803d0b5e105426d905b181e2eac2c483ad12524e72013c4db0b5e477c5d5402380d62a540358003007a008c0148031220e118402980ab004e297472984c70a763e740a991452209009e014802f0056009c7d3402b80d6000c01e85af004600a401891071c8e3d6c263853b081a00ac7ba402f80d62a540118029000600f4035802f006e47243cc85810b5e3ea472980b10a7610249724037952a4d247d48f9d088612ec29780db022a44c2017c02900d6000c01e807d0b5e3f8c01180290062441c2068003007a49043cc92e50a7639ba015d4f52481008e011802980063482011c023007601aa011c003007a01ac2d78ec3004640a405a402380463b0c001803d00d616bc0828003007a01ac20a86bf00da416c2d784db0246146481b94dd093e245c0148fe904663b42014c4db0246146435f86f12239008e0118fc3000600f47a281191c7246fc7614027881a009c13a81d4804701ac001803d00fa035c07f4003848a4eec22a802300062a540c7841f000a06fc0288fa71f863b0c01c846102a6160419191051cde3f9c012c17f2a49008e05e80039e82000c01192a108864f3476883bf1e99008e7a38025031e00a40838001004500a622a8eaa804b063c02d8e8b0047119c0c2910f002b21c407e400380460054012845504360f5c001825f04760484015402588aa049c042802f002a0f5c0018097265201dc030856f243a1e6480080251c0e3cba012c0ab01ee3c62011c02300c60422011c127010a00bc00a828922d60c1c4fa8023004a127c0e4821d01c6174c837814b255500960128409278a273c1264025a22641bc90a804924d1008e0178041051200541eb8003060e17ec0fd8127083e008c9a485af0052127c2608037004a1fa4a628049829609e2014c1270392087428d85eb056a237a011c023083e00bc00a812705120214014849f039208742f588df00260ad428b4029824e27d4183916b005253142e98c0b214100a6093802924d2052c07683d7000601247a74023805e0104144801507ae000c2fd81fb024e45ac04280231796072401284b30982113c01bc44303e21b4a011c12722d602144fa8239005e110c00a85d3089e4d2498390a103e2127c011821c805f00541eb8003024e0214026841f00be09bc034803700ae01ec4fa802f1cfe3c5471485811e2100be98f9323005d01ee02f803700ae09dc0348085002a00e47108e73220e115c8b481e880af049c8b589a4806f01a40428037002a00e474b807b221a3dcc08392411ef21e648b4853b2002015a03dc08500d23a5c00a80391c8a05dc883823480d3017c0428037024e005404b82751d1603bc71b916b0c5d017e026841f006e005478c829724fa1e843cc87f52002408c0289075047e1a74166405787d24e4a026c085006e0054745804d04be49f43cc900100ae0372026c38b04bd00de00a83d700063d3a00ac037152a3d5c01b841f00be41d4028801f031e013481187a70f5a20043fa889f002a16bc0218f2923ee1a4c034826f04e24f2c7634069a0461eb43fa82971ace0b3a021c29708ce09d4021925a802b0054792405f806e005469c80691e5203240938037002a3c948b48f2300be3c7c2c080611c5501a611f804d0da23c3a026c005002a01a4161830f058e45a41a68ad5046e0b042c0807b021500ee54a8f2a802b005401bc24b024e00fc43f908921ba107425f8431003a021c11680e4802b0014038818f006e01340c28a951eb600540a988670b32041c07480010fa2218498d91150076073a00ac569002a2a547ac80771ea500de01b805f831e017a01bc069269e00dc3d340778b6a032201bc79b21ea2a5409381851d8e29a48b58f23021a38aa00ac465007a01c401b827500be0614912892d0fea227c03482970d321b44098925b002a)) (q (ReplayFast.packedGroup 6 0x1ab499582a913f64e1430886cd0c4e4f5a028c0010b5e0142051c5090449027e008801d02c6489a04ecea302a6363a049c00100ca068c05b4059800201b422186af0126068c423828303264ebc81483bb09e213f4066809d013e0f0419c8e670276216409e805906fd027e54e8000813b00041dd86af0126281c54e409b8a12178a04ac3610315024e00080b700224ebc81484fd0a165192048c001054a06944fd403980020aa401c401f80020eec1548ac90d5a023c1778011003e29545e9408f80020aa4356868a811b3a8c8608ec081134eec673407f8d5a121a03ec0031d1501ee0ba800080db024c000406b84ea1bea034c18301f9018e168909a80c3089447c843480bf176c782405b8326057202cc3a5027e06ca01ac3bb0d5a0aa424389fb270a160c2e6402d96a62d6c46e866b22810026049802d077a1824a05832e800700041e38245281216cc004819f006a03c400140358012067ca9f87ba801300d402c800900b5016602c842d237a004400e819f0b66121c24194092a2613e4275806080b346f4008801d033e016402f85b32a0604bc030c1eb2846039202cc5b1033e162c275805900bf0ec402dd19900f2092a02cc19f0176530a02bc6eb0e75003e007827b184d014e18e80650d4101468cf83a7109d01360d6944a80671d2c0d6803280932ea45c6847f1771010e9a69031218d00f60678c2f0eca30f201cc6ad05dd00de1d5843480670eac4fd402f8d4201940d987ca805351e4166402588c6147c393873f0aee21ac4c8880126322f1a011c6f5072900660b180e2802b024c40c40018002376a007c1df00120c14351825e801b2cf41628b56800f007400880de800b197c1db873f0b3e055a001c19f11ca16cc98a94092a7e544c15894ad09f20472000c03900a2005415c80010092001400380a5004a008c0298fe320463f6c30c82dd001e00643d485af0bfa1cf428e8835000616240068fb68047001c02880231a2900960038051007200047ed95191f31008e0288007049a00940288001000e54ac7ed4015802a00047a34015809a0a7c0124013806e10f2000c005000e00040118f448003000401488650026005415c85690092001400380ab02f2474c25d84c70b6a010c1b4826f03ca06c42b0851d0f4e1c8c40080d30d320a5c59982dd003218f42e082b31832129c372887d10a500a60008005000e008c52082c0800300540038001005e0bdc6fc8028805f004c00a8049005e0014000803d098e36c402d8d40805f00bc011c013002a012430c86990e7e003a00ac001002a056c00a802300022a546b6402f800a00041a78a951b25008e00a8005000236c402483cb0026014c30c918b002a001c0008da30046005400084c71a81008e0118015848a2a5442b8f0f048a219400a836900264dd43d780430a3a215c002805f1efd00561228857152a2194222801300a611942b48049000a001c04680ab1eea3d4c749861907964e5c3d3918b101238fc28e80148027004c003824d148200ba009c02f002611940248005011a111454a8857006605e426391d30b6a12ec964826f19f232c467686190796462c8f18cef0d264152019c02f10ae004c0038f70805f001c0008da300462a542328049000a000404684c7277632546508c8f079618646fc8529192220244358bb08027001c0008013152a00bc17b8ad5067500be25f8a95000e41a41f3401380920014000802f006600f42638013192a328464783cb00b1004e00280011af600f4093841f23de063c1b4856900920a5c81c87ad113e54042fe931f0026071a019c02f009200140038001069e0bdc19d816b221a02141938057065500be003806107ce001c042802f030a0da415e402f805e4434019402f810a15a405581b105720124002862b01561adc159802f00d5018600380611f3205e49648d0280c30184002800700c63f8c0308063000a05e49648cea80c701241e5844508ca023430c869900c605e48e985b5097609bc8f1406390ca001c75b804910ca094c2228007037a0774294933b1c490186222934080bf02fc024402980020cac0028029069d016e294801880af14a40de405194820092026c025000e215c78a40499e9a4cc4012404382f2124201ec007000235ca01dcd8f081a3652014d34f052e00a201cc023000e29041264033800e0932014c69d0f5621b43d6889f08ce1cfc2cf8185199e2b62003c02510ae009499880071e990056022816101f202a2003cf19002a034c5998007048a009422293371da1001e01480d3000e38d200ac0150166009200ac02901a6001c00a8245004a38cc0198ce4802b00a40c280d308ce3c6400a9038806f11dc0158588805f0a5c34c8c1a805714e438b843c8053009412288651d15009e2068ea2801b132491a400b8a4a456c8b64007800e002c233800d000f149430c846707aa066c00387c512b5003600687c2804b00046bb40238002056a007c053052e47c2001c41520b500060008245152a3c9a000c001000600f4122800f081202c2007c00f004a008c81f87a70f3648740a5802708ce0a5c3f6826f0002000c01e8245099e00c403b917f1e8210244168ae1020638d2013c0250002000c01e82450b5e110c01182491da100960018ce68003009400080270006028401e4027804e000c01e8001049616ac297817b1945) (q (ReplayFast.packedGroup 6 0x632034d285264a014a031c069152a018a07dc39906b102ae6738245083e02aa07cc38507060c1c00c406b847601ac18240f780f2092a051c1511381016e0518484805f1724623400180b60002005c00b005e0002036c06d033100ce019800081eb002c350800081e71ec400040f1a83e0002004c0090001005600a8000801f002c007401380da004a015c06d005503be036841281db01b408840eb89a20002074c06d0a090386005854681bf002c21940dd8016283206dc06d10b1035e036881681ab1ff400040d380da0fc2068c00b0719033e0058b08819b48c400040c98762000205fd53f000102f6a818000817703ec00040b9a956000205bc1ab000102d698580008167495400040b184620002055c97b000102a600583b5000101e6000800b00f102964a78000814301b4342409da41a000204cc06d0e21025e9098000812302e4000408f80161aca033c06700010236036843c8117002c158407f855a000203ac00b079101a60058f5680cb002c78c40638016097a030c00b04c90176005826a80b3017400040558016099a029c9fb0001014605b8000809b40ec0004043835a000201ec193000100ee5768b7300e62cba011c06d004500de000800b006d00e6000800b043e44740f786a0806f556451186a0806b00040058052805b000403384aa804f002c18a83190791007e03680010cce00dc4fd4019851e002e0798245152a0164016801f277a1024046802d1e9a000477c8ce700b2007c9de84090b6a110403f800b006200648608fa700863e7c7278025829a018a00fc01f005a01640468019003e024c74180011df2339c013801f805a002c00c809300b2025c00c856f003e1e643ce879f0f2a20a4817803b007200f401280351f7500f67f285991fc100ee7cf8fa513823e6201cc05900723f940128fba8073000402c883910623be46738031003200d4012840d08ba488c15590571fc239b487e92db0996128ca4e82570e7e477201acfc113823eda016c00b0032024c81493af0b6a1424797800107723d3c036800107721abc9d7844302223d1c20483bb0c2618ac745800108ba3be46738055079a016404b80190ade00c400f87990f3a1e7c41888390f2a20a481792db286a01d415586010bfe043c11f803d005a393c0348f98805b0004152805901160ae4819838f026e1b948ed86c503fe431c01687230069007e0008059012e00642b78ef9243a045a005d5190002007c02c8245108e16bca7f80390016009401d8fe9000201b477c8ce700b210342b4804d088214bc93f801310664702026c0011df2339c02c840d004a00c400c80ad01324f1487e87990f3a1e7c37288310f2a40bc99094351fc210ac2e0848b1ff2095c80b403b80b200944238ec08017000400f8245108e53fc01c8ea300b2211c7d283cd011600647d38e4f0c32117c00580a11f3100e67c48fc100b200648608e591d56102401c89b70f3e3edc817847280734a9402c401f848a00041548ef90b5e53fc356804d077601fc8cb8091003e1bdc216842f27fe1624047861107821b2401c9087068e00ea01ac2d905ae018200fc00115920194154801901260eec0288035009a1bdc2179183003d024600082a913f6014401a8587085e0242049c001053a0cba048c091000100f6000801900790246154868c80b3215c6bb405180020eec00c82a9159227ec032868e807b40ec17789fb00ca555201dc6e701a200ec3b8876918a500ee0688c550eee321a012c0011df2175c6734019848a009400c93bd1e8100960008857003202ac04980910776102420d803d015201443a7803b08f6009418f83f302d20f048ea8503074500f620d84090b6a009201dcc81004b368c8608f988033215c000802500760cbc27a84e901260eec048831f0602006201dc025007600f427f850d067a006202bcb0302aa2bf201eca950079010e30c8f4e807b0094059803b0b7602ac02c8727007a174c4988ed129a6555c207812b013a09dc021403d80760f042a18025007a02cc04880a50e9e015c53885f080af02ac39380b301220094052874f00ae3144642875f1905015e0368543004a00f423e847f007602cc049805908720e5427386f50252145a01ec091004a02cc052874f00760f042f1403b8002024c04883bb063d009600080570a8602cc04880a90e9e29b4055809300b20eec18f80b100761ec41978415241a486426482d905be1b24366873b1bd600f46ab8da91b62363c393859f004a318201ec0b50e4e00f205ac27702bd00ee0008093077602440558a6d063e02c42a180a901663be467380bb0076022c05a840d1f860b847dd40bb8002024c1dd8091015629b418f80b100ae1a4c05980a90176355c6d48db10b3e147c30c873f0c3604a404f40bb8002150c77c808b218202d608b8f9f1f1204047d340578a86016402b86c70486015c04880a9090e10bc21680b30e9e0d543904057800201640498543016629b404880a90e9e4d4c24483bb0c260c7c02b8487085e0f0425685f5016a078419e83490a0613dc06686d3255a174205ac3c101660244054874f0e06089202bc05707820782054c0010d5a4cac05440b38002069c8cf85af109e27ec38d82a929e102c600081930b7622a2055c0591e9902a60008487085e02441dd82a90d1a023c4fd8611034e1372052c0010776) (ReplayFast.packedGroup 6 0x3e00982450056005c2848031004a11ec28180190a1e038c0a5800d002a003a00cc013001a1bc41b58379002f091400d85f108f60092009c105000a0914006802300f2004c00c80c3002e02ec286850700621224375837d06f2193412180e7002203aa00bc245004601e400980190186003400b84850912110c27f801f005301f4072401f848a00ac032800d06f2018401680f2802f09140158065004601e400980190186003454a8693002e00ec1db8d57003e00c427f86f1048a030c015806501c603940a580110096532402687a105221fd4014401f800a1a4c39186eb06fa0de4326824300ae49a405681f500be384200cc00d048a16bc0188c0f06fa0de42c484ed09f6038a009c245004601e4015800d003e16bc0098c0f002e010400c84fb0086162a00cc017152a4464048874b003215ac183804b00710106032804f0075007e54a80c3003e01a42218091008244643a68019043a13fc27684890ff615ac34080b10099008e122800d004600cc03580c3003e01a42218091008244643a680190d9e4194183809324d20dc400d847d0d02146426b805280d7008c00682450b5e01ac1b880d5004e0dac88c80070a32161c028406b848a008c00980b50b5e122400680331fe603e403585870a320364288406b817e037c0294033806600fa011c005048a003403583730746178c2d7837d06f2193423e80c30046039c03ec04b003101ae122802b001a031c2f880d5004e027488c806b072500ae083802a80e7041c043406b80e6042c57c406180c201aa03cc34300e901de122848701361212038c003017a01a2035c78b167e0b2c5bd40618f161dbc3aa8b7c802b019400a804f876e01f200ac693003602dc1228b7b0eaa1db45be8b75002a160c23c805100a6007400880e906920d1c01d4033800a0de41be80b700261c3c019873b01221d1c37a86f3063e00640718345162901061d6807f00a500fe9ac80af00a500c60188b7d16f61d5c5ba403180622efc3b88ba880631d643b28ba6805703b401f80808043014400e8094802f00b41a3807b00820182006c24500422d6c0068b470ec61d643b2875f16aa2d645a78b57131e143423f8016801b00845ad800d048a01d404e83410686005c5ab875b0eba2d5423f8b4e804309140108025802a007a010c00d048a00845aa847b004a2d1c08080750682005a012c005048a00845aa847d169e110c3bb8771004900860028245088600845a387750ede00965ab8d6516b10086006824501a2040403a834116ae005c3b98479169d005e5758b29169201cc0434015805602843a3848701ae1a042c280528027110c01580a107390036002824500060124031801316b60c840348097017a47e45ac83c307022d1c19c833d0ed60032009c73d021a16ec122400f96ee00843b88ba2800b01940028013088e003a009c07701ed003e0448005092a01dc03c8105002a003c125804f096e0fb42e9806a800b0014012801700ee0214022927d0f4224b4434803100ee496c746801300ee0e5c7a4401780ee00547f4801700631c8c0184017800a01dc022802524fa1e844968085002e110400980150c76185c1f980fe806316d41174025952a00547958a9500ee3e940128a9500ee01c474040258112005c0028077008a186440a8723006216d42208a9500263c94012919d1c55001654a81051ada001400bc01500ee005a002c077010a04146ab85b5002600540478da9000a36c2009c013002a01dc03280178d461a747f4401380ee005404780131dde03da009c077002a023c2d5852f01120f5c2238063002e004c01584f704b500561228105190201dc02285b508820054086822f003216d403b80450882005408693bd06e60e8c281850f28e504365a78b5b0eba1d943ab8b57168e0ccc5ac400f80ee0114044947900aa0064007406d80da0e1a085c07506860dcc57a875315ed021604280788113022412240ff9e963a3c0a28e38814751e41c9405d80ce016490a8a230672017200ac01f0cf6005203ac0d500e9027606a80fe810b37e4024cf41037616ec0429353009202740474085810a16ec1ce80a31e9902162dd8085024603f2042c0a3037602140248fe8810b021403280a30006042c7368fe51f82123c23181051aee054480f94e321fa23d49e2410b83760122051c1051aee3d0400185bb010a0194552879f205e048c07e8f47014638d2024c07d009216ec1ce8f4e809304340858048821b110ca10410b88861a4c9b340498886007c7a3873f0092165c6fc8f408197032c064407b805a0172038d20f00f6023a022c24500e209bc02287d880e335dc7a6827500c9010602c8109020e0104038805081e3041c241407b812e024403d406d80da03c2079c339041e4da204ec09d0cfe03ca060c0c122d607bc88c408b862a0c4c045410980b20132041c0dd006d01c6041893b01010176038805c80ab01c402a40818102339a041c08319cd021e0438ce6820f107c67340ed824e339a042c08519cd00fe01f8ce680830104673405980b2339a02dc05b090d031632883da81870314061402b805603b2017c643005d01de03b824481030164040408380b2020a082c14f0489040e432824482030e8407fc33f00e9005e55080168153105405440c3803a030c075402b805600ca050c57f0b06028402940fd807a)))) (q (q (ReplayFast.packedGroup 4 0x1694006805528f216bc59a400d848a001c0228443004a09bc00683990c4211241d994db03f900360028007020a033c2d28065076e09140008a950006003406a802700ea0d04005809f01e900361228007008a110c0128b7500ee02a434986b1142d000e00780628003001c1378245000205c40534001800a09140038049152a003409780e1000a16ec000804900c6000c1378a9508864d9c3228641011a03bc3898215001f427c768400d848a001c00685bb000600fc84883a2801b16ec00080d506ea0dbc1e1800d03ae08ac07184b3000a000c022844321c203ba006c0bf0149000601e80210001001e0068007001e00541b98012802b0f0c0384013801e091400385bb024603f4081816d04564b5c00285bb00922a544828b9e801f001c12285bb03d9001e0068245000e110c012800f0026193403b4013801e09140038443004a004c02d847f0061003e1228007088600940158065001a027403c83730512028a003c019048a004c0158065001a003c1b880d5004e02741ae837300f2041488c80e3000e13f400a80b3018245d4a3c8b25072500560028245002a009423d856f09490056002856f1621003e00c824500260034082800f00660df403e8325018616bc1d185030a1e038a007c013020a006400680170a06143c00780c30051) (ReplayFast.packedGroup 3 0x85c026805101ea022c005802703a60334036400b8e0a002a006c245000e01142218025000209bc07d802d056a03d402c807b067e17c2004c2450002001c137804501f600d4221800901ea007450f86f1001a0cdc037814900e900361228025001700042f84009800e09bc0f7930c8003001c1378245001a01140008067012200b400581ef001200da005c04b00190026221809900964c1c02380da800300141228007008a110c04c826f001a003c4d38a95005e1bcc0128001260e031400480d30016035403b400f8766017407a400988860ecc1cc80c901961884004400d815600047458005020a09140328007019e)) (q (ReplayFast.packedGroup 2 0x28a002c065048a001c0228443004a000400485f100621424286805528f200ec59f87591681000e0028a9500920114a30800280130004003826f0012011407d805d009a02e4025808280170004003826f048a011422180fb004a022c03a85f08013001c13782450002011422180fb0bd6009400680090022) (q (ReplayFast.packedGroup 1 0x110c07d800500b2042405c80dd000601cc28680f0800709140038009000600140058108800b01941228007008a110c01280010012000c002809d00f2) (ReplayFast.packedGroup 0 0x48a001c1378001008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33188 : (runProg 6 (evenMask 217) (s33188,get4 s33188 0) p33188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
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
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h52 h72 h74 h85 h94 h103 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6433 u21 21) u52 52) u85 85) u116 116)
  have u89 := (R (R (R (R Z6434 u21 21) u52 52) u85 85) u116 116)
  have u59 := (R (R (R (R Z6435 u21 21) u52 52) u85 85) u116 116)
  have u123 := (R (R (R (R Z6436 u21 21) u52 52) u85 85) u116 116)
  have u64 := (R (R (R (R (R Z7629 u21 21) u52 52) u85 85) u116 116) u128 128)
  have good : Claims4 f s33188 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3570,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z898,Z4464,Z898,Z898⟩,⟨(R Z1813 u103 103),Z5175,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2613,Z7158,Z2613,Z2613⟩⟩,⟨⟨(R Z189 u72 72),Z3784,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u94 Z1135 94),Z4620,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R Z2058 u103 103),Z5859,(R Z2058 u103 103),(R Z2058 u103 103)⟩,⟨Z2841,(R (R Z7413 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4026 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 (R u74 Z1345 74) 94),(R (R Z4756 u8 8) u72 72),(R u94 (R u74 Z1345 74) 94),(R u94 (R u74 Z1345 74) 94)⟩,⟨(R u108 Z2262 108),Z6843,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),Z7554,(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩,⟨⟨Z726,Z4238,Z726,Z726⟩,⟨(R u94 Z1548 94),(R (R Z4860 u8 8) u72 72),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2414,(R (R Z6978 u52 52) u116 116),Z2414,Z2414⟩,⟨Z3317,Z7685,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z934,Z4516,Z934,Z934⟩,⟨(R Z1867 u116 116),Z5294,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u101 Z2729 101),Z7308,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z294 u72 72),Z3830,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1180,Z4658,Z1180,Z1180⟩,⟨Z2122,Z6729,Z2122,Z2122⟩,⟨(R u64 Z2873 64),Z7448,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨(R u74 Z603 74),Z4068,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1394,(R (R Z4780 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u37 Z2281 37),(R (R Z6879 u52 52) u116 116),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3155,(R (R Z7589 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨Z760,Z4290,Z760,Z760⟩,⟨(R u91 Z1586 91),(R (R Z4883 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u64 Z2449 64),Z7022,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3378,Z7760,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z990,Z4554,Z990,Z990⟩,⟨(R u101 Z1933 101),Z5582,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2781,Z7338,Z2781,Z2781⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z3879,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨Z1208,Z4692,Z1208,Z1208⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6783,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u57 Z2924 57),(R (R Z7483 u52 52) u116 116),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z665,Z4112,Z665,Z665⟩,⟨(R u91 Z1426 91),(R (R Z4798 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2325,(R (R Z6928 u52 52) u116 116),Z2325,Z2325⟩,⟨(R Z3237 u59 59),(R (R (R (R Z7619 u21 21) u52 52) u85 85) u116 116),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z781,Z4354,Z781,Z781⟩,⟨(R u94 Z1643 94),Z5038,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u57 Z2490 57),Z7073,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3443,(R (R Z7791 u52 52) u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3742,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1032,Z4586,Z1032,Z1032⟩,⟨(R u37 Z1971 37),Z5772,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2807,Z7374,Z2807,Z2807⟩⟩,⟨⟨(R u74 Z507 74),(R (R Z3994 u8 8) u72 72),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1240,Z4726,Z1240,Z1240⟩,⟨Z2207,(R (R Z6810 u21 21) u85 85),Z2207,Z2207⟩,⟨(R u57 Z2952 57),Z7510,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4182,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u94 Z1530 94),(R (R Z4822 u8 8) u72 72),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2378,Z6949,Z2378,Z2378⟩,⟨(R u64 Z3272 64),(R (R Z7656 u52 52) u116 116),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z822,Z4408,Z822,Z822⟩,⟨(R Z1737 u38 38),Z5105,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2565 u52 52),Z7112,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3510,(R (R Z7837 u52 52) u116 116),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3577,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z911,Z4474,Z911,Z911⟩,⟨Z1818,Z5187,Z1818,Z1818⟩,⟨Z2632,(R (R Z7163 u52 52) u116 116),Z2632,Z2632⟩⟩,⟨⟨(R Z193 u72 72),Z3791,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u94 Z1139 94),Z4628,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R (R Z2062 u72 72) u103 103),Z5870,(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,⟨(R Z2853 u103 103),(R (R Z7418 u21 21) u85 85),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z560,(R (R Z4033 u8 8) u72 72),Z560,Z560⟩,⟨(R u94 (R u74 Z1352 74) 94),(R (R Z4762 u8 8) u72 72),(R u94 (R u74 Z1352 74) 94),(R u94 (R u74 Z1352 74) 94)⟩,⟨(R u108 Z2266 108),(R (R Z6852 u52 52) u116 116),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z3111 57),(R (R Z7561 u52 52) u116 116),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z742,Z4250,Z742,Z742⟩,⟨(R u94 Z1552 94),(R (R Z4865 u8 8) u72 72),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R Z2429 u103 103),Z6993,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3333,(R (R Z7737 u52 52) u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z945 27),Z4526,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5414,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 Z2740 101),(R (R Z7320 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z298,Z3840,Z298,Z298⟩,⟨Z1184,Z4666,Z1184,Z1184⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z6744 u52 52) u116 116),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨Z2888,Z7456,Z2888,Z2888⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4082,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1398 27),(R (R Z4784 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2291 37),Z6891,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3175,(R (R Z7594 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨Z766,Z4300,Z766,Z766⟩,⟨(R u91 Z1596 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2457 u44 44),(R (R Z7027 u52 52) u116 116),(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3385,Z7766,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3694,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1001,Z4562,Z1001,Z1001⟩,⟨(R u101 Z1937 101),Z5734,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2792,Z7354,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z443 65),Z3891,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1216,Z4702,Z1216,Z1216⟩,⟨Z2170,(R (R Z6789 u52 52) u116 116),Z2170,Z2170⟩,⟨(R u121 Z2932 121),(R (R Z7492 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z670,Z4120,Z670,Z670⟩,⟨(R u91 Z1430 91),(R (R Z4803 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2342,(R (R Z6933 u21 21) u85 85),Z2342,Z2342⟩,⟨(R (R Z3258 u123 123) u128 128),(R (R Z7624 u21 21) u85 85),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨Z790,Z4370,Z790,Z790⟩,⟨(R Z1657 u128 128),Z5067,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2519 121),(R (R Z7082 u21 21) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3452,(R (R Z7804 u52 52) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3750,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1039 u116 116),Z4594,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z2011,Z5798,Z2011,Z2011⟩,⟨Z2815,(R (R Z7388 u52 52) u116 116),Z2815,Z2815⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z4002 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1249,(R (R Z4733 u8 8) u72 72),Z1249,Z1249⟩,⟨(R u108 Z2250 108),(R (R Z6815 u21 21) u85 85),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2956 57),(R (R Z7527 u52 52) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u94 Z707 94),Z4202,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1536 94),(R (R Z4834 u8 8) u72 72),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2382,Z6957,Z2382,Z2382⟩,⟨(R u64 Z3276 64),Z7662,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R Z827 u72 72),Z4430,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1761,Z5112,Z1761,Z1761⟩,⟨Z2584,Z7116,Z2584,Z2584⟩,⟨Z3536,(R (R Z7849 u52 52) u116 116),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,Z4486,Z922,Z922⟩,⟨Z1831,Z5191,Z1831,Z1831⟩,⟨(R (R Z2644 u116 116) u123 123),Z7293,(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3813,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1148,Z4642,Z1148,Z1148⟩,⟨(R u121 Z2093 121),Z6716,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2858 u103 103),Z7424,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R (R Z4040 u8 8) u72 72),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z4767 u8 8) u72 72),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u108 Z2270 108),Z6860,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3136 121),(R (R Z7569 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z751,Z4262,Z751,Z751⟩,⟨(R u27 Z1559 27),(R (R Z4870 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2434 u103 103),Z6998,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3351,Z7743,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z970 91),Z4534,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1893 101),Z5473,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2760,(R (R Z7326 u21 21) u85 85),Z2760,Z2760⟩⟩,⟨⟨(R Z323 u8 8),Z3860,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1196 u85 85),Z4676,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2145 108),Z6767,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R (R Z2906 u116 116) u128 128),Z7463,(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u108 Z611 108),Z4090,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1402 27),(R (R Z4789 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2307 101),Z6917,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u94 Z3194 94),(R (R Z7602 u21 21) u85 85),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z772,Z4312,Z772,Z772⟩,⟨(R u64 Z1615 64),(R (R Z4895 u8 8) u72 72),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u108 Z2468 108),(R (R Z7032 u52 52) u116 116),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3401,Z7773,Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z88,Z3710,Z88,Z88⟩,⟨(R Z1013 u52 52),Z4570,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1941 101),Z5741,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2797,Z7359,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z3980 u8 8) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1226 u8 8),Z4710,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R (R Z2193 u44 44) u59 59),Z6798,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u121 Z2942 121),(R (R (R (R Z7497 u21 21) u52 52) u85 85) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z680,Z4150,Z680,Z680⟩,⟨(R u94 Z1476 94),(R (R Z4807 u8 8) u72 72),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2351 u38 38),Z6938,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3263 u123 123),Z7643,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R Z803 u8 8),Z4384,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5081,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2537,(R (R Z7095 u21 21) u85 85),Z2537,Z2537⟩,⟨Z3469,Z7809,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z141,Z3757,Z141,Z141⟩,⟨Z1107,Z4602,Z1107,Z1107⟩,⟨(R (R Z2033 u8 8) u38 38),Z5834,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2824,(R (R Z7398 u21 21) u85 85),Z2824,Z2824⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z4010 u8 8) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1253 u72 72),(R (R Z4744 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2254 108),Z6821,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2976 121),Z7536,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u94 Z711 94),Z4218,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1540 94),(R (R Z4848 u8 8) u72 72),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2395,(R (R Z6963 u21 21) u85 85),Z2395,Z2395⟩,⟨(R u64 Z3280 64),(R (R Z7674 u52 52) u116 116),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u65 Z866 65),Z4442,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1773,Z5153,Z1773,Z1773⟩,⟨(R Z2588 u116 116),(R (R Z7133 u52 52) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z930,Z4500,Z930,Z930⟩,⟨(R u108 Z1853 108),Z5226,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u37 Z2703 37),Z7299,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3818,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1167,Z4650,Z1167,Z1167⟩,⟨(R u121 Z2106 121),Z6723,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2863,Z7432,Z2863,Z2863⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R (R Z4048 u8 8) u72 72),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1387 91),(R (R Z4775 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2274 108),(R (R Z6874 u52 52) u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3143 121),(R (R (R (R Z7574 u21 21) u52 52) u85 85) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z755,Z4276,Z755,Z755⟩,⟨(R u27 Z1572 27),(R (R Z4876 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2439,Z7010,Z2439,Z2439⟩,⟨Z3372,(R (R Z7755 u52 52) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z979 91),Z4546,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1902 101),Z5493,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2776 u38 38),(R (R Z7330 u21 21) u85 85),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3864,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1201,Z4684,Z1201,Z1201⟩,⟨(R u108 Z2155 108),(R (R Z6775 u52 52) u116 116),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R (R Z2910 u116 116) u128 128),Z7476,(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨Z640,Z4100,Z640,Z640⟩,⟨(R u91 Z1422 91),(R (R Z4794 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2316 101),Z6922,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u94 Z3204 94),(R (R (R (R Z7608 u21 21) u52 52) u85 85) u116 116),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z776,Z4342,Z776,Z776⟩,⟨(R Z1627 u30 30),(R (R Z4900 u8 8) u72 72),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2476,Z7058,Z2476,Z2476⟩,⟨Z3434,Z7785,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3718,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1021,Z4578,Z1021,Z1021⟩,⟨(R u37 Z1961 37),Z5750,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2803,(R (R Z7366 u52 52) u116 116),Z2803,Z2803⟩⟩,⟨⟨(R u74 Z498 74),(R (R Z3988 u8 8) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1231,Z4718,Z1231,Z1231⟩,⟨(R u108 Z2198 108),Z6804,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2948 57),Z7503,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z698 74),Z4166,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z4811 u8 8) u72 72),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2367,Z6943,Z2367,Z2367⟩,⟨(R u64 Z3268 64),Z7649,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z810,Z4400,Z810,Z810⟩,⟨Z1726,Z5093,Z1726,Z1726⟩,⟨Z2558,(R (R Z7102 u21 21) u85 85),Z2558,Z2558⟩,⟨Z3491,Z7815,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3776,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1117 u21 21) u30 30),Z4610,(R (R Z1117 u21 21) u30 30),(R (R Z1117 u21 21) u30 30)⟩,⟨Z2048,Z5849,Z2048,Z2048⟩,⟨Z2831,Z7405,Z2831,Z2831⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4018 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R (R Z1330 u10 10) u25 25) u30 30),(R (R Z4750 u8 8) u72 72),(R (R (R Z1330 u10 10) u25 25) u30 30),(R (R (R Z1330 u10 10) u25 25) u30 30)⟩,⟨(R u108 Z2258 108),Z6827,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2980 121),(R (R Z7542 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4228,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u94 Z1544 94),(R (R Z4856 u8 8) u72 72),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2404,(R (R Z6968 u21 21) u85 85),Z2404,Z2404⟩,⟨(R u64 Z3284 64),Z7679,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z887,Z4450,Z887,Z887⟩,⟨Z1799,Z5168,Z1799,Z1799⟩,⟨Z2592,Z7139,Z2592,Z2592⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z901,Z4466,Z901,Z901⟩,⟨(R Z1814 u103 103),Z5176,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2616 u52 52) u59 59),(R (R Z7159 u52 52) u116 116),(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨(R Z190 u72 72),Z3786,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u94 Z1136 94),Z4622,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R (R Z2059 u72 72) u103 103),Z5860,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨Z2843,(R (R Z7414 u21 21) u85 85),Z2843,Z2843⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4028 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u74 Z1347 74),(R (R Z4758 u8 8) u72 72),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u108 Z2263 108),(R (R Z6844 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u108 Z3094 108),Z7555,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z728,Z4240,Z728,Z728⟩,⟨(R u94 Z1549 94),(R (R Z4861 u8 8) u72 72),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2418,Z6979,Z2418,Z2418⟩,⟨Z3319,Z7733,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,Z4518,Z935,Z935⟩,⟨(R u37 Z1879 37),Z5301,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2732 101),Z7312,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z295 u72 72),Z3833,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1181,Z4660,Z1181,Z1181⟩,⟨Z2134,Z6733,Z2134,Z2134⟩,⟨(R u64 Z2874 64),(R (R Z7449 u52 52) u116 116),(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4070,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u27 Z1395 27),(R (R Z4781 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2284 37),Z6887,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3158,(R (R Z7591 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z761,Z4292,Z761,Z761⟩,⟨(R u91 Z1590 91),(R (R Z4885 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2450,(R (R Z7023 u52 52) u116 116),Z2450,Z2450⟩,⟨Z3380,Z7761,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z992,Z4556,Z992,Z992⟩,⟨(R u101 Z1934 101),Z5649,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2784,(R (R Z7339 u52 52) u116 116),Z2784,Z2784⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3881,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1210,Z4694,Z1210,Z1210⟩,⟨Z2160,Z6785,Z2160,Z2160⟩,⟨(R u57 Z2926 57),(R (R Z7484 u52 52) u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z666,Z4114,Z666,Z666⟩,⟨(R u91 Z1427 91),(R (R Z4799 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2329,Z6929,Z2329,Z2329⟩,⟨Z3251,(R (R Z7620 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨Z783,Z4356,Z783,Z783⟩,⟨(R u94 Z1644 94),Z5053,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u57 Z2493 57),Z7074,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3446,(R (R Z7792 u52 52) u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3743,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1036,Z4588,Z1036,Z1036⟩,⟨(R u37 Z1972 37),Z5777,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2808,Z7375,Z2808,Z2808⟩⟩,⟨⟨(R u74 Z508 74),(R (R Z3996 u8 8) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1242,Z4728,Z1242,Z1242⟩,⟨Z2211,(R (R Z6812 u21 21) u85 85),Z2211,Z2211⟩,⟨(R u57 Z2953 57),Z7522,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u94 (R u74 Z703 74) 94),Z4186,(R u94 (R u74 Z703 74) 94),(R u94 (R u74 Z703 74) 94)⟩,⟨(R u94 Z1531 94),(R (R Z4823 u8 8) u72 72),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2379,Z6950,Z2379,Z2379⟩,⟨(R u64 Z3273 64),Z7657,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R Z824 u72 72),Z4414,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1752,Z5106,Z1752,Z1752⟩,⟨Z2573,Z7113,Z2573,Z2573⟩,⟨Z3512,(R (R Z7838 u52 52) u116 116),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3578,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z913,Z4476,Z913,Z913⟩,⟨Z1819,Z5188,Z1819,Z1819⟩,⟨Z2639,Z7165,Z2639,Z2639⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3792,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1140,Z4634,Z1140,Z1140⟩,⟨(R u57 Z2067 57),Z5871,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2855 u103 103),(R (R (R (R Z7419 u21 21) u52 52) u85 85) u116 116),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z565,(R (R Z4034 u8 8) u72 72),Z565,Z565⟩,⟨(R u74 Z1353 74),(R (R Z4764 u8 8) u72 72),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u108 Z2267 108),Z6857,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z3112 57),(R (R Z7562 u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z744,Z4251,Z744,Z744⟩,⟨Z1553,(R (R Z4866 u8 8) u72 72),Z1553,Z1553⟩,⟨(R Z2430 u103 103),Z6995,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3337,Z7738,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z954 27),Z4528,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1890 101),Z5445,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2753,(R (R Z7322 u21 21) u85 85),Z2753,Z2753⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨Z1193,Z4668,Z1193,Z1193⟩,⟨(R (R Z2141 u10 10) u44 44),Z6745,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨Z2889,(R (R Z7457 u52 52) u116 116),Z2889,Z2889⟩⟩,⟨⟨Z608,Z4084,Z608,Z608⟩,⟨(R u27 Z1399 27),(R (R Z4785 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2294 37),Z6896,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3183 u30 30),(R (R Z7595 u21 21) u85 85),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z768,Z4306,Z768,Z768⟩,⟨(R u91 Z1597 91),(R (R Z4890 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2462 108),Z7028,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3386,Z7770,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3696,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1003,Z4564,Z1003,Z1003⟩,⟨(R u101 Z1938 101),Z5735,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2793,Z7356,Z2793,Z2793⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3974 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1219,Z4704,Z1219,Z1219⟩,⟨Z2181,Z6790,Z2181,Z2181⟩,⟨(R u121 Z2933 121),(R (R Z7493 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z671,Z4122,Z671,Z671⟩,⟨Z1446,(R (R Z4804 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2345,Z6934,Z2345,Z2345⟩,⟨(R (R Z3259 u123 123) u128 128),(R (R Z7625 u21 21) u85 85),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z796,Z4372,Z796,Z796⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5069,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2523 121),Z7083,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3460,Z7805,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3752,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1040 u116 116),Z4596,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2016,Z5805,Z2016,Z2016⟩,⟨Z2817,Z7389,Z2817,Z2817⟩⟩,⟨⟨Z512,(R (R Z4004 u8 8) u72 72),Z512,Z512⟩,⟨(R Z1250 u72 72),(R (R Z4736 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2251 108),(R (R Z6816 u21 21) u85 85),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2973 121),Z7528,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z708 74),Z4210,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u94 Z1537 94),(R (R Z4842 u8 8) u72 72),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2388,(R (R Z6959 u21 21) u85 85),Z2388,Z2388⟩,⟨(R u64 Z3277 64),(R (R Z7663 u52 52) u116 116),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R Z828 u72 72),Z4432,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1762,Z5113,Z1762,Z1762⟩,⟨Z2585,Z7128,Z2585,Z2585⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z924,Z4490,Z924,Z924⟩,⟨(R u108 Z1846 108),Z5192,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2645 u116 116) u123 123),(R (R Z7294 u21 21) u85 85),(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3814,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1154,Z4644,Z1154,Z1154⟩,⟨(R u121 Z2096 121),(R (R Z6718 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2859,Z7428,Z2859,Z2859⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R (R Z4042 u8 8) u72 72),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1379 91),(R (R Z4768 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2271 108),Z6869,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3137 121),(R (R Z7570 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z752,Z4264,Z752,Z752⟩,⟨(R u27 Z1564 27),(R (R Z4872 u8 8) u72 72),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2435,Z6999,Z2435,Z2435⟩,⟨Z3352,(R (R Z7744 u52 52) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z971 91),Z4538,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1898 101),Z5478,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2766,(R (R Z7327 u21 21) u85 85),Z2766,Z2766⟩⟩,⟨⟨(R Z324 u8 8),Z3861,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1197 u85 85),Z4678,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6769,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R (R Z2907 u116 116) u128 128),(R (R Z7464 u52 52) u116 116),(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨Z618,Z4094,Z618,Z618⟩,⟨(R u27 Z1403 27),(R (R Z4791 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2310 101),Z6918,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3201,(R (R Z7603 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨Z773,Z4316,Z773,Z773⟩,⟨(R u64 Z1616 64),(R (R Z4896 u8 8) u72 72),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2470,Z7034,Z2470,Z2470⟩,⟨Z3403,Z7774,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3712,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1014 u52 52),Z4572,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1957,Z5747,Z1957,Z1957⟩,⟨Z2800,Z7360,Z2800,Z2800⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z3982 u8 8) u72 72),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1227 u8 8),Z4712,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2194 u44 44) u59 59),Z6800,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7498 u21 21) u85 85),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z686,Z4154,Z686,Z686⟩,⟨(R u94 Z1477 94),(R (R Z4808 u8 8) u72 72),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨(R Z2353 u38 38),Z6940,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u64 Z3265 64),Z7646,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z806,Z4388,Z806,Z806⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5084,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2541,(R (R Z7097 u21 21) u85 85),Z2541,Z2541⟩,⟨Z3470,Z7810,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z161,Z3759,Z161,Z161⟩,⟨Z1108,Z4604,Z1108,Z1108⟩,⟨(R (R Z2034 u8 8) u38 38),Z5841,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2827,Z7399,Z2827,Z2827⟩⟩,⟨⟨(R u27 Z528 27),(R (R Z4012 u8 8) u72 72),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1307,(R (R Z4747 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u108 Z2255 108),Z6823,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2977 121),Z7537,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z712,Z4220,Z712,Z712⟩,⟨(R u94 Z1541 94),(R (R Z4849 u8 8) u72 72),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2398,(R (R Z6965 u21 21) u85 85),Z2398,Z2398⟩,⟨(R u64 Z3281 64),Z7675,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4444,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1787,Z5159,Z1787,Z1787⟩,⟨(R Z2589 u116 116),Z7134,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z931,Z4502,Z931,Z931⟩,⟨(R u108 Z1855 108),Z5231,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u37 Z2708 37),(R (R Z7303 u52 52) u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3822,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1168,Z4652,Z1168,Z1168⟩,⟨(R u121 Z2109 121),Z6725,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u64 Z2867 64),Z7444,(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨Z596,Z4054,Z596,Z596⟩,⟨(R u91 Z1388 91),(R (R Z4776 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2275 108),Z6875,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3144 121),(R (R Z7575 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z757,Z4280,Z757,Z757⟩,⟨(R u91 Z1580 91),(R (R Z4879 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u64 Z2443 64),Z7011,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3373,Z7756,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z980 91),Z4548,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1903 101),Z5507,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2777 u38 38),Z7333,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3866,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1202,Z4686,Z1202,Z1202⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6776,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R (R Z2911 u116 116) u128 128),Z7477,(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨Z647,Z4102,Z647,Z647⟩,⟨(R u91 Z1423 91),(R (R Z4795 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2317 101),Z6924,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3205 u128 128),(R (R Z7609 u21 21) u85 85),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z777,Z4344,Z777,Z777⟩,⟨(R u94 Z1634 94),(R (R Z4901 u8 8) u72 72),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u108 Z2479 108),Z7062,(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3437,(R (R Z7787 u52 52) u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3719,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1026,Z4580,Z1026,Z1026⟩,⟨(R u37 Z1962 37),Z5751,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2804,Z7371,Z2804,Z2804⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z3990 u8 8) u72 72),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1232,Z4720,Z1232,Z1232⟩,⟨(R u108 Z2201 108),(R (R Z6806 u21 21) u85 85),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2949 57),Z7504,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z699,Z4170,Z699,Z699⟩,⟨(R u94 Z1527 94),(R (R Z4812 u8 8) u72 72),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2371,Z6944,Z2371,Z2371⟩,⟨(R u64 Z3269 64),Z7650,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z813,Z4402,Z813,Z813⟩,⟨(R Z1733 u38 38),Z5095,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2560,(R (R (R (R Z7103 u21 21) u52 52) u85 85) u116 116),Z2560,Z2560⟩,⟨Z3495,(R (R Z7833 u52 52) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3778,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u94 Z1132 94),Z4614,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2049,Z5850,Z2049,Z2049⟩,⟨Z2834,(R (R Z7407 u52 52) u116 116),Z2834,Z2834⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4020 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1331 u10 10) u25 25),(R (R Z4751 u8 8) u72 72),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R u108 Z2259 108),Z6839,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2981 121),Z7543,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u94 (R u74 Z716 74) 94),Z4230,(R u94 (R u74 Z716 74) 94),(R u94 (R u74 Z716 74) 94)⟩,⟨(R u94 Z1545 94),(R (R Z4857 u8 8) u72 72),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2406,(R (R Z6969 u21 21) u85 85),Z2406,Z2406⟩,⟨(R u64 Z3288 64),Z7680,(R u64 Z3288 64),(R u64 Z3288 64)⟩⟩,⟨⟨Z890,Z4454,Z890,Z890⟩,⟨Z1801,Z5170,Z1801,Z1801⟩,⟨(R Z2593 u116 116),Z7140,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z904,Z4468,Z904,Z904⟩,⟨Z1815,Z5177,Z1815,Z1815⟩,⟨(R (R Z2618 u52 52) u59 59),Z7160,(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨Z191,Z3787,Z191,Z191⟩,⟨Z1137,Z4624,Z1137,Z1137⟩,⟨(R (R Z2060 u72 72) u103 103),Z5862,(R (R Z2060 u72 72) u103 103),(R (R Z2060 u72 72) u103 103)⟩,⟨Z2847,(R (R Z7415 u21 21) u85 85),Z2847,Z2847⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4030 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u74 Z1349 74),(R (R Z4759 u8 8) u72 72),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u108 Z2264 108),Z6845,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R (R (R Z3100 u116 116) u123 123) u128 128),(R (R Z7557 u52 52) u116 116),(R (R (R Z3100 u116 116) u123 123) u128 128),(R (R (R Z3100 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z733,Z4242,Z733,Z733⟩,⟨(R u94 Z1550 94),(R (R Z4862 u8 8) u72 72),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2424,Z6980,Z2424,Z2424⟩,⟨Z3322,Z7735,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z936,Z4520,Z936,Z936⟩,⟨(R u37 Z1880 37),Z5318,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2734 101),Z7314,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z296 u72 72),Z3835,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1182,Z4662,Z1182,Z1182⟩,⟨(R Z2138 u44 44),Z6736,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2875,Z7450,Z2875,Z2875⟩⟩,⟨⟨(R u74 Z605 74),Z4074,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1396 27),(R (R Z4782 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2285 37),(R (R Z6888 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u64 Z3161 64),(R (R Z7592 u21 21) u85 85),(R u64 Z3161 64),(R u64 Z3161 64)⟩⟩,⟨⟨Z764,Z4294,Z764,Z764⟩,⟨(R u91 Z1591 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u64 Z2451 64),Z7024,(R u64 Z2451 64),(R u64 Z2451 64)⟩,⟨Z3382,(R (R Z7763 u52 52) u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3691,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z995,Z4558,Z995,Z995⟩,⟨(R u101 Z1935 101),Z5689,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2790,Z7340,Z2790,Z2790⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3882,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1212,Z4696,Z1212,Z1212⟩,⟨(R u74 Z2161 74),Z6787,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7489 u21 21) u85 85),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z668,Z4116,Z668,Z668⟩,⟨(R u91 Z1428 91),(R (R Z4801 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2336,Z6930,Z2336,Z2336⟩,⟨Z3252,(R (R Z7621 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨Z784,Z4366,Z784,Z784⟩,⟨(R u94 Z1646 94),Z5057,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u57 Z2499 57),(R (R Z7078 u52 52) u116 116),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3449,Z7794,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3746,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1037 u116 116),Z4590,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1973 37),Z5785,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2810,(R (R Z7384 u52 52) u116 116),Z2810,Z2810⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z3998 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1245,Z4730,Z1245,Z1245⟩,⟨Z2214,(R (R Z6813 u21 21) u85 85),Z2214,Z2214⟩,⟨(R u57 Z2954 57),Z7523,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4190,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u94 Z1533 94),(R (R Z4825 u8 8) u72 72),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2380,Z6953,Z2380,Z2380⟩,⟨(R u64 Z3274 64),Z7658,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z825 u72 72),Z4420,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1759,Z5107,Z1759,Z1759⟩,⟨Z2574,(R (R Z7114 u52 52) u116 116),Z2574,Z2574⟩,⟨Z3514,(R (R Z7843 u52 52) u116 116),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3579,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z918,Z4478,Z918,Z918⟩,⟨Z1822,Z5189,Z1822,Z1822⟩,⟨(R (R Z2641 u116 116) u123 123),(R (R Z7167 u52 52) u116 116),(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3810,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u94 Z1141 94),Z4636,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u57 Z2070 57),Z5872,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2856 u103 103),(R (R Z7420 u21 21) u85 85),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z570,(R (R Z4036 u8 8) u72 72),Z570,Z570⟩,⟨(R u27 Z1372 27),(R (R Z4765 u8 8) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2268 108),Z6858,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3118 57),Z7564,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z747,Z4252,Z747,Z747⟩,⟨(R u27 Z1554 27),(R (R Z4867 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2432 u103 103),Z6996,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3339,Z7739,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3639,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z964 91),Z4530,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1891 101),Z5457,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2755,(R (R Z7323 u21 21) u85 85),Z2755,Z2755⟩⟩,⟨⟨(R Z321 u8 8),Z3858,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1194,Z4670,Z1194,Z1194⟩,⟨(R (R Z2143 u10 10) u44 44),Z6764,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨Z2895,Z7459,Z2895,Z2895⟩⟩,⟨⟨(R u108 Z609 108),Z4086,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1400 27),(R (R Z4787 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2296 37),(R (R Z6897 u52 52) u116 116),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3192,(R (R Z7599 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z770,Z4308,Z770,Z770⟩,⟨(R u91 Z1598 91),(R (R Z4891 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2463,Z7029,Z2463,Z2463⟩,⟨Z3388,Z7771,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3707,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1006,Z4566,Z1006,Z1006⟩,⟨(R u101 Z1939 101),Z5736,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2794,Z7357,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z3976 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1224 u8 8),Z4706,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2188,Z6791,Z2188,Z2188⟩,⟨(R u121 Z2939 121),(R (R Z7495 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z673,Z4126,Z673,Z673⟩,⟨(R (R (R Z1469 u21 21) u25 25) u30 30),(R (R Z4805 u8 8) u72 72),(R (R (R Z1469 u21 21) u25 25) u30 30),(R (R (R Z1469 u21 21) u25 25) u30 30)⟩,⟨Z2348,Z6936,Z2348,Z2348⟩,⟨(R (R Z3260 u123 123) u128 128),(R (R (R (R Z7627 u21 21) u52 52) u85 85) u116 116),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨(R Z799 u8 8),Z4378,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5071,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2525 121),Z7085,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3463,Z7806,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3754,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1041 u116 116),Z4598,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z2019,Z5813,Z2019,Z2019⟩,⟨Z2819,(R (R Z7392 u52 52) u116 116),Z2819,Z2819⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4006 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1251 u72 72),(R (R Z4740 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2252 108),Z6819,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2974 121),Z7529,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u94 (R u74 Z709 74) 94),Z4214,(R u94 (R u74 Z709 74) 94),(R u94 (R u74 Z709 74) 94)⟩,⟨(R u94 Z1538 94),(R (R Z4846 u8 8) u72 72),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2389,(R (R Z6961 u21 21) u85 85),Z2389,Z2389⟩,⟨(R u64 Z3278 64),Z7664,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R Z829 u72 72),Z4434,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1763,Z5114,Z1763,Z1763⟩,⟨Z2586,Z7131,Z2586,Z2586⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,Z4494,Z925,Z925⟩,⟨(R u108 Z1849 108),Z5202,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2646 u123 123),Z7297,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3816,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1156,Z4646,Z1156,Z1156⟩,⟨(R u121 Z2100 121),Z6721,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u64 Z2861 64),(R (R Z7430 u52 52) u116 116),(R u64 Z2861 64),(R u64 Z2861 64)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4044 u8 8) u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1380 91),(R (R Z4769 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2272 108),(R (R Z6870 u52 52) u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3138 121),(R (R Z7572 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z753,Z4266,Z753,Z753⟩,⟨(R u27 Z1565 27),(R (R Z4873 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2437,(R (R Z7005 u52 52) u116 116),Z2437,Z2437⟩,⟨Z3353,Z7746,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z973 91),Z4540,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1899 101),Z5480,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2771,(R (R (R (R Z7328 u21 21) u52 52) u85 85) u116 116),Z2771,Z2771⟩⟩,⟨⟨(R Z347 u72 72),Z3862,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1198 u85 85),Z4680,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u74 Z2150 74),Z6771,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R Z2908 u116 116),Z7466,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z619,Z4096,Z619,Z619⟩,⟨(R u27 Z1404 27),(R (R Z4792 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2311 101),(R (R Z6919 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u94 Z3202 94),(R (R Z7606 u21 21) u85 85),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z774,Z4320,Z774,Z774⟩,⟨Z1623,(R (R Z4898 u8 8) u72 72),Z1623,Z1623⟩,⟨(R u108 Z2472 108),Z7054,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3432,Z7782,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3713,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1016,Z4574,Z1016,Z1016⟩,⟨(R u37 Z1959 37),Z5748,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2801,Z7362,Z2801,Z2801⟩⟩,⟨⟨(R u74 Z492 74),(R (R Z3984 u8 8) u72 72),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1228,Z4714,Z1228,Z1228⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z6802 u52 52) u116 116),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨Z2946,(R (R Z7499 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R (R Z694 u10 10) u30 30),Z4158,(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨(R u94 Z1483 94),(R (R Z4809 u8 8) u72 72),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2354 u38 38),Z6941,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u64 Z3266 64),Z7647,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z807,Z4390,Z807,Z807⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5086,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2547,(R (R Z7099 u21 21) u85 85),Z2547,Z2547⟩,⟨Z3472,(R (R Z7812 u52 52) u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3763,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1111,Z4606,Z1111,Z1111⟩,⟨(R (R Z2035 u8 8) u38 38),Z5847,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2829,Z7401,Z2829,Z2829⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4014 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R (R Z1328 u10 10) u25 25) u30 30),(R (R Z4748 u8 8) u72 72),(R (R (R Z1328 u10 10) u25 25) u30 30),(R (R (R Z1328 u10 10) u25 25) u30 30)⟩,⟨(R u108 Z2256 108),Z6824,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2978 121),Z7540,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u94 Z713 94),Z4222,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1542 94),(R (R Z4852 u8 8) u72 72),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2401,(R (R Z6966 u21 21) u85 85),Z2401,Z2401⟩,⟨(R u64 Z3282 64),Z7676,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨Z883,Z4446,Z883,Z883⟩,⟨Z1788,Z5161,Z1788,Z1788⟩,⟨(R Z2590 u116 116),Z7135,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z932,Z4512,Z932,Z932⟩,⟨(R u108 Z1859 108),Z5274,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u37 Z2712 37),Z7304,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3823,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1170 u21 21),Z4654,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2112,Z6726,Z2112,Z2112⟩,⟨(R u64 Z2868 64),Z7445,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u108 Z600 108),Z4058,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1390 91),(R (R Z4777 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2276,Z6876,Z2276,Z2276⟩,⟨(R u121 Z3149 121),(R (R Z7576 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z758,Z4286,Z758,Z758⟩,⟨(R u91 Z1584 91),(R (R Z4881 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2444,(R (R Z7012 u52 52) u116 116),Z2444,Z2444⟩,⟨Z3375,Z7757,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3666,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z985,Z4550,Z985,Z985⟩,⟨(R (R u101 Z1904 101) u103 103),Z5508,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R Z2779 u38 38),Z7335,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z352 u103 103),Z3868,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1205,Z4688,Z1205,Z1205⟩,⟨(R u108 Z2157 108),Z6779,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2916 57),(R (R Z7479 u52 52) u116 116),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z648,Z4106,Z648,Z648⟩,⟨(R u91 Z1424 91),(R (R Z4796 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2320 101),Z6926,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3211,(R (R Z7610 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z778,Z4348,Z778,Z778⟩,⟨(R u94 Z1635 94),(R (R Z4902 u8 8) u72 72),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R Z2485 u128 128),(R (R Z7064 u52 52) u116 116),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3439,Z7788,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3721,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1027,Z4582,Z1027,Z1027⟩,⟨(R u37 Z1969 37),Z5752,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2805,Z7372,Z2805,Z2805⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z3991 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1234,Z4722,Z1234,Z1234⟩,⟨(R u108 Z2203 108),(R (R Z6808 u21 21) u85 85),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2950 57),Z7506,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u94 Z700 94),Z4174,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1528 94),(R (R Z4815 u8 8) u72 72),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2376,(R (R Z6946 u21 21) u85 85),Z2376,Z2376⟩,⟨(R u64 Z3270 64),Z7652,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z816,Z4404,Z816,Z816⟩,⟨(R Z1734 u38 38),Z5100,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2561,(R (R Z7105 u21 21) u85 85),Z2561,Z2561⟩,⟨Z3508,Z7834,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z183,Z3780,Z183,Z183⟩,⟨Z1133,Z4616,Z1133,Z1133⟩,⟨Z2051,Z5851,Z2051,Z2051⟩,⟨Z2837,Z7409,Z2837,Z2837⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4022 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R (R Z1332 u10 10) u25 25) u30 30),(R (R Z4752 u8 8) u72 72),(R (R (R Z1332 u10 10) u25 25) u30 30),(R (R (R Z1332 u10 10) u25 25) u30 30)⟩,⟨(R u108 Z2260 108),Z6840,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2982 121),Z7552,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u94 Z717 94),Z4232,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1546 94),(R (R Z4858 u8 8) u72 72),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2407,Z6972,Z2407,Z2407⟩,⟨(R u64 Z3289 64),(R (R Z7682 u52 52) u116 116),(R u64 Z3289 64),(R u64 Z3289 64)⟩⟩,⟨⟨Z894,Z4456,Z894,Z894⟩,⟨Z1811,Z5172,Z1811,Z1811⟩,⟨Z2594,(R (R Z7141 u52 52) u116 116),Z2594,Z2594⟩,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z906,Z4470,Z906,Z906⟩,⟨(R Z1817 u103 103),Z5181,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2619 u52 52) u59 59),Z7161,(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨(R Z192 u72 72),Z3789,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u94 Z1138 94),Z4626,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R (R Z2061 u72 72) u103 103),Z5869,(R (R Z2061 u72 72) u103 103),(R (R Z2061 u72 72) u103 103)⟩,⟨Z2850,(R (R Z7417 u21 21) u85 85),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4032 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 (R u74 Z1350 74) 94),(R (R Z4761 u8 8) u72 72),(R u94 (R u74 Z1350 74) 94),(R u94 (R u74 Z1350 74) 94)⟩,⟨(R u108 Z2265 108),Z6846,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3105,Z7559,Z3105,Z3105⟩⟩,⟨⟨Z739,Z4246,Z739,Z739⟩,⟨(R u94 Z1551 94),(R (R Z4864 u8 8) u72 72),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2427,Z6992,Z2427,Z2427⟩,⟨Z3331,Z7736,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z941 27),Z4522,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1885 37),Z5323,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2738 101),Z7315,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z297 u72 72),Z3839,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1183,Z4664,Z1183,Z1183⟩,⟨(R (R Z2139 u10 10) u44 44),Z6738,(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R u64 Z2879 64),Z7451,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4078,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u27 Z1397 27),(R (R Z4783 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2290 37),Z6889,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u64 Z3172 64),(R (R (R (R Z7593 u21 21) u52 52) u85 85) u116 116),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z765,Z4298,Z765,Z765⟩,⟨(R u91 Z1592 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u64 Z2455 64),Z7025,(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨Z3384,(R (R Z7764 u52 52) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3692,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1000,Z4560,Z1000,Z1000⟩,⟨(R u101 Z1936 101),Z5696,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2791,Z7341,Z2791,Z2791⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3890,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1214,Z4698,Z1214,Z1214⟩,⟨(R u74 Z2162 74),Z6788,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2931 121),(R (R Z7491 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z669,Z4118,Z669,Z669⟩,⟨(R u91 Z1429 91),(R (R Z4802 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2341,Z6932,Z2341,Z2341⟩,⟨Z3257,(R (R (R (R Z7623 u21 21) u52 52) u85 85) u116 116),Z3257,Z3257⟩⟩,⟨⟨Z789,Z4368,Z789,Z789⟩,⟨Z1649,Z5059,Z1649,Z1649⟩,⟨(R u121 Z2516 121),Z7080,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3451,Z7803,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3749,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1038 u116 116),Z4592,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z1974 37),Z5796,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2813,Z7385,Z2813,Z2813⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z4000 u8 8) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R Z1248 u72 72),Z4732,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2222 u123 123),(R (R (R (R Z6814 u21 21) u52 52) u85 85) u116 116),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u57 Z2955 57),Z7525,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u94 Z705 94),Z4198,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1534 94),(R (R Z4831 u8 8) u72 72),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2381,(R (R Z6955 u52 52) u116 116),Z2381,Z2381⟩,⟨(R u64 Z3275 64),Z7661,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z826,Z4426,Z826,Z826⟩,⟨Z1760,Z5111,Z1760,Z1760⟩,⟨Z2577,Z7115,Z2577,Z2577⟩,⟨Z3530,(R (R Z7844 u52 52) u116 116),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z920,Z4482,Z920,Z920⟩,⟨Z1825,Z5190,Z1825,Z1825⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R Z7168 u52 52) u116 116),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3811,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1144 u85 85),Z4638,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u57 Z2074 57),Z6715,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R Z2857 u103 103),(R (R Z7421 u21 21) u85 85),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z582,(R (R Z4038 u8 8) u72 72),Z582,Z582⟩,⟨(R u27 Z1374 27),(R (R Z4766 u8 8) u72 72),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2269 108),(R (R Z6859 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3132 121),(R (R Z7568 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z749,Z4258,Z749,Z749⟩,⟨(R u27 Z1558 27),(R (R Z4869 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2433 u103 103),(R (R Z6997 u52 52) u116 116),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3341,Z7742,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z967 91),Z4532,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1892 101),Z5462,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2758,(R (R Z7324 u21 21) u85 85),Z2758,Z2758⟩⟩,⟨⟨(R Z322 u8 8),Z3859,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1195 u85 85),Z4672,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2144 108),(R (R Z6766 u21 21) u85 85),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2901,Z7462,Z2901,Z2901⟩⟩,⟨⟨(R u108 Z610 108),Z4088,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1401 27),(R (R Z4788 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2304 101),Z6899,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u94 Z3193 94),(R (R (R (R Z7601 u21 21) u52 52) u85 85) u116 116),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z771,Z4310,Z771,Z771⟩,⟨Z1606,(R (R Z4892 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u108 Z2466 108),(R (R Z7031 u52 52) u116 116),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3390,(R (R Z7772 u52 52) u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1011 u52 52),Z4568,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1940 101),Z5737,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2796,(R (R Z7358 u52 52) u116 116),Z2796,Z2796⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z3978 u8 8) u72 72),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1225 u8 8),Z4708,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2191 u44 44) u59 59),(R (R Z6793 u21 21) u85 85),(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,⟨(R u121 Z2940 121),(R (R Z7496 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z675,Z4146,Z675,Z675⟩,⟨(R (R Z1470 u25 25) u30 30),(R (R Z4806 u8 8) u72 72),(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨(R Z2350 u38 38),Z6937,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R (R Z3262 u123 123) u128 128),(R (R (R (R Z7628 u21 21) u52 52) u85 85) u116 116),(R (R Z3262 u123 123) u128 128),(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨(R Z801 u8 8),Z4382,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5074,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2529 121),Z7093,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3465,(R (R Z7808 u52 52) u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z139,Z3756,Z139,Z139⟩,⟨Z1095,Z4600,Z1095,Z1095⟩,⟨(R Z2032 u38 38),Z5819,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2821,(R (R Z7393 u52 52) u116 116),Z2821,Z2821⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4008 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1252 u72 72),(R (R Z4741 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2253 108),Z6820,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2975 121),(R (R Z7535 u52 52) u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z710 74),Z4216,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u94 Z1539 94),(R (R Z4847 u8 8) u72 72),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2392,(R (R Z6962 u21 21) u85 85),Z2392,Z2392⟩,⟨(R u64 Z3279 64),Z7673,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u65 Z859 65),Z4438,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1765,Z5151,Z1765,Z1765⟩,⟨Z2587,Z7132,Z2587,Z2587⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z929,Z4498,Z929,Z929⟩,⟨Z1851,Z5213,Z1851,Z1851⟩,⟨Z2700,Z7298,Z2700,Z2700⟩⟩,⟨⟨Z247,Z3817,Z247,Z247⟩,⟨Z1158,Z4648,Z1158,Z1158⟩,⟨(R u121 Z2102 121),Z6722,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2862,Z7431,Z2862,Z2862⟩⟩,⟨⟨(R u74 Z592 74),(R (R Z4046 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1381 91),(R (R Z4771 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2273 108),Z6871,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3142 121),(R (R Z7573 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z754,Z4270,Z754,Z754⟩,⟨(R u27 Z1570 27),(R (R Z4874 u8 8) u72 72),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u64 Z2438 64),Z7007,(R u64 Z2438 64),(R u64 Z2438 64)⟩,⟨Z3359,Z7754,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z977 91),Z4542,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1901 101),Z5492,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2774 u38 38),(R (R Z7329 u21 21) u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3863,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1200 u85 85),Z4682,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2154 108),Z6773,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R Z2909 u128 128),(R (R Z7475 u52 52) u116 116),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z621,Z4098,Z621,Z621⟩,⟨(R u91 Z1421 91),(R (R Z4793 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2313 101),Z6920,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u94 Z3203 94),(R (R Z7607 u21 21) u85 85),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z775,Z4326,Z775,Z775⟩,⟨(R u64 Z1626 64),(R (R Z4899 u8 8) u72 72),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u108 Z2474 108),Z7056,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3433,(R (R Z7783 u52 52) u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3716,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1018,Z4576,Z1018,Z1018⟩,⟨(R u37 Z1960 37),Z5749,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2802,Z7364,Z2802,Z2802⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z3986 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1229,Z4716,Z1229,Z1229⟩,⟨(R u108 Z2197 108),Z6803,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2947 57),Z7502,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z695 u30 30),Z4162,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1489,(R (R Z4810 u8 8) u72 72),Z1489,Z1489⟩,⟨(R Z2355 u38 38),(R (R Z6942 u52 52) u116 116),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u64 Z3267 64),(R (R Z7648 u52 52) u116 116),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z809,Z4396,Z809,Z809⟩,⟨Z1712,Z5087,Z1712,Z1712⟩,⟨Z2548,(R (R Z7101 u21 21) u85 85),Z2548,Z2548⟩,⟨Z3475,(R (R Z7813 u52 52) u116 116),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3775,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1114,Z4608,Z1114,Z1114⟩,⟨(R (R Z2037 u8 8) u38 38),Z5848,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2830,Z7402,Z2830,Z2830⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4016 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1329 u25 25) u30 30),(R (R Z4749 u8 8) u72 72),(R (R Z1329 u25 25) u30 30),(R (R Z1329 u25 25) u30 30)⟩,⟨(R u108 Z2257 108),(R (R Z6825 u52 52) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2979 121),Z7541,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u94 (R u74 Z714 74) 94),Z4226,(R u94 (R u74 Z714 74) 94),(R u94 (R u74 Z714 74) 94)⟩,⟨(R u94 Z1543 94),(R (R Z4855 u8 8) u72 72),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2403,(R (R (R (R Z6967 u21 21) u52 52) u85 85) u116 116),Z2403,Z2403⟩,⟨(R u64 Z3283 64),(R (R Z7678 u52 52) u116 116),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z884,Z4448,Z884,Z884⟩,⟨Z1791,Z5163,Z1791,Z1791⟩,⟨(R Z2591 u116 116),Z7137,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,Z4514,Z933,Z933⟩,⟨(R u108 Z1862 108),Z5275,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u37 Z2714 37),(R (R Z7307 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z272 u38 38),Z3824,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1173,Z4656,Z1173,Z1173⟩,⟨Z2117,(R (R Z6727 u52 52) u116 116),Z2117,Z2117⟩,⟨Z2869,Z7447,Z2869,Z2869⟩⟩,⟨⟨(R u74 Z602 74),Z4066,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z4778 u8 8) u72 72),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u37 Z2278 37),(R (R Z6878 u52 52) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3150 121),(R (R Z7588 u21 21) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z759,Z4288,Z759,Z759⟩,⟨(R u91 Z1585 91),(R (R Z4882 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u64 Z2445 64),Z7014,(R u64 Z2445 64),(R u64 Z2445 64)⟩,⟨Z3376,(R (R Z7759 u52 52) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3670,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z989,Z4552,Z989,Z989⟩,⟨(R u101 Z1932 101),Z5571,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2780,Z7337,Z2780,Z2780⟩⟩,⟨⟨Z406,Z3875,Z406,Z406⟩,⟨Z1206,Z4690,Z1206,Z1206⟩,⟨(R u108 (R u74 Z2158 74) 108),(R (R Z6780 u21 21) u85 85),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u57 Z2917 57),Z7480,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z660,Z4108,Z660,Z660⟩,⟨(R u91 Z1425 91),(R (R Z4797 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2322 101),Z6927,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u64 Z3219 64),(R (R Z7618 u21 21) u85 85),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z780,Z4352,Z780,Z780⟩,⟨Z1640,(R (R Z4903 u8 8) u72 72),Z1640,Z1640⟩,⟨Z2488,Z7072,Z2488,Z2488⟩,⟨Z3441,Z7789,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1029,Z4584,Z1029,Z1029⟩,⟨(R u37 Z1970 37),Z5755,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2806,(R (R Z7373 u52 52) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z3992 u8 8) u72 72),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1236,Z4724,Z1236,Z1236⟩,⟨(R u108 Z2205 108),(R (R Z6809 u21 21) u85 85),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2951 57),Z7507,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z701,Z4178,Z701,Z701⟩,⟨(R u94 Z1529 94),(R (R Z4819 u8 8) u72 72),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2377,Z6947,Z2377,Z2377⟩,⟨(R u64 Z3271 64),Z7655,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z819,Z4406,Z819,Z819⟩,⟨(R Z1735 u38 38),Z5103,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2563 u52 52),Z7108,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3509,Z7835,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3783,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1134,Z4618,Z1134,Z1134⟩,⟨Z2054,Z5852,Z2054,Z2054⟩,⟨Z2839,(R (R Z7411 u21 21) u85 85),Z2839,Z2839⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4024 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 Z1344 94),(R (R Z4753 u8 8) u72 72),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u108 Z2261 108),Z6842,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3052,(R (R Z7553 u52 52) u116 116),Z3052,Z3052⟩⟩,⟨⟨Z724,Z4234,Z724,Z724⟩,⟨(R u94 Z1547 94),(R (R Z4859 u8 8) u72 72),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2411,Z6973,Z2411,Z2411⟩,⟨(R u64 Z3290 64),(R (R Z7683 u52 52) u116 116),(R u64 Z3290 64),(R u64 Z3290 64)⟩⟩,⟨⟨Z896,Z4462,Z896,Z896⟩,⟨(R Z1812 u103 103),Z5174,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2606,(R (R Z7148 u52 52) u116 116),Z2606,Z2606⟩,Z3569⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33188 ok33188)
