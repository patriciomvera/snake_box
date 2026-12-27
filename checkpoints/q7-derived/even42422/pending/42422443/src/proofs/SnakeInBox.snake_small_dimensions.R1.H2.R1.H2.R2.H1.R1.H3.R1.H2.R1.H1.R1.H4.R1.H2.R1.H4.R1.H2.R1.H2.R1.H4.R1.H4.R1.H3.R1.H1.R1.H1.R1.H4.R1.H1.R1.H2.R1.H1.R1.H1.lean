import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s26911 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539287) (lf 57349) (lf 57349)) (node (lf 8412526040113757855876) (lf 837768496401563700) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 40136939708425) (lf 84671790792716) (lf 40136939708425) (lf 40136939708425)) (lf 110621361578709332567638062)) (node (node (lf 110512261177481) (lf 107215269789760) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304007577765) (lf 9150359765465805717532) (lf 130304007577765) (lf 130304007577765)) (node (lf 14967038163) (lf 7231916395095520575514) (lf 14967038163) (lf 14967038163)) (lf 9298276040562678857908)) (node (node (lf 99516071190675) (lf 878300894926897196) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098979476296204436) (lf 8412471989217083588638) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 139103053717661) (lf 129754184122416) (lf 139103053717661) (lf 139103053717661)) (lf 70927023841377)) (node (node (lf 6241361941) (lf 963886881576763476) (lf 6241361941) (lf 6241361941)) (node (lf 4362592287) (lf 9150666030031676768320) (lf 4362592287) (lf 4362592287)) (lf 1062975421309026468) (lf 3326223))) (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 1144046256412147824) (lf 26940786663433) (lf 26940786663433)) (node (lf 1925339) (lf 8191345237617185357836) (lf 1925339) (lf 1925339)) (lf 62129856946225)) (node (node (lf 95117487743109) (lf 954870333587488792) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015240155279) (lf 7084387479601361141788) (lf 105015240155279) (lf 105015240155279)) (node (lf 15101239497) (lf 130852890460196) (lf 15101239497) (lf 15101239497)) (lf 17114833147)) (node (node (lf 2080563219) (lf 954870335063883822) (lf 2080563219) (lf 2080563219)) (node (lf 4362543145) (lf 8265006128515753967656) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862815) (lf 129757136912476) (lf 140202833862815) (lf 140202833862815)) (lf 70926620958785)) (node (node (lf 52228882915343) (lf 1080987068958376032) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 9372063005305799114848) (lf 17114325151) (lf 17114325151)) (lf 7315742819) (lf 3227941))) (node (node (node (lf 11074084997) (lf 3457393) (lf 11074084997) (lf 11074084997)) (node (lf 828755251310133384) (lf 6420178592157042720796) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131956429357200) (lf 84672327663636) (lf 131956429357200) (lf 131956429357200)) (lf 1153054011731837104)) (node (node (lf 95667176464518) (lf 900827138327379996) (lf 95667176464518) (lf 95667176464518)) (node (lf 35737416605737) (lf 9371810766343270563868) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794139) (lf 122059079008326) (lf 1794139) (lf 1794139)) (lf 141304224768221)) (node (node (lf 84122774184073) (lf 1135014320561684532) (lf 84122774184073) (lf 84122774184073)) (node (lf 9150449853405299277976) (lf 9150611973642008690728) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 15101321437) (lf 141304224555201)) (node (node (lf 1335331) (lf 1135043458626453624) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 90169080578056) (lf 1597507) (lf 1597507)) (lf 68726792478821) (lf 3359035))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 26941055082509) (lf 7379454319987958022172) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308438262509764628) (lf 7231916391796985692180) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 8121131093)) (node (node (lf 10134659219) (lf 963877533244899358) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607917) (lf 9371909845535072895004) (lf 132504104607917) (lf 132504104607917)) (node (lf 9224371956933029675162) (lf 2097280) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 14093889002893577273406)) (node (node (lf 120407194820755) (lf 1008913531800387648) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362510381) (lf 9298239971626505338924) (lf 4362510381) (lf 4362510381)) (lf 8634112179769926238370) (lf 3547567)) (node (node (lf 88255274378863047984037892) (lf 1080949682140479516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 954873085387358340) (lf 8707745983091911983112) (lf 954873085387358340) (lf 954873085387358340)) (lf 132507057823917) (lf 3293509)))) (node (node (node (node (lf 286727) (lf 3277149) (lf 286727) (lf 286727)) (node (lf 6912598055) (lf 1135009370343440442) (lf 6912598055) (lf 6912598055)) (node (lf 1646791) (lf 120955675049996) (lf 1646791) (lf 1646791)) (lf 140203907735783)) (node (node (lf 7379454313395251101828) (lf 123158389719136) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1433647) (lf 7084333436405832597532) (lf 1433647) (lf 1433647)) (node (lf 14430036119) (lf 8191345245313766752282) (lf 14430036119) (lf 14430036119)) (lf 206716307144760)) (node (node (lf 99516071190661) (lf 954870334929666092) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564857) (lf 8412490003615593103390) (lf 1564857) (lf 1564857)) (node (lf 1135028616763703452) (lf 120959433146436) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70927023808577)) (node (node (lf 121506572230797) (lf 1080980471888609364) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228243487) (lf 9372062987713613070400) (lf 4228243487) (lf 4228243487)) (lf 1892455) (lf 3375385))) (node (node (node (lf 872488965) (lf 3178861) (lf 872488965) (lf 872488965)) (node (lf 10920724719606218145828) (lf 6346382606463792283672) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 5302181903) (lf 129751768203276) (lf 5302181903) (lf 5302181903)) (lf 13577380161132323242032)) (node (node (lf 94567664820356) (lf 1035935126880305176) (lf 94567664820356) (lf 94567664820356)) (node (lf 12819226767) (lf 8412553052910864777244) (lf 12819226767) (lf 12819226767)) (node (lf 14295834777) (lf 120958090969136) (lf 14295834777) (lf 14295834777)) (lf 17114816747)) (node (node (lf 10268893319) (lf 1080971124630487086) (lf 10268893319) (lf 10268893319)) (node (lf 8120639529) (lf 9371810772940340330536) (lf 8120639529) (lf 8120639529)) (node (lf 140202699579551) (lf 130856782774366) (lf 140202699579551) (lf 140202699579551)) (lf 141304359002337)) (node (node (lf 10551960982613777399822) (lf 1035953271707844708) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 70922862583857) (lf 9298276037806919712880) (lf 70922862583857) (lf 70922862583857)) (lf 16040960235) (lf 3457321))) (node (node (node (lf 13221601413) (lf 3473779) (lf 13221601413) (lf 13221601413)) (node (lf 12550791341) (lf 7822131141761518780444) (lf 12550791341) (lf 12550791341)) (node (lf 14698586323) (lf 107762072190996) (lf 14698586323) (lf 14698586323)) (lf 811091)) (node (node (lf 97316511015053) (lf 1026927927893983260) (lf 97316511015053) (lf 97316511015053)) (node (lf 11216124835161333661736) (lf 8855337961075482624028) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6241869851) (lf 140750776959046) (lf 6241869851) (lf 6241869851)) (lf 141304224653533)) (node (node (lf 10268876937) (lf 954870335869190202) (lf 10268876937) (lf 10268876937)) (node (lf 16845856923) (lf 9150666016837537234984) (lf 16845856923) (lf 16845856923)) (lf 17248821471) (lf 141303419248833)) (node (node (lf 1351843) (lf 774702708455473176) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 120955406614536) (lf 1630403) (lf 1630403)) (lf 68726792429613) (lf 3309885))) (node (node (node (lf 13355901063) (lf 3441023) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416781) (lf 8486258964412544385052) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510330785941) (lf 107762072190996) (lf 121510330785941) (lf 121510330785941)) (lf 8389566517)) (node (node (lf 945840594210685075) (lf 1144021518340046878) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 132503030800529) (lf 9298167905236374257692) (lf 132503030800529) (lf 132503030800529)) (node (lf 53332555767837) (lf 7231916400593078714404) (lf 53332555767837) (lf 53332555767837)) (lf 141304358887647)) (node (node (lf 981886983952629915) (lf 1116999922857476160) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8389140525) (lf 9298023803242437673012) (lf 8389140525) (lf 8389140525)) (lf 59930162274341) (lf 3227913)) (node (node (lf 125905424130211) (lf 864777999537930270) (lf 125905424130211) (lf 125905424130211)) (node (lf 1630279) (lf 122054918258696) (lf 1630279) (lf 1630279)) (lf 1080994218402152620) (lf 3227975)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 11745419427) (lf 1116998270368809024) (lf 11745419427) (lf 11745419427)) (node (lf 13490495625) (lf 140746884644876) (lf 13490495625) (lf 13490495625)) (lf 140203773452463)) (node (node (lf 106507) (lf 136352529252472) (lf 106507) (lf 106507)) (node (lf 61026049777679) (lf 8412499009715336232988) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711868629) (lf 130852219371546) (lf 16711868629) (lf 16711868629)) (lf 17249018041)) (node (node (lf 6641530511650192507012) (lf 1080971124496269356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564823) (lf 6420241649148895789096) (lf 1564823) (lf 1564823)) (node (lf 53332690001951) (lf 140750642741316) (lf 53332690001951) (lf 53332690001951)) (lf 70926889590897)) (node (node (lf 120956816408724) (lf 1008923977362178134) (lf 120956816408724) (lf 120956816408724)) (node (lf 12953575599) (lf 9298239987019668127816) (lf 12953575599) (lf 12953575599)) (lf 131407143297191) (lf 3195163))) (node (node (node (lf 1409392645) (lf 3309933) (lf 1409392645) (lf 1409392645)) (node (lf 92919941079177) (lf 9371810764144247308312) (lf 92919941079177) (lf 92919941079177)) (node (lf 16175079625) (lf 107761669537806) (lf 16175079625) (lf 16175079625)) (lf 16175194349)) (node (node (lf 25840603750407) (lf 1144021517937393688) (lf 25840603750407) (lf 25840603750407)) (node (lf 131404458745999) (lf 9371783744745506291740) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711950489) (lf 130853695766576) (lf 16711950489) (lf 16711950489)) (lf 16846119099)) (node (node (lf 10671546503) (lf 878307492533633076) (lf 10671546503) (lf 10671546503)) (node (lf 12416622745) (lf 9298113868637915480104) (lf 12416622745) (lf 12416622745)) (lf 1144037465621446814) (lf 141304358969537)) (node (node (lf 122608365592731) (lf 1144039662764933220) (lf 122608365592731) (lf 122608365592731)) (node (lf 141300197744817) (lf 76974940848136) (lf 141300197744817) (lf 141300197744817)) (lf 16040943843) (lf 3211569))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 15772115119) (lf 8855148809891132719132) (lf 15772115119) (lf 15772115119)) (node (lf 8043744303020015894674) (lf 1212436) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2007251)) (node (node (lf 11879456911) (lf 1135014318951071772) (lf 11879456911) (lf 11879456911)) (node (lf 97318524493969) (lf 8412670146501176623132) (lf 97318524493969) (lf 97318524493969)) (node (lf 14832853203) (lf 130856648556636) (lf 14832853203) (lf 14832853203)) (lf 1153060609606975708)) (node (node (lf 1269787) (lf 1035935129162006586) (lf 1269787) (lf 1269787)) (node (lf 4362559517) (lf 9372080988917983051816) (lf 4362559517) (lf 4362559517)) (lf 2105569) (lf 9482770506746634698944)) (node (node (lf 1351717) (lf 783712106733486108) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 140746616209416) (lf 55531042054213) (lf 55531042054213)) (lf 13429788191944845590572) (lf 3440961))) (node (node (node (lf 40134926082057) (lf 107212585435160) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315234829) (lf 9371702679952213475356) (lf 7315234829) (lf 7315234829)) (node (lf 16443416773) (lf 120956211920916) (lf 16443416773) (lf 16443416773)) (lf 16712114389)) (node (node (lf 46731190542357) (lf 900827139132686376) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 9298185919634883772444) (lf 1482805) (lf 1482805)) (node (lf 12839492374438441861148) (lf 129753378816036) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1153061709118554334)) (node (node (lf 15944730714125) (lf 963880284506996808) (lf 15944730714125) (lf 15944730714125)) (node (lf 8388976669) (lf 8855337980866691924032) (lf 8388976669) (lf 8388976669)) (lf 130307497681061) (lf 3244301)) (node (node (lf 125906229469349) (lf 864785696119324716) (lf 125906229469349) (lf 125906229469349)) (node (lf 98530627489893313900199942) (lf 5682263784414951669772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1957999) (lf 3260747)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 15503515783) (lf 1144037460319125600) (lf 15503515783) (lf 15503515783)) (node (lf 876635) (lf 96766418878476) (lf 876635) (lf 876635)) (lf 1144046262788341934)) (node (node (lf 1206980094170578948) (lf 878296495538143256) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12819243183) (lf 9371729701549977747484) (lf 12819243183) (lf 12819243183)) (node (lf 15101255833) (lf 120957285662756) (lf 15101255833) (lf 15101255833)) (lf 8389615707)) (node (node (lf 7822230220957683957892) (lf 878300895061114926) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543157) (lf 8264925063722461151272) (lf 4362543157) (lf 4362543157)) (node (lf 105785658228184424664121374) (lf 130855172161606) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926889525313)) (node (node (lf 1302559) (lf 1135024766928781398) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 9150666047623862812768) (lf 12819325087) (lf 12819325087)) (lf 130857387475110) (lf 3359007))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 101716705222793) (lf 9372026936926361485336) (lf 101716705222793) (lf 101716705222793)) (node (lf 16107962568) (lf 122055320911886) (lf 16107962568) (lf 16107962568)) (lf 17248952557)) (node (node (lf 81605370723245044522893318) (lf 878297595318222876) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 62125695688749) (lf 8412580074508629049372) (lf 62125695688749) (lf 62125695688749)) (node (lf 1117015867253227672) (lf 1605700) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 8658067565)) (node (node (lf 13745439023113) (lf 1026927929504596020) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711688377) (lf 8855446054063609479208) (lf 16711688377) (lf 16711688377)) (lf 1585337444088922204) (lf 141304224751841)) (node (node (lf 999886538786652302) (lf 1144040762276560998) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441922744) (lf 81372987424776) (lf 140750441922744) (lf 140750441922744)) (lf 2056427) (lf 3359031))) (node (node (node (lf 4764852231) (lf 3506553) (lf 4764852231) (lf 4764852231)) (node (lf 128655344107682) (lf 6346436651858344083484) (lf 128655344107682) (lf 128655344107682)) (node (lf 51132995510293) (lf 6493992585651732906004) (lf 51132995510293) (lf 51132995510293)) (lf 137455329886418)) (node (node (lf 792713258540826760) (lf 878304192522305566) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106114751766697) (lf 9371900838335818137628) (lf 106114751766697) (lf 106114751766697)) (node (lf 16846151899) (lf 130856782774366) (lf 16846151899) (lf 16846151899)) (lf 2089087)) (node (node (lf 102815008792731) (lf 1144021520219095098) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389091381) (lf 8265105209906579554348) (lf 8389091381) (lf 8389091381)) (lf 15772459235) (lf 3227907)) (node (node (lf 55528894308389) (lf 954848892573876252) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940559313576148996) (lf 96766150443016) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 139104127639781) (lf 3178821))) (node (node (node (lf 84122371432583) (lf 107213927612460) (lf 84122371432583) (lf 84122371432583)) (node (lf 11611185293) (lf 7822194192156302082076) (lf 11611185293) (lf 11611185293)) (node (lf 1761367) (lf 140747421515796) (lf 1761367) (lf 1761367)) (lf 16980549813)) (node (node (lf 83418980732527781374738436) (lf 1080971124227833896) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702322458773) (lf 9372026939125384740892) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709890977949) (lf 8707755012281399296048) (lf 123709890977949) (lf 123709890977949)) (lf 1148555359906676926)) (node (node (lf 51129237069837) (lf 1080973874818842696) (lf 51129237069837) (lf 51129237069837)) (node (lf 11658900736126092673052) (lf 9150593972437638709312) (lf 11658900736126092673052) (lf 11658900736126092673052)) (lf 130307497435301) (lf 3162383)) (node (node (lf 8412526040113757855906) (lf 1080958478233501740) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035945575462789314) (lf 81373255860236) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 69826572574767) (lf 3359063))))) (node (node (node (node (node (lf 155653) (lf 3178845) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 864790094165835828) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 90169349013516) (lf 13490512069) (lf 13490512069)) (lf 110621361578709332299202606)) (node (node (lf 110512261243017) (lf 109964250185800) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304007577741) (lf 9297933718055750565916) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134471) (lf 96767358402586) (lf 14430134471) (lf 14430134471)) (lf 2039929)) (node (node (lf 99516339626131) (lf 878304193461829676) (lf 99516339626131) (lf 99516339626131)) (node (lf 134152566636692) (lf 7084324430306089467934) (lf 134152566636692) (lf 134152566636692)) (node (lf 1135030266232520916) (lf 130853695766576) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 70927023841345)) (node (node (lf 6241361933) (lf 1008922877850550356) (lf 6241361933) (lf 6241361933)) (node (lf 8523358271) (lf 9298239982621621616704) (lf 8523358271) (lf 8523358271)) (lf 1099004218327990436) (lf 3195157))) (node (node (node (lf 1597603) (lf 3408231) (lf 1597603) (lf 1597603)) (node (lf 31339370061861) (lf 1135043455203901560) (lf 31339370061861) (lf 31339370061861)) (node (lf 15705260226) (lf 120955675049996) (lf 15705260226) (lf 15705260226)) (lf 70926084202545)) (node (node (lf 95118293082253) (lf 963877532842246168) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403519221903) (lf 7379535384781250838556) (lf 131403519221903) (lf 131403519221903)) (node (lf 16711950549) (lf 140748495257636) (lf 16711950549) (lf 16711950549)) (lf 16980599019)) (node (node (lf 2080563207) (lf 963877534318641198) (lf 2080563207) (lf 2080563207)) (node (lf 4362543129) (lf 8855301938875533361192) (lf 4362543129) (lf 4362543129)) (node (lf 140202699612375) (lf 130856648556636) (lf 140202699612375) (lf 140202699612375)) (lf 70926084087873)) (node (node (lf 52228882882575) (lf 1117015865977405536) (lf 52228882882575) (lf 52228882882575)) (node (lf 9371810785588751483038) (lf 9372081019704308629600) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 8255283307) (lf 3309861))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 828759099802173576) (lf 6862900449926877265948) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5839167571) (lf 84672327663636) (lf 5839167571) (lf 5839167571)) (lf 1007733)) (node (node (lf 95668115996815) (lf 954870333855924252) (lf 95668115996815) (lf 95668115996815)) (node (lf 62126769446953) (lf 7822320292945868685340) (lf 62126769446953) (lf 62126769446953)) (node (lf 6376104027) (lf 1622086) (lf 6376104027) (lf 6376104027)) (lf 139105067180253)) (node (node (lf 10268893333) (lf 1144021519816441908) (lf 10268893333) (lf 10268893333)) (node (lf 1531963) (lf 9298185926231953539112) (lf 1531963) (lf 1531963)) (lf 141302345490653) (lf 141303956250849)) (node (node (lf 2617548835) (lf 1144050657881211000) (lf 2617548835) (lf 2617548835)) (node (lf 565315) (lf 96766150443016) (lf 565315) (lf 565315)) (lf 68727060930661) (lf 3391803))) (node (node (node (lf 10134610055) (lf 3359103) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416805) (lf 7822176177757792567324) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832804051) (lf 7305703368091958116372) (lf 14832804051) (lf 14832804051)) (lf 8121131061)) (node (node (lf 10403094675) (lf 1008913529518686238) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 8412724189696705167388) (lf 132503030833297) (lf 132503030833297)) (node (lf 1810525) (lf 130857722298476) (lf 1810525) (lf 1810525)) (lf 14093889002892771967038)) (node (node (lf 120409073901723) (lf 1026927930309902400) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362510365) (lf 9372026947921477763116) (lf 4362510365) (lf 4362510365)) (lf 1876069) (lf 3383707)) (node (node (lf 88255274414894044026257412) (lf 1116978479159509020) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026930679425286276) (lf 108860778528776) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 139104396091565) (lf 3342661)))) (node (node (node (node (lf 548871) (lf 3293533) (lf 548871) (lf 548871)) (node (lf 11342766243) (lf 900825488254632000) (lf 11342766243) (lf 11342766243)) (node (lf 13490512009) (lf 122055186694156) (lf 13490512009) (lf 13490512009)) (lf 132507192058031)) (node (node (lf 7379454317793297612932) (lf 125357412974692) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941189316623) (lf 7822203199355556839452) (lf 26941189316623) (lf 26941189316623)) (node (lf 999917328870719638) (lf 120956614574106) (lf 999917328870719638) (lf 999917328870719638)) (lf 206716776947768)) (node (node (lf 117110136316053) (lf 963877534184423468) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515687) (lf 9371720695450234617886) (lf 1515687) (lf 1515687)) (node (lf 1135030266232471708) (lf 122058944790596) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70927023743073)) (node (node (lf 121506572181645) (lf 1117009268907638868) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341871) (lf 9372081002112122585152) (lf 8523341871) (lf 8523341871)) (lf 1612349146651181094) (lf 3490073))) (node (node (node (lf 1409359877) (lf 3195245) (lf 1409359877) (lf 1409359877)) (node (lf 10920724715757726105608) (lf 8265006119719660945432) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7449862223) (lf 130851279847436) (lf 7449862223) (lf 7449862223)) (lf 1657395039200722992)) (node (node (lf 94568470151309) (lf 1080971123154092056) (lf 94568470151309) (lf 94568470151309)) (node (lf 16040583343) (lf 8855274910680699322396) (lf 16040583343) (lf 16040583343)) (node (lf 16711852185) (lf 122057602613296) (lf 16711852185) (lf 16711852185)) (lf 17114816731)) (node (node (lf 14429659287) (lf 1116999921649516590) (lf 14429659287) (lf 14429659287)) (node (lf 8120639513) (lf 8265042157312772997160) (lf 8120639513) (lf 8120639513)) (node (lf 1144037465621479638) (lf 140752387571806) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141304359002305)) (node (node (lf 87421577519247) (lf 1080989267981631588) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362543153) (lf 9372063014101892137072) (lf 4362543153) (lf 4362543153)) (lf 15906726115) (lf 3359023))) (node (node (node (lf 11074183301) (lf 3506547) (lf 11074183301) (lf 11074183301)) (node (lf 15772016813) (lf 7895918118056491204636) (lf 15772016813) (lf 15772016813)) (node (lf 14698602707) (lf 108861583835156) (lf 14698602707) (lf 14698602707)) (lf 1666398940121808978)) (node (node (lf 9731956877) (lf 1035935127148740636) (lf 9731956877) (lf 9731956877)) (node (lf 106114751783085) (lf 9298059818845317169180) (lf 106114751783085) (lf 106114751783085)) (node (lf 8255168603) (lf 122060555403356) (lf 8255168603) (lf 8255168603)) (lf 139104664527069)) (node (node (lf 12416393365) (lf 963877535123947578) (lf 12416393365) (lf 12416393365)) (node (lf 137451705688218) (lf 9298239969427482083368) (lf 137451705688218) (lf 137451705688218)) (lf 1843421) (lf 9482770506747171700960)) (node (node (lf 15235063971) (lf 711654512695427100) (lf 15235063971) (lf 15235063971)) (node (lf 1728707) (lf 122054918258696) (lf 1728707) (lf 1728707)) (lf 13429788193594314408036) (lf 3326269))) (node (node (node (lf 13356032135) (lf 3473791) (lf 13356032135) (lf 13356032135)) (node (lf 3020201997) (lf 8855193845887406506012) (lf 3020201997) (lf 3020201997)) (node (lf 14832804037) (lf 8707745989688981749780) (lf 14832804037) (lf 14832804037)) (lf 7852564565)) (node (node (lf 1220629) (lf 878296496611885096) (lf 1220629) (lf 1220629)) (node (lf 132504104607889) (lf 9371954881531346681884) (lf 132504104607889) (lf 132504104607889)) (node (lf 68725987057693) (lf 8707655926492527198244) (lf 68725987057693) (lf 68725987057693)) (lf 141304358887615)) (node (node (lf 981886983818403986) (lf 1135014321366990912) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8389140509) (lf 9371846808334429126708) (lf 8389140509) (lf 8389140509)) (lf 13134604257418382426148) (lf 3326217)) (node (node (lf 99517413499043) (lf 1026907586123563038) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630151028807) (lf 129751499767816) (lf 56630151028807) (lf 56630151028807)) (lf 1135039063399415980) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 1135012668878323776) (lf 15503515811) (lf 15503515811)) (node (lf 13490495625) (lf 6493992581253686394892) (lf 13490495625) (lf 13490495625)) (lf 1144046262788374758)) (node (node (lf 122891) (lf 138551552508028) (lf 122891) (lf 122891)) (node (lf 11142328850567662002214) (lf 8855220867485170778140) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14430150809) (lf 96768029491236) (lf 14430150809) (lf 14430150809)) (lf 140754200461496)) (node (node (lf 7822122132367603810436) (lf 1116999921515298860) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1368215) (lf 8412490009113151242280) (lf 1368215) (lf 1368215)) (node (lf 69825498701855) (lf 120959567364166) (lf 69825498701855) (lf 69825498701855)) (lf 70926889590881)) (node (node (lf 120956816408716) (lf 1026938375871692886) (lf 120956816408716) (lf 120956816408716)) (node (lf 12953575583) (lf 9372026963314640552008) (lf 12953575583) (lf 12953575583)) (lf 130857387704518) (lf 3277083))) (node (node (node (lf 2483134469) (lf 3342701) (lf 2483134469) (lf 2483134469)) (node (lf 101716705222821) (lf 9298167903037351002136) (lf 101716705222821) (lf 101716705222821)) (node (lf 15101141137) (lf 108861181181966) (lf 15101141137) (lf 15101141137)) (lf 132507192107185)) (node (node (lf 9961593097067773902854) (lf 878288799225069596) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8781505959783715618958) (lf 7379562406379015110684) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16711753881) (lf 108864805060676) (lf 16711753881) (lf 16711753881)) (lf 9372081034554964132026)) (node (node (lf 14429708439) (lf 900827139937992756) (lf 14429708439) (lf 14429708439)) (node (lf 16711622837) (lf 9371900844932887904296) (lf 16711622837) (lf 16711622837)) (lf 1843297) (lf 141304358904001)) (node (node (lf 122606218043535) (lf 1080990367493259366) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197695665) (lf 76974940848136) (lf 141300197695665) (lf 141300197695665)) (lf 16846282987) (lf 3309873))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (node (lf 102266259734690) (lf 9150296715071022415900) (lf 102266259734690) (lf 102266259734690)) (node (lf 1744981) (lf 129752305074196) (lf 1744981) (lf 1744981)) (lf 2056419)) (node (node (lf 9731940489) (lf 1144021518205829148) (lf 9731940489) (lf 9731940489)) (node (lf 132503030849705) (lf 8855392004271011168284) (lf 132503030849705) (lf 132503030849705)) (node (lf 16846135515) (lf 140752253354076) (lf 16846135515) (lf 16846135515)) (lf 1153060609606910172)) (node (node (lf 85232590831888008332066826) (lf 1080971125435793466) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8389140539) (lf 8855301941074556616748) (lf 8389140539) (lf 8389140539)) (lf 6913040483) (lf 9482770504547611443392)) (node (node (lf 29139809902627) (lf 837755302262030364) (lf 29139809902627) (lf 29139809902627)) (node (lf 55530236715013) (lf 8117306057544056471560) (lf 55530236715013) (lf 55530236715013)) (lf 13429788193594314358828) (lf 3506497))) (node (node (node (lf 9740061028098481635332) (lf 107212853870620) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11879686309) (lf 6420241642551826022428) (lf 11879686309) (lf 11879686309)) (node (lf 14295802005) (lf 122055723565076) (lf 14295802005) (lf 14295802005)) (lf 16712114357)) (node (node (lf 46732801155093) (lf 954870334661230632) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557072917) (lf 9371972895929856196636) (lf 3557072917) (lf 3557072917)) (node (lf 12839492372788973043740) (lf 107763951239216) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1153061709118554302)) (node (node (lf 1946378261) (lf 1008916280780783688) (lf 1946378261) (lf 1946378261)) (node (lf 11658630516849915559964) (lf 9298059838636526469184) (lf 11658630516849915559964) (lf 11658630516849915559964)) (lf 125909316706469) (lf 3260685)) (node (node (lf 125905424130181) (lf 900814493138354220) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217785703672605851654) (lf 81373255860236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129856929839) (lf 3342667)))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 1135032460087623780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175328519692063621130) (lf 8707655913298387664908) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1144045712696983726)) (node (node (lf 1206988890263601156) (lf 878300893584719896) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11879702671) (lf 6862999529118679597084) (lf 11879702671) (lf 11879702671)) (node (lf 16711868617) (lf 122056797306916) (lf 16711868617) (lf 16711868617)) (lf 8389615675)) (node (node (lf 7822230220957885309060) (lf 878304193596047406) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825639465) (lf 9297942731852075089960) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862875) (lf 140750776959046) (lf 140202833862875) (lf 140202833862875)) (lf 70926889394241)) (node (node (lf 17044242358287) (lf 1144031966183538774) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325179) (lf 9298240000213807661152) (lf 17114325179) (lf 17114325179)) (lf 1071983720075411622) (lf 3440927))) (node (node (node (lf 4630814725) (lf 3309935) (lf 4630814725) (lf 4630814725)) (node (lf 6789194545579406164104) (lf 9372080980121890029592) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15034024080) (lf 129751902421006) (lf 15034024080) (lf 15034024080)) (lf 141303419347121)) (node (node (lf 87420906365063) (lf 878300893853155356) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416622121) (lf 8855301932278463594524) (lf 35737416622121) (lf 35737416622121)) (node (lf 1117010369560772760) (lf 130855037943876) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 8658067549)) (node (node (lf 31337759285257) (lf 1035935128759353396) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416524441) (lf 9150593959243499175976) (lf 12416524441) (lf 12416524441)) (lf 193522637217886) (lf 141304224751809)) (node (node (lf 999903581552459926) (lf 1117024662070427760) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922736) (lf 8707529810309797806088) (lf 140750441922736) (lf 140750441922736)) (lf 1941613) (lf 3424567))) (node (node (node (lf 9597689991) (lf 3539321) (lf 9597689991) (lf 9597689991)) (node (lf 128655344124066) (lf 6420223628153316507676) (lf 128655344124066) (lf 128655344124066)) (node (lf 12544308438262509879364) (lf 7231862348601457147924) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2007157)) (node (node (lf 1204243) (lf 878307491057238046) (lf 1204243) (lf 1204243)) (node (lf 97318390276241) (lf 8265105201110486532124) (lf 97318390276241) (lf 97318390276241)) (node (lf 14967070875) (lf 140752387571806) (lf 14967070875) (lf 14967070875)) (lf 70927023726687)) (node (node (lf 120407194837147) (lf 900827140743299136) (lf 120407194837147) (lf 120407194837147)) (node (lf 3959791645) (lf 9371909854331165917228) (lf 3959791645) (lf 3959791645)) (lf 15369789603) (lf 3252619)) (node (node (lf 55528894341157) (lf 1008892088102420508) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 8781442887394336833544) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 130307900350637) (lf 3195205))) (node (node (node (lf 92919001325703) (lf 107214061830190) (lf 92919001325703) (lf 92919001325703)) (node (lf 15906218149) (lf 8264916049926136627228) (lf 15906218149) (lf 15906218149)) (node (lf 52232641470535) (lf 120956614574106) (lf 52232641470535) (lf 52232641470535)) (lf 16443547861)) (node (node (lf 83418980840616371656237074) (lf 1116999921246863400) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 101167217803412) (lf 9298275991627431346204) (lf 101167217803412) (lf 101167217803412)) (node (lf 139103053766813) (lf 120958090969136) (lf 139103053766813) (lf 139103053766813)) (lf 2105473)) (node (node (lf 6241361947) (lf 1117002671837872200) (lf 6241361947) (lf 6241361947)) (node (lf 1564735) (lf 9298167925027583557696) (lf 1564735) (lf 1564735)) (lf 134705543946405) (lf 3211535)) (node (node (lf 8412490009117514285188) (lf 1116987275252531244) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 963880284776317062) (lf 84671790792716) (lf 963880284776317062) (lf 963880284776317062)) (lf 61030076833839) (lf 3408215))))) (node (node (node (node (node (lf 286725) (lf 3195229) (lf 286725) (lf 286725)) (node (lf 3154452519) (lf 1135006071808557108) (lf 3154452519) (lf 3154452519)) (node (lf 13490512069) (lf 96766418878476) (lf 13490512069) (lf 13490512069)) (lf 132507192090855)) (node (node (lf 6198790635083801870468) (lf 116561319952468) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130303739076749) (lf 9371720694350722990108) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967038151) (lf 107762474844186) (lf 14967038151) (lf 14967038151)) (lf 206716776947828)) (node (node (lf 99516339658901) (lf 878307491996762156) (lf 99516339658901) (lf 99516339658901)) (node (lf 516135) (lf 7895981169550786134046) (lf 516135) (lf 516135)) (node (lf 1008927827197329564) (lf 140749300564016) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 70927023808625)) (node (node (lf 86322065875085) (lf 1026937276360065108) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341807) (lf 9372026958916594040896) (lf 4228341807) (lf 4228341807)) (lf 9003074083391570215076) (lf 3227925))) (node (node (node (lf 873787397950718084) (lf 3424615) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786647049) (lf 1144050654458658936) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 8707854071681992327180) (lf 6375989319) (lf 6375989319)) (lf 70926084186161)) (node (node (lf 774704907479523460) (lf 1008913529116033048) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11745419407) (lf 7822257242551085383708) (lf 11745419407) (lf 11745419407)) (node (lf 15101239449) (lf 107763951239216) (lf 15101239449) (lf 15101239449)) (lf 16980599003)) (node (node (lf 5838725143) (lf 1008913530592428078) (lf 5838725143) (lf 5838725143)) (node (lf 8120705081) (lf 9150449844055423057960) (lf 8120705081) (lf 8120705081)) (node (lf 122610245099679) (lf 140752253354076) (lf 122610245099679) (lf 122610245099679)) (lf 141304359002361)) (node (node (lf 10551816850382935736334) (lf 1135030264486920288) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581121) (lf 9298276031209849946212) (lf 1581121) (lf 1581121)) (lf 7449960547) (lf 3375401))) (node (node (node (lf 10000375941) (lf 3391859) (lf 10000375941) (lf 10000375941)) (node (lf 828759099802157192) (lf 7084261378811794538524) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 6107603027) (lf 90169885884436) (lf 6107603027) (lf 6107603027)) (lf 958547)) (node (node (lf 95668115988614) (lf 963877533110681628) (lf 95668115988614) (lf 95668115988614)) (node (lf 11216124826914795126824) (lf 8265042150715703230492) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6241869907) (lf 129755660517446) (lf 6241869907) (lf 6241869907)) (lf 141304224719085)) (node (node (lf 10268893321) (lf 878307492936286266) (lf 10268893321) (lf 10268893321)) (node (lf 1414197357364863002) (lf 9371972902526925963304) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 1843423) (lf 141303956250817)) (node (node (lf 1306097770557636643) (lf 1144052856904466556) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 581699) (lf 107761266884616) (lf 581699) (lf 581699)) (lf 62129722662957) (lf 3440955))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 3288702989) (lf 8264898035527627112476) (lf 3288702989) (lf 3288702989)) (node (lf 14295916741) (lf 96766955749396) (lf 14295916741) (lf 14295916741)) (lf 8389566565)) (node (node (lf 14161191059) (lf 1026927928028200990) (lf 14161191059) (lf 14161191059)) (node (lf 106114751733905) (lf 8855446047466539712540) (lf 106114751733905) (lf 106114751733905)) (node (lf 68725987057755) (lf 140753327095916) (lf 68725987057755) (lf 68725987057755)) (lf 141304358985967)) (node (node (lf 837756402579759250) (lf 1035935129564659776) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8389140533) (lf 9298276000423524368428) (lf 8389140533) (lf 8389140533)) (lf 59930162520133) (lf 3178761)) (node (node (lf 88255274414894044227608580) (lf 1134992877669023772) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8412670170696942895236) (lf 120955406614536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139104127590573) (lf 3162439)))) (node (node (node (node (lf 286739) (lf 3342685) (lf 286739) (lf 286739)) (node (lf 11745435815) (lf 1008911879311720512) (lf 11745435815) (lf 11745435815)) (node (lf 13490512009) (lf 1146892) (lf 13490512009) (lf 13490512009)) (lf 140203907735727)) (node (node (lf 7379454317793767399558) (lf 126456924602470) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 34637904994319) (lf 7895990175650529263644) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101255893) (lf 122056126218266) (lf 15101255893) (lf 15101255893)) (lf 17249018101)) (node (node (lf 117110136348821) (lf 1008913530458210348) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515671) (lf 9298023791147809767454) (lf 1515671) (lf 1515671)) (node (lf 1826911) (lf 129755526299716) (lf 1826911) (lf 1826911)) (lf 70927023743041)) (node (node (lf 86321998758028) (lf 1135023667417153620) (lf 86321998758028) (lf 86321998758028)) (node (lf 8523341855) (lf 9298167929425630068808) (lf 8523341855) (lf 8523341855)) (lf 1612345298024710182) (lf 3522841))) (node (node (node (lf 2483101701) (lf 3244397) (lf 2483101701) (lf 2483101701)) (node (lf 10920724719606218145800) (lf 8855301930079440338968) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 6375989263) (lf 140746884644876) (lf 6375989263) (lf 6375989263)) (lf 1657395039200706608)) (node (node (lf 94568470126724) (lf 1116999920173121560) (lf 94568470126724) (lf 94568470126724)) (node (lf 16040452239) (lf 9150422815860589019164) (lf 16040452239) (lf 16040452239)) (node (lf 16711950537) (lf 1441840) (lf 16711950537) (lf 16711950537)) (lf 17114816699)) (node (node (lf 10671546515) (lf 1135014320159031342) (lf 10671546515) (lf 10671546515)) (node (lf 12953526453) (lf 9298059825442386935848) (lf 12953526453) (lf 12953526453)) (node (lf 1008928926708973726) (lf 130857722298476) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 141304358969585)) (node (node (lf 105014032031887) (lf 1117018065000661092) (lf 105014032031887) (lf 105014032031887)) (node (lf 8657575985) (lf 9372081028500401651824) (lf 8657575985) (lf 8657575985)) (lf 16846266603) (lf 3440943))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 12550774947) (lf 8264852999531353325596) (lf 12550774947) (lf 12550774947)) (node (lf 14430134419) (lf 120956211920916) (lf 14430134419) (lf 14430134419)) (lf 2056437)) (node (node (lf 97316511015049) (lf 1080971123422527516) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318524526737) (lf 9371846795140289593372) (lf 97318524526737) (lf 97318524526737)) (node (lf 6376087579) (lf 1802332) (lf 6376087579) (lf 6376087579)) (lf 9445872513900345131228)) (node (node (lf 12416393353) (lf 1008913531397734458) (lf 12416393353) (lf 12416393353)) (node (lf 4362559541) (lf 9372026945722454507560) (lf 4362559541) (lf 4362559541)) (lf 17248821469) (lf 9482770506747171700928)) (node (node (lf 1368227) (lf 756690508969213980) (lf 1368227) (lf 1368227)) (node (lf 1859779) (lf 1114120) (lf 1859779) (lf 1859779)) (lf 13429734148749317144620) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315234853) (lf 9150341751067296202780) (lf 7315234853) (lf 7315234853)) (node (lf 16443482325) (lf 108861583835156) (lf 16443482325) (lf 16443482325)) (lf 16980582645)) (node (node (lf 46730922074131) (lf 878300894658461736) (lf 46730922074131) (lf 46730922074131)) (node (lf 7084346957107568115856) (lf 8855464061865049227292) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12839492374438441861204) (lf 8117450188125295378468) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 140204578824415)) (node (node (lf 981886983952621714) (lf 1144021520621748288) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8389042221) (lf 9371846811632964010042) (lf 8389042221) (lf 8389042221)) (lf 13134604253569890156580) (lf 3178765)) (node (node (lf 99517413531813) (lf 774711504548495400) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687899719) (lf 130851011411976) (lf 56630687899719) (lf 56630687899719)) (lf 1135037413930598572) (lf 3195211)))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (node (lf 11745419399) (lf 1144019868133081152) (lf 11745419399) (lf 11745419399)) (node (lf 1646729) (lf 90169349013516) (lf 1646729) (lf 1646729)) (lf 1080995317913796782)) (node (node (lf 221195) (lf 139651064135806) (lf 221195) (lf 221195)) (node (lf 11142328850567594819598) (lf 9150368772665060474908) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101255881) (lf 107763145932836) (lf 15101255881) (lf 15101255881)) (lf 2056315)) (node (node (lf 7822230220957885309074) (lf 1135014320024813612) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 104465954029718) (lf 8486276985408123666472) (lf 104465954029718) (lf 104465954029718)) (node (lf 69825364451359) (lf 122059079008326) (lf 69825364451359) (lf 69825364451359)) (lf 70926889590849)) (node (node (lf 990878240020267148) (lf 1035945575126450262) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114341567) (lf 9372081006510169096264) (lf 17114341567) (lf 17114341567)) (lf 130857387704486) (lf 3293467))) (node (node (node (lf 4630618117) (lf 3162479) (lf 4630618117) (lf 4630618117)) (node (lf 97318121808009) (lf 9371954879332323426328) (lf 97318121808009) (lf 97318121808009)) (node (lf 16174882961) (lf 120955809267726) (lf 16174882961) (lf 16174882961)) (lf 17248952559)) (node (node (lf 9961593105863866925062) (lf 878294296783290396) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1450033) (lf 7822284264148849655836) (lf 1450033) (lf 1450033)) (node (lf 1117015867253227720) (lf 120959433146436) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 2072701)) (node (node (lf 14429642887) (lf 954870335466537012) (lf 14429642887) (lf 14429642887)) (node (lf 12953526441) (lf 8412724196293774934056) (lf 12953526441) (lf 12953526441)) (lf 70925010329693) (lf 141304358772929)) (node (node (lf 122608365592719) (lf 1117019164512288870) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115624272048) (lf 78074452492296) (lf 106115624272048) (lf 106115624272048)) (lf 1958123) (lf 3391797))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (node (lf 128654538801314) (lf 9297870667660967264284) (lf 128654538801314) (lf 128654538801314)) (node (lf 51132995625029) (lf 130851816718356) (lf 51132995625029) (lf 51132995625029)) (lf 2056403)) (node (node (lf 11879456909) (lf 878297595452440606) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783057) (lf 9150539909450900865052) (lf 106114751783057) (lf 106114751783057)) (node (lf 14832853147) (lf 1818718) (lf 14832853147) (lf 14832853147)) (lf 1139548161054703836)) (node (node (lf 85232590957988797898440714) (lf 1116999922454822970) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3959857197) (lf 9298023798844391161900) (lf 3959857197) (lf 3959857197)) (lf 7181492323) (lf 9482761497348356702400)) (node (node (lf 29140078370853) (lf 864776900026302492) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940565910847266882) (lf 7231916385199915925512) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 132507057873125) (lf 3522881))) (node (node (node (lf 9740205143286557491204) (lf 107212988088350) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879686285) (lf 6862963500321660567580) (lf 11879686285) (lf 11879686285)) (node (lf 16443416725) (lf 129752305074196) (lf 16443416725) (lf 16443416725)) (lf 16980549861)) (node (node (lf 46732801187861) (lf 1008913530189774888) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363716797751741415444) (lf 9150666010240467468316) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12839492374438441811996) (lf 8707746005082144538672) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 1153061709118423230)) (node (node (lf 51129237069845) (lf 1026930679290298440) (lf 51129237069845) (lf 51129237069845)) (node (lf 11658900736126495326236) (lf 9371846814931498893376) (lf 11658900736126495326236) (lf 11658900736126495326236)) (lf 134706081079493) (lf 3293453)) (node (node (lf 125906229502117) (lf 1008900884195442732) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 6493920523659648335884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 69826572574823) (lf 3391829)))) (node (node (node (node (lf 1597575) (lf 3391845) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 1117024658647875696) (lf 1384489) (lf 1384489)) (node (lf 1794243) (lf 107761535320076) (lf 1794243) (lf 1794243)) (lf 1974385)) (node (node (lf 1206988891270258698) (lf 878307490654584856) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 16040468655) (lf 7084360458003596869660) (lf 16040468655) (lf 16040468655)) (node (lf 14430052505) (lf 1343524) (lf 14430052505) (lf 14430052505)) (lf 8523833435)) (node (node (lf 2080579607) (lf 878307492130979886) (lf 2080579607) (lf 2080579607)) (node (lf 3825639449) (lf 8412526037910170271784) (lf 3825639449) (lf 3825639449)) (node (lf 123710025195679) (lf 122060555403356) (lf 123710025195679) (lf 123710025195679)) (lf 70926621089889)) (node (node (lf 52228882915351) (lf 1026943873429831776) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819226783) (lf 9372026976508780085344) (lf 12819226783) (lf 12819226783)) (lf 1925227) (lf 3457315))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (node (lf 828759099802173604) (lf 6198817663272125448220) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 16107765904) (lf 130851414065166) (lf 16107765904) (lf 16107765904)) (lf 16175177905)) (node (node (lf 96217938927759) (lf 878304192388087836) (lf 96217938927759) (lf 96217938927759)) (node (lf 62125695688745) (lf 9150449837458353291292) (lf 62125695688745) (lf 62125695688745)) (node (lf 1117015867253129368) (lf 140750642741316) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 8389501021)) (node (node (lf 1261038683667218452) (lf 1080971125033140276) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 16711622825) (lf 9298167911833444024360) (lf 16711622825) (lf 16711622825)) (lf 193522637217884) (lf 141304224686305)) (node (node (lf 999903581552459918) (lf 1135039060579942512) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231119024) (lf 6493947543058389352456) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 62129722712165) (lf 3473719))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 6862945485923151052828) (lf 1417261) (lf 1417261)) (node (lf 12544200348022960848916) (lf 8117306064141126238228) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 8389599349)) (node (node (lf 1812111379) (lf 900827138461597726) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833321) (lf 9150548916650155622428) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698569883) (lf 1933420) (lf 14698569883) (lf 14698569883)) (lf 14093889002893577404510)) (node (node (lf 120409073885339) (lf 954870336271843392) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389091373) (lf 9371954890327439704108) (lf 8389091373) (lf 8389091373)) (lf 15772475619) (lf 3326211)) (node (node (lf 88253503491431971867082756) (lf 1026906486611935260) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940565910645915652) (lf 8117450172732132589576) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 139104127639725) (lf 3227973))) (node (node (node (lf 92919001391241) (lf 107214464483380) (lf 92919001391241) (lf 92919001391241)) (node (lf 15906218125) (lf 8412490002516081475612) (lf 15906218125) (lf 15906218125)) (node (lf 1540282755446358038) (lf 1261594) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 16443547829)) (node (node (lf 83418980840616371454885892) (lf 1135014319756378152) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134152768102564) (lf 9372062967922403770396) (lf 134152768102564) (lf 134152768102564)) (node (lf 139103322218709) (lf 8707854091473201627184) (lf 139103322218709) (lf 139103322218709)) (lf 70927023841401)) (node (node (lf 1946329101) (lf 1135017070347386952) (lf 1946329101) (lf 1946329101)) (node (lf 4362592315) (lf 9371954901322555981888) (lf 4362592315) (lf 4362592315)) (lf 1099008066820260036) (lf 3244303)) (node (node (lf 8412526037914533249156) (lf 1135001673762045996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035937878814244998) (lf 8117261023746805940236) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 69826438291503) (lf 3424599))))) (node (node (node (node (node (lf 155655) (lf 3244381) (lf 155655) (lf 155655)) (node (lf 6912548903) (lf 864793392700719162) (lf 6912548903) (lf 6912548903)) (node (lf 110514274869385) (lf 107761535320076) (lf 110514274869385) (lf 110514274869385)) (lf 140203907735787)) (node (node (lf 7379382255801213173892) (lf 117660831580246) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062946280693858444) (lf 6862972507520915324956) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14967038103) (lf 108861986488346) (lf 14967038103) (lf 14967038103)) (lf 1693423836756607032)) (node (node (lf 117108525703317) (lf 900827139401121836) (lf 117108525703317) (lf 117108525703317)) (node (lf 1396149973103722518) (lf 8264916051025648255006) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1135030266232520860) (lf 108864805060676) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 70927023808609)) (node (node (lf 121506572230805) (lf 1035944475614822484) (lf 121506572230805) (lf 121506572230805)) (node (lf 8523341883) (lf 9298276011418640646208) (lf 8523341883) (lf 8523341883)) (lf 1099008066820014244) (lf 3277077))) (node (node (node (lf 1089541) (lf 3457383) (lf 1089541) (lf 1089541)) (node (lf 31339370061833) (lf 1144052853481914492) (lf 31339370061833) (lf 31339370061833)) (node (lf 7449731143) (lf 122055186694156) (lf 7449731143) (lf 7449731143)) (lf 1657395039200723052)) (node (node (lf 85771571798148) (lf 1026927927625547800) (lf 85771571798148) (lf 85771571798148)) (node (lf 16040452263) (lf 8264979100320919928860) (lf 16040452263) (lf 16040452263)) (node (lf 16711852233) (lf 108863462883376) (lf 16711852233) (lf 16711852233)) (lf 16980598971)) (node (node (lf 10671562903) (lf 1026927929101942830) (lf 10671562903) (lf 10671562903)) (node (lf 3825541145) (lf 9298023796645367906344) (lf 3825541145) (lf 3825541145)) (node (lf 140202699612319) (lf 129757271130206) (lf 140202699612319) (lf 140202699612319)) (lf 141304359002353)) (node (node (lf 10551960982613777399830) (lf 1144037463741677664) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592305) (lf 9372081021903331885156) (lf 4362592305) (lf 4362592305)) (lf 8255299691) (lf 3424553))) (node (node (node (lf 11074117765) (lf 3424627) (lf 11074117765) (lf 11074117765)) (node (lf 11745468579) (lf 7379409283991684235292) (lf 11745468579) (lf 11745468579)) (node (lf 14430150867) (lf 96766955749396) (lf 14430150867) (lf 14430150867)) (lf 1007715)) (node (node (lf 79724190736521) (lf 1008913529384468508) (lf 79724190736521) (lf 79724190736521)) (node (lf 11216124835161333678124) (lf 8412616103305648078876) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8255152219) (lf 130855172161606) (lf 8255152219) (lf 8255152219)) (lf 141304224719069)) (node (node (lf 101715094446217) (lf 900827140340645946) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325083) (lf 9298194933431208296488) (lf 12819325083) (lf 12819325083)) (lf 17248821471) (lf 141303956119745)) (node (node (lf 11208532131) (lf 702645114417414168) (lf 11208532131) (lf 11208532131)) (node (lf 1614019) (lf 108860778528776) (lf 1614019) (lf 1614019)) (lf 68727060930605) (lf 3277117))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (node (lf 7315267629) (lf 8412471988117571960860) (lf 7315267629) (lf 7315267629)) (node (lf 14295916693) (lf 8707655917696434176020) (lf 14295916693) (lf 14295916693)) (lf 8389566549)) (node (node (lf 14161240211) (lf 1135014319085289502) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607913) (lf 9150593952646429409308) (lf 132504104607913) (lf 132504104607913)) (node (lf 68725987057749) (lf 140753461313646) (lf 68725987057749) (lf 68725987057749)) (lf 141304358985951)) (node (node (lf 981871590655615122) (lf 1080971125838446656) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362444829) (lf 9372080991117006307372) (lf 4362444829) (lf 4362444829)) (lf 64328745918533) (lf 3211529)) (node (node (lf 99517145063587) (lf 1144000076923781148) (lf 99517145063587) (lf 99517145063587)) (node (lf 1026937276495052932) (lf 9445723832432693313544) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1135039063399416036) (lf 3211591)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162463) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 1080969473349779520) (lf 15503532199) (lf 15503532199)) (node (lf 1646789) (lf 129751768203276) (lf 1646789) (lf 1646789)) (lf 140203773485231)) (node (node (lf 7379454317793767399556) (lf 131954482741360) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 61026184060943) (lf 8264925057125391384604) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430150857) (lf 129752707727386) (lf 14430150857) (lf 14430150857)) (lf 16712114361)) (node (node (lf 117110136283269) (lf 1026927928967725100) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564839) (lf 9298185920734395400222) (lf 1564839) (lf 1564839)) (node (lf 69825498701911) (lf 130855037943876) (lf 69825498701911) (lf 69825498701911)) (lf 70927023611969)) (node (node (lf 990878240020267148) (lf 1144030866671910996) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575611) (lf 9371954905720602493000) (lf 12953575611) (lf 12953575611)) (lf 131407143526599) (lf 3162395))) (node (node (node (lf 4630585349) (lf 3260781) (lf 4630585349) (lf 4630585349)) (node (lf 97318121824421) (lf 9298023787849274884120) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449731087) (lf 1163278) (lf 7449731087) (lf 7449731087)) (lf 141303419363565)) (node (node (lf 1171471) (lf 1135014318682636312) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 9297996768450533867548) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101141145) (lf 129754184122416) (lf 15101141145) (lf 15101141145)) (lf 16846250171)) (node (node (lf 14429642899) (lf 878304193998700596) (lf 14429642899) (lf 14429642899)) (node (lf 12416622761) (lf 8265096200508301541416) (lf 12416622761) (lf 12416622761)) (node (lf 1144037465621479582) (lf 140753461313646) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 141304358969569)) (node (node (lf 122606218076303) (lf 1135032463510175844) (lf 122606218076303) (lf 122606218076303)) (node (lf 11806492703664705568816) (lf 9372081032898448162936) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 1941739) (lf 3178801))) (node (node (node (lf 13221798021) (lf 3375481) (lf 13221798021) (lf 13221798021)) (node (lf 15772115117) (lf 8412426952121298173980) (lf 15772115117) (lf 15772115117)) (node (lf 14698569875) (lf 122055723565076) (lf 14698569875) (lf 14698569875)) (lf 2007267)) (node (node (lf 9731956873) (lf 1116999920441557020) (lf 9731956873) (lf 9731956873)) (node (lf 106114751783081) (lf 8265096193911231774748) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967087323) (lf 129757136912476) (lf 14967087323) (lf 14967087323)) (lf 1153060609606975724)) (node (node (lf 828746454143238280) (lf 1026927929907249210) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362559533) (lf 9298275998224501112872) (lf 4362559533) (lf 4362559533)) (lf 17248821469) (lf 9482770506747171569856)) (node (node (lf 1859747) (lf 774704907478728732) (lf 1859747) (lf 1859747)) (node (lf 1613893) (lf 129751499767816) (lf 1613893) (lf 1613893)) (lf 13429788193594314407980) (lf 3375425))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 9297915703657241051164) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832803989) (lf 8707754996888236507156) (lf 14832803989) (lf 14832803989)) (lf 16712114405)) (node (node (lf 29139004497941) (lf 878307491728326696) (lf 29139004497941) (lf 29139004497941)) (node (lf 8855234388183685070992) (lf 9150611967044938924060) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12839366271999406669852) (lf 8781532974780047196196) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 140203773386943)) (node (node (lf 1286173) (lf 954873085252239432) (lf 1286173) (lf 1286173)) (node (lf 8389042205) (lf 8265042170506912530496) (lf 8389042205) (lf 8389042205)) (lf 130307497681093) (lf 3195149)) (node (node (lf 125905692598437) (lf 1026913083681701928) (lf 125905692598437) (lf 125905692598437)) (node (lf 56629748359175) (lf 78074720927756) (lf 56629748359175) (lf 56629748359175)) (lf 1135039063399366828) (lf 3244363)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 1135030261064368224) (lf 15503581351) (lf 15503581351)) (node (lf 876623) (lf 8707601870102859120652) (lf 876623) (lf 876623)) (lf 1144046262788374702)) (node (node (lf 1155085) (lf 878287699444989976) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 9297942725255005323292) (lf 11879702695) (lf 11879702695)) (node (lf 16711950551) (lf 108862657576996) (lf 16711950551) (lf 16711950551)) (lf 8523849851)) (node (node (lf 7822230218758660702340) (lf 1144021519279570988) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515577) (lf 9371720700947792756776) (lf 1515577) (lf 1515577)) (node (lf 69825364418591) (lf 129755660517446) (lf 69825364418591) (lf 69825364418591)) (lf 70926889525345)) (node (node (lf 120956816359564) (lf 1080981571400237142) (lf 120956816359564) (lf 120956816359564)) (node (lf 12819325103) (lf 8855464092651374805076) (lf 12819325103) (lf 12819325103)) (lf 127008761233574) (lf 3326235))) (node (node (node (lf 2483200005) (lf 3211631) (lf 2483200005) (lf 2483200005)) (node (lf 101716168319113) (lf 9298239960631389061144) (lf 101716168319113) (lf 101716168319113)) (node (lf 16175079569) (lf 9445723835731228196878) (lf 16175079569) (lf 16175079569)) (lf 16175194289)) (node (node (lf 9961593105864873598986) (lf 878296495806578716) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 26941189365801) (lf 8265006121918684200988) (lf 26941189365801) (lf 26941189365801)) (node (lf 1008923978503880856) (lf 122058944790596) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 70926889492573)) (node (node (lf 1253401) (lf 1008913530995081268) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 8486511172588747358248) (lf 12953526425) (lf 12953526425)) (lf 1585337444088922204) (lf 141304224751857)) (node (node (lf 855771350710796430) (lf 1135033563021803622) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620231119024) (lf 81372987424776) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1925347) (lf 3424565))) (node (node (node (lf 1543626759) (lf 3473785) (lf 1543626759) (lf 1543626759)) (node (lf 128655344124076) (lf 9371657643955939688476) (lf 128655344124076) (lf 128655344124076)) (node (lf 64327672045637) (lf 140747421515796) (lf 64327672045637) (lf 64327672045637)) (lf 1859795)) (node (node (lf 11879456905) (lf 878300893987373086) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607919) (lf 9298113862040845713436) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967070931) (lf 129757271130206) (lf 14967070931) (lf 14967070931)) (lf 1153060609204256988)) (node (node (lf 85232590957989897410068490) (lf 1135014320964337722) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3959857181) (lf 9371810775139363586092) (lf 3959857181) (lf 3959857181)) (lf 15504023779) (lf 3162371)) (node (node (lf 55528357437477) (lf 900805697045331996) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953868501719538221060) (lf 7305703361494888349704) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 139104396091627) (lf 3547567))) (node (node (node (lf 9740205152082650513412) (lf 107213659177000) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15906250925) (lf 7379472334386467536924) (lf 15906250925) (lf 15906250925)) (node (lf 9003002017000365523092) (lf 130851816718356) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980549845)) (node (node (lf 83417800140907063963435012) (lf 1026927928699289640) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973625493) (lf 9298239962830412316700) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709890978005) (lf 108863462883376) (lf 123709890978005) (lf 123709890978005)) (lf 1153061708313116862)) (node (node (lf 1946378253) (lf 1035937878545055816) (lf 1946378253) (lf 1946378253)) (node (lf 11658900732827557789724) (lf 8855446067257749012544) (lf 11658900732827557789724) (lf 11658900732827557789724)) (lf 134706081079461) (lf 3326221)) (node (node (lf 6641602578041397330052) (lf 1026915282704957484) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821735768159698950) (lf 8117234002149041668108) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129856897071) (lf 3490133)))) (node (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 1135039057157390448) (lf 26940786663461) (lf 26940786663461)) (node (lf 1925315) (lf 108861046964236) (lf 1925315) (lf 1925315)) (lf 70926084202605)) (node (node (lf 9887652997285959254020) (lf 900827138058944536) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318524477583) (lf 9297969746852769595420) (lf 97318524477583) (lf 97318524477583)) (node (lf 16711868569) (lf 129753378816036) (lf 16711868569) (lf 16711868569)) (lf 8523833403)) (node (node (lf 5838675991) (lf 900827139535339566) (lf 5838675991) (lf 5838675991)) (node (lf 8120639541) (lf 9297996775047603634216) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862871) (lf 9445732885811436437596) (lf 140202833862871) (lf 140202833862871)) (lf 70926621089857)) (node (node (lf 34636696870927) (lf 1035951072684589152) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325167) (lf 9298276029010826690656) (lf 17114325167) (lf 17114325167)) (lf 7449976939) (lf 3195173))) (node (node (node (lf 10000343173) (lf 3441009) (lf 10000343173) (lf 10000343173)) (node (lf 792726454291169416) (lf 6346391615862070296604) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16107962512) (lf 140747018862606) (lf 16107962512) (lf 16107962512)) (lf 17248952497)) (node (node (lf 86871083442310) (lf 878307490923020316) (lf 86871083442310) (lf 86871083442310)) (node (lf 62126769446959) (lf 9298023790048298139676) (lf 62126769446959) (lf 62126769446959)) (node (lf 1117015867118911640) (lf 120959567364166) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 141304224768237)) (node (node (lf 10330428896601853558792) (lf 1116999922052169780) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711622809) (lf 9371954888128416448552) (lf 16711622809) (lf 16711622809)) (lf 15101321437) (lf 141304224686273)) (node (node (lf 999903581552427150) (lf 1144046259834699888) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140750441873584) (lf 84671522357256) (lf 140750441873584) (lf 140750441873584)) (lf 68727060930667) (lf 3522871))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 3288703013) (lf 7084306414808068325404) (lf 3288703013) (lf 3288703013)) (node (lf 12544308438262509879316) (lf 8191093040436098662420) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8121131109)) (node (node (lf 1812127763) (lf 954870333990141982) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 9298122869240100470812) (lf 106114751766673) (lf 106114751766673)) (node (lf 16846119067) (lf 1949806) (lf 16846119067) (lf 16846119067)) (lf 14093889002893577404478)) (node (node (lf 102815008776339) (lf 963877535526600768) (lf 102815008776339) (lf 102815008776339)) (node (lf 8389091357) (lf 9150666019036560490540) (lf 8389091357) (lf 8389091357)) (lf 15504007331) (lf 3514795)) (node (node (lf 88255274414894044227608610) (lf 1035913685866692636) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1026937276696404162) (lf 107761266884616) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 139104396091621) (lf 3260741))) (node (node (node (lf 110511187435657) (lf 107214867136570) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390243469) (lf 8855211860285916020764) (lf 97318390243469) (lf 97318390243469)) (node (lf 1540278906820018198) (lf 129752707727386) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 16443416757)) (node (node (lf 83418980840616371656237060) (lf 1144021519011135528) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134152768102548) (lf 9372080982320913285148) (lf 134152768102548) (lf 134152768102548)) (node (lf 139103322218653) (lf 122057602613296) (lf 139103322218653) (lf 139103322218653)) (lf 70927023841393)) (node (node (lf 51129237020685) (lf 1144024269602144328) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362592303) (lf 9298185939426093072448) (lf 4362592303) (lf 4362592303)) (lf 1099008066820260004) (lf 3293455)) (node (node (lf 8412526040113556504708) (lf 1144008873016803372) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 8191048000041778364428) (lf 1646665) (lf 1646665)) (lf 110620845065368920025317422) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p26911 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5ec5ff4c8982ee060c6444ecb8d561bd2764c6bd0b9d3b1e63a84591a193b1615483149d87016c01f80849d831bac158861688d3141c28286a70cee11a275bc3931d6e06fa75fc39906953af615680c497f73af40c1817b17f53af6604817718f53aee35a83749d730ab42da82549d6f0c341da4eb58d721af46694eb3887610f42a486409d630bc408b4eaf8b721962756c2791d57072412c482590aa2092752c0111d4939b629f8e6c908b21143254ea9808a061407181189d4f006c0fd4ea5803607da74bc2ad0b6a3a5a234c46916e33a8432c4a0b96e210dc2188a0a96e3283c2198b709cc306bc730478390be1e0a3c2c84d0f091e3e3c7885d0fb11ff642a87fc9d4707240fe4ea1879a16dc2114e9d8b723a7274fc05b019e02fa74ec5b70cb13a6e1568e6e9cd31ba47344e998b6616c432c4e9784b6006c0624e958686096a749c32d07693a461e3804308260f8a747c01b04b537d60fe82f70629150e26785431bea14ba746c13702253a2e26d81689d13073c12d4e878c9e194c36a4e73808e39ca742c3cd0cb13a0e2da82791b793a060e482529cff0cdc1da4e7d8a6a13c273dc335076d39e617b81169cef108412d4da384f2368a73ac05b019e03023e3c8390f8d1dde3e687769ce709e40564e718b6a395e12d8e5704ad201642f88049cdf16d430b4e6d88de1412735c5b5084539a62a3852e8a87133c37485430a5d399e33b86ce9ccb04943fc46d781c61b5a731c5b504b5398607184db02cd397e014809a9cbb06d41cf80c49cb707240124e59805201da3c9c8390f25395e0e482869cab072412d4e53839207ea728c02904d2393e724809a9c9b1af413881830b9e351404e4e4b9062202a724cd450b9d391e3aa860d0e9d391615680c08f6720443d94e1f806a387a721c2071a613906018809f1a8a1732418c811106138fe02783e49c7b108429646078c0e108a3dcc39b0f7138ee35386ce9c730cf41214e378d2e1bfc2fc86de9c6b0414719c33105fd38c631a843e8ef31de442e87648fe71fcc20d4769909a1da26fecdfd10c520ae42f882a9c5f0e5439983bc9c5b0c3418481b69c5721944314e29867a1a4a713c4cd0342054a712ce1d0135388e3bd87db90be1f6a710c1531a921db270fc09907ae38763bb87cd0fc5386e3f4884d0ef938660a480868f6f21543db47c190ca1f0270bc20f0b2d385628f86f50622122a709c4850a59384623186589c1f0cf46e64e0d8caa1b42700c39f0c2937ae33a8dea9b370cd41ca82e7076d1fe63308d430d1237f43fc4d579c0207ea3cdc229060e355c3d241a7834e0c1c6cd879a97fb06045fe4e0b840a37ca704c8510feb21843fa4e079bee04fa702c32d1c0719e417f4e018bbe1b4a6ffc0711bb137f6432884e9be70ca46f947a990861ea26fdc5e30da5214e42a88529bf319d43684df78ebe21626fac6a10d9d37ce1168df18d1237be3d4884310ad37b619682fe9bd7177c36747b58f6a21420dec3a1036d06e60dc8311037937a633a85df0afa194c36647d58cf21b423b0c7610fa9379e1ca83bc9bcb152c28248279086209a6f1c66f1bba0c2c3494de18ce60ccc3494ddf9b8a1e226eec5570b2d376e30485989bb30fb45f147b590c21ed23dcc6ad0de91d8e3b187b9060d375e3e887a790aa1e9a410c865104137560388bb89ba704f46e8c3071aae1e226adc4431ab6350a6e7c2170c1616626e6c66d0d25210642188408f1705e4626475f8ebe1e2a6e5c6ad0cb137062a98dc09b9305240454dc7904221943d24dc590ca1fe26e1c6a10de537061f6858c9b7f16bc6dec1c904a91e1e41c87868daf13540b346d38dae19343694dbb8ca615fa6dcc6770da91f3e1bf8587875e0c1c6ab87ce8b03084c2af8594877f1604327858687770efc18483ba9b6f2df45ce871f17410906184830f048136d65c08ba90e062eaa6d9c0e302cd36c602480a69b5f19ec2be4dad8e6a0e5437a4dab8676090a6d4c045014d0ec61d983b10629369e24283fa9b4b0a146d1c047015120b641687dd909a1f726d0c30f076d367e022818b014d367602483e29b3721543dd43fd87920ff26ccc0490151091613f80a8847f08fc18582449b2f085c6cac5570b29364e0198261013636461628d8f8ede217c3d84d8d853a18523adc09b0ee21d6c3ee83d89b170cb41dc4d898ee6361e41c88089b0b0f0c2b483d89b070f0c2b4803b07b1360633a86589aff16bc2114d7d8b52108a6bdc1cf0cb135e613e85e89aef18f421f47a390221e8a6bac4d70cb135ce31885a90bd135c614780b49adf15fc31885949adb136c21141e18066078404d4d6b8d7a174204dc091013535a600a8d6381aa358a6b3c03b044a100402a80769acb09f405440b5812602d26b1c2750151358614d80c09abf0cdc1de4d5d88fa356e32587fb10c221123f2c85d0fc9356631085cc9aaf21943dc4d55846a02226a9c023002a0f8a6a8c0590169353e318843c9a830e843508d409a9b1db46a5c85d0ef1352642e878e9a8f1e4442f877a9a8b20c4408877483c307843d0c771109a1e8240bc819102d350e221847c9a83148439486f483e70e6c356834a83d307a40f980249a7f0e041d746118c2234f610b859a9a7717dc10482929a73083c2ca4d37891604ac25f4d358146065a699c2db01460a1a698c5530b15) (q (ReplayFast.packedGroup 6 0x3f9e26f84dd1fcb15bc2ba86589fc71dec415814c9fc316e42114fdf8bfe20ec3bf4fdd880a3b627edc56902993f6629f85029faf167c260879c9ab30c540a38ec2829b167c6ac40cd80b603320a2c14d028a0c527b1c5af1ec53f562678d7e9fa710ac3ce429f817e0a7c0604fd187a2258a762c2a51d890a7e1ce829e819b03346b04fcf830e038c0b54fcd8ece1dbc7104ee58a9a140a73cc14b1cf1371e031806506291fde0d68ee48c971fdc32547fb840e371c721447d888611f422f87f50ff53f2e00d81fc9f933a646b64fc78296050c18a4fc580960bf27e1c3c91af9372601f8dc89f8301ac18a4fbf81c600fc237814902253ef624084509f7702cc6a680989f730a1c4fb4f0183923c027dbc5a91ad93ed602980749f673e4c04c4fb18b6a35b27d7c25504b23eb61068fab872e0aca7d4c53509d93e9e142804701593e9613e80ac9f4738747204fa18f0e1dca7cfc26101353e760e785609033068440c4f919f2235427cdc29704a93e6621681a1016d3e5e088867f02253e5623781149f2738741ec4f918ef61dbc04d4f8f8b5a3e362d586589f170444089867f05f93e2606e81710fad3e1e0e785829f0b07dc0fd857705fd3e0e1f982890b1218527c0c5ad0b563d127bfc3c708453df626f834902d53dee10e80769ef309dc2f44f65885a3d9277dc5791d99386e77d82fe82370fcc70d8d50822b046c00981149eef134c26a834a9eeb16bc13b82549ed715dc2b88f6a9ee7137432c4f719046203c2b54ed18d961b0c7718ed10cb13dbe02581fb003e044a7b6c1cb0fca15842c483f29ed73b8c28385050d8638427a5c5a905023d2a7b4c2611ace3b5c72f4f6782fe11644214f65834202ca7b1c3c71ebb0f8c76c8f5d08453d8636485e69ebf11641eb4f5d89b215bc7a24f5b865e0bfa6ccc2831b313d663b6809e9eaf1d543a98f558d421be27a9c39b0d5a1be23f5c56b103a1faa7a8c7250da13d3e41383069e9b0a24162447388e60f9a7a5c6330bd13c5e2178f169e930f0c02a8401001e1f8c1eb4f47899a1fcc3cb81529e8b119423886589e871ddc04c4f4187e20f5c3f287d89e7f0a246df4f3d872e0d2a6bdc15d09ba137c6bd82589e7715d42f6867707cd3ce633b86d09e6f011c13f80a49e6b03740ba81529e671ac475f4131825a04c40124f319a9602ca797c6b70c4a174a42ec56510b93cb62e084f29ddf09d47774f2b8382398a794c51107ed3c9e2398ed89e4b19ec2bf4f238d6e18942e74f21890a0fe274ac1c11d293c7e20083d69e3b011c13c80a49e3709d40524f1984ea366278bc0531ae13c5640888229e270a6418a4f118c3614c42c4847907ed3c3e14d80c29e1b130c3f94ef982fe00c404f4e5b883213c22bdc5730af61962720c45907b9389e26480dd02a9388601480989c3f133440c4d6f80a602ca432c2691cbd218602980b490bf019c062485d838a0c1a42ac28f1aa121360d087d7000e02ca425c59f051e1802424c0530eda352c05a484780c20f2472d484586863a5a3cdc0290f35210e0488e1e906b0244720475b806a1d6a40fc5571add20660188e208fdb0f0c77c47d7812a389a3c5c1710f150f5e1e183d687b70f0c1ed43dd87860f721eac3c307a90f661e183d887ef0f141fb4157812a055a0aac09502a90fd61e283f487e70f141f94153812a054a05bc093016d02e604980b88167024c05943f1878a0fc204cc09101310276048809c813f024404f478d8fae1e323e6c8550fd91d7642a875c801f1f3400747cb8f9a1f2a3cbc7cd0f2d1e063e687808f77217c3dd479f90be1e7a3ffc8190ffd1fde40c87f6838b210c0e2481d9086207a408c8611089203e430881c8f8721843e147ab90ca1eaa3ccc8650f311f2640887c88eb321343ac47e9909a1fa23cec85d0f391d5e42e87568fe3217441a47ef90ba203a325c84b0c951fb6423864a8fd72124325441b8fe2106a3dec7ef08351eee3f6841a8f3b1fac20d43078f7a0c1a3aec7bb060d07163ce81c4801f1d7400747598eb2003a3abc757001d354621480931aa13c2e02183e29c6f0e2c71b4e3f878e38fa6cdc7331b350fe61e483f888a30f2c22843fb87920fea2b0c3cd0ac10f7e1e383de87cf0f1c1f343e5878e0f921f1c3c707c53c2639b8e0e9b7f09ec6df4d9d878e3672783c4530a093c160338d609c4302440b880dd1c42027a126c01f049a05aa781c2731b793c0613981fa9dc7134c7714e5b8082396a77fc55b00490a7e14f83149077204441d4efd8db618021f0c043078e11ac20983e09df7012c0fd4ef9806a09bc2b4875a9def1a9c12c405f80ba017c18a4ef58b3e18023cdce5900ea0c9c3cd4dc79b8e08a2779c82d0b991dae01e80a6811f1f343b5408d811a00440474ef1878e11ac02783e09ddf16d414e82549ddb153c21f4eeb8d7a13c2100c0551cb107e6100801503f10abe03282af01813ba633a86d49dcf0cb419b81109dcb06ac18a4ee389a219623dfc3070fae1efa3c8c85f0f213b8619a83b49dbf11d432c4e898b6e3a2276ec31500ca0a940624edb8cda1b3a76cc3c707c13b5e3b3876f90be1dba76ac1ef047d3b4e2a2843e9da30f2c2114ecf8a8a10e2766c3c7009e0f8a41cc96112da1c1c4b44809901220e43ef4c89899e1412431c86310ca204c29d4c21803202fa5ffcc891842) (ReplayFast.packedGroup 6 0x205c29d5109885e44223d0c7a103c5451e1cf9024a28b1a7c3704fcd8052014c7e68076a12b18cc84a51438ac63eca8a0c69f0a261b8289fc3930771375e1908dd7045144f619982fea2770ccc33982fc9f0710a47c151398f8e1dca89bc67f021a37b289ac7a7045144ce71587a4a2631da4039512f91120092896c3390e62379a82cc39d20b144ae1638d8f013d43ee06990faa25311bc25b4e19807e3862893c2170565420e3378e288faf06843eb8d47210544961628321058d448e0c480ac9f3f00cc7cf511d899e4472890c54b0875447e11282610591037e06f811d02a544762a0852ea23706146d451199e2e0a3c3d7509d885a42723d7c7af0589445e0658da2a22b107c30d511386620bea888c5b50c35442688480b4a18b21841028053016600a403a811d07124312887c2a3206143be13a90eea0d70f24835510d82920232885d01100e93a9e0088ea6a2131dfc41d86008b03006c2c083fca20f010478051058b2616643298e891d420c3c26d834aa207102c880c06107f943fe2ab8592a1fb016c06050fb807a02a287cc1890ed515de6c4809c8ae315dc2b8865885eb0c7c17a50f78d7a167c72450f5840e154c2c650f380ce163c1fe50e9885243a2755c27b1d5543c62cf85a70fd53e0e02c8d4b0fca3e0c05a50ef81920a6c0548011018143b606a8244a1af151421d502f882a00f4069902f21ad43ae01a83d69e2b154c2d18f151a6143a63f28d4b00b2415c059847920d9439e2a58438a1cb152c871c4090875438602a83f2a1bf150421d50dd84d2026a783cee30a0520260b78f0689db0f5c40484eca1b71f8441885caa1b3154422050d78816034c21d4f4389e23d0c40650d58cae193c2ab83e308ed434e0738450a0cf419c04f4645879210146d343d58fba0f52230d06701391176230864508b940a618e9028a1a304946a150cf89ce199c23050cd8d2e1b727e0c0691f813f1608a80e30ce60ccc7e28112a02f062480b50cb80fa0cec0a750c98c3a10e2863c4cf0a5539ee1728e7aa18b0c9c6e950c382ee21321f3c04907cd430620a8149097d42fe69b84b4a17b01542008074a177109c1f850b98d96337285bcdf1045142d67518286a1670bac1dd445f8886117a858c393215542be1e48422a15b019c1fd4ab595662ad41e88ab8a1570cdc1dc50a987a23432407c80f10a1429e20283de9f9700447e547b58f6a0bd2852c2df0775428e02581172143007c0fe509f8852415a84ec1a11add426e135809e93bb275c4ec83d113b942661ca83b8a12f198434350958502409a3c9c0dd00621e4c0aa4c1b99d6306a02fc05f0049424e01a809aa1230a9c1558314909b35246a5842d10993ece01a8fb2a11f04bc01247938f261dcc04f4ceb84ca09ac675508d84be305a845c4a70ea9305660a8569185142261ce83991cc5421e2368ee2a10b38ac409508380b210a405c5081884218bc2f34ff38cc63fca83fc853107d41f601a8e2507ad2f5e02c805317ad41ee0298076982709b4609507980d20ff23adc3c30eb53e667cc90779a8e1f5a83ac76d013541ce1e48ff51b4e019c06c50718c6a10e2798c0531e621db2837c2690c42173a836c1990a5941ae0338da6a0d305fc82590679b1213ba832c49107f5418e02c83f2a0c3032c053505f8842058c12d505d868e0d24379505b8d4e3afa82cc087011208340a2483d8eee20f2724ce49013d415e02c83f0a0ab012476c4f3589923cd2829c3ad1619414640484f28f971f2c40647978f2e2032827c80909dd4136014805310c202cc72c80750712047415b82050f35412e018817f0131412602a83f0a08f00d404c4f2d878600d422c817f01321db43b887730f3a1f746c38f2d07b94116008801909aa0624211816b049e02b2821cde103ed410632f8684a07f182c81ec2170b2937ce0388df29b5b1a8428fc51f1b59084601282110629375e6eb83ae8d4b1a8c3528422a07702f40df503987161b7a81bc5b51e0540d63318688a0670e3c1a5503180ce0302817c06107f61264043502d9d6a3372815c6070de540a6079813c9d7f056475f50278b5217aa812c6a10de9401606a80aa9cfb130c73e4d8581260684266900501651f9e3b8876f0fba36143f383d8a047133c21146c39dc61b0c2815021806609bc04d427f84fe02b27c6c4511f19407e78a858aa03b141428584c10d6a406e3ce88290b9d091602382448ff738f429583a10de51f9e02a87670fce01d403b83f3064e1fea262c055098613127f6cfed1b65406621085e8a02f1354282501588421412809c045031602b2808cf310ec9106e20d900f9b0e13b27c6c5ef0bd21a8c7c64f4781ba3d1a806c03101351ebe6a587aea0170064045500989b606fa803c5a90c2d40163c087f29c4700bc21484011ade388c1ec4ff98cfa3fe2801c14b02254006012810303fd3ffe0478076836706cc05f4fe189b23f827fec4d909ae3f927fdc03b0ad20f72746c059085202ca6aec48907f5131e01783d71d1a01d2262c4c7098a00bc20083f100ea047c6ae4e8d88a63a326aec3d707b20fc41f984570aa63572736c4cf031639b27fcc1f505f93fde14780b69feb01841e4840d1b4d35c62178d709fe70c7c3434ff18a0e141433b86a30cb13fbe356839b0de53fb61cc816a9ebf00e47af4feb850602a27f4c5b91e89))) (q (q (ReplayFast.packedGroup 6 0x192a93ec7ed193949ee2a8843ea4f3151493bc409087139be14e8e6ea4eb1f94048859f084e471c262847ca4e738ac370527184e60a6c75380c0a4df492c3f3526d86720ee2935c127029d49a61c18dd6a4cf1ad48e5524f8d72493a85bc329216d49962008d1a9c3b3be470e8e40a4c710b43ce441b8856106a930c6b7249d497e3698a1aa4bb3f1425f525b8036005404351079b0e13ca20dc6b70b3e02441e1853509863f4c20d882907a249627bdc235220d1e6e3cd80989edf00d40298e5f249a41f43b8813708a61da47bd8f6ea4b3167c30f85caa4af1ae42e9510b80a6442a826c7670ef6413292ac27305dd1f9e01a87e6a4a7133c87452518c3e167c35c817d1c91493e30f920ca3f7187c8fd47e788521f9a926ce5f1dae3ed2925ce5f0f3710bc029876d0ee2352c3b480b3016a1e6c03a4f4983063d223cdc11d07120a443cd5249829611d425f52478a0638462368e10a48b153c83851cb806a140c283845302de472a8adc54b22b53abe12d8e891d5d490e0f98e96a483083471c523f82fe1adc724523d88020802076c0ed00e939e60258e78a4771fdc42f52398b6a462291bc0152311169e2d384cb89961e7291ac2170b3148ce26a816ca46319d42c2522f9bfa1b7a842c6e1210a14e26c8cd9121b948b60a4846f097d48ae2dc8254a4530cb418a51c588564712913c47505f2045a3cbd2270f2e3cd2911ce4b0ba5360e6c1856904da488a913c4c908b205d4277522584ce1af42e952238d7a481a910ce5d0d561bca878c1f31ce116962d290f09b871cac6e1521f82160bfc33c850aa43b0e441db4375874a0dd290dc3d9105b20b42e844c587861f94262879ca433167c213879c908b066442252178e920eea851c137043a428a7dec4671f79485628184910e95484e6668f5f18a13ef60728fbc8397072c2b052118d8e140a907c4430c96117a906c59f0b9d482e7af8be49ca7011c13c8e5281db03b43ab4f718aa63dc42c54827904e215a17bc2f72145482640888231c8544461569110a403167c3109200a40f1f8441885d29e8f02547a352058ad23272901c5691de5480601d856904c63bca8ffcdef045508c611b823106293b16093831482bf00940708ec4825b04b40af51fd839236f40fb81fb0b6e46728fdc59f1de547e6294874ea3c3010411b91e0a3ef007c0fb51f58562217a8f9c39f07221d3a8f8c2671d9130860d78c2102d947be1e884f2a3db3ccc12d501b8b3e188480d4f2b86863caa8f5c18b1ce547a600680fca3cf062473951e5902e14da8f1c4d50a11478617b81f6a3bf20c42e851dd81c6061408951db831213540b451d98a9a3f3a8e2c095238946d626d91b4a3af15f433e81f6a10f0e4c1da415f8732057c0dd4fcf8a0e421c2854c4189aa3f3a3c5c78b188147560288f7b1d4d474e0cb91b5032547466c4809e8367018c0d951cf899205e427851cd884217aa14fc065053d413e22c904f1ebd472e04f8e1d07ad1e3e7af878f1e6946168c28f5e9ef316bc7bc51c9999a05fc62851c7884e41228e2c4cd0f3944e62d785e686e7027c89c8372a38707248de51c18c7246fe2a884389ee7137c7b951bd84b23cf412a51bb803e05928dcc065018146de00b802303ed46d6071816ca36719f417e51b18c9a194c2c151af82660c5287bc5af04b23aac7c34efd88563bf2761c1411d853d2613890f69b0b10b46c24d7b805e3d2240cc4211af51e4e266881882e305c43c9484b8c42212a726c0911c99415e2149056a2af1c448ab503b873a40ea7b3c3c31ecd390601c8e40a1fb035c87e514d87064532831c42920c545161c3914485eb198c17a5035863e40d27dec4d71f79389e0ba8e269de73bcc1ec4eab8b5e3aaa7cec5b71f3946b633c8e3482af351c0ab51ab944a285438a8a269c37386c0fc51a989aa42ba7dfc1871f7d469e1e48fd4a34b035c8c651a38c4217fa8d0c3c91afd17ce2f980b4a33f1bd430b519d8cfa15f26d3c3c91b4d38067008612a29f01048a7519b807e0f240718581004946662ab8d38a1d710346e44fa3806a3e8c8254809a1d6202482348438786210a8cbc6390bd5465602480ac8daf061c36b51938a9e10e27edc2631fb53f662678fd8a0b3033c82c5191898641a2406c80d0eee412a234c54108d1463e2a0843ea31b18f421e4d55808235528c5c28f1b2546261438254a30f065c4e751859c3a3be20a2c1450115460e13e90fa8ed7034c3b5518182020092263c187098d3a161e58e84a2ff103c6ce4fe9878e108c7508fe8a2fb12341fc517b8c6e10f28bcc3c5098610943ce46198c2a18641d085b30a421bd2239c56307bd01360268472a2ef3ce42f34d9981aa36628bac33f0d253c9e026840f1e4d45ce26184f2a2e316bc12a4f3382c63cca8b7c2752009415e2009056a2db01242358ed8a0bb14bc82e816902da038c0cb516b885a02ca7ffcfff0fc53f4e2618fd2a1fb18dc208843ca0b3016c74f905921f91f5e06e87d6a2d3038c0b25167890e14b2307c60f084540de14e90369c671444868410b8cfe042c7195165841217dc69851638cbe45861948686a2bf0cac84b515d86521a2a8a0c3872281456e2378502a2b3047c09e51578cba1a1a8aac32d22a719e417e5151820a06328a7c23503f545363818f318d2e1b82710cf311c41452e0799068a293) (ReplayFast.packedGroup 6 0x1a3c92452278096489a425c42f10953fb60718fec81cf1344073528389ba4a0a8abc32922ad40ee093903a9e2b159c78a52f98d52108a778c40f1de14bde3b69046a26315448384f7188ae3dc2894c54b2251002611280291f3e07843b8800922614bd635886589cd3136c0d78e688237185c30982890b12046a979c0cb1b3d48661e29218a5e3102483552ef878e39aa03bc02d044a01da976c27d0bd9069e1c48327040a04e40d352eb9dee17b2974c2850bd14b9e3098e011d954b9613c90faa5c7123485652e1882a4702837c59f20dd174678580430ac63b642e88453251d4b7e2008f82a5bb119476c52db9c8a16d4156801b003a108c0618f331cc53fde2178ff6a2db103c8b652d98c16365a96bc0d1018143e606990f8a5ab152c26a846b0a06103c1ef86751de2439c7bf85df0afd4b4e30692d1873e1bca675c27119d54b3e1cb8258a59b48746da92c9a43a4b22963d2cd1b6a487496352cd8e0a1c3437f8b86a5970e7415952c98e322eba90ec71f0e124872963c7050dfa2e0a90ec715175946be1ce91aea39b1bf43838b7a96c70b3c19a921c96a72d4c5b0870316c5411601a91cd013d1ebe3d780b49fe3102c70c455d8792062426a854b2506108c8228ff10aba0ff261dc07718763ed2962c06b250d4b0e068843ea583033c76140ed805603b27aec3c700223d7295fd1d31d1542be26d90aea57b01147d252bb806a0f0c04884c90f3a1db494b52b9802201ac6ca83e28aff16dc2bf52b78492030a95ac59f0c4247c2959c1af0a5d4ac6054801523794abe20790d6a55b18dc76752ab8a9241c2954c0d522f54a9e2938616a54b18c421f52a38052027a2afc2130abe165a72dc09d0eea1dcc4188d871cb617420afc1c902bd48262a9920899d309941358ce8a54310d42f5529f95f22bd43838ae4a53b4a7494f8b790e1a2e8294fc70b0e462e2294ec71f0e3a1c145be4129824e04a405f529b8dfa284a2b0c5ab0ac141962539064a53303041ce80bea3934724606529782f20262097c44d025e03a213fc04704fd4a5606585a6a2d7014c8b55293872a0e3c359529180ce0ff23c8c79102a5281e2d490229407280c503835914254a3e20c84f2a3ab00dc8ea4c2189b63082550cabf06b22a82946cf3310bd4a2e2b1845307c94a26138924ea50f15742ca52858cfa1962941c48301cd01362bc804c9d770e9475d423387661d52073c0e70465487e198921ea39b47343b8528189b606bc296527f8d6a13d293ec853208149d62d78f7e846b11e411a51b5835e46d292cc6b724b149c670e8be484530ca4114526f8cf20c0a92ac41520b1426e019909aa4a7010c2089058a49709c460e52139202076448751e18caa1b3a8eac2f303c51e860be82f30f42027a8e8c29b1ee947363ee83dc9d8710548904e0d8ca238326accec31ab143ae03090eaa01305dc63f4809a01205aa231c299045d11467c585410eda1f64404423388c61142117c233045e0c528c2c183199d37962378de480bf322402f863d1ef2158c7d9817d18a1450e030840b07f544362a580d7082a1102108c211209b085418a45598bde47342ac8506a06f11542d250118fb603c41eb500182f221327c6c061081a022c71484be9def3bdc8de4f8b8a82494a61dc32700a62184059820518753dbe33686d09ddb09dc2f5405f991218f402f4dd38c7a3de2678c03503064744647478d8f1a04f2647c6bb1cf9109e89d84be80bf00d402f809b0ee21f74213450988421422644c14119b90b7616e82d304a930ee08e83891ba511160e6825a80bf111402f825d1d5616bc0e4863d0bd63de43cdc6750d4e15c474291bd09ba108a222c26b1939017e1358141006a0f3c15a8c3b19e240dc025805f1a5a2fac21780530f3641340bb81830fb6323c69086d7088a0664808455982de450a234c5411911109e1ec85631ef108d680c8f8c83ef3ef432c414182820334213414184e2109c06b8035028207dc628918502fa333404f84150a961dd48bd84411062337c31f924f19c107de21385bb079e017e139805e828300d490283d90fc61ddc04f816f030605dc0be8ccd18fa314426a86d71882038c01f839908d206fc18681411f15017e11a80411ef607240fb91e10cfa15f41e686530ab246f412a80e30532017a177c27305320bba72cc3950c2d37d689d81169b1b18fc86c4c3f882a443261ec5b51b191fb620a90d68fcf0a6c92a464b8c7e3bb2213c4271799169e2a5843e898f012c00d80631be9109e21380d124fa00d4138809b0ee21da43ad8563098e03440288d60898f396410e9270884f00d4138809b0fda109c3b887dd056a00d461785a72426492c66f8637098b10248734427a4fa00d4138809b056a03ac02584c5084e40dc3254427806a026c3b887dd0ed21db43ad85650ace158c83e84c70b3e1f9401a84271865192e68c87e71879169e15a8035185e49bc66144c5806a09c404d87710ed249f43ad856300960f24262903704e6072461e91d520023dba262c27124fa10242d391bf0be200d404d87710ed21d6c2b1804b0eea20c426245a784e249f401a809b0ee21da43ad856300961dd441886370c7e131626284c780a6396410e8f00898b30f49278c3e888b038c263442780aa109c8e3811f00e9109e3f280910786109c90c91c724ea1314222845f0b4e)) (q (ReplayFast.packedGroup 6 0x29e403f9233158e053a564ce8123652a960b7921f0f152a8e257921e94f33cdc05281092225274e20e8504939f10540a7450985be05bc28489cf13b2274c5fd49d99e6e36a488949d38a1205bc177810b095e142a4e7c16f0216478c404c16f1012444c79b91c8901305bc0968331020236a45fb89cf245114260b7812d066219e48a98e05050204042848c4102d6137c36a450982de0b7c19891531e6e4a7a22ec205216d0f961028229065219846f842ef86620f9409682ef05c20b5c74082fc87cb0bbc33c867d0a12274c08482e105d60414052810b07ca040416b812d066211745fb92291012273e8b4829f17f9202617786790cfa14244e9812d020a042c08483e505d60b8416b80a517f611765518809139e077c22e49d385ae0b840968e812225142633e82ef05ce0b8417583310a12444c7538d55029d1426085867905de0b5c170812d020a142412b4809852e0f44530445da4963432177c12d02160bbc32d86790ce619f499e911301d6042408283e51012138c6208ac7253e274c57a8ac915a62bb457b83d108ba1fd442886850df61bf4855839515f1274e4ec82e505b2273c4e9835d13c9298653c8aa506ba2b5a4ecc4e301d6298416f89cd13b227744f189e522ae382422e4a6194c2327278dc51721a12b1e6cf82df20252026177867d02164cf4889810907ca04140808679025a202417282df05aa3274530923302d6108412b4a618bde298414b8ac7150629e453f85c321512b1e0eb8a6b14c617148544a6194c22b1c0eb8a7690134cf4889810502123c6c99e82ef0cfa042c889810907ca32e499e82ef0cfa444c404839121b242aa404c10b025a040408289dd17ee2fec91491b910114cf6177867d06620be499e534582fe31a29a1c12d04e54d061c8827384e63a0299fc7470a154a7e606817718f9493657b8afb0e0a2bfa565d29f15961c5c37f8aea95972bec38e8ae885df49341774ac395862b2c2738ac4a46731f40bd8ccc85df0cc499f90ab072204b417e923305dd4cfe8558391025a0cc417e82d91d01493609690d90662493417e533b878e15f2551cacb15460d7453b524d85aa48ce16f8e8097fb0e4c5fe5033878e39862ef857c9c470e549144d1f8e26347a5ffc391042e48a25fec809036d2fde1c9916917f52fc6082814e963f04140cb4b05832e48cc0c6478b8f162c145f8817b17ed2c160b98bfc8f1705f43c5435b86b62974537835d14b10d6e2988bff160a0dc41ad8b1e98632a041ae8aac97df0bfc32880e894fb2a9c55687071561202640481648a532fec14bcaf115520d7453e412d871e04b48898331245207342948297076914a619883c91f82460214bc38f066204b417e92290c9a073414b90332226455489d90ab0a522fbc12a82df237206fc14b81cd071e2fbc12a82e1020a36cc20e9181267630562a8874a97df041420f8421230201940df8db28a530e3c096911321560cc417e92290c9a40cc0828e6109b636cc64e81990a8e444c0a481cd052e3dd48aa913b021604dc31f874b0a5212d41ff8d6325fa2fbc019805f17be3434618826d24992fbe5d98c1d17de307c60a8e22a29f139c6914adb845219746f7868483ef0ca4997412d86620e3c1da81c904e604b418a8297245504b6198838f076a0724139914f05f24cfc56d92291d0a0a5c0968f030b6e07da99fc3311c6a041433e933d9ef6053a56dd33d06620e3c1da81c904e60a5c8a7922b15b640ca99ec38f24512b6e17c8db3083a1ac426e8adb230219640fa82191f392b6e20e8421230208546de4a4b94964cf456d851715d54cf6289851115c1292e5268a4b0a1e295a99dc0190432059c26d86151ea54ce6092933786521fe28a7c33105fe053c33e914e825b0e3c0e481bf025a0ed403280cd004a012c0a7518182124602965c20d017a4b2a862c02f085a3f347b380990ee21da43b68d4b21894cd635b8e7ca0db024c6a5879d016613048364451899e11423cdc5af04f63aac0e485e90f3617aa7c9c02f1f26397a08dc0590852046a063c03d018e02a28d7c1ed235d4cce32f8686a66338ac371532f8bf21c141c586871bfa1b8a996c6a90de14cae31c92769ebb19142028f5d00d64a1c790532988b241a2993c53520d1431e31884389c27083415946c98d92142a0dec53f099e12146d38e13218e01a40de41e589fe1b4a0efc5af04ad00160f2800503bd4c9635891bca6473274990ccfb044a2f926b1c0451ac536ee3268dba8caf195c32984e0a62718fc989531fa40a337298ec64d0ca6161283fd07f0d0d4c662fa9318a63717e498cc6df0c564c5e420886aa62b076464e53138a9210fa988c30f061208ea987c0cb1ac94c3606987eca61716a47bf53098c2e184c10b8596a60f378425f4d479f12351c84e530589b6384a981c0111db120d62cf826f10694c0624584bc9e5b0244261842d1e59470e2d791c29cc71ee473152ff8a5a14c426c92d2a43b19ec23b86571b5d20fe412883ea0ff41fc31551af865e454a7aac20d235d161e19082070b0d2d761cf8f5496b707b489d4b598e5a4b4a585c70d17452c1e54c82bd15f12c165828b59160e145c5ae4b0596b62c142878b0a96b714442898b5a9b6b4b1c6da921d17094bf618583131e4e053a203c043080e018404552fb844a3272963c6d9258d473638491cca493) (ReplayFast.packedGroup 6 0x99415c82b70202485c2858ac70caa139c53789e500fa36aa294c7070a5119560ef8c2482032bdc1ae8aaa80f70a5c085812d00fe059403c91510192388c13f8a610cd61174177839306f62a0c51f8a8500f6195437e810114f6485c53f8e370f8349f4434410195062a1437e8513020101ee89d83310ce60bfc45b8a730f8229640f3918100f6090a3e0c2bd14fe1d141dd46679d0244ea14bc16500f2454403f827f025a0cc456482968cab2ab457d835d150111765438a9706ba29ca1adc6610cce2bea084ce2b228904065418a8515023cc4052cdfd0d0901e603c8e35020a202433e911300820d6a03cc0a50192042c1dd810100f21cec99f41018e7e485c2854079814a09fc03f8165020203241dd86fb00f2404c084810b05de0dec711812d0a9a142c5538aeb235e1a7c22e4109814a138c03f82ef07260dec13f8e23025a042c1988533243e142c2828d9f2026454c2688ff9235e42940e886fb0e761cfc3e0810914ba298c4e58a6c821304240fb8655155a2bf434f8a428cab0ca484b41f7a3ca2162084ca8b15b22b545698ad10652197c99740a580fe0bbc1c9837b04fe388c064812d02160cc40848679235a454c0e88fa70da61b5437d87410e761cfc34a80a508ba0bf40fb8a4915162b6456a8ad314c645041028329057a44d4434445d95d62a3c5678ae715ca299433085f9245e4582052c33122a6011c8d691af08ba02920fbc1090cf246b419891531f4e1b5434a86550da61cfc39d874105de1bec0e8807f07260dec13f8e23019204b40fb82fd08ba1f044e58a4395fa2a5457a8a6d057a4c6a4e5c6610d451f062868a4b24ee122a351c685109e215c71587a9228a2a645388b07040a08a222ec33100fa090a17eca4315622ab428986e110d2214c820915d155207c452e41f78662454c8d68047014a46bc4f1866113a2279c4e589e103ee2732084c0c902120eea0e3c7130e022bf2084cacb029204220b4c2050652458442787c11c561d8c1a2819d1e610426198827f019204b4084823b03ce07b4129410985de2b2c084816502d201fc1c9837b1c4603240968add0aa2117437d8169020202b41988531093e1214286810b20c201b4297841d038e07ac17e8c9d0cb61a8c5518afb155e295457f8af1208237f48a04aa38a6e3cc456c8a7109ce4c8229bc86910da214c40b86850a6e139c56a445d86620424085816908ba2c7c5518e5322752b165748a550a262bfa551caa3093a292c68e8d270d7a2bec52a8a6f15be4ce456b4aa399720f0c3a590610c6a02b412e8aa3195a2b345628c8d1a3a349c61c8d29012a132435e842f20352b3656c8acd07a22bca58fcfa7227618e43a54add86623fe40564ac7954e2b1c5744acb82ca05a437d810100fe09fc03cc331029e01bc17f86730cb6444c02381d1159602b405381eb00f2071c45c88cf116a0814342832923fd05a6082819082cb0bbc1c980c9025a042c0b2842102d205b48d68e35020a004c1dd867d22263b9458f835b9596394a0b2c27f025a0d6c0828164959707b486580a8958b144c5248a47149e2954552c4e707a234224e5c9db1396144c4f34aa3959e2b8c56283d119711a8e5738aa715d614a634285099bfa45121adc27f025a0bbc1c9916902cb3954889407f85de0e4c13f812d02de01fc8b481692226108472a407f819201fc1dd854d246501fe0b782ef072609fc096810b066201fc8b4816517f6142c80a835a88fb333c0bd8c7e88bb0f9c7fc919482cb05bc08581650a1604b4177839300fe45a4919416580fe0cc48a991eb02de0cc48a98fa70cf204b436a86a31d5901fe06483bb05de0e4c13f8e23025a381419882ff0ce61d2c889814f0082193c328810b02ca01fc03c84b508ba34dc31a8595220511760b7921f22263a2c080878b015a07ac012841d0a5d05968898331029e01040b780a702de2a940b28169003e39da1adce5522a50bbe0648331076909fe0648331048b0e441da41c78662460401291130082053a080c33102022fba064c2ef095e11f417382d705c20cc40e382fd0cb6042c8d991552276091413f850901920bbc15a812d0c7e142c858849d21560e542948a6106b611745518aa7158f0d7453d445d95f62a0c54b81d708b92a8e2988a4b1862139c68f4a798e0e2bfa4eccae715d2273e37e8aea88fb0bbc257847d05aa10fa23ec47d07620bbc257812d039a10fc16f825288fb071c8aa913b048a032417790b1095e127485583951596292c2988d2a87cb493438886fd15f1071e23e89cf038e074412280c9056a04b408589d907ca07248c049d9859e09ca23ec33126860e4482643e5916a230c1f2866117fe42dc10388ca87cb22e445a83e51185071e4e7812d268248a4064812d048a0bbc2598aad119e042c56a849d15ba12bc573810101d60c3c0e390ab23021bec0328bfd14a6049471985110ffe21b48a28afd0e562bec33384e708f9273e198814f06620bfc33e8f7b2225091628482ef020a20240c6911300fe0912404c33117e109fe4ec827f05be444c08480ac8a130bbc0968509020204148b490b117fa12bc31f92c28a130bbc19889ce81930bbc0b780c90a122a8c8e44509958e05bc096810122d231045fe80d110110326563850902de0bbc096833114f201fc064814f02022ff48b44ac78a1205bc1778331253e)))) (q (q (ReplayFast.packedGroup 6 0x167c3ce800b1ae12b5e2cc8dcf0432030256ad0dd1a9a35c2004c26100112b4e5d08ba30e2a2df2568c633204d2b3e1868309037d2b367fe930a94ff09e40e48a7f1ca52b2e132875a95930cb419a81fc958f1afc3628e84958b130c35b8fa895870894016877895631a947334aad861e0c241214aab840a0af41144aa9841217f46984aa7875a097c1634aa38986294a54cc5451aed2a5e30f8a90952b06248b74a918d6e488c99a447388a611ca0a6c269029a20a44198d4b0eee35c400090dc951b098c1128a6295173bdc2f54a87830a4af20abc1a1213a13340ab4a85a0ee42722c8c20d0b22090a3c8d09d0342133406e87910ef5135e26b84229507103c77d4a8195022bf43878ae695031c243908aea94ff3d6c0ff4a73806a29ca301c42d051e1b6c3014a7da53206ea2c8c30905650ff6035859107f929ee318861694eb09f48b84a739f0641d2063c27d018d1de6029907b0ef235c2536c4c31e5e1adc29a900f105d298e310911894c306446d84a5d84de397a52bcd691ddd29568e8829b00364b5a529c09324c5057e025815e82d3139c3808168827b03bc09e8df71fe529461c78741077129363929024949713f479c4a4986721a4a523c39d1d89290e19986731c3644ea436c4d90a551e261c1870f027a1b8471587888fff145c1c68f1b1e621ffc4364a418e560eda23fc67322790c063398333060104d609a908e827f047c22180f308fe377c09f4a3f8326044a51ec0cf087d2826200805e940b100487049dd81aa10fa4e7c0d50879272e20483fc90d70ffc21e47f38b3e10bc3f9484981ae45ea2a4c5490871207613786b71cb5202625384a10ea91ff606987c1882a10f23cbd2c7259a2e2a351c61f1c9d1a6e20783e28ccf212472f44e589ca486232ac409252118a601486290135192672f8d450299190e147842f0f5d18a676b923c8c4f0eb416345f990a61a2a2f7c8950aff1c24448456d940a0d345044537871204743b145298e261a2a268c3c7079a160a24cc0351c4a0f7222ec3cb078e141c23b445b8baa15fa1adc6b31d090bf637f8afc85df0e4416a83bc85731aac6ba4297a68a32d213fc2e5047d032601880c8847b10040a041f7883a00920efc4d509a203a20d4c1a10f2d067624c8a64819305fc8258fa101fd01e6064833100f20c3c1da41698d2e144c1c6908482cb14340d4412d8a260e34798410183ee1a1203fc8c9004901ee460802480f3059403c915100fe0bbc1c9837b04fe388c064812d02160cc403d915302d208f40808643033a077c37d873f052e2bbc0f88a42852f042c14b864305fa06743308a4915b22b448a081f110d2298c429915c852f2b3c3308ae6847b1cec1dd4101819201ec0b48e0502ca01e48a8807f05de0e4c1bd827f1c4604b408081df0df61cfc11e8a4b093a10e211ec33122a607440a48685109e38ac12186a3150e2ac455585f90dc5077e06483ba82d31d041dd410180fe059403c915101922b9c08086fb0775040603f82ef0726059403c91511c4604b413f807b06f62ab419891531d02294c57e85130d3e46bc22e90a50e7e290a03dc10b025a388c177839300fe059403c9151066201ec7fc8101052e05a45548a4f15e62b445778ae30a260d6c2944169852e04040b2807922a201fc17783931c4604b4085819d02d229f415c81c7139e2b9a0b4c10b00fe059403c9151052e05a40cec65f0cd62b520b4c10b025a032471182ef06f60e4c03f816500f2454403d810104fe0cc47fc81df052e05a411e810b033a116c29b856d14a514de085856d155a2bec29b91408adb1a14294884f155e38ac798445b95fa2b6457f868509ce07da0cec10b0a162b14525849d0932081422d851315fa2b64342832909ce213c3b1819d18f5116e0858a4914a6291c273868507a2215c428881d0fea433c22d80eb0c92444c0e8856c893329c42898a3c88bb278c29489e682d30cc45678aa715d219ac0b4823d83da08f20b4ca4d15ce29940b48aea85732bfc5628ae90a522bea14bc101066201ec7fc816500f2454403f82ef072609fc71180c9021619cc89d82ff0a160524259849f1c7e14c45258d0b17d2347456189dd0802036442f8d1483bf2a2c5208a8715322a5c5488a8f0cd6144c3808f310a5221a454a87fd1c66127c5464101866201ec7fc816500f2454403f82ef07260dec13f8e23019204b4085921707761bec3a3810103be2a2c5208a99152a2a44335829714b645844278e2b1e62145c24c8a8c852f07b4988807d13a1077e198810b06f63fe408081df15e62b445768aef1c6e0d6c05241df86620dec7fc81010cca077c57a8aab14a22be40b48a6b03da4c4403e89e082d31a6c0b441df86620dec7fc81010cca0dec0ef8afd14ae0a5c5388205065245844278763024a1264570429783da4c4403e89e683bf170c2fc8e3710d621043134101955e2bfc54b8af115ee2bec34f85f90f821b7a03dc16500f2454403f82ef072609fc71180c9025a0a5c2b1845d00f6040490b83bb0bde1bec0ef8a8315ee171415c41df83be172415cce811835077e5428a7f0bf238dc2e193170c5104060858a610cd6142c563810109ce077c51f8a8514ea144c29486671501077e2e481df19f904065578aff158a14a43338afa80f704b413f807f02ca01e48a880c908ba042c530807b04ce) (q (ReplayFast.packedGroup 6 0x3cc6398c710db6145c35b8ec718ee238c3199086926b33843808b591ba224d45f78982926b2d6436c909b0946403c49a88f305ce0eea49ac9350046005c10e92cc9ba337445ac509b883e10743398e850d663f6e1c78d8a9ba341841e88de1126641841e8836d22ba241a5acc6d9045a4184670896b21521bfc251896712ba1e9680784ad12c60f444ad422da0c233841d2822d0db21c0c854909b1fb612b4251900f12fa1d8e4c683d1135d08b690b822d19c241d41d291ff1f4108b690b89c519c20f341e583c916b2420c3378de3201e23f46e589b7243e26f419082c3040e255c24b84b106fa2664457811f0ec61e9411684ad1f512d6690b906119c226bc5ac8dd1243d40a64108e429ba312b44be83d1094626325acd217138a40ac4db8de112820c6495e897d094e26349858e29093612cc3268999115e2d6408f892d20520dfc1048dd0a61725044d78023002e23f4966c1fd26294af66f089af20c2008c00b83d1131a19c471481fd21c14ace4bf89b107a2263a90bd217257a4b32807d2b3201d4b36670871b1bc20d9449b52bda59a0da495e52cda42e338438c83cd07963f6c2518989259a26ac3378dcb06a6254a966cce10e3241841e884ad12f14af690b84ad257a10dc44152bd8946418421b8879110a0f4444592b38bc23532472c92707a2248246fc8e507a2237a63fc323079a0f2463f8537040a223470b8876a09b0f341e4904ca42f338438a8ce120ea0e9490b8fa0a5270f444ce527d93560f444c45263878e0f2c33f847697432e8449a80ef114142a6854896d12d61c044b0524b928a0d5c498522f937625b43858966a44719b46cd521fa43e26f439189a4a43f1c6438d89a0a42f10dc44852138cf2366a41cd2131071426e84d87150e1227128ffc437112546761e683c7233935361e683c71a9926ee8ff87230e1a269a463c9bb118e26824ddc7230e4226ea909d213134e1c244d152138e421c3c4e151ff937e1c3c4d051e3933a1c844d651e1886e22028ebd1d703f5161633e8584a3a30f3499d5181937626fc37e89bca2df1c1c4dd5169883a19c422e4eff8046005c33a8efe9cb3107c1c88e58a2cb170c4874913922a244c3888910a2bb0b841dd51518a421ee28a0c017004204442528118a27b10fc89ac4ad087944561dd911385c2107c01182d704a940ae1e683c92055438647e89af262a2502868c9ab0b9226f2867d0cf21a2269c37e89a4a1a31c1c38989c4a19f27044e18701134534f61e683c90c1634f285bd21303aa075c49c50b192d633841e48fa112ce378c38b896512c20fb424b895e9f533ea44be50a9a152271438789a4a1531c6c38189a6a0eb41d44e087211349426e4e1870313813dbe20f83cd0d4e3b447b7508f875a3292842c8f9066a259a807d083201d41d638a871b134541861e38cb8a09b25dc70b88f0a05718242c94da18616368280dc3cd079226a470b88f69b371a847424b6396c6366c88a5015922627041b48968a01f0f341e38023002e410c7fec66f0b0524a6494892b0e2224b27e8cfd1137e26ec38489669fd7107c20e833925260ee27d0cfa1137a26ec38a89669fbf3f7c4d189a50e2226827efcfdf137a1c744e04fdf8e2e1c4c4dd4fd19fa21c3438f89c29fb73f6c386871913893f6e4df870313793f464b6870512d13ea603888ae9f433e844b5871112d13e8638f87191381231e38f89a29183231c460843310e53dee440843512b53d6e70b86149e73083c2cd4f37911a17d444a4eff8cf207f277dc0171fd60eea77bc9311de70d644a24eef9fa22572774cee9069e0d4c48a4ee9920a0d744b54ec59d5a240c1b689569d5b0d541ac891483bb00340ee4ea784ba158c6b94e8b92d625041a689569d03481477944f39b1213ca73bc6750af9381e45f894506be25aa557c11f0656381c3434aa195420d341b28aae9ccf09b464e4e5b82fa426a729c65123c129ee2d48a7a85030a0431e85ea8f37177c3cd4e3f842e3774309480d901a13ca71ac01109060fea712c30f0b2e3802566cacd07c5388e1e68efe9c1334846848fdb1a4537de82a8d9d08a6158c91184f29be30ab40d24d918c4209a4321828f000236426efd139050d371e716913e9aef178c39b86d2948f0cec52347cd8aa61f32392c6a10cda1c943674d758a023ce2567c309061602f456782b30a1a17c48664d558d4e1b526a6c66f0af91ef626d92b287ab0f543de4d1f87260e440614cfd8cc21a2263fc11d07021d8a5b5cb6b14921d1c63dc7450871310639d8a4896db047c8144b6b8ce62dac3368b950d1a1a3c6208b7506b22db41c783b8988319b45ca867306ca2daa618c0f518e1309627f873d1bf52ffe2f28ee897fb0c943454bf78a0236e216cc33505b20ed241fc39105960ed2315c5f722ca20fc3154bf1840e08b25f7c67114912e8e97c902a834b371c06241238162048c0d24ba181ea03c444d4b71916a22ec0ec88c88a6f082429b4b1f904e162a583c8531fe52bfe39990a4842f184c10b861695fb00cc135809a95f33f845b84af38abe165c1e6802495e3103c21d4187830e13546f24aef8c7217a2576cf17051e10bc7ef4aeb83de36f2409c0d31d850426084881295c7010c76c4ae18a5e122a0ded06b0379291e1068a4695bf00d486e4add97322e6c38a8b7695b31be43a7400b9a96) (ReplayFast.packedGroup 6 0x81c449813f0df6306c0ea83c70e8a224456d8d0119e607442b483bf1115433e286850f2162221a85ec8210bea390a2c2c1f50b0942de6f3831ca11b107c2f38ff90bd53ce64b2836512753bde316907f0b7617c498e86f89d17198c3da48ef91de23f26fec6651d1524e64d7893906ca258a47cc8fd0b8623e26d5c51310e9085e20f8017003a00841e4821715e6184a60dc89324f604fa03fc023002e0074010807f0b8623322c2c3cd078e16123d4c3cd07964a12332d0991ded15ae3d4888089a333ac8468c1a8107224c09f808324f507c60f8867d09a1117e1e683c91e71020e449813f0aa210ec20a845f010604fc31c81d5027e1bec1e683c91c2e22344408871066a1d1439982430cca224444a820d06561a1c34b8dfd10f5117e21d813f03aa10740118017003a008420a8aad08be129c396849b1c7214ac189820d018206fc44a912f110a05a443a445f874a0f341e48e1703aa08fc0e8836510fa07c40f6856a810710ec09f863903aa0cec25980830cca08fc6d581d10626053c07590b7095204fc37d8023002e0074010912f110a117c4488325212d117e42788511b8a1fd422f50b7827e1bec44887b510fa01e444047b5863e1ed47f950b187960f24099848aa1531074010908702d937f66fe880e8ccb0f341e3865b0cba19942be89ac938b0cac34346698cd2197449f4911872e3aaa407c5fd20711ea61a9887e8b8f0c941d787d110a61a1c32e865f135d151e1d983cb079204cc245854723f115ae1d986fb11262234448888b110221e432e83250b92154c343880f0ad50ece116813f12d50c7609f831d13890b7620f83cd078e3ff433781ef059717ac2be4229845224548b28910845343442e385c5135d07560ea8893027e49ec20f802305b90756449813f03aa224431f913c83ab224c0ea813f0d0618fc0ebc5510ea9075609f81d703aa22420ebc7452279075609f83b30df621dc15a865d22c2213c42b8e2b0f52075417082cb111e21ec71b88950e6a10fa0eac8770046005c1e4887903aa327411481fb0406081c6ee888c83ab07440ea81d710fa46cc445445f89521274442888709ce38cc22f887501d649aa84dc511133542661b28353125d23be476836511dd3ff61e683c71ff9375e1be8dd68f4300dc3d047fb88421fea1adc39506b54216299922ea03700bc85e41238712048a7f5c66108bd135e1e584d69f430cac8ac48eb8e1a23aa44ec03111393dee01a83d8825b1c040964cfd865633f278ac04523b93bce16892ca83cb1d040f24c418cda3102571c41115c5370e1ca8dc2827f1ad409f4d65802a35922aec4090ab937ce2a692149a87167c78a47a184d61e82489c031247d131e03284c691d71874964489d84e24942308c3cd0792385a18dc893027f04fc670831b0c223f7c47582eb0046005c00e802111221c4c89746118c2210c4670831d0636350c09f839507722274670831b0e2204fc196893d06da244c852888e913b04fc1dd831b1122227409f8dd5883e008c763489d863604fc47582d511211846475889d0c2204fc20f80231baa37cc763c2df04a937ce18d88909bab0b5421e4611827e338418e831b113a350c1ca822d0cba1c444bc88eb056a0ee41e683c9066e42144558df3040a081c49486111365350e4e18711137d227644e88eb877604fa44ed113027d0c6e18d84a3027e0ce418e90611fd60ee41ca8e850cde12b49594883a16e23dc47681db11d51e96445888307a222121b8d29313050c6e09f833919c20c7418d909906e10c6e09f831d083a005c01087a5113a0bc418d89a716d612cc25388b10a06263c08b80f309ce313218dc3391c5e0e54524864d0635227609f8339113a0c746f08942913b426409f47a5827e0c7452483ff201e0ce4830864d0ce24acc1ca8e2f063718dc379413f863a08b48308ce1079a0f2c4b68d431262375409f89610e2e259c807896306360f444ae86711b963bca18dc22d19c204fc4b087171ef6259a09fcdd5045a350c498813f095a256a09fc22d0f4a125c4af84a312ba41841e88963210642c447784b106362274038813e8f4b128c4ae87a520c13756670822d1f4225a438991e112c137460d08c7c9a8708b46f0896919c21c4c4b091e11f410dc64df8717134d0d7e1b888b706be240a1b8c37106ba22f25acc20910f520062f081ef077d18ce9698254863b08b467086d9063a18cc8c088010dfa25a467086fd07760bac448493582261e2a1adc41f083a0e3c1ad4801863a338436c8633230247fc86746338e0a1bfc4e0431d8db233845ac86331002128c49a909b1ba2250483083c9092e12b4258899912fa22bc1e8831d135e420c6f188fd1a8626da6e8cce10dfe18cc40084a3126a41841e4893d092e12b4258899712f222ac93e831d2106378c47c89b31a8701c41f6813e926b263437f89889003200437f8701134120064de870b134918ce3198935096612b425388af093626946f0898d13322504287811f01e60c743c6cd430f1a200249ad00f0c664af44be4633a01e2d6436c8ce10e0218cc4ce909b0962403c49c84ad0946005c01081170946261445380f312ea0f2424b8993126a406c1f68c6c926b005c00e821d01163752319cce10e022d6419c86d9083a0f1c00b8021126a12cc25684a7114a126c6f089830a0626442958937022e))) (q (q (ReplayFast.packedGroup 6 0x1ca439e82cf11190b0607788810046005c00e8021225e0b0404189350e42224a160cce101060b0436086c71d090bd6350866d1ea10b06041801705ea02a405380ef083a008c1e5801d00420f24440912f087e178c6bb8dfb11221bec393835510fa0b047f986a720b609244278bf710ea14bc43d8dc5110a38cc63f888710e2127469b435585ea10fc0418017014e02a46fd8727112a03bc4408d7711221bec2f18023004200748978679235a1edc36a8871110a1a543da915e85eb020c17a85090cda0d546708737087d209e2c2888a8a13008c0108017003a44bc0778881056a020c448872119c2142443e86791b3618fc3a9450981de220444883250e42020c7f9885b0ec234fc1a6887510fe416c1b188728583008c00b801d004244bc448889510fe0b0443e85091fe51f164ac834f122d1f0e1c1837d12b11ede08688268f6b0e0c4278e2b05821b8232dc8c712c225a438e896685eb196c17a8355926a22221a2d0851376258217acce105ea020c21f873711210bd632d835501de020c34187b519c2366c3a98193032e317c3e1815101d624344b089a70bc60c941c18d550daa0a1c4a6869503a20d143e287b710a60bd499989370b0a26723e1c65b0f6a33840418c5f10f20d540cb819302a2196c3da8ce101de1a0c0418d9b0ea621ac20e85e31aaa1b548e9869510ce1f0c43f837d0689219e192886710a2425c6a0895907061b84286850f2162252a6a0c867069a263c1609144931f250c086898e90d7020c6cd8ce101de10744b6819302a2317c48285e31aaa1b548e989450d2a0e1c1a287c310ce451428690b110d5317e62f8c05158e09c46574c5f958e257e1338cdc8f6b1a0c4af41db92c624c43da81d103b60a1c482465b810619b432d88911112338407787211101196e1aa865b01061b1633c887c8cb7020c0cb866d112203ac04186c50df619d432d80ef0f6a07441438c5f121e0d844b14c5f83b621e25b1c0ef1101257e07780831b3620e249ac0ef1102020c387856a86ab03bc01083551efa2204439893506c621f249ac08310db0f341e586790cb121ae4af850f12d90d565fd887283cb005c01089351185075600b80211dcd03be04181d5110a19dc0f2887301de005c05383cd07960d541dd40ef802e079405381d501060f341e580ef110a21cc33b83558cb2107401086a70d8205ac5fd40ef81062d8c33b8d9b112a350443582e705c2020c5b186771b360d54670801703ca0f3401183cb00421c1c448900f09561244821865910da4554441811110e20b0443e887301de317a6a0c3551111306e60d870b0e0a268a60dd16f134121ae435835519c23504444486b81062d8c33b856b9b3622521aac1d5110a15ac1aa80830cee366c250886b12fd15ae0f28083078e008c00b83cb05c20b9c5b184fd0cee11dc8a08d5722a90d5667083550e0a020c60d856b0da5306e0ea808309fa22122b5c083083e0f34768801703ca029c0ea8083083a00842b5898b118612c47b7811302d61e2a2b5c4a3094221ac4bd435583aa2624250886b12f107960418017004236b46d5835503ca15ac77d8c1b1b1642ac08b84a123190d561aa88889b570d546d580829b5b0d5404183bb1b571d044444c1b883e10741e6838f07263b448e9435598362d8c89b8dab10fa21fc1aa88789b57020c5b1867707960f34353865895b7041c56d4d418e16223a60dc083183614cc21f4c1b8e7e45725b1c1d511092b6e33b8826948319dc6cd4827878e0f2c28084768ad7020c3a084ff03ca3bec0cb431b8e0a1c744d342cf879a0f2410b859283ab075404183cd0046005c1e5801d00420b3c670831b0d42370c2b5912f104e223c38e8659112719b444848278be2020c35083cd0796182432c888d0cea19b433c888b112221f47218827206915ae041831b1a8221d46d68887024a0e5416790250a1a1a840ea83cd07961964336933711210c6e1678ce1010622542b5888f0e0a0c6a2b5c083079a0f1c2b588778cea39822b5c453059e15ac444906108621e9239dd061201e12b43d2456b99c2020c383831b98822242167c0830e7e1d0421f42c1a19e36aa0eac45301060f341e38023002e007401088770582370c22f889503aa223c79b831b0df61d0439d912f11221984342884f104238ac167888b072319d4563857c859f117c44680831b86225400e8aa91a6221ec18282cf0722384c37190cf017d0c6e0418ce10e0a383c44841d58106370c44a82e70e7e3c240ea8ce120c222443d2870708622222160c87701060f341e482c11c2e1cfc5b142c190ee085c72c82c1066a290404142c1883e0f341e482e7059e3d6a0eac5df0c81020e18d8adb1836020c43b8893227a21ec0ea874505810756041887715b6306c449913d10f60754160c881058221e4124856a83ab1bec44888930cba020c43b83290d0e213c7158c1b03aa008c00b801d00421ccc3a48895225e04b443a90cf228a21fc124887906da421c196887ca27b1bec0118017003a008415d88810e661d243a28895225e22441c583290cba1a1c4278e2b025a3cc48678874a227143428790b1132943465f586bd17c92b6e60d808303aa0f341e48877112604fc31c86350b26223410390d122260744440813f0df62b6c448872d24d22252889c3c7077e222c680920519e543460418877111a) (ReplayFast.packedGroup 6 0x841a98d3f128e0dac46e86ad1d7e01ea190c95b12e60b044bd872119c21d3c4bf838312e625ec3908325075e1f44429909712de117c1c542c192b612bc4bf870f0706338439b897d05820da41b2886f120e24cc3b08b5b11e20c841d7432f865209140f8832f06ce12be396922307650d9e0f8824506520cbc4ad897312f61c84670872712fa0d9c2578365021624ca257c97b12fa256c19289730e4225bc273909710b2205c4b983cb079214e424ac50d217d0d9e25f895b12e625ec3908ce10e4e25f41e683cb06ca0d4c49989470cfe372a197c95b12e625fc3878ce1065e1d3c4b9897f065e25ec192870f083a0f2c1e4838b08be25bc84b884f1b8a0d9c8d68933069a251c82d852f11ba34dc78d897086cf10740118017003a008403d850506c60d9c1a88933120e251c33c85e31aa9117e0118017003a008456d810b00f60d8c499438b879a008c00b83cb003a008425f86770cb21a9c4a3834d06a224cc3db807a865f1c3c670873712fa0da41b28353120e24cc4a38b5b11e20aec124891e85834534096850d0a1e23748588970848b07c412282c1065e0e543958d5f1b3619dc33684be865f09140f8897312fe0ca439f8ce10e0e31044bd432983e210e2160c2c101050b5616a8ec685830b546ea8082848b09140f8897d027e1ccc21c424592fa04fc37d81f112e6020c20e897f0d2e0914478845f0a5625c4287832912ee0e2c4bd874b0cba0bac342884f1c56203c1978f31123e23741bd82c0871725dc4bf89730a1e107c3a289790c2617d4694432988be25f409f849512fe25cc4b8850f12fa1a5c09f86fb12f61d2c1948d3d0a52247c427838b24e5117e4be897f0d2e04fc37d897308be25dc24a897b0e960ca469e8529123e213c1c58e2b0dc204b428690b111b912563a282ce88bf25fc4be813f12e6107c20e858908be1d1424889791be6184c4b785f5229d117e4be897f0d2e04fc37d8973010625ec3a5865d05d61a144278e2b101e04b448f88dd069f47cc160cacf076909164be897f0d2e04fc37d81f112e6087419a824512f21d14826897b0cba0b041a7884f1c56203c096891f1eaa23721a7cff3138a24cc44f812b00f10b064bd865d027e1bec4b8850f014a1a5c09f86fb0106203c19790cd123e23742f88ef2848b43240f8c2c112f21254257897b03e225fc3828ce1048a0c94195831f12b6227c4998741094a01e44be896f0256049c4b887ff11b909164bd897912fe1c146708083069e256c1728741066a25f432e8687109e38ac71b8245123d0d3e4bd897912fe1c1467083a50e9a1a2c4278821069e251c353845f10da24ca22fc34f128e1a9c4bf841f0046005c00e802106c60d8403d890709fe09245ff8617123e25d422f8aa912ed0d3e1a6834f126646bc48341f1895e25ec1608979092a15ac39a872912b625f44bc841f06ca24cc0f889750bce170c66e456b8106338438f895b05ca0cd46f344af895e25fc397813f244625f2257c495067a12bc4be85098e723732257c2c1083e125436c89790d6a0b744ba85e70b8612ba24ac2c112f223c424a897b0a1225f409f86fb0e8e1cbc4ad897f05861a5c1c182cf263225da284c49512f60b044bc8083083e008c39c8ce1244625fc386895b06720bbc528825a892b23c416089790046005c24a89750a1225f42b58ce10e3e1c144ad897f072a362c96689328ad725e437d872922c625fc167884f217a25da284c975058225e420f86b5027e1c448ab85c30bce215c42084af0e6a256c161862c895f25e44bf82cf042e25dc2fa8d2c892b1544160897919c204fc382897d12fe0d5633a8d9a865f0e3428b8f30858310dc04140f18bc21612077c32f1315020e0778355058212540788885010619dc6cd8b6306aa17bc670449589461cea197c97b07a226b2078c45320c203c4160832f096212543d2432f81e20b041978497095e12542298b6306aa4184670888b25660f44384897a895f0d54160808307960f243508e14892b2d8c1aa8ce10afe020c33a856a865f03c422980ef06aa0b0439d84ba81eb227c1e888a681e32d8c16084ad092a12bc0788323064a22b2078c08301e203d433a888a81eb2d8c077835519c2020c1e683c701ea1c2473089ac81eb020c6cd8509136103c65b180ef0582020c2c580f101ea03cc44b8c2506c22262078c58b01d6158c07782c10106008c00b8647127e22b433c80f1119e30947018303065e07ea323cb6306aa338438486c506aa33845b187090c8d1b16041889b242622c2323c3550582020c078889510e621f435084ff0fa9162e041858b1122191c3628d9a8c8f0d546708b630e1222522c5c8910cd62d8c07782c101061a2442888590fea1d7c1b083630b162314612890a8b1703bc1aa80831fd62db42718dfb113114260778083093b0f3481940ef86aa338407780831102223c24e871f2446224224ec35519c203bc440888f0e1a22521aac2c101060f341e586fb0e7a1ca45b183550b12127419285090cf2223c44a8f3707062b1c32c86950d4e1b7c43f8869069e214c43c9333104d142616080830e52225424e86fb0a1221f42c58b0710d1162e5b18383093a0d542c482c101061ca439e86fb111e3cdc43f86df1fe6191c4278361104221e42c5824916b114265b1834d10f9127616080830e7222421aac2c10106)) (q (ReplayFast.packedGroup 6 0x1cfc777873d06e21ad407892b3083a0f2c1e48ac7096a34dc286852f03320e0c192820903e20ebc8a487d283e3337430e826703e1082637185f910d107c69068083105220cc6a587771fee424c617816581963032091c10101e24acc077807b01061c1c21b8370814b040407892b301de020c09180a50df61c248598962814b0294077807b0246261433085f1020203c495983cb0792338439e873f1dde0c941c184b50d0e34dc427850d266102960778123130a1984078831d0df6029408080f1063a01ec95987630d2e1bec09185f101061b7c81c86dd07060e34493850d12c6237c3a4903b097d048e2f8810101e24acc077807b07a2048c18e87630df61a5c820884f104238ac36f9039060a24846988d3d130d048e03d810101e24acc077808302463bbc175873f0775048e32f85f107960f24192870907061a1c670884f0e7a38ac24a86e2820303c495980ef00f649f43828ce1020215443a94101820203c495980ef00f649f43828ce10e8210e2080c0f1256603bc03d927d0e0a305467040f180f604040b280f102461d8c09f87351dde154411640f581ea2282078c12302ca040407880830aa2338409f83b3138226bc1ca865f03e20ef417782b505ca24a447e84a51f52382a0f8c3b3027e008c00b8335065a2b2487041658d42048c3948a4b02461ca46708165020203c403d927d0e3e03ba0b2c3190d420404078807b148249f477783950e56338438e83710a3e05920f7c083083e42942f486d282cb42ac25d410186aa040409181650aa20eca0edc2d104a905960418735027e270418f816512ae429475641658e6a04fc1e683cb0d5a372c3dc91510a3e19ec28688e7133239944c6412381e210e2090c41d06c104060788165027e040439a8438820303c4080812312610406080893f03b604061e683c70cfa0484078810083b7059409f80f10eaa076c1b4890083b704fc37d83250cba1a1c04183cd078e005c01081db11da07bc16d85831daa19ec03e811706d622ec2a68d3483b724f442787ab079a0f241618353125e092448c820506fe0a4c69d85f10b263ce20b2c0f11282048e33e83cd078e0404090c1f50b05040633e841f079a0f1c16540f981061ccc1aa8aff083e008c07c86ad0c6503e60418aff1d8903c60788733222903c6041843701f203c41b28353020224fc1228954820301ec07880f906ca0d4c1b5812106d207c41d383ab06423384393861d079a0f1c1e48101213224041ae86ad073607cc75f8249109e054446b891910421e6415d812311de385c49d820902ca34c4400893882cb17c432181650df1040632e807b064233841e683cb07920b04343884f1b8a040433f810d0216196417f86e703b50b061e387a90d5a46c40fa89028203197403d832119c20f2c1e4837105821ab475f88df06ce0f4427381011c66143469b899286cf020c484824912420aec47981ed0c7234ca090c3cd079622ec45e86ad1b961ea433f812086c319ec22e435d97fa24fa160c94907a2253a090c8c307a22322078c07b01f20c8467081f102421c9c15a8083083e03c44ab86ad0f5225041b08363122a23442f08249014624b414382bb15d623f2078c34d1dd203c44a0412180f60c84670872713820c94345884f079a0f2c1e489af07a2263409089410cfe372c32c89570dce0d4408588d1021a0bfc0edc30d26010486670872706c2245441083cd003a0f241b1834d11a2255c35682491d7e24b406282bb11fa385c4db82091a620a3c61740f980f603e44b58a4106aa3bba07cc96100f625a40f886b50e260b044b183d120822574427885b01f225141ae866481f3258c1e8895d0e260f341e586ad1b960e6c33f893106da2414124891d1262258c1e983d10cba04fc1b7834b117e056446d86390712020c48288bf014624c418f82b50c3a0f3400b83c903b642d410e8e17059225943d882090a6e1e0c3df812101f10b064b086b5083a0f341e583671b9619ec4ae850309ce33320f8c41d079a0f2c0f8896105820d544b583670d5a372c3d4867b1262257428184e701060db448282e319f50d9e4b589450cca03c477442c183e201ec4b4896307a2257452083b320e20d9c4b083d112ba29041d986fb2082216440b896b0cca0b047a94367948225ac1e683cb0cfe372c4a2835d86ba241404180211c0e042c08680a3160a151c25e432f824e12f2190d0751b36290433a91e307a2260c390898a83e301ec0f889a3064a0c8419789830cc21a2442d876106ce0d5483a436799c20ebc393837f06fa2694492894d06d20924486432f879a0f2c520867b134a372c194c35312990c864d18325133a0f4432f8983148241d42e38687060a0e041bf884f11c6249441085471a7a26446e0899e83e307c483a87210633366c33b867501dd07c6670872703e20c9418c89c1127e09141a98954848b0f341e586ad1b961ea433f80ee83e3338439381f11a7e0ebc1bf837d048a24b446a891b06d61ab475f88b8848b338439381f1075e0dfc1be82450d16216440b8d3f0106391c1608f5311b2151c81d84bc8583143429d4245a02a24ac124895483e301ec3e888530d161e9c04183c9205626d40f88bf111f60ba465641f18802330a03dc1f112e609144ad8329065e0b044bd8721064a3384190872712fa01ec3e888530a5101ee0118017003a) (ReplayFast.packedGroup 6 0xf1c0118017079600840fe8c9d1106366c09182df060a04441a7847682170424041807d086a04ac052812d082a10cc1ff86b50046005c010810b0e560b3c0ed81fd193a220c12e82df060a04644e98b7124660d4473f82ca83b7020c1728335155a0ed2085c10b043a0294096810900fa10540418023002e076c11f81ff04ba09140518e72848b042403e84150792330c5e686291819076e041841f00460b6c0ed410b8106042403e8435025610cc09180a507fe366c363810b195a03540d88c0c821704b4011801703fa3274441841d00420ad41228305023207c4919816b0492042c18c84e91861085e0798e8a83df0afc31541b181a2017a095c0a5025a04ac369412d879a0f1c73b412b8212020c03e84350866338432d812d0d4221b41ca80a5079a005c1e5812b1b960c7c73d8ea3240a4294733890e8257020c084807d086610d40528ce1025a1a84436865b072a020c3678e7b0cee3bfc4e981b106c23272084cc41064219b4052872503de1bec39c873708724744253849b09660b3c084896d137e25644cd89b911621f0c1a687c5023e250c8d788ff0586161a084c217059e0a4c084894d130626744c8899f070e1a7c221866b0bea1f3443486de821310742958109020204ac171c5f519bd042669485f512a2042429d42939342254c4d589891156265c4d9869f0cd6154c08f850f1ab509164d08961058623d20f7c0a50da6338439283210a960d1418d8f09201e07bc12282e3249622fa122c501048907be052872519c21b4c2a5831b083a008c23f8a4305263792095d113133d03c62538438814b020c20f8023014a10cc21b807d0cda1ce41908ce10946366c07883390256179412c40f1814a020c219850900f902960529223158e33840528083083e0f3407884350cb60d5476881ee814b2b1c0418ce106c60d24052436399c2008c00b831b0872178c2ef8f091bc2410c104431b810610d4620834483630c6c041841f004606c418243218d4e0c821b0c1d106364554441435d919a22d415e88b885972e841654351883a00841a3816a869f020c74286c119c20d2621a812c85970b2c63a43259176233446788b516e222e47f98def15550c863368e84863f42e4369431b879a0f1c9184319926223b415d8918860b020c00b80a321690b8e17188bb06a224ba171c363069a22f2165cc9d0076481490d8985135a23dc45389a90b3e155467e8207163d0a4e670807d0106429416582930bca403c369872509fe0d12165cce1094635d428086a11aee0d12149c083214a01f43368ce11b360914612812a848b338403d808325660dc4385870f24fa42cc777422d937a25ac16188fc83630b3412d412b80f63bbc93e870d256501f61e683c700fa02940d8822d10ee04aa116c083078e0b8c174863b077e46748db412b8362029403e80f1010610741e683c707960f2421b91c10e9e36bc25f84b502562b841c98e7e83e322d445f82c3119906c605280f1182a029403e83cd078e0e42085c8f312ba0aec49040ef883a0084124816a814b03c40418ce1014a3f4407782e5077503be0788ce1014a3f4403e831d0cea0f341e385830afa17948db8fdb1d55029603e80f1063a19d424e407d81e2020c07780d703e201f467082cb086e0a4a03ed1bf03e2020c07780d3019e035c05280f1079210dc31a863903620c1411681b10c72020c21b80d301ae020c20f8023002e091485884bd00fa042c81d90b504a9091620e83cd079600840b3816d032e0d2476f422d883e008c00b83cb003a0f240dc81010926122c045830d0622384c1da874f04b619dc6aa41b18c7218d40418437019e107c20e8023002e0074295852f092604cc0458ef3036206dc1cc825a8363020c06980d7083e008c0d88231231107c607780a501e2091421c822d03e10c1668a8d291a4e33fc61c8c2704d20bfe14782c1806a3e42116c08301ae034c1228639181a32b466e8453079a008c00b8269093248142368e110d821d3c1ad8ac9076907c607880a5048a020c07780d703e103be05280f1045a03bc21c824589fa153c18e41f181e20b02077c083086e03c40778ce103e220e2077c083086e08b405280f1083e10741e68023002e0f2c1e4863f08de11b470886c10e9e47641ad86b31bda0ed4077830d066a2b2425e8ae1193a056444180a3031908b603d80a501e2020c122840105fe18745f2822d0c6a18e431f8bed17d62f642cf91f11c9a20a45d98d4b019621545da422d883e0f3401183cb063a19dc32c822d0d4e178c12c42ff81e20bfa122c3c917c603c412282ffa37e0b2e670831d03de3f42122c083086e0914175863f10723382122c083086e091431c82c199c20a4e1dd8838848b0f2467b8d13010618740178d17045a18d468c859f23e23d244148c1f1a96032c78b8c32845b1b4c18e4209910632720f8cce1222a04b660d89c3063626fa091c65b0ea63382080c101134e426c47441018202238c28788e08203144c28b899081df0cdc73f8107071e0d6c854846d0321029603d80f101de4acc08080a5024607c41e8831d0c7e1d8c37d8083079a0f2421b83710e9e164c8208987109e20847158aa9025a23941a788de83e303bc03d81230ec61974078831d0df6040404183cb0792261421b837109ce12d43428d3710b214348f2412381de01ec080812319c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e403f83b30e8610740b784eb0a0e3332080c07900fe0ecc0788743083a140c07780f5026e01f40418017003a10d431c807b01161d8c1b88ccd09ce23cc03890d081df0f24661810100fa01e4077807b0ec601fc1d980f10e860dc41e4841d0a060f3470b8121199a139c4c284af256618e4838808305d2087430e83ef07d610045e68cdd19be32b406785c9185e17f43d7412180fa261c1e889a8820301fc07884af0922129c03d83cd0792385c08089b913360fb4661410180f203c43388e850d2a12441e683c91c2e01fc1d987430df604044b2899f132a0e0c28788630dc1040603c807f076603c43a1841d095e1244295841f0ce23a1435984a7226201ec04182e9079204840808ef3027a34642fe89230a1e249209ec3ed124617f466f412181060f246948d150bfa10041f68be91246033c7d640f580f201fc1d980f10e8612bc041841d079a0f2421a863500f6164c07a84ab114a22c445484910a56048445140f5879a0f2403c807f076618d42c98083086a01ec0788743095e01f420e92b301ea0dc424f852b025a0f444c08121130d04b61e48993135204861f6850f1a29029603f80791bf901f603c807f0766020c0528ffd00fa04842198754824302947fe80f180fa03be21a8082814b020c0778435014a01e403f81d70765029607784ad096601e403f83b30d1a47441ff80a5083a3b942b18083083e0f3400b83cb004210d414092a10ea20b7414281f51b96045c0cb8021002e045c03f841d02d607943c5816903e23ecc5fa40ef80f201fc1d983cd078e01f434691c10af902961e383cd1b5e01e403f83b32382154431c908a80ff020c078813f00fe1d1421a807c80ff03c409f81db014a01e420f8439027a1d2c1ca807f226e03bc2f381b1002e008c0ff8083025a020413f40ef814a114c0ed843907fe020c03f816f108601e407780a3181903be20f83cd078e17ac6d7407f814a076c21c84a900f203c409f813d0e96107c1e68023002e0f2c010807f0cf604846e5811103aa3fe412c407f883a076c03c8507014a10e4078813f027a1d2c20f85e700fe0e5404180ef041207cc1af88bd05be0d6474988ba84130e5409f86fb083a0f341e5802102d6372c33f88bb06da22dc12482d9064903be20e83cd079600841b7847d02d6372c33f893709d6333a03fc08300f208a416f80f100fe076c21c841d0a0e04fc09e874b072a1bec0118017003a00841e48e930cd20b641da923303fa0c2c18b80ef240a2bcc49389ab135a23dc4d482bd0bee41fa0d8c083002e0b7c05182d9216904f625380a481e3076c0528079027a270407880790672020c1758745216d04f6041868300fa10d4341807d03b6029403c8083083a0f341e5802107923f7c670874b072a123c2548999115e0cac08f868b10b604f4283846f08da44dc6e58957041223f410b82df01460ed45828e1106161b9c372859b1d6e26dc05e8207125a0e143df413d80f20294341807d095222bc247899910ae21643af813d1282498c0758fa0827b210403c868300fa02942478999095222bc08f832b03b63f7c670874b072a26f404183c705e2198c09e88d1041223f410b8d3501d611d47458aaf03623a140e88225135e1b9c77b421780f2107c2f5812c8413020c03c81db0d063f7c670874b072a0b94770413d865604f20edc0a50946128403e41b183b23a2a0b4cba1112e03cc45d41099156170c45340a58106107c01182d5014903e61ca83390e620ee2052c0f9014a0e5403c8083083a44b41dd8e7f076a1bec39a8109065a0cd4281812d1a6a05a40e881b12392230c4678897042e22ea0d8c079014a03e48968395076a0cb419a841d07761cd428180831cfe04240968d3504f205a620e83cd078e0f2c01083bf193a1a045b88dcb02d648ca096c3c7236e0efc104412b99f61884691412399f6348c3108d2081f301e407c8083083e0bac16f85ea81f3029403c841f024609f42f585ed0e6638bc09f832d01f22502091c0a502461ccc1dd4123814a44b403e83ff072a01e420f841d002e00842f38e930246140c0958e7f022d04ae2b191c91f66308c5fc8459032e230a091c7350775029603c8083063a02943a3843300f9042e21980828213005c0108e93022d029603c831d014a31ec03e40a580f20c7404184350e9612cc03c841d0a060ffc18e8083086a1d2c19c80a50212065c0c880d521520e3c1da41098672020c01180170042045c339908d227647441ad83b505ca0b7c70d40a580f20c743a583390106107c01180170042044c23f80a507260ed417282df01aa465c6a681ff110606c41148c16814b008400b811302120294461410986721074281831d0106472406a83b50d1a0d6a052c8b31182234c0b488d080f3020c0118017014a042403e8435086604b408586791b36048c196915503b607ec16f812b076a10741e583c906220e4c03c8ae1097104ae041810900fa10cc21a810b0cf2366c0919155014a04ac09680170046076c0fd82df065a381416786fb226e11bc6dc8d550d2a42a41da883f24660dec1ae88cd11964c6446941db8216020c084807d086610d433c8d9b024610540ed410b821201f420a8083086610d4052810b048a0a4c5208122852704b40418023002e0b9411f8aad05b207fa122c10900fa042c2548677010610d4052812d0866) (q (ReplayFast.packedGroup 6 0xf4e5078a110e0a28521b2ca030ada0d4c1b28a00879b4a746db8b990e122dda1e5d2c70f2e36d4475871117110f261848692877b0ef459043c7a5f632b21e0c3a120490ef659e8703167d0ee67ce8f72876b1914202801115990ece53e80be875f01847f843ab807e050a0f1c033208a078c2298eb0874f099462c439b89864ca21cac7b31e990776179817d03b90e4e021841325b90e468d8836b0dea38fa090c2f31cb61e840908770871713240bc906683bb077407e438988a6158c1ed42cb83020eb435d8e7d0f960b2a1c3c16b109a000c7ac43858e3a2af21b6cb03014627a218dc27d06363e92168c2d106d90e0e94b8c7c809b01342d48285009e3cec2bc8a7e870346c432b84e10ca2160a108c0e501c613820a1c0e3004904ae104812b0da103be0a1821101de0c521becfe703c90dee2a88e3086df19dc1b74371889e03a21b7c2090da103be077861486db00bc7ff83d886d70c3c6ee8e0086d309943134367830634221b1c6c11dc90d860e4813085b718bc16d435f80264282175c5ad05d50d762b18f7a804319d4010435b8a9a1b2207ac2f302fa03d21acd2431d350d466c3835086ab038c08b4351a4fe179a1a7c6bd251e39321a6c4cd02e2211470f43498306323a13fc0591a961f9405a827f1d190d16377861686571e8c00243298eca406a192c5b11c210c8e18184710cfa0f9a190c30905f50c7e61a80cd17c90c760e4813e8637005409f416b80b205aa18cc27d0b5e359497543178fb23d7a182c4c103c90bae26c81e485d3194423690be85cb13540f842dd89aa085a16dc5a91ec10b662da8202801b00348ea42d58026402a168c563059f16bc6bc42cb84be0bcc35d837885273c54754833122a505ce0b98c7c84ff06641448f1084b708242704017802e2be212ac0171745093600b8ab08263005c0984211802e084209ac0170269091600b8d7c845b005c7db415f802e057a114c0170c1d086600b8fd4842f005c7354213802e3ec2104c0170d49080e00b902283ff005c7f041fb802e3f220fac0171ad907c600b8d7e83df005c30341e9802e07a20f2c0170845009600b802483b7393c272876c83af05e463e41d5832e27820dfcc511ece33320d8c017140d05ae83b8f6482d345e44144167a64a096209fc5af151504f60b98790825b060c775412b8ca21382091c5af04b504863c291e8823f068421681791f75044e13290928217450c8818e9115c6466424984068213062c80984d50203005c071804502ce3fb40df824d026103fe3818709144503ee2cf862115d903d607f800301f503c600b8fef1f621ee2077c0170426086401240a5802e3b2c97c86f4811705f404f408383760692040c45307bd01fe207913080fb1304977407ba376096a03cc40307f64ae41fc4023881242b2010c2551b7a3e1a00ec5fd1a1d005e830808300f201fc1d9801d002e008404091be804301e400e807f076646fc00b801d00f201fc1d98083083e18440858755094e01ec045802300fa1854273802080fb007403e807900fe0ecc37d896b137a26bc4db81ef1259008e00e807d00f201fc1d986fb130a26244ae898703de2482010c02100f201fc1d9801d02161d54253841d1dca348a010c083002e007403c807f0766042c3aa808b0c22129c24d807b0d1a12cc20e8ee500fa1bec05280f109ce03bc114810900460b6c1918e39025614f410189970042206c08f87be81e326244c385f71241029600e8079014a26f2077c07900fe0ecc00e810b0eaa129c20e8ee5083e01f42f38d20814b26dc2fb892c81170b44920407b879a01fc03c801d07661d441e587550d1a372c4b083291349008e00e807d00fe259c2e1896280430f341e5838306fa26fc6e58952802f01e403f83b30aa201fc03c801d07661d443aa868d002e0f341e58dcb08fe029200bc3cd00fe01e400e83b30ea20f2c3aa868d1b96022c03d849b096610744048ee5083e01f42f386fb0106008c00b8021079203ac089816f1d0a1a5437386e50b2603bc0e881fb014603c407a8c2918461af44b588fd045a26dc4ab82071bad03d604580351f6602643b6866b012201e403f83b3083a0074045807b10123b9420f807d0bce0f0407a8d2d1a4e348481b8fd281eb19ac1e683c90b2601e403f83b3083a0074045807b10123b9420f807d0bce05042b280f50246483c4cb40f580f2007447c808b028219ac048807f0782115435e822d137a26dc9048cff0b7a3f4a078c07900fe0ecc00e808b00f620244c6895d06a62522077c07900fe0ecc00e8021002e37d43aa408b803a01e403f83b307fe46fa00ec07900fe0ecc1e68017003a0f24078874301ea04dc0778101094e124403d90710116164c0968121132223d46ff899e825b005c00e808b079223f47d489991bb226da090c07900fe03c4257810101de03d409b83b30e860f3400b801d0792129c248807b20e2022c2c98121027a11fc096413d879223fc4cd8dff1371048608080f1024204f422980ef00fe12bc03e8023002e04340fe812d11fe26c498a898e825b01f41e683c900f201fc1d980f10e86040425390710b26107425784910a5601ec096802301de005c03e81fd00f201fc1d98639263d04f607881010ce23a1434a80f500f201fc1d98743095e45a445f88d3092203ac19188c5023e143c3c4412181e2) (ReplayFast.packedGroup 6 0x1a9e30e92248d4b10a41e280930f3a16747c1469f886e2cea34ec6b71e851a5e52e8c9c82e300c406e81711e561d5a34acc73213a310a345cf2319c10e1e1c38c7c8d0f04f462546858eda352c16e85468d07430c7ac467d9d4e3dea33bd0e70c6e0362334cca71982312c13287928ccb13540f245838cea155c2c144f98b52079431884f909f64a9405190268cc70a0c802425b84b60792140c6310b520a041c885e68a3318f406c40b7885a18c46a587ef016e146414486d9200d0af62d4837d1d210aee15e8437156e2a3c15d8a64852736e4149466183262fec4ea465f84f207247398217030a059a08cc1192006454a32ec3bf13d5196e5e18bcf178a015c0894647881601848cd464385e62da231dc5e113d9002e3f8800a8c6709e431945498c7e1522319c4dd09be15c480c457b8af63b32273c041072f16bc13d8eab1b7e07247d7839709cd177e2b48ffb04da20b218dc5af03fe07d431740378b3e468a007c037001d002e217800a83bb09ac0ee4101830a0402059c42d016500ee01d831a8a9b15342ef462f84f6470a316c42125cd18ae0e68f9a805700bc015429f86160a7a313c4dd21a5077601881dc87ab0f0c1ea461784121b32201cccf0a2a32a2130c22500a610bc147826115861ebc1ff90c8871b100c7ee843b07c60e348be46118b5e09dc8b88f9b1e25183e66e8515195903d60cc86d71ba100ce2fb83f6801b09ac72d87750ee21e8c3c280f508e600340194607a5f61de204ac63f087100ce01980948c0709c404f460189b607c22ffc3130b2a41e22fcc1c923ad17ce1118a388bdf18fc8c945ed92be493a18dc56904da47ea0c6c18b0635039e7de848101ce06322f2c4d50bc90cb6136845903020cb2281c5690a0517a61338c128bcb062428345df88da484207bc26d01ed002e6a5800a8b93072413c82170426059a2e3c071138d170e8d8831889cf139c7c245c18ede16f61328e5e8b3711cc00245939d0648122c6cda70b1709f42c5450f875a143a2c5c5af003601ac12c8fab22e1161e2d792ec8b0b3aac6df81f1072e3dda162d2fb0589154e2d287bb0c0217fc34e85530fd514e66d384850a7104fe29b813f0cea3e1a2bfc177177d15f63ec8e4089fb09b42b484fc8aef09f42d792b08adb060c862456b8096050a015c02d0056316a2b3c02d005631721f5c3eb0dfe1c145b244639e02118c78145558ade15d423586c31fc9151e6e8916a82f705ec63e453b82b649d229cc05120d914de2d78eec869f1abc1a745178aea145a294d1c9032e27920ead1c903a9090612082ec8a3f38d420292dc8a2f3e3c1be412d84e204b220cc067091212141d9434f8d6207921a3d205077e0d1c52780a313d50d1e1df920516110cb635e85691ff60cb43f0841923bd0cb68288ffa8607136c95f42fb8306099404e87750ee620c46c38183244a4a2c1a7401f8062007a0e9c847068e04ba07bc56924ad02c6181913b05f60cb43268ad8812b0bcc0be80f6801f037404a80fd02a6074c058800e8a2b09a404d80578eea015c3b645139b1e3e7a287c265006205f48954509875a2e0a281d0db1c8114060bf86b71df2244c3b98419220d09fe214827e80af1ecc41d8d4b00ad13fe15690f11d3508c6134900c828b08c40a240b39ba202ca27ed2071ff512be1e184af1e2d13a636983bf1435002e274800a89d71db43b98a531b0e17048b944e9909614547fb44e786160aca272d2fb1765101e0f98e548657092c0f2412d830615dc09640f38eea03cc19541219d3a079200fc17d0241004e00f8012871b155c7924249849e092494681e483d30184249812f03d2101a02bc2690c42167c147842f029a36446b8884b10aa3fdc89285ff040e43d402b838d1e9d12ee2b384550b464822257c78108ed11f620290ac87270e4c7f28e9087d72d8437e8b5e87530fac5858b7a84474cb437886ab03c9087e57e8d8f154d068e147862308561b6c1308f9f23160b043ba876d0446087c3d9883b1a960b1c23e86011fee0ea42aa858d03463d3a22ec6bb08b912ae57e8d89069112a62178d4b0be6294a24eca3100e22ca2095c12b03c90f3694e83cd093a1c843878baa893b0f3494e8b850e0e2e0224cc5af04f617aa1d3c9111c250d1637b86f10612193434942b185620d1218ec26b074d04d613d831c8027004c09a43ed8e2e0fb21f5c71907d50d8e269836282cf10840b344958aa24caa005c093001512460258a3e876b0ed47ae447fa46a441223ec6230c0511de04987f2853f0c4c14f43e58d060f9222fd31f197111760c18f42832b193c32986d08207040c0ca444d8c9e1a4a09ac44d026a122a227cc1f00be341a0a2c061081a0ff40a242bf8e2e0afa1fdc3fd07f5108e4f289db0e3627521c2c423070a2bd43908aba870b1c8c1c2442395ce2b9438f8ab6883f0e648fa441d943a288437e8a1e88272e745cd870316ed0fee7e08d5d06290fe6081801323ed0f4e1e983f90e3e1c3451243f9943a1c2451041f984f607e215fc71d0e462e1a15ec2bd157629ac15d8a92857b0fe415f82bd14bd0fe652d82c315110fbe56e83ef173e1c7c5bd43ef8e321c5c3888b7887db1c8c3858b8a87d71bfc38b8b7c86a72a8454d8a9f06a62a7207fd1ab01fe4a6c50843e7874202920e3c9d9038e29e457d43db95a647345cf870316f1))) (q (q (ReplayFast.packedGroup 6 0x63208dc039176618c42d4800f015e4b8420a803f0292071486391a50a6630146058c091822130c1dd86bb075a079431680b703722fec0c98dd1148902de2d4863101c6137c08d819f02de0974278880b0f920de4178811708ea35d405b8f72833f18c46b98df9204d046e26f80e31f2e3dcc36880b78aae179a01cc039181a2f34007841501a643ec2759131187e37ec4008cdd015e003c88d81b919aa003c6e8865f08be3ad45874039801e00e40cf8d9e807302bc00782dd0072028431a8bb1015e06e42a5846f082a00fc0a490c11bc2045c1dd82d51c1e303c6028c7d181630440d086b920a502862a581c501b210fa01cc637221a2eca007ccb9001e00e405080b70235069e3b687d90cfa397a08dc5450c6249dc63685a90c6200bc76783ff0a8a080c0a281f702361f6409b81e50a460f5c1ec84530ac612e417a85e6816f003c05080390a8a18c493b85a9040607942608cc30c620c5c66640a198a200e4050800f034e16a40f284c1016e33320d3c6310b52199426281a71a2a351c64340a18506028401c800f18fa08140d483ff081233041468cbe8353431c29982db0352335216dc13d19950b2e63e8c0b0f162a12141c0a10072003c1028c0d05060b2c2048cc2859716a40f28631238233346568ce10c6632741658cd4850718c42d492a901aa0a0c876840906f60e446b942058b5218c42008f830fb23d7c66641f78c6216a419240a1807200bc037800f0b5218c433284c50b4e31f40fb80a10d0e3302050c4f90c62439c1ff84c50b5202bc08d8f830fb202820fbc13d1815077e5398f8304ba1f641ae8d72807300e462841c5882a439a05bc4591ece02dc834419b8a66431a05bc53307fe431a01cc00f0c6200e42a28ecf24ee10545e386311d9e10541ff81450fb23d7c0d88bc88073003c31885a9007202dc0ef81c5218e14cc0cd8ccc83bf13148738415178d02de01c800f034e02dc1ff84151ece2f2205bc1a70c6216a486391c10a66077c8d280b7033711647d1904b02fe158c1a88772816f431c29980970b52332c654821702260994260876d0f260b0405b8c7d0512066453d87b90335077e5e483052651069e31885a921ce0ffc0be8f8325ed00e60078039034e071620a8409178d00e600780390c6216a40d383ff082a3e0c3ec920a834f353c606819f81a62f320cdc19700f500e61f480390c6216a4057854b21ce4a941ff84151f06046c3ec8bb109f20286050835b07120b6a050c5a903ca134c31886f50d5a18b4188830f1ae6157c0ef806d014207da0a2c5011d9e1084205400f801e32e2076c5891e5204b2007c00f19b9023e2008d16801f31440768545028a01bc057808f001e05d62048da700d23c842c784850a8a49dc0ff86090c0a14c485784d71c5a19640a784b70ce212f2007c00f1985023e16c8ccc801f10047af87d90fca415c23c84290fc6023c3ef8787005e014c04983c31a92352c22c850d21d23a346a8901b20f6069c83684c1033e066c102813b01ba05d42d0800f060e07146bd41a79d1a35447da81a720f503b60768c5083a709a40e940ed81da3352192d2df065103b607683251e5a3332192c42d01da05140178093181a333422c84c3064a1164216805307aa18d46708ac51006201c6a587dd016a3904144859287ab32b42618317198610248988ce1205a18941dd86d30a110c9631b90ed2552035421f83bf240a0ffc29983d509da16fc2508b96862f10043528316851b06843c740ed828a00bc19280ed051a43743b68d4b05ba1a52146c0af024a311a076c145064a0a3407682b5012e01bc05780d908f6439468a447b805e1a1486e428d864a02bc146812519fd0a360a283251a8e1222092c63700be0ffc87340ed805e43743b887690eda1f946a5826900a6024c1608e8d20ae0a341458125078609a42008f690c523e4c83e80ed044e2172192cc51028a16cc23d86c319aa152c192813d18f91b0e15a806f015e307c06c90e488f7051466a8489080210a401780dd213a06840b5877b2022442a15bc401085200bc02990170bca114c35a83d70fc21f643f188311a961f9404780b5140a415c83d828b056e11ec2e78d430ba516ce6568a5718190c9633290170b660c920a2c145179914062a290e907fe3b3a275c0d30879102e1ff8f82828b32e4628840b028a330c66e86c309d6105416c8cad04d23b3c955861d19c2333422c850089d71b0c362809723921b1c56f83c3199a335422c84eb1f451b1e1e18ca9195605fc22c8fa3209613ae26184ea8d8b01646568adf0eda352c66a82dd01651b0e057805f07fe2122205cc5119ba303433b840b199a43ec12e80d3082a4c348988cad08b233546708a6d1b464812360c691097d1ace0cb91c907762aea33bc4151091102e4098c0c8557035c761414588162f7c2058beb08162edc20582ab028a19dc359826f0ad249c2359cbd3240a3e8a33bc40b055643940578097081219da205ccb919ba05141558c51240a102c64e826f1c3a3332205cff52206102c8738605235205f4823876d1a9231f47c48cd489130b7463e42ab979a40bc60641d38c4a14020a2cbcd2286122402081450b6a0aac0e98e5485733e7415c46b18e4e14aa350c6530d424c22357c6310b521ab2140c55f0245065631885a9050206549848e2520491ab671f836b0149) (ReplayFast.packedGroup 6 0x314a098c1310302315a098ca6d0302311a092c039016b003c793840f0c6e4aa487391c8807300e46068cd5001e3c9c8b680b5016e31f403f812517a21e4462b4125801e3c9c05a8c7d081e45b405b81251ba204c4401905508a614d435d84f48263352c6a48f35213a2eda092cccb189a1e445e440b5801e103c82a847108ca36748b6807f1e4e018405a8cab19b63a6428b81e519ae130426f86b70c4a15ec6fb8263193502d6007807f19c2003c05a840f20aa11946ce851719b9047e03d8bce816b003c2078f2700fe45b482a846508e201846ce85630b764cd44058831195a257c7974061801e36746698c4d19523a6428b81e5199e137c2bd86cd19320eec1918eb5075a190a01cc00f00fe3c9c20790fd0c6e4aa45d890e717e600e463e80dd059500e6954800f0c6e018460785a900723dfa030d2a9181610b4604800f21fa2ec40298c11266a200c6a5916b016a066414481970c6e16d40308e6e81db3c9c20780b30f1502de0c8876a81670f842a580d9087501ee2d4837c80c31ee403d403989ba137c28b917707bd003e65c8061016600e404b8409016e003c07680af012e03646a78cdc81db00e404b80b3016e003c20480350c6e131408f80ed199a0e0c3b68d4b0a8e349c8638533006a33341c1876d1a96151c3b98d8704ee2b4435a91cf1919047e0598039012e02dc31b84c5001e337424a8fc309be09dc0cf40ed816600e404b80b7001e102401a806101da2f3c5e58495218e130c5e8853308b903b631b84c5179102de204813120e618dc93c400f8166102403080af0072025c00780d9016e439407640b78c6a4362007c0af0072049431b80b308120ff401a800f199a335426182710306180c35e812d19e21dcc2998ce11b0e39bc8b986eb08a60fec7e386c080c332e400780b31fea00e401a8061016e047c6668383028a1db208fc3af01ae00d47fa84c50c6232bc132900918fa1a0c66b40b78166003c01c8061016d04268c28c8f19c902de05b8ff50212044c3b98d8719ba125466a834919c104267df8ccc816f3efc1d780d7006a103465784951f86431c68284c10a66117465440618166003c01c80b70212047c0308adf0eda3fd4666814598fa400466a406184d22b7c3ba80610756070407187a30212052401f8ccd108e060c90281e31939047e05b8cac821302bc875840d2202052401f8ff508de13147df854b248a4304305860903723784784833d077609c47ca811722b60fec849816f01b613041d1876d068635240aa8c7c816f02cc00780d7075d02ce0598cb8800705e402c811f000605aa059ccc30166051401c86370c6218742f88cdd195a042405b4145816600e40078145032a18c466e4195801e00e430e86310c6e18d40578195195a17c405b8ccd006a43743b98d870eea20c4134809719c240b410982171e5e2fec26091ee832b151420a846f1f7e3f649168dcd0cda38b42a141458c6a004c31886370c6a3374076ccad04d2333466a8cf119c1004e20a8149007e11bc2a5922d225237840098116816f10a401a83c3012609a486e907d0eb60b043b6866b0aca0a2c3f2909f20c6110c6988d431046393c3ce8699102102ce65c8cc301da00e4059854508720ffc0a240b3816e03b401c8097015e02cc0a283ff032a353c15a80d8832b0ffc20091c1032a2f620a2c5a903bd02ce05b80ed0b5200e417290e707fe02cc3b681a70afe411a05bc0ed007205146598415218e14cc76791a5038a003c0a4803f25c216a401c81a9196a099465b8cbd098607dc0f2908f0c5a1aec05b41f786ce0e1a0d4c415234a32920a2c4151d9e46940e292e1195a051465f8265199233c466041458b524b8420a91a51d9e32b4089876d1a9635441448a7b0c2a1ee414040ed997200e40d48cc319ba09c40769093028a1db2076c27100b210a466690930eda352c3f28e8d1aa20a2466a85b5098603b430a41a9835200e404b80af014106c61ff8438835300e433b8cb9015e017c661810988022f32059cd4b00b24b7c0598bca81cb17a426840a389ca306201cccb9001e02bc01c8fbd014616a43188545087e10e41ff841501ca036417581090352014c65692fb05a106a63188545087204ae20a8bcc821315c497440e5814600e42a28631087210fc1169279001e3ef46b180e502121ba43768c2d0362067c0c98bfb05be0e1425384b31bc20452072c6310b524254350812a814700e400780e5181a063403785c9077e08fc6568cdd25f6084c736920513de32741318b13014648cc533418da61a2f32098c54521c503be8448131036d03960078d63181900e600780390c623034543818d0b52079402286310cae06a49748285204e096c07284671c1a112c73c8551092a4c241b58a4d01de12e20d4c5a903ca011431883811ae6179c12d80e508ce383408c80a306f504ae2b88f4a821318c42d48a7b0c260b346b9858315a100e601c80af181a04240dc8cd5001e358c6e8806f001e32b432f931f077e08fc97d8b008213003c02280af021206146b180ad0202137c66e806f199a003c32f931f077e08fc1498cad25f61af45a1411b87863c3201cc00f015e00e42d486310236358c0f287fd03522a1c0dc8657179637440fb8bc917860eec5e886bb075a04ac58641f7892a4c240f986ab09c2194413e90f7059d06a631885a90cca)) (q (ReplayFast.packedGroup 6 0x2f6208fc0071771042e0c38c7c81fb06840bb8e2081bb000c66f4079800e31da018d0d70a323b3a003c003000d00361b1854d0cb1001e0068007081200c466f8cdd0c1e10bc2cf807919720f0c06e8cd5090a15147908da700a201ac83692870eda080c8258ccc81bb001c2048f2d199a17bc44e8ce080f300340188cdf0c1e337400380eb012e01e42428cd502162f346a38c7d25aa33348e4904b0ee6361c99a8ce10aa218fc93b400d800e12540068ce119722a0c1da810b193a33545e68d4718fa468426a84ab1999003666f80070b5e037466684c5234e46a431e8cd5001a0a3c65640dda342130424a8ce10812025c9948fa30a6614d42b1843b19aa374c83940598be6007e0388b4c801b31f406e8130800f000c66f8007015e330c0068cb914120162006c0fd199a152c661800700a6103c778846b193a0f7c2b1800d1cb60bcc13581370eea1db425b87a30fca007a07ec00720961db46a58f17195a001c825876d085e352c43082890062014c0bf8fbb0332138c2f88097012602bc6618a091972103c07e8cdd0b3e48648bc84c919aa31f42a28ecf0c7e05ea07ecdd31b7e3dd42b18c9d03821e8200fc00508f201c485d4007979a001c00f8e910117003c66f401f800e3a4400f8059995a330c03d8cb8803f3a4400f85330a8a152c65c8cd50736333200fc41501ae05c4220863d19c2227466e4007800e000c07e8cdf003e016403d8cac80b300c4652885504ca1dec3b7808a803f000c0188ae307c219ec00f80590806334202ccae308ca01641e280310126412c3ba876d0ee21dcc4188d4b1a92361c6a88289032a2154657859f1d3a047c7e98c7d03ea32aa0cac17f082a000c6588ce304ca1af42e8401f88a6000c2b18a83199a412c3b68d4b032a007c65041959506114c42a801f192503f620a856301ae03f45718043032a18f422084a524b60234043823900ba18420cac0d7255e0f840b88003199a05fc82587731b0e06546738cd9266a338a0cad04b0eea20c466e814da4b2338207ec00319be035c0038059078a03ac04b814d0c7a05ac88680fd196a32dc82584c30eda12a40ea40fd8c7a443407e414d99ba05c42b1803101d60aac0a68297197a32d404c8d4524b1053615580fd8ac63e8c66640078ac6000c663800719663e8c65f80fd02e24434664863d113a331207ecfa3197e000c6638097015e329c147814d198a055466486230a1d001e0018cc7000e33040b58ca7029a33140ff8392800f0f8465f904b0ee21e143b68d4b02fe2b8c2298003198e00c426190690a6a33240b88ca7029a35c46628007150603f41798c9682e310540b84181881e3b3a0bdc4db20b905d62cf82711ad505c606b8d8c81db103c076416b81ae1fb20aac639014105162d085a3203d04c60be8f9918f904be7908da7258a080a059c8650ee21e143ba87a304d2089417980b2825b10047af4125878611da08fc0dd1c4e3a543ac4109809e4b742bd40ef8006343a076d0e7099e11ac77883df1fb219d422d81e4816b100422840b38b360772040c17f101901f60018bec80f7099417f406d8c420b1c8a68ef4807300e491c8d53039e3c92030c5b525ea395201cc5b5246e3b62001c00f015e000c01c8061012e4abc2078f2700fe1514059907301b23b3c78590c715c6158c229846508e207ec0768e9900da329c6628c4b1992074c65f406d99ba01641e28c7d012601b4264807b04ca02743ba876d106209fc797860d02e2315a03dcc471a0a412c35b84f280db01641e2800f01263134654823125de09943b684c104fe18340b840618072000c00780af00da138c957840f1e4e01fc2a28ecf00f603640ba804920aa36740ff846508e207ec74c8f4521aa156c07780610c3607cc744407b80064c34606406d8072000c00780af255e01b406c916d199901b698683e11811018697f82a7090e04bc0368e228073003c001840f2559000e01c8097001e3c9c00180af00c202cc8e44061816a000e01c8097001e01fc793840f015e01ec0598003189e32ac66d8ccb0062099404c8775106201847488ae30ac6114c797807d0336335a030c097015e03646a7843b19ae14cc03040038072003c793811f024a0204092800f1e4e00e403d8c7d023e04240018668824b047c2618039015e003c04b807b016601fc793840f024a03646a7843b0a6633740988029205a3d0a092c11f015e003c01c809700f602cc03f8f271d222b8c15e856308a6130c0928ce5264e314a092c12518ae311c1328a6c824b412c3b98d87205a45ca08fc07b007202bc00780970166333203ec00f00fa41a2084cae308e23a44793840f228644041fe848d03d2207c93b40b3881e02ca03dc039001e01fc793840f21fa18dc21c8533024a01ec63e84c90102313c66d803108b9020663e842d1ba22134710876d20962eda03dc07b19a90186030800e80f700e4092800f081e18dc21c853321ce43f403f8f27098604b4040802901321dcc6c384ef08a60f7c03d810881032edc08f808120d104b62618637087214cc0964131976e2f44018869c824b003c31b840f21ce3332030c6b700fa3d0a01cc00f00fe3c9c207803902de0494606916d20aa1dac232847100c231f40bd8ccb189a04f45e44061801e41542298d9d00c2145c0a2816f001e465412e85630262060462741458302) (ReplayFast.packedGroup 6 0x1e01b80130042151406e82611939000602b8013179e000405780070026008406e85f10066015c02e81870a7e025c03580b500d233e406c90e280d70004009802100ae03b4686406980be0ffc0de808e80bb03b45dd8c6700ba31aa02bc00100ae004c01084cf22b61ad46f2816f04e2004c01080ed01ba167c04b80af013a1dd43b688310b9e187405084c51d9e0ffc7c5844e80af00040098021006603742f8800701da015c0348c61016a318c204812e80d3004c010800101da03742f88007015e31a402ec05f14120ffc0978c6c80af004c08f4051813a35148374033856a000406e80130042066c076865a8003037400080330052014c56a8cdc8067015c0198f2719e600cc02b8f2700a2340400983bf012e02bc90280d919d63ee2028c03319f600cc02b8f27000200a406e818301321db402e8d010b3e33cc1ff8013004215141e1840100a233da02ec0dd000210bc014818301321db46a5886105220a243b887690eea1f244188e210392015c0258033002600847de80531f9a01d410e811d064e47f412e805d0ac607f417882f91d5e0d0c1b983770d761f3a02ec18302ea3ecc67a40578066001c632800100520374029800715aa31d2000c013000e2ee406e801300421434793805d00d2000401a8d7117c21dec3bf805710561ecc41d810a80d300cc06e8013026101760098bd9006700cc6908033000e0174684801300662f94057805f07fe0f0c009803301ba00842cf85450be228246898da71e420144008806b00d23654943876d08c61a5a02ecf2718e100ce019803680a3037421780130a72008201bc013179900ce66e803700a23c9c06e842f00520e0c3b68d4b10c21f943ba8831002600842a2859f00a6017403c83c520da11e4019407981ba4a240098021196632f4204854880bb0374217802907061db46a588610512075c71081990eea20c400980210a8a167c04983c30f3a130429781f302ea09cc90240519e4e004c010854501ba00a4029842f015e136c0c18e21013206643b693050a5a352c3f2847910c200a40288cb3006700cc7a440519412330a01bc0dd0b3e00a421780130042001c01b8051257631247a4861d030101460038c42806f03742178029012e472404c876d1a9621843f28e210332004c010854500a6001c26d93050a5a11e47a485f707ee312a009c01301ae3b0c06e8ccd0352004c0b58cd5002605c406b8415000e02bc6708cb918a2017c0a48e19187e106c92d805d0472184466e401382360f3c007800700a2004c01b819518aa001c18e82fe806f004c0038079006e311a03cc01300f2046a01bc01300a2001c6228013000e31b408d8013006e001c7fa8495189e068c62b4013806e046c1e7800f012e02bc03d8149007e152c237815500263e3487591030c9e34e203dc07b006e046c1e7800f19863fd487591032342191c32b8d3880f7046c03d8cac802708640aa801280f70f3c007807b19bd0146028803702360f3c00780af09cd0146020803702360f3c00780af0292105407e4037806e09c46808265006f10540458037023632b417f90930eda352c6b88ff700a2372410e8d91198a10546e4821d1b220f3c0078ff50c8e374466b408b82360f3c045403782360f3c007800718aa10bc08d813f220616240038195051e314c56f883d006d01e61e7800f00f104fe08d83cf001e001c0ca8c77006a001c03d851518dd046e0d48cb882170a3c2178d9104d21884810906f006e081c892822b226601b207ecdbf02a20e9c16a4095988e3c9c65240218042067c656402181fa02540858bcd01ba07042cf80951e4e10bc049802104e2397c3bb8ccd023632e2010c0951e4e342c04a813f01c603742178bcd038207141388e5f0eda352c6b781990eea1f2431f85510b3e00842f8809307861e742608db302da05bc1a18f53039e1a346aa8d1d0ea21af41ba41cf8ea63aec3a541c5979a03740e0859f012a3c9c014842f199a09c47a48e5f0c3e1ddc6958093023632f20e0c02119b902560cf8007188e00840038c75179a0374217800704e2397c3ba876f1062069c94483ff18ae154404a4021804206a67938135800e3142010c135004204fc0d48187033e2f3401481c10a66154468281c51952130c22e41c5833e32aa0e0c0af012e036409f81a9030e067c5e690e3194e33fc200856d195106a60cf8194834f00a402980070ece1dec61d4021826a04fc5e68007015e00842d781a72352282462541a7826a2f3406e842f012e47240d34021826a04fc07181870c7a2f3401480dd085e16bc6e9802104ee14dc315856305120a64430877b0ede1f6c04c83dd1ef605bc22983ff1efa3f1c6fc855124b9069e823876d1a9621841448020827f03f463e4135833e03f40d38c810c7a04d46e98277027d069e0cf8bcd01ba10bc0d3866705123294010c2770041069e5e6802901ba10bc0d380990eda352c430828903523cfc67441a984ba008631e85af1ba6008429b41a7800e069c0d4826b18b506a60c3818304d633b20d3c19f02de001c0d38c61052e18f47bc854b1ed5069e0c38366833f2f340cdc0dd1e2e17043bd41519b7e07244888025042a0aca07ec151179a025c66a909d0ef61dbc07e929f208d03f607e8f27197103f65e680dd085e03f40038c72832b001c632417ba24e272a098cbeb0a2a)))) (q (q (ReplayFast.packedGroup 6 0x2a045c04d00d6003c049800b000600040458187185602846004093813a002a035c00b00d6024c04ec0011e4e3072049c06b00060004615800f07860134029859f1b0a01ac0188001184601ac0058001030e3002035c00b1e4e358c679800b00d603d4026916b0f02023c2608d63000603f4681406b8016358c03e404d80d60134005842d001e000c0498f271ac602740c581872026152c237876b04ba2f6c5de8bd50b3e0f0c6c2901d17ae1874262409d80d6002c6b1804d00fb00c467d406b80620004611804d00022ec40008ec301ae3012026c00b1e4e0084018804d1a12002c0c5876b17bd01360018031009a348c026800b0006062c3b58bec809b003c1e1800b085a024c2cf8621009a062c809854b08de097480e400b804201348b68cb9009a01ac0108a950006002c681807d001e0084026806b013a153c54a800b0b3e02d4649407d809a00848f3806a80170374026809d0a9e0084035800f0c42179435a8267001501ae02680210a1a003c2dd80af22da01f487d876b0372374412e816f00d6008403e876b02de314407b804d22da40bc67980ef051e034a03ecc7d085a3144010804d020206848b6800f00fa167c5e283c3017101f603e8101827a314207ec125001d03de026809d00420354325409d809a0084286800f0b7602bc07e83cf013a43b406a8a9503723744902865c813b32b4007809d0b3e16ec310828f01ee3bf441b882b0bd903de007809d0b3e03f41e18c51085a03dc6e880b881ef02740078621009a152c07e802121f215745e882b71991027604e80fd009a0084628800319ce32842a5800f000632c43128263075a03dc17986b9105e13f43e3845306f2405c0b9409d809a008400780030b760eec658854b013a06646e891db202e17942368e3a813b003c0018ce700420eb41338e73009a008428680af013903f6010804d01b345b465c40d398fa1f5c65940b998fa05cc7a340b5a02e179422986b50bbd002e007920d001620a2056c71b171d028626684ae813b06240dc836c80f310842d585ad0bae491a02fcfcf0bba3b42007c021009a45b465c8021015e03742f88cdd001e01e4661400f813a003c06e805f10aa1df43b48d6717990276010809d01aa32b204ec04d001e0744010916d19ba09f42d78d65015629d412c81890b863cf2047c18b1bc9022e01880011845011e60e8401183d003e64e80af004243b4023808b050a003c0269013072d01360188ccc801f0134007408b8006022c010804721da02bc13c808f1de2448c0e4809d0bf21644556825324560d2a04ec6530b6e46f2047c0311a41022e972802080f701140c28101015901d63fd805d0a5501ae972834680d30354989405d89b21aa40f24037880232e2018c0370062037402e8bcd195a3c5c3bd882b256900de01880211ac643b401b840f18a232e41968c9c806f00848768d6301aa00c42dd80dd00ba363486b806b006e01a465c8049071901a601090ed1ac6167c2dd83c3079e4c7c03440378042035487685bb1ac601ac2cf8037078601d4551857d18a100de01080d521da16ec6b1806b0b3e024c6618cb919c245e401b403199ba000c01080af006201e62048581081201e413e85af14ea162c967817a80f318f44e74031998601ec0188cad01ba008406a8d6321da36643318a99005631440b78cb900a610bc049840108b233547af8f4109861f648278d4b0fca45e42888a050bf602e2018c05d179a01e406e80211e2e1dec3be87db0ed21fa466e82851b4a3e9c5418cb9005e00c466a808b07fe102421a877907b23d7c1eb8fb5198608742b18c5108a604dc82b83f9244e08d2018c0211f4e05bc4028c8f00623382045c07919ba2a0c65c802f0786037478b877d0fd21dfc41d877b0fb60744147842f0006008404980af0a8a10e430e808b1986004c200905707ae110c22b855281170ad42c64079993a01e4286805d056a08fc06e828f0006008403d822519ba09f42d7825f22322c4430e82cf0bd6365c5ae8b150bea2c5a03dc05d179901e602e8bcd19aa037478b877d0ed200b430383ff056a000c01080af19ba01e465c8d670b1a330a03cc0491ec501a655188290fb2496403440758786167c2b48aa31782325c62287d9025901ae64d8cd719b6313c2cf86b70c3e140c78c8cb680d332f47208c5680bb017402fccdd2306008202ec415004240bc02e85631b3a017c1e183c51965017e010841500ba158c6ce930d0126017c0348cb70ad24b9464d40698b3e105487d825d01a63f4c414806921b218747644069a1f609742cf8fd310524984670405f8042105402e85631b3a000c077856925ca328202ec021082a4c3481780d30006017486c861d19be008487d825d0126167c2e68cc302d2335202ec0210ed605bc87d825d19be01741e28cc1152e332202ec0930b3e33547e988290299015e243832f22cd00de401882924b211cc56240339fc63c5a018c6390b5e09ec24c879b15dd00860008c0c802710041ec400780a60a3c88440018002004c0108097015e00c40098021000216bc0fa8219000e04d47938037005203742178d09190a015c94b4007806e037421780af0066017c003904700af1dbc0d34033802600840008097015e00c61ff8030800f004c01080010b5e07d410c8007190605e467d4007800e0004009831b0041) (q (ReplayFast.packedGroup 6 0x4724084816d0ac605cc1f1416d81f632740b886b702d903ee003859d01f505b600380d102da114c76c8173802235820b8cc2d1a5e20d463c4109808e14cc029804f02123b3476c84df0ac6114c0f2859d0d7a05b627a8e4b0b9503f6003804702ae138c073814d009a05a437b805301a205440a5816b02da03f436980fe81fb0b9c17080fd240a32e20b6c00700a6138c026816b0d6e055c0688151029605340b682e705c203f4274416d800e014c271804d02d6011c0ab80e7029a05a437b80d102da37a407f416d80a601340b586b701ce053402381690dee05b45bf8ba70e122e920b6c4e3009a052c3694157800e03440a6804709c6013407381690dee014c0a8814b02ce055c0b586b724be138c369841d0b8a187c6878c2b19e234a20b5c007019a2f3468d8d11047a30b20abc00701a2059c0ab83be8237001c0688151029a0a7c18a40fd800e034414f82d724523a9496b4047800e0344782800701a2014c578804d025a039c0668bcd01fa011c65c92650802346420d8d1481fb001c068805315e230340a08cb8809b001c07380d102a2053414f863f0aa201340b5405382963372026c00701a2358400d829b018606bc782814b029a0a7c31b8c3d009a03f408d85971d0e014a0b5c31507621a447ab4169800e034414f8637221e0a8c06186190b2e194c2d8919e8173001c2a280b882cf103c21e4163895a0f2a0abc22f0fcd05568e48197038d05460038063035602fa0a6c00701a20a840d680c282972954003413f8af208fa05bc66b00aa1a243fc884f07ea471c81440ab800e43bc05580b7179a0f1c00380ab0016032c53083bf016e08fc22f89ee8157001c06580ab1e3904f651a8a330e0628aa055c0ab000d04d66448cb8815702ac0c8412f800e032c05540e7800e06bc07340f58536001a073c0d11e1d0396003850d09c6086407280d121be0ffc64440e5825e003200bcceb01c90036003800d0196005a006c00725822f3401782030b3a133c2dc85b71c2203d423486b501ce003409a8cb1180a32bc68282710d4504d635a8cdd08d205bc018ccdf00623032098d2f3000d04be66682d919a904b600386372585049631490a32035047e27f8006823b09a4324411b853a398c73740018eba1eb400040d98b3e036208cc6210b3e393201cc2ad081e00e2088c39902c606ea030c2ad081e119423892ef02163b342b9806082170ab401c4017a31e19040ff8545099e1534750801701ea12043584101881e448207ec0d10c6e169a07dc0d11ac2006c14d80c323da0792058c321016103de1048d8081eb152c92340efa1de001a074c55115e101ae07485af03e2137c03540e983e209f46b2816681bb089c06f878c81b309a49338e4e81af00bc20091c707ea08041eb83d9040e3dc2034c0690e361c3c5a840d58ade365c2ff859510be0c3c1be81ba81a716a4318840f00fe1abc2f383df08ca096a00ac69b048a0054156905f1d79031e74d84db0a4e0d6205ccc211fde1ef205ac55904ba424c8e5877108421f741ae85e6815f152c2358555214d02ae0d78c2103ea094406140a1855a3914061801b00c6422482f81ba80e71bcc0da8072813b032c21e409382960bda047ced70225022e840824480fb44d41e9407784d218842cf8091005201da03dc4050a3e3f9203bc1db10c9002e005807580924c3c003406d873e0292005c00700da16b406581e509be0c640368007001646c2039c39f018501b62d7806b800e0794065827d1aca09642bb815d015501a65948701164d014e34882328003000414a40518ca20d7c17c80e8809b1fdc6f8403b803200440884033835e4adc8da403184d20142003c001185d000e0018cfb00020c7a001cbe5000e000c018804124a900c600085bb0be230d49298c9d1a123824900883307fe1ddc82c8adf007a308a003cbe51a4216bc00180070006031c02d8031019e39d494c8289054a32646118d93043e08746928d590c720752018c0310006187451e40318062187406787c0806300043118551186d0086065843e801f091c012400b81963692003ceab1d3e3ccc0f24003986a00060188ccd0042036400080dd051e003c310859f085e000c267853f0016099c01d8f1701f6001c53180330ef61dfc3be86d910561ecc41d87e90a56173c23c806d20ae21a441290f48077063400140018002000e0058cd4800300040108003015e14fc267930d195a43b454a80d513ba01a486f802d090e123c7ec82091ad209d401d911d1b8e06dc1ce8240807707cc9698252805b01d40f24001800600c469180310002308c005803100fa00b49868cca805b002c0188d1d1ac60354876800f0b3e00c42a28069255e435c21f83ff0c3a00b42b38d09193a09b4901402d801e00c45e98be700762f72005c003006200b4691802d0016022c026806b00a614340078031015e167c03983c3095e3614260807b191501ce016800b1e4e00c465a402d8016022c026806b0316003c016808f098212bc5468f271ce63252016c00b0116013403581870a8e1df43b4854b08de062c79380530006024c04e8cef044a01dc016807307fe04dc2138f94813b024c005846f0116062c2a5850b008a046406d804d0126002c04581870a8e1dec3cf901304ba000c648804d00d6003c0018a8502ae0d5c65082250ad20012049c08b23d6) (ReplayFast.packedGroup 6 0x1af40404039805601ec20780150ac60f3c87384390a66154401c804f1db2114c66680af012a464465540af999a33841328e5f0eea20c47978cdc8073103c21c853321ce01ec79380150ac602bc132803918a6333c66b8c9f02fe412c2618225001203cc2304039815e099420784390aa214cc873807b1e4e025c00a856310ca04743ba88310f4600e46958cd318ae328c26182250012452c00240398056001c20790e7002a158c797803919a102be015840f0872154429990e700f600542b183cf012a34146498caf195205fc40e407b8056103c0378097002a2a0c09f80cd017209940578ecf00f502be01580150aea15bc09f8f270bc217540f2837d1dc6063c3c58a5880f7103c8e0801500f61abc11190ff1e4e439c21c80af0a2e0df423286270bb6176424b8b1707d63382057c18f0f1629a453882e314d501ee00380150aea15bc20791c11e4e4a4423e848300f602bc28b8f8f01ee063c3c581e501aa29bc355863114e229ac37f8ce0804700ac65680070056059c20790d715e201bc00a82650046123476c8011009e030405f823f25b204cc94880d3091627b4225832a8047001c20790d701d2011c0b3801500460344069c0d315064bea068c02b04ca01bc068813f0c75034601580070c820abc06840d384ca059c30e80e9081e435c8908f27012e00542b191c9199a338466e8a9119a903466ee80c9a222001a05cc02b1959028e09e80a314761c6c51840a38e021c3c5174099800e48d48dc859880ef2d445a385fd1635005e015801680db00ac6d04047800e0f9c03680c28087001c95380c4804f3ae40034015800e00ac20783df004e00548bf8060802b001c013840f07be11ac1f180110c62431c76780b9002a034a013c007081e0f8c00883df004e47047c081e50086488411140438056009c20791c10776001c20783df004e3c9c04c8047086e3e040f291c108d611c41f180111aa645fc021818f02b63dcc06285611b9e4194670818f01ce178c40c4043881e0f7c0138f270132011c21b91c108d611c41f180111aa63b348bf80772392010c540830120ca1a4c18585990ac23d141a7820906a501de013840f23823382023c40f004e47041ef846b06de44e2013c40f07be11ac238917f1e4e009c21c8ecf09461544111861719c247240cb80f4804f00ac20783df08d63c9c8bf8047031e3fa4051846508e20f8c0088ecd0c82009c3a2830120ca1cdc03b834f06a501de32c84e108fe3e72013c007081e3b3474883df08d63c9c8bf8047013210dc7f480a308ca11c422983e3004e00446a980770c8a07fc32c8f9d1b9e166406292fd0a4a12f203bc0070056063c74e8bcd09c2195c1a786ab1d5e096405e903d04ba4a4466e80c9191a33fc68a8c271a3a34a403b838a819300ac11f8bcd019a0672023c02b081e0f7c7488f271fd2028c23583e30022354c766917f179a011c06880ef092608fc0cb8287002e0322077c007081e42b46e740e787b6039c38987070e422e2a073c0e70e1e1c6c5d740e7970e1c045c440d1800e417c06240cd80560f1a064ca5914ee01c451440a3881e0f7c2358f2722fe472204cc02b081e10f40748641000e00ac20783df15e212941f18011017e11ac766917f1e4e3a445e6823f239203f429d818e808f11c41dc8fe88087103c5598ab907be11ac2298ecd22fe3c9c748802b179a327411f8a5f25f601c499181d9014603246324037800e010c02d80cf15c610ec2528086805b1504267802c8057001c0738097005603345e680d101de011c01b816715e2103c07481011e4e45ec1118ad70f16063c4ef89e7013217f44e882d301fa04a425293030765026600380cd179a039c01580970f1600a404880990eda348c07d8d1922f234a201bc14b01ce04d4003802b01a203bc6618007019a00dc5e64047800e0344957800725e2330c65c800701ce011c0688a9919b903d61f2924d05fa2bd2077c0070832008a073c0ef1819020e04180068173001c25092e280a70fbc15f80530e361c4c5c04053857e2e0c3908ba8809b0ea42094047800e033411e8bcc8077001c186831103560692015c04d000e011c02980d10296053401d802b0a8a152c256843102d21b4c69280a5023500ae003803b081e10241ff80ef008e014c06881510296053414f80cd179a04b405c80f50c3a039c35a86d31ca6082412684d50cca061c2458deb0d9e14142ce866d0cf205bc18a84b90536358419d90ab1f960bb4015825d1d02392460e40f5800e03442d38c2302823422073c03b01de1874606840f07fe011c02981411a12001c0298271019a2f34014840f081203bc26a86650a0e16740b78e490d7205aa01dc00700a6011c07780d1224205340a880e702961b4c0848d250d7204b437b829f02aa14a418a9249021e378452480f525ae030c01d815906c9043e00380d102a20a7c0a683150882039c25e84bf088e122c03390310b020b5c1698143021e0d020aac3151f8e0cfc0aa411b883a187c6914109800e05340688053008e4484073814b0da605a437b8d251a3a348c35c8108808f001c877800701a23c1402340fd93ae171c4e64047800e046c07e8333008e12c425184e3009a014c0a580d10d7a1b4c29480e302e6045a084c6db144d03f6003804702ae10c430e814d09c6013407381690a66014c06880fd1e4e))) (q (q (ReplayFast.packedGroup 6 0x332206cc36919c101e602a807903c9035e2a58168816b4bec03440558a9601540008021087232e460683ff01690156365854b087213140b4821907fe035c66a80b904ca000465c8cc3022607c47b48f9300aa1094771876d084232742b18f6c81af152c0108c0c81a3083403f40cb812e152c66a805102d100d6089876d0a9600d205bc075012e004c08987710ed21db43f2826520fa1d6c33580910786333466a8ce10a9e00d466f92450812330c02a923d084a0fc41f982210886038c2659208806b00d404883c301b210ac7eb40a1829a0344065903e8137042404d409382120382028cc0d00a2039466640518a8a03b407d805109c631f426480dd037e035c05c81130eda02440a440518172004c089877109c615143b4876d0fca352413280e90a1a000495280fb01ba03b40df8cc319ba2fec0b3907d18fa02847de8629203648142b18453099218d410e8227026e037c0928491012640b402880b71bc2040c8488afb1d32058a009c545181a004c076c0dd01fa11e405c81130eda1f943ba883104ca03ec3008cdd1986471c8248cdf082e0b7407b868b1999037620080fb1985028607280fb198610040504013817209940728c7d02261dc43ee87690eda024401780dd086a333426480ed01f6330c66e81490802004c80d8f1f240a18d40df8563026e114c98381248293330c66f921919b903b60768cc30802035c0df40dd88720ffc0728409014306fc06b8c7d199a132405c81130eda02446618cdd2432028466f40d781d602e4132907d18fa044c3b887dd0ed21db43f28d490a1a16ec5fd8ccd1986132402a901b0402037406b4147839a0562042c14702920212044c05b00ea053c09580410112013a0b4c075025610ea0b3cc0d159632e20b2c2651819058e6aa814a82bf083c19e807e82bb28bc0388b26807300e4181414f80b601d4024400f80b600fc007804881130224523808680df01bc0a7407f80de01fa03dc06f00f5019e0378066810f021c5e6408981122f32042c085179902360468bcc828f051c5e64149846e2f320a2c149179900f601e8bcc807f00fc5e6407580ea2f32020c0411799016e02d8bcc81af3da406b40d98c42036208fc11f087d038e2cf8144816349bc058401981c60062039c0730445030e05780c282b3019410d408780b6021a044c05b0111021602d8084826702cc22240e1866a026a00cc01901c204ca039c05d00e5055e28d852104520182028c051244d04be0808004815704bc055415582aa1c6c3908afa82ab05544f28afb15d21c7c21b8af682ab1c6438a8af513c610dc5734151832e064c0258354823f058c21e406980d20ef2015c01502010036015800c814300ac08f40078142001a039c073000d053632a8006813b0274003414b8056395a063c0c7000d050688b80068043008400340338066001a09fc02b0d6504f61248006827748ec00341398562001a09ac41f000d04ce1d98006825b00ac84741298f7a001a08ecedd000d046e6f8800682333af4003410f8056377a085c1a5000d042668f800682034b6c00340fda502001a07dd2f1000d03de734800681eb4a4400340f382be001a077d295000d03b6835800681d306cc00340d5898e001a069ce45000d034642f8006819f397400340cba1e6001a062c02b2169030e0158e7081833b0400340bf9d36001a05ece97000d02ee062800680cb0194003406380c6001a059c2a5000d02be1568006813f00ac1dd409b80560eda04ac02b050d0206154800680ff00ac121407b805608ea03ac0cf000d016e02d800680cf00ac11f40618186001a027c0bf000d01260608006807306bc0034037836a001a014c0bb000d008e05e8006802b032c003400980ce001a002c02b0c8100060038005179a00040b2840f000a2f34000800900923032004c0151b46002200aced9000a2f340008c0d0056001c21d80150cf610f422d81e509ee112403a8db11e4a36ec01180c3005213841568eb28053001c0158db100ea005433d845b03ca057474b80e90c81008e28e815b0cad00260028bcd00023032002c411006d000600a85631e4e01ec00080ed0172099472f87751062008c0028c53189a04647978008804702e413280011cbe1dd4418840f0302187400a8563004617342ce81e509ae13642bd8c9c804701ec66e400580f6337405c840f01650006003802b00f6103c0148097002a158c01c861d009e00046498caf04de026c3ba88310b9a167c0858cb08003013c01c861d00f63c9c00a856304ca000472f87751062489400240099e4e02ba002c2651cbe1dd43d18c53193e089417980048003001c132804f0072187403d8f27081e00a40008c53199e335c64f92d508d6089463e817d1db2387c04f801103321dd41ca80c48003099402780390c3a3c9c00a856310ca04743ba87b30046328462a82250012078488f8d93027604e40e1837f0001008e01580150ac6099401c861d10ca1dd441885d30d6a1ecc037804f047e008c21b807f019a0b241d280610e361c541de8b3b014a19bc1e44061800e01fc7938d2b19a6315c96a834d18f9013e0158007081e01ec04b80150ac6013c7788ed901020254667811d00c23342057cc5500fe315a04ac081009e00e430e807b19ba103c17d40818056103c0278ed908a63bc403d83cf012a32bc6558ca90986) (ReplayFast.packedGroup 6 0x1bec02180351fde011424d81ff002638f49688e8f019d01160198439008700dc00f800b0df610d40ff802d00264b447f780cf0036048c002402d8066002c03a8069005a01842984037803e03ec019800b00ea1bec01b8043008a10d40098069005a01c4051833f08fe0162022c6fb002600d2021c01f0016008c01485b5008a010c10b4045801600a400a86310199007e37d801f008a01e405785b50df6002c936803300ea02fc0348435005a085c03880a3067e046c0268127022204ca022c6fb0016007c936803300ea1bdc03480b9008a4bea02cc023024e051c18a40458df600cc005801f24da1bdc01a807500d210d4016807101460cfc02c80450ce607e40024045801601d401986fb003e49b401a843500d200b403891750145007e37d830f0612020400f8049009a002c03a84350df601ac07a80b9010200cc00280451b7e02d2026c0070092032410b86930ca2193432784e10276165a024c0790445007e01986fb00e602fc024840909660114026801e80e71ee41d080bd0689012618486fb0d26193c1878033017e165407a8045006b013401a404581020c2418780330df644fc00e80ba8067002c37d84370a8a02cc0238044803f002c01a843300ea00cc02487031726007c51c4045801610dc21980750df6151425882230089007600580750172000437d8a491bc216645f7866f1f964bec039807d086a00740418b31168601dc59683d11a1d007659b8b3f165e2cd45958b1907a20072041c0070df629243378bef0e022dac5998aa5168901f65a68b4b0e022ce2039c00b00ea02e400a80010c4632746878c2b1ed23462035c309061e11342ca406180e2127c051404d8c3a0fb402640598cde1a4a016c05916e600b45ba405980b22e343878b9480b31c0c0564045817200cc02280490e0601645c94049946e2e440388b4a808b1c64161870d16a100ce0058437086601d40198045093a1bfc0ae404596e61bfc5ba4033941628b40388b228027029402e86f2801b004c5a98b570e322d9a005c00b001a01ac4af80b8801b002c0b280b88017003437d80450016011c01985e300f900ce02386fb001600cc08f8431010d011e37d809e808b1bec04f80070df604043698073000a047a019c007006601846d48049021a041437d90d7008e0064006809d1bf6027c02281411bea03fa024c007006610ec37d90d7008e018400c800d013a37ec04f804501fe12c425181168067001c00686fb0066020c04980490962021c6fd8440809310f401986fb0106024c04c800d0c3a303404d8087094637840308019005602e408a811702de004402592a300921dd414487b30589026e0038dfa8133001c00686fb0a8a3b4c6fd808681271bec86b804680671bec04c804700c200ac00686fb013e00cc0494099800e003437d8099013e37ec1e940998df6027c07f402b825600aa041c339013501f603e843e80c3001c00686fb013e020c04c8dfb0a8a018403e4083800e1bec04180a10156011a050c00701061bec04f91c9032e011c2a284228107001c37d809f014247240cb808281431bec04f811f025e00342f085868133001c6fd843e8127001c000866100a204b2046c00100a232ea030d14707820182043c087142a284c3808a0c810f021c513871b1431021e381870f142d020e4f389d50e062792015c145007e021a009c6d916a61bfc3868b54801b004c4ff802b13e21c34381870f0e1227e44fe89f513f63c242588431001900ae00989ff0df6026c0498337067200344fd87050e0e27e421889f480271bec005c00b008d00364e489ed13e601c4046400b80e6055c377843f04aa18342938060801300240af8de31f95001e2a58013000e003437d8223017200ac00686fb0016027c04183cd006a082476d4035806a013438d870f1759020e003800d0df6002c0024035809a2e143808b828057001c006800b005500b63808b6e8027001c00686fb0016001401680ef002500b6003800d001602e4015c6250c4634b2009c00b000e003437d8005099e035c000802d231e079487380b9091e16747ec86b50026035c0058c1d1ca23432003c02b0a96003437d80d700160b7405785b5042e080c26980070106027c0598079086a032401a80e71bc2057c02f80cb0142004400d8ddd018a46f201ac035001a1bec2da82030166085c003843509a6152c00580c30d9e04f433682e8806b003437d85b5040601e4064821709a602bc16e802704ae157c09a834a801b000406b80b90016138c65c854b006a04c400a814101de0404871912101324bec1df806708be00340028f9d166a02c429e8b1d102a214c7f98b410d1a129c39b8f06806b338400580b9181a138c01a837b22620ffc05b8cdc806b002c66e80d701723034089876d012201441e18cd519be167c01a842b0f3a471420084c118fa330c0f2854d25063a72066c0af0b6a032e02f80ba816701e405f408386260c2c18780b3010501e61f387b90179017e0f28f33029500d601a80ca80ab01041b0400b8a9608640058c0d00aa18c430e80790c7205a4111805f02de13ec06c80b904ca411c3ba87b30b0a019c06682c9074a01a4670405f80be03660008cb880bf02e402a816900f21354269862f00ce002c60686390c3a099497d90930c521dd463e87b302ee03641648a5905120eb402f8e89027a)) (q (ReplayFast.packedGroup 5 0xcb40448c028027001c03a803d014e0644008c07500b6013c0a7803d0152029c125815b03c9003603a812b000a10f431c8ce0800b00440028cd50016004c3b98d8706920032005c0071999001605c80050c3a188c0058075001a025c04680c7042d004e006800b00ea16f405c4005801a002c03a80b9000a144c88f4005993a001c00286fb06361b4a006c00b002a3032004c08f2479001637d809f000e0024005801503262fec006800500230eb405c40058016001437d8ab7157e1c4c38b8abd1576420c71484350ce22ad406c400d8a8a002c00a8011001a337405c8269181900360058437002e1bec0248007001610dc004801503260014013800d094612c40f6811501720eb40038009001600545fd81930df604fc55f86ff1581004600584370932005a004c00700260024002800b002a10dc00b80110052008c00f8027003a128c258801b01723f148e48c0d006600b402f4033800a009c37d9083227100b6013867304ca003412783528023004c00586fb00ea00140088027067a034403f830f0215007600486fb0026002c03a80270946125c313800502be420c21b8017024210840e58f728037001c0cb815103ce15aa00bc00b00ea001437d8017014a0c3c184807a802f002c00a80050df6009c841810f2272005c00640138a8a002600380090252002c37d801501e200e2004c009000a002c37d807500230294187830900fd0026002800b0df6039c01a833d1c5219443388075086a057c068806700fe03d401d80650416122c2b590cb096d00160028075001500160238009001600140088013169e1c8438f8b3d086e2d2a009c00b0e2a1c6438d869f16910046004800b164a2c9c3888713164610dc5904005808e00240198053004e002c37d8435005a017405c801103ca00740f780570ff60c2406784810026006c25f806f006e175400240378d020be497d401b8cf619fc7e592fa80273e3c0024011800e002402380270066014c37d800b005a017496980b9086a005426d85270a4602ec25e84b50022006c0318065006e004c184806f020e2fec004800b0576055455f8713157900de00380b900021bbc31883151f8e4bec198921d03f900ce2a280470012009c016c6fb0091009e00580e7086e0f2a00fc6fb0a420f9a00ec6fb04a90026019800b0df6007c07d800900da0ce407c926d227e0bbc1c780bb017a0072004c01f01f600040058037008616d4057811900c6019400484350c62079401682131bb61bbc203811d077e1a3c15c4009808600dc08c801b004e018c05785b5001601d400f80fb002a1bec30a81391bc604741998009021d010e01b801f0066) (ReplayFast.packedGroup 4 0xb900061544002800119c1000e0028ce08003000c0068001000e036421c802100a2002c66a8cdf181a0ffc132907d08aa044c3b683c301223f4c60683ff092a044c3b8876904ca41f47c9866b1986359c2d24007800600340008439004203640038c0d04ca0ffc7c9856301161afc6b981130ee21da483e845300a216a40608217092a06fc1088cc31ace406c0048c9d026e08740258491024a03540f581428003000465c800d004230340058183001e337435e8030801f337400585f1036200840288cd5181a099472f87731b0e1db47c9800f24ee330a007c7e5012200242128a0522f2060c35e84bb22e50036003861d0c7218d46668001197200bc00683ff19ba337c7a48c0d002a10ea006ccdd005e360c66f8c9d1e9205046064003801a257c007800300ea025c0a78001002202541df845f13ed004601f805b010a03ca001c07500b600340078097009e053c00180950496091c0208055004a07940b083708007001c006800f0006060c04b807512be461a001c00700ea016c001400f800e01d402d800f0007000c0698cd0801f337400b807500b6013c0cc814f0002006c01e81410152029c0088013001e092c0b78c7d01b600640f284c902a614743ca843f1062117c353401b80ea00ac5f9401781d6004c6078001180e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26911 : (runProg 6 (evenMask 217) (s26911,get4 s26911 0) p26911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h38 h52 h80 h85 h94 h102 h103 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6333 u16 16) u52 52) u80 80) u116 116)
  have u89 := (R (R (R (R Z6334 u16 16) u52 52) u80 80) u116 116)
  have u59 := (R (R (R (R Z6335 u16 16) u52 52) u80 80) u116 116)
  have u123 := (R (R (R (R Z6336 u16 16) u52 52) u80 80) u116 116)
  have u30 := (R (R (R (R (R Z7440 u16 16) u52 52) u80 80) u94 94) u116 116)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s26911 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3724,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z935,(R Z4826 u8 8),Z935,Z935⟩,⟨Z1822,(R (R Z6928 u52 52) u116 116),Z1822,Z1822⟩,Z2830⟩,⟨⟨Z186,(R Z4008 u8 8),Z186,Z186⟩,⟨Z1134,Z5099,Z1134,Z1134⟩,⟨(R u108 Z2197 108),Z7333,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z2998⟩,⟨⟨Z488,Z4320,Z488,Z488⟩,⟨(R Z1357 u89 89),Z5202,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2374,(R (R Z7682 u52 52) u116 116),Z2374,Z2374⟩,Z3267⟩,⟨⟨(R u30 Z690 30),Z4592,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u27 Z1559 27),Z5747,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2590 u116 116),Z3390⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z995,(R Z4900 u8 8),Z995,Z995⟩,⟨(R u101 Z1901 101),Z7022,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2863⟩,⟨⟨Z285,Z4088,Z285,Z285⟩,⟨Z1182,Z5127,Z1182,Z1182⟩,⟨(R u108 Z2260 108),(R (R Z7409 u16 16) u80 80),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u27 Z524 27),Z4388,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1399 27),Z5366,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2418,(R (R Z7837 u52 52) u116 116),Z2418,Z2418⟩,Z3283⟩,⟨⟨Z739,Z4660,Z739,Z739⟩,⟨(R u91 Z1598 91),Z5851,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u37 Z2706 37),Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1039 u116 116),Z5059,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u104 (R Z2063 u102 102) 104),(R (R Z7173 u16 16) u80 80),(R u104 (R Z2063 u102 102) 104),(R u104 (R Z2063 u102 102) 104)⟩,(R Z2907 u116 116)⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z4152,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨Z1212,Z5147,Z1212,Z1212⟩,⟨Z2276,(R (R Z7456 u16 16) u80 80),Z2276,Z2276⟩,Z3187⟩,⟨⟨Z593,Z4464,Z593,Z593⟩,⟨Z1446,Z5405,Z1446,Z1446⟩,(R u104 Z2463 104),Z3306⟩,⟨⟨Z830,Z4724,Z830,Z830⟩,⟨Z1659,(R (R Z6779 u16 16) u80 80),Z1659,Z1659⟩,Z2758,Z3589⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1107,Z5078,Z1107,Z1107⟩,⟨(R Z2143 u44 44),Z7228,(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z434 65),Z4224,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1242,Z5171,Z1242,Z1242⟩,⟨Z2325,(R (R (R (R Z7485 u16 16) u52 52) u80 80) u116 116),Z2325,Z2325⟩,(R Z3234 u59 59)⟩,⟨⟨Z657,Z4528,Z657,Z657⟩,⟨(R u30 Z1511 30),Z5504,(R u30 Z1511 30),(R u30 Z1511 30)⟩,Z2537,Z3339⟩,⟨⟨Z906,(R Z4764 u8 8),Z906,Z906⟩,⟨(R Z1760 u102 102),Z6845,(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2792,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3746,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z954 27),(R Z4847 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R Z6940 u16 16) u80 80),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,Z2837⟩,⟨⟨Z190,(R Z4024 u8 8),Z190,Z190⟩,⟨Z1148,Z5104,Z1148,Z1148⟩,⟨(R u108 Z2205 108),Z7383,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨Z499,Z4336,Z499,Z499⟩,⟨(R u91 Z1379 91),Z5216,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2380 u102 102),(R (R Z7755 u52 52) u116 116),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3271⟩,⟨⟨Z706,Z4608,Z706,Z706⟩,⟨(R u27 Z1570 27),Z5751,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2594,Z3432⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1011 u52 52),Z4906,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1971 37),(R (R Z7031 u52 52) u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z2881 u52 52)⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z4104,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u85 Z1188 85),Z5132,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2264 108),(R (R Z7428 u16 16) u80 80),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u91 Z546 91),Z4408,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1403 27),Z5372,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2427,(R (R Z7844 u52 52) u116 116),Z2427,Z2427⟩,Z3293⟩,⟨⟨(R Z748 u16 16),Z4676,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1615,Z5869,Z1615,Z1615⟩,(R u101 Z2729 101),Z3512⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3839,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1070 85),Z5064,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u121 Z2096 121),(R (R Z7192 u16 16) u80 80),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2926 57)⟩,⟨⟨Z382,Z4168,Z382,Z382⟩,⟨(R Z1227 u8 8),Z5153,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u37 Z2285 37),(R (R Z7460 u16 16) u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3198⟩,⟨⟨(R u108 Z606 108),Z4480,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u85 Z1493 85),Z5412,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u104 Z2469 104),Z3310⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4736 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6787 u16 16) u80 80),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2771,Z3603⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1111,Z5083,Z1111,Z1111⟩,⟨Z2150,(R (R Z7253 u52 52) u116 116),Z2150,Z2150⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z455 u89 89),Z4252,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1246,Z5176,Z1246,Z1246⟩,⟨Z2342,Z7502,Z2342,Z2342⟩,Z3245⟩,⟨⟨(R Z668 u69 69),Z4544,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u30 Z1515 30),Z5606,(R u30 Z1515 30),(R u30 Z1515 30)⟩,Z2560,Z3353⟩,⟨⟨Z913,(R Z4773 u8 8),Z913,Z913⟩,⟨Z1765,(R (R Z6874 u52 52) u116 116),Z1765,Z1765⟩,(R Z2802 u102 102),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z973 91),(R Z4856 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u104 Z1857 104),(R (R Z6945 u16 16) u80 80),(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z2850⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4040 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1167,Z5109,Z1167,Z1167⟩,⟨(R u108 Z2252 108),(R (R Z7393 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u108 Z3097 108)⟩,⟨⟨Z506,Z4356,Z506,Z506⟩,⟨(R u91 Z1388 91),Z5313,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2389,(R (R Z7765 u52 52) u116 116),Z2389,Z2389⟩,Z3275⟩,⟨⟨(R (R Z720 u80 80) u94 94),Z4624,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u91 Z1584 91),Z5784,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2639,Z3443⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1018,Z5011,Z1018,Z1018⟩,⟨(R u104 Z2054 104),(R (R Z7133 u52 52) u116 116),(R u104 Z2054 104),(R u104 Z2054 104)⟩,(R u104 Z2888 104)⟩,⟨⟨Z317,Z4120,Z317,Z317⟩,⟨Z1194,Z5137,Z1194,Z1194⟩,⟨(R u108 Z2268 108),(R (R Z7432 u16 16) u80 80),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z555 91),Z4428,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1423 91),Z5388,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2433 u103 103),Z3297⟩,⟨⟨Z766,Z4692,Z766,Z766⟩,⟨Z1641,(R (R Z6716 u16 16) u80 80),Z1641,Z1641⟩,(R u101 Z2738 101),Z3546⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨(R u85 Z1083 85),Z5069,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z2112,(R (R (R (R Z7198 u16 16) u52 52) u80 80) u116 116),Z2112,Z2112⟩,(R u121 Z2933 121)⟩,⟨⟨(R u104 Z389 104),Z4184,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1233,Z5159,Z1233,Z1233⟩,⟨(R u101 Z2307 101),(R (R Z7477 u16 16) u80 80),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3207 u94 94)⟩,⟨⟨Z618,Z4496,Z618,Z618⟩,⟨(R u30 Z1503 30),Z5417,(R u30 Z1503 30),(R u30 Z1503 30)⟩,(R u108 (R u104 Z2478 104) 108),Z3314⟩,⟨⟨Z883,(R Z4754 u8 8),Z883,Z883⟩,⟨Z1726,(R (R Z6792 u16 16) u80 80),Z1726,Z1726⟩,(R Z2778 u38 38),Z3616⟩⟩,⟨⟨⟨Z161,(R Z3976 u8 8),Z161,Z161⟩,⟨(R u30 Z1115 30),Z5087,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u108 Z2157 108),(R (R Z7279 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z472,Z4276,Z472,Z472⟩,⟨Z1307,Z5181,Z1307,Z1307⟩,⟨(R Z2353 u38 38),(R (R Z7561 u52 52) u116 116),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3258 u123 123)⟩,⟨⟨Z676,Z4560,Z676,Z676⟩,⟨(R u30 Z1520 30),Z5713,(R u30 Z1520 30),(R u30 Z1520 30)⟩,Z2574,Z3375⟩,⟨⟨Z924,(R Z4802 u8 8),Z924,Z924⟩,⟨Z1787,Z6901,Z1787,Z1787⟩,Z2806,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z982 91),(R Z4888 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1885 37),(R (R Z6978 u52 52) u116 116),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2857 u103 103)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4064,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1176 85),Z5114,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z2256 108),(R (R Z7405 u16 16) u80 80),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u57 Z3111 57)⟩,⟨⟨Z510,Z4372,Z510,Z510⟩,⟨(R u27 Z1395 27),Z5333,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2406,(R (R Z7792 u52 52) u116 116),Z2406,Z2406⟩,Z3279⟩,⟨⟨Z724,Z4644,Z724,Z724⟩,⟨(R u91 Z1591 91),Z5847,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2645 u116 116) u123 123),Z3460⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,Z5053,Z1032,Z1032⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),(R (R Z7163 u52 52) u116 116),(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,(R u104 Z2899 104)⟩,⟨⟨Z326,Z4136,Z326,Z326⟩,⟨Z1205,Z5142,Z1205,Z1205⟩,⟨(R u108 Z2272 108),(R (R (R (R Z7449 u16 16) u52 52) u80 80) u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u30 Z3173 30)⟩,⟨⟨Z567,Z4448,Z567,Z567⟩,⟨(R u91 Z1427 91),Z5399,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R (R Z2458 u16 16) u44 44),Z3302⟩,⟨⟨(R Z772 u80 80),Z4708,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z6760 u52 52) u116 116),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R u101 (R u85 Z2746 85) 101),Z3572⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3863,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5073,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z2135,Z7203,Z2135,Z2135⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R Z400 u80 80),Z4208,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1238,Z5164,Z1238,Z1238⟩,⟨(R u101 Z2316 101),(R (R Z7481 u16 16) u80 80),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3211⟩,⟨⟨Z647,Z4512,Z647,Z647⟩,⟨(R u30 Z1507 30),Z5481,(R u30 Z1507 30),(R u30 Z1507 30)⟩,(R u121 Z2519 121),Z3321⟩,⟨⟨Z898,(R Z4759 u8 8),Z898,Z898⟩,⟨(R Z1735 u38 38),(R (R Z6825 u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2784,Z3632⟩⟩,⟨⟨⟨Z172,(R Z3992 u8 8),Z172,Z172⟩,⟨(R u85 Z1127 85),Z5093,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2170,(R (R Z7289 u52 52) u116 116),Z2170,Z2170⟩,(R u121 Z2979 121)⟩,⟨⟨Z481,Z4300,Z481,Z481⟩,⟨Z1353,Z5189,Z1353,Z1353⟩,⟨Z2359,Z7657,Z2359,Z2359⟩,(R Z3263 u123 123)⟩,⟨⟨Z680,Z4576,Z680,Z680⟩,⟨(R u30 Z1526 30),Z5735,(R u30 Z1526 30),(R u30 Z1526 30)⟩,Z2586,Z3382⟩,⟨⟨Z931,(R Z4809 u8 8),Z931,Z931⟩,⟨(R Z1812 u103 103),(R (R Z6913 u52 52) u116 116),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2815,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3742,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z936,(R Z4827 u8 8),Z936,Z936⟩,⟨(R u104 Z1845 104),(R (R Z6932 u16 16) u80 80),(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2831⟩,⟨⟨Z187,(R Z4012 u8 8),Z187,Z187⟩,⟨Z1137,Z5100,Z1137,Z1137⟩,⟨(R u108 Z2198 108),(R (R Z7339 u52 52) u116 116),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3052⟩,⟨⟨Z491,Z4324,Z491,Z491⟩,⟨(R (R Z1358 u89 89) u94 94),Z5211,(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,⟨(R Z2376 u102 102),(R (R Z7683 u52 52) u116 116),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3268⟩,⟨⟨(R u30 Z691 30),Z4596,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u27 Z1560 27),Z5748,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2591 u116 116),Z3413⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1000,(R Z4901 u8 8),Z1000,Z1000⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R Z7023 u52 52) u116 116),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,Z2868⟩,⟨⟨Z287,Z4092,Z287,Z287⟩,⟨Z1184,Z5128,Z1184,Z1184⟩,⟨(R u108 Z2261 108),(R (R Z7410 u16 16) u80 80),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u27 Z529 27),Z4392,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u27 Z1400 27),Z5369,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2420,(R (R Z7838 u52 52) u116 116),Z2420,Z2420⟩,Z3284⟩,⟨⟨Z742,Z4664,Z742,Z742⟩,⟨Z1603,Z5852,Z1603,Z1603⟩,(R u37 Z2708 37),Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1040 u116 116),Z5061,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u57 Z2067 57),(R (R Z7184 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2915 57)⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z4156,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1219,Z5148,Z1219,Z1219⟩,⟨(R u37 Z2278 37),(R (R (R (R Z7457 u16 16) u52 52) u80 80) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3192⟩,⟨⟨(R u108 Z595 108),Z4468,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1447,Z5406,Z1447,Z1447⟩,Z2464,Z3307⟩,⟨⟨(R u1 Z833 1),Z4728,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6781 u16 16) u80 80),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2764,Z3591⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1108,Z5079,Z1108,Z1108⟩,⟨(R u108 Z2144 108),Z7229,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z437 65),Z4228,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1243,Z5172,Z1243,Z1243⟩,⟨Z2329,(R (R Z7486 u16 16) u80 80),Z2329,Z2329⟩,(R Z3236 u59 59)⟩,⟨⟨Z660,Z4532,Z660,Z660⟩,⟨(R u30 Z1512 30),Z5505,(R u30 Z1512 30),(R u30 Z1512 30)⟩,Z2541,Z3341⟩,⟨⟨Z908,(R Z4765 u8 8),Z908,Z908⟩,⟨(R Z1761 u102 102),(R (R Z6852 u52 52) u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2794,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3747,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z964 91),(R Z4849 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u104 Z1851 104),(R (R Z6941 u16 16) u80 80),(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2839⟩,⟨⟨Z191,(R Z4028 u8 8),Z191,Z191⟩,⟨Z1154,Z5106,Z1154,Z1154⟩,⟨(R Z2222 u123 123),(R (R Z7384 u52 52) u116 116),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R (R (R Z3077 u44 44) u52 52) u59 59)⟩,⟨⟨Z501,Z4340,Z501,Z501⟩,⟨(R u91 Z1380 91),Z5221,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2381 u102 102),(R (R Z7759 u52 52) u116 116),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3272⟩,⟨⟨Z715,Z4612,Z715,Z715⟩,⟨(R u27 Z1571 27),Z5752,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R (R Z2616 u52 52) u59 59),Z3437⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3811,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1013 u52 52),Z5005,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1972 37),(R (R Z7032 u52 52) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R (R Z2884 u40 40) u52 52)⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z4108,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u85 Z1189 85),Z5134,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2265 108),(R (R Z7429 u16 16) u80 80),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z548 91),Z4412,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1404 27),Z5375,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2429 u103 103),(R (R Z7845 u52 52) u116 116),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3294⟩,⟨⟨Z761,Z4680,Z761,Z761⟩,⟨(R u30 Z1617 30),Z5870,(R u30 Z1617 30),(R u30 Z1617 30)⟩,(R u101 Z2732 101),Z3536⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3840,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1072 85),Z5065,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u121 Z2102 121),(R (R Z7193 u16 16) u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u104 Z383 104),Z4172,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1229,Z5155,Z1229,Z1229⟩,⟨(R u37 Z2290 37),(R (R Z7474 u16 16) u80 80),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3201⟩,⟨⟨(R u108 Z607 108),Z4484,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1496 u89 89) u94 94),Z5413,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,(R u108 (R u104 Z2472 104) 108),Z3311⟩,⟨⟨(R u65 Z866 65),(R Z4751 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6788 u16 16) u80 80),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2774 u38 38),Z3604⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u30 Z1112 30),Z5084,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u108 Z2154 108),Z7254,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 Z2954 57)⟩,⟨⟨Z459,Z4256,Z459,Z459⟩,⟨Z1247,Z5177,Z1247,Z1247⟩,⟨Z2345,Z7509,Z2345,Z2345⟩,Z3246⟩,⟨⟨(R Z669 u69 69),Z4548,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u30 Z1516 30),Z5616,(R u30 Z1516 30),(R u30 Z1516 30)⟩,(R Z2563 u52 52),Z3359⟩,⟨⟨Z914,(R Z4778 u8 8),Z914,Z914⟩,⟨Z1771,(R (R Z6878 u52 52) u116 116),Z1771,Z1771⟩,(R Z2803 u102 102),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z977 91),(R Z4857 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1859 108),Z6947,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R Z2853 u103 103)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4044 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1170 u21 21),Z5111,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2253 108),(R (R Z7399 u16 16) u80 80),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨Z507,Z4360,Z507,Z507⟩,⟨(R u91 Z1390 91),Z5321,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2392,(R (R Z7783 u52 52) u116 116),Z2392,Z2392⟩,Z3276⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4628,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u91 Z1585 91),Z5785,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R Z2641 u116 116) u123 123),Z3446⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3817,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1026,Z5040,Z1026,Z1026⟩,⟨(R u104 Z2055 104),(R (R Z7141 u52 52) u116 116),(R u104 Z2055 104),(R u104 Z2055 104)⟩,Z2889⟩,⟨⟨(R Z322 u8 8),Z4124,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1199,Z5138,Z1199,Z1199⟩,⟨(R u108 Z2269 108),(R (R Z7444 u16 16) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3155⟩,⟨⟨(R u91 Z557 91),Z4432,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1424 91),Z5389,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2435,Z3299⟩,⟨⟨Z768,Z4696,Z768,Z768⟩,⟨Z1650,(R (R Z6727 u52 52) u116 116),Z1650,Z1650⟩,(R u101 Z2740 101),Z3550⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5070,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z2117,(R (R Z7199 u16 16) u80 80),Z2117,Z2117⟩,(R u121 Z2939 121)⟩,⟨⟨(R u104 Z392 104),Z4188,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1234,Z5161,Z1234,Z1234⟩,⟨(R u101 Z2310 101),(R (R Z7478 u16 16) u80 80),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3208 u94 94)⟩,⟨⟨Z640,Z4500,Z640,Z640⟩,⟨(R u30 Z1504 30),Z5460,(R u30 Z1504 30),(R u30 Z1504 30)⟩,(R u57 Z2490 57),Z3315⟩,⟨⟨Z885,(R Z4756 u8 8),Z885,Z885⟩,⟨Z1728,Z6800,Z1728,Z1728⟩,(R Z2779 u38 38),Z3618⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z3980 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1122 85),Z5088,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u108 Z2158 108),(R (R Z7283 u52 52) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z2976 121)⟩,⟨⟨Z475,Z4280,Z475,Z475⟩,⟨(R u30 Z1324 30),Z5182,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R Z2354 u38 38),(R (R Z7648 u52 52) u116 116),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R Z3259 u123 123)⟩,⟨⟨(R u30 Z677 30),Z4564,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u30 Z1521 30),Z5715,(R u30 Z1521 30),(R u30 Z1521 30)⟩,Z2577,Z3376⟩,⟨⟨Z925,(R Z4803 u8 8),Z925,Z925⟩,⟨Z1788,(R (R Z6902 u16 16) u80 80),Z1788,Z1788⟩,Z2810,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z985,(R Z4892 u8 8),Z985,Z985⟩,⟨(R (R u37 Z1888 37) u38 38),Z6979,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R Z2858 u103 103)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4072,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1177 85),Z5115,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2257 108),(R (R Z7406 u16 16) u80 80),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z511,Z4376,Z511,Z511⟩,⟨(R u27 Z1396 27),Z5338,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2411,(R (R Z7793 u52 52) u116 116),Z2411,Z2411⟩,Z3280⟩,⟨⟨Z735,Z4648,Z735,Z735⟩,⟨(R u91 Z1592 91),Z5848,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2646 u123 123),Z3463⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3824,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1036,Z5056,Z1036,Z1036⟩,⟨(R u104 (R (R Z2059 u102 102) u103 103) 104),(R (R Z7167 u52 52) u116 116),(R u104 (R (R Z2059 u102 102) u103 103) 104),(R u104 (R (R Z2059 u102 102) u103 103) 104)⟩,Z2900⟩,⟨⟨Z331,Z4140,Z331,Z331⟩,⟨Z1206,Z5144,Z1206,Z1206⟩,⟨(R u108 Z2273 108),(R (R Z7451 u16 16) u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u30 Z3174 30)⟩,⟨⟨Z579,Z4452,Z579,Z579⟩,⟨(R u91 Z1428 91),Z5400,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R (R (R Z2460 u16 16) u40 40) u44 44),Z3303⟩,⟨⟨(R Z773 u80 80),Z4712,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1656 u80 80) u94 94),Z6761,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,Z2753,Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3864,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5074,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R Z2138 u44 44),Z7205,(R Z2138 u44 44),(R Z2138 u44 44)⟩,Z2946⟩,⟨⟨Z406,Z4212,Z406,Z406⟩,⟨Z1239,Z5165,Z1239,Z1239⟩,⟨(R u101 Z2317 101),(R (R Z7482 u16 16) u80 80),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3219⟩,⟨⟨Z648,Z4516,Z648,Z648⟩,⟨(R u30 Z1508 30),Z5487,(R u30 Z1508 30),(R u30 Z1508 30)⟩,(R u121 Z2523 121),Z3322⟩,⟨⟨Z901,(R Z4761 u8 8),Z901,Z901⟩,⟨Z1736,Z6827,Z1736,Z1736⟩,Z2786,Z3633⟩⟩,⟨⟨⟨Z175,(R Z3996 u8 8),Z175,Z175⟩,⟨(R u85 Z1128 85),Z5095,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2181,(R (R Z7301 u16 16) u80 80),Z2181,Z2181⟩,(R u121 Z2980 121)⟩,⟨⟨Z482,Z4304,Z482,Z482⟩,⟨(R (R Z1354 u89 89) u94 94),Z5190,(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,⟨Z2365,(R (R Z7674 u52 52) u116 116),Z2365,Z2365⟩,Z3264⟩,⟨⟨(R u30 Z681 30),Z4580,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨Z1553,Z5736,Z1553,Z1553⟩,Z2587,Z3384⟩,⟨⟨Z932,(R Z4810 u8 8),Z932,Z932⟩,⟨(R Z1813 u103 103),(R (R Z6917 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2819,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3743,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z941 27),(R Z4836 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z1846 108),(R (R Z6934 u16 16) u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2833⟩,⟨⟨Z188,(R Z4016 u8 8),Z188,Z188⟩,⟨Z1140,Z5101,Z1140,Z1140⟩,⟨(R u108 Z2201 108),(R (R Z7358 u52 52) u116 116),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R (R (R Z3073 u44 44) u52 52) u59 59)⟩,⟨⟨Z497,Z4328,Z497,Z497⟩,⟨(R u27 Z1371 27),Z5214,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2377 u102 102),(R (R Z7684 u52 52) u116 116),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3269⟩,⟨⟨Z702,Z4600,Z702,Z702⟩,⟨(R u27 Z1564 27),Z5749,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2592,Z3415⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3787,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1001,(R Z4902 u8 8),Z1001,Z1001⟩,⟨(R u37 Z1969 37),Z7024,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2874⟩,⟨⟨(R Z294 u69 69),Z4096,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1186 85),Z5129,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2262 108),(R (R Z7424 u16 16) u80 80),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u27 Z531 27),Z4396,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1401 27),Z5370,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2421,(R (R Z7839 u52 52) u116 116),Z2421,Z2421⟩,Z3291⟩,⟨⟨(R Z745 u16 16),Z4668,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1606,Z5860,Z1606,Z1606⟩,(R u37 Z2712 37),Z3508⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1041 u116 116),Z5062,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u57 Z2070 57),(R (R Z7188 u16 16) u80 80),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 Z2917 57)⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z4160,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R Z1224 u8 8),Z5150,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u37 Z2281 37),(R (R Z7458 u16 16) u80 80),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3195⟩,⟨⟨(R u108 Z600 108),Z4472,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1473 u21 21) u25 25),Z5407,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,(R u108 (R u104 Z2466 104) 108),Z3308⟩,⟨⟨(R (R Z852 u21 21) u25 25),Z4732,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6783 u16 16) u80 80),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2766,Z3593⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 Z1109 30),Z5081,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u108 Z2145 108),(R (R Z7234 u52 52) u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z441 65),Z4232,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1244,Z5174,Z1244,Z1244⟩,⟨Z2332,(R (R Z7487 u16 16) u80 80),Z2332,Z2332⟩,Z3239⟩,⟨⟨(R Z665 u69 69),Z4536,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u30 Z1513 30),Z5506,(R u30 Z1513 30),(R u30 Z1513 30)⟩,Z2547,Z3351⟩,⟨⟨Z909,(R Z4766 u8 8),Z909,Z909⟩,⟨Z1762,(R (R Z6870 u52 52) u116 116),Z1762,Z1762⟩,Z2797,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3749,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z967 91),(R Z4852 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z1853 108),(R (R (R (R Z6942 u16 16) u52 52) u80 80) u116 116),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2841⟩,⟨⟨Z192,(R Z4032 u8 8),Z192,Z192⟩,⟨Z1156,Z5107,Z1156,Z1156⟩,⟨(R u108 Z2250 108),(R (R Z7388 u52 52) u116 116),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u108 Z3090 108)⟩,⟨⟨Z504,Z4344,Z504,Z504⟩,⟨(R u91 Z1381 91),Z5266,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2382,(R (R Z7763 u52 52) u116 116),Z2382,Z2382⟩,Z3273⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z4616,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R u27 Z1572 27),Z5772,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R (R Z2618 u52 52) u59 59),Z3439⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1014 u52 52),Z5008,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1973 37),(R (R Z7033 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R (R Z2885 u40 40) u52 52)⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4112,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 Z1190 85),Z5135,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2266 108),(R (R (R (R Z7430 u16 16) u52 52) u80 80) u116 116),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z550 91),Z4416,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1421 91),Z5380,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2430 u103 103),(R (R Z7849 u52 52) u116 116),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3295⟩,⟨⟨Z764,Z4684,Z764,Z764⟩,⟨(R u30 Z1621 30),Z5871,(R u30 Z1621 30),(R u30 Z1621 30)⟩,(R u101 Z2734 101),Z3539⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 Z1073 85),Z5066,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u121 Z2106 121),(R (R Z7196 u16 16) u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2931 121)⟩,⟨⟨Z385,Z4176,Z385,Z385⟩,⟨Z1230,Z5156,Z1230,Z1230⟩,⟨(R u37 Z2291 37),(R (R (R (R Z7475 u16 16) u52 52) u80 80) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3205⟩,⟨⟨(R u108 Z611 108),Z4488,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u30 Z1501 30),Z5414,(R u30 Z1501 30),(R u30 Z1501 30)⟩,(R u108 Z2473 108),Z3312⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4752 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R (R Z6789 u16 16) u52 52) u80 80) u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2776 u38 38),Z3613⟩⟩,⟨⟨⟨Z139,Z3885,Z139,Z139⟩,⟨(R u30 Z1113 30),Z5085,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u108 Z2155 108),(R (R Z7261 u52 52) u116 116),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z463,Z4264,Z463,Z463⟩,⟨Z1248,Z5179,Z1248,Z1248⟩,⟨(R Z2350 u38 38),Z7525,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3251⟩,⟨⟨(R Z670 u69 69),Z4552,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u30 Z1518 30),Z5671,(R u30 Z1518 30),(R u30 Z1518 30)⟩,(R Z2565 u52 52),Z3372⟩,⟨⟨Z920,(R Z4784 u8 8),Z920,Z920⟩,⟨Z1773,(R (R Z6879 u52 52) u116 116),Z1773,Z1773⟩,(R Z2804 u102 102),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z979 91),(R Z4858 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R (R Z6955 u52 52) u116 116),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,(R Z2855 u103 103)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4048 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1174 u21 21),Z5112,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u108 Z2254 108),(R (R Z7401 u16 16) u80 80),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3105⟩,⟨⟨Z508,Z4364,Z508,Z508⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5322,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2398,(R (R Z7787 u52 52) u116 116),Z2398,Z2398⟩,Z3277⟩,⟨⟨(R Z722 u94 94),Z4632,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u91 Z1586 91),Z5788,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R Z2642 u116 116) u123 123),Z3447⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1027,Z5041,Z1027,Z1027⟩,⟨(R u104 Z2056 104),(R (R Z7159 u52 52) u116 116),(R u104 Z2056 104),(R u104 Z2056 104)⟩,(R u104 Z2893 104)⟩,⟨⟨(R Z323 u8 8),Z4128,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1201,Z5139,Z1201,Z1201⟩,⟨(R u108 Z2270 108),(R (R Z7447 u16 16) u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3158⟩,⟨⟨(R u91 Z558 91),Z4436,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1425 91),Z5397,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2438,Z3300⟩,⟨⟨Z770,Z4700,Z770,Z770⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z6744 u52 52) u116 116),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R u101 (R u85 Z2742 85) 101),Z3564⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5071,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z2122,(R (R Z7200 u16 16) u80 80),Z2122,Z2122⟩,(R u121 Z2940 121)⟩,⟨⟨(R u104 Z395 104),Z4200,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1235,Z5162,Z1235,Z1235⟩,⟨(R u101 Z2311 101),(R (R (R (R Z7479 u16 16) u52 52) u80 80) u116 116),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3209 u94 94)⟩,⟨⟨Z643,Z4504,Z643,Z643⟩,⟨(R u30 Z1505 30),Z5462,(R u30 Z1505 30),(R u30 Z1505 30)⟩,(R u57 Z2499 57),Z3316⟩,⟨⟨Z894,(R Z4757 u8 8),Z894,Z894⟩,⟨(R Z1733 u38 38),Z6819,(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2780,Z3619⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z3984 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1124 85),Z5090,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u108 Z2159 108),(R (R Z7287 u52 52) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z2977 121)⟩,⟨⟨Z478,Z4288,Z478,Z478⟩,⟨(R Z1331 u25 25),Z5187,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R Z2355 u38 38),Z7649,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R Z3260 u123 123)⟩,⟨⟨Z678,Z4568,Z678,Z678⟩,⟨(R u30 Z1524 30),Z5716,(R u30 Z1524 30),(R u30 Z1524 30)⟩,Z2584,Z3378⟩,⟨⟨Z927,(R Z4806 u8 8),Z927,Z927⟩,⟨Z1789,Z6905,Z1789,Z1789⟩,Z2811,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3776,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,(R Z4898 u8 8),Z989,Z989⟩,⟨(R u101 Z1898 101),(R (R Z6997 u52 52) u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2859⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4080,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1178 85),Z5116,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2258 108),(R (R (R (R Z7407 u16 16) u52 52) u80 80) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u27 Z518 27),Z4380,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1397 27),Z5346,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2412,(R (R Z7833 u52 52) u116 116),Z2412,Z2412⟩,Z3281⟩,⟨⟨Z737,Z4652,Z737,Z737⟩,⟨(R u91 Z1596 91),Z5849,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2700,Z3483⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1037 u116 116),Z5057,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u104 (R (R Z2060 u102 102) u103 103) 104),(R (R Z7168 u52 52) u116 116),(R u104 (R (R Z2060 u102 102) u103 103) 104),(R u104 (R (R Z2060 u102 102) u103 103) 104)⟩,(R u104 Z2901 104)⟩,⟨⟨Z334,Z4144,Z334,Z334⟩,⟨Z1208,Z5145,Z1208,Z1208⟩,⟨(R u108 Z2274 108),(R (R Z7452 u16 16) u80 80),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u30 Z3178 30)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4456,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1429 91),Z5401,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R (R (R Z2461 u16 16) u40 40) u44 44),Z3304⟩,⟨⟨(R Z774 u80 80),Z4716,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1657 u80 80),Z6767,(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2754,Z3577⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,Z5076,Z1095,Z1095⟩,⟨(R Z2139 u44 44),Z7209,(R Z2139 u44 44),(R Z2139 u44 44)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z411 1),Z4216,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1240,Z5169,Z1240,Z1240⟩,⟨(R u101 Z2320 101),(R (R (R (R Z7483 u16 16) u52 52) u80 80) u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3232 u59 59)⟩,⟨⟨Z654,Z4520,Z654,Z654⟩,⟨(R u30 Z1509 30),Z5493,(R u30 Z1509 30),(R u30 Z1509 30)⟩,(R u121 Z2525 121),Z3327⟩,⟨⟨Z904,(R Z4762 u8 8),Z904,Z904⟩,⟨(R Z1737 u38 38),Z6842,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2788,Z3635⟩⟩,⟨⟨⟨Z184,(R Z4000 u8 8),Z184,Z184⟩,⟨(R u85 Z1131 85),Z5096,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R (R (R Z7303 u16 16) u52 52) u80 80) u116 116),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u121 Z2981 121)⟩,⟨⟨Z484,Z4308,Z484,Z484⟩,⟨(R (R Z1355 u89 89) u94 94),Z5191,(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,⟨Z2367,Z7675,Z2367,Z2367⟩,Z3265⟩,⟨⟨(R u30 Z688 30),Z4584,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u27 Z1554 27),Z5737,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2588 u116 116),Z3385⟩,⟨⟨Z933,(R Z4811 u8 8),Z933,Z933⟩,⟨(R Z1814 u103 103),Z6926,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2824,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3745,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z945 27),(R Z4838 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1848,(R (R Z6936 u16 16) u80 80),Z1848,Z1848⟩,Z2834⟩,⟨⟨Z189,(R Z4020 u8 8),Z189,Z189⟩,⟨(R Z1147 u94 94),Z5103,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u108 Z2203 108),(R (R Z7366 u52 52) u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R (R Z3074 u52 52) u59 59)⟩,⟨⟨Z498,Z4332,Z498,Z498⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5215,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2379 u102 102),(R (R Z7737 u52 52) u116 116),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3270⟩,⟨⟨Z704,Z4604,Z704,Z704⟩,⟨(R u27 Z1566 27),Z5750,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2593 u116 116),Z3417⟩⟩,⟨⟨⟨Z35,Z3789,Z35,Z35⟩,⟨Z1006,(R Z4903 u8 8),Z1006,Z1006⟩,⟨(R u37 Z1970 37),(R (R Z7027 u52 52) u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R (R Z2880 u40 40) u52 52)⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z4100,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u85 Z1187 85),Z5131,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2263 108),(R (R Z7425 u16 16) u80 80),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z544 91),Z4400,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1402 27),Z5371,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2424,(R (R Z7843 u52 52) u116 116),Z2424,Z2424⟩,Z3292⟩,⟨⟨(R Z747 u16 16),Z4672,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 Z1608 30),Z5862,(R u30 Z1608 30),(R u30 Z1608 30)⟩,(R u37 Z2714 37),Z3510⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1069 85),Z5063,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u121 Z2093 121),(R (R Z7190 u16 16) u80 80),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2923 57)⟩,⟨⟨Z380,Z4164,Z380,Z380⟩,⟨(R Z1225 u8 8),Z5151,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u37 Z2284 37),(R (R Z7459 u16 16) u80 80),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3196⟩,⟨⟨Z605,Z4476,Z605,Z605⟩,⟨(R u85 Z1487 85),Z5410,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u108 Z2467 108),Z3309⟩,⟨⟨(R u65 Z859 65),(R Z4733 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6784 u16 16) u80 80),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2768,Z3602⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u30 Z1110 30),Z5082,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u108 Z2147 108),Z7235,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z450 65),Z4248,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1245,Z5175,Z1245,Z1245⟩,⟨Z2341,(R (R Z7488 u16 16) u80 80),Z2341,Z2341⟩,Z3240⟩,⟨⟨(R Z666 u69 69),Z4540,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u30 Z1514 30),Z5508,(R u30 Z1514 30),(R u30 Z1514 30)⟩,Z2558,Z3352⟩,⟨⟨Z911,(R Z4767 u8 8),Z911,Z911⟩,⟨(R Z1763 u102 102),Z6873,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R Z2800 u102 102),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3750,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z971 91),(R Z4855 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R Z6943 u16 16) u80 80),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,Z2847⟩,⟨⟨Z193,(R Z4036 u8 8),Z193,Z193⟩,⟨Z1158,Z5108,Z1158,Z1158⟩,⟨(R u108 Z2251 108),(R (R Z7392 u52 52) u116 116),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u108 Z3094 108)⟩,⟨⟨Z505,Z4348,Z505,Z505⟩,⟨(R u91 Z1387 91),Z5301,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2388,(R (R Z7764 u52 52) u116 116),Z2388,Z2388⟩,Z3274⟩,⟨⟨(R Z719 u80 80),Z4620,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u91 Z1580 91),Z5773,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2632,Z3441⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3814,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1016,Z5010,Z1016,Z1016⟩,⟨(R u37 Z1974 37),(R (R (R (R Z7078 u16 16) u52 52) u80 80) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2887⟩,⟨⟨Z300,Z4116,Z300,Z300⟩,⟨Z1193,Z5136,Z1193,Z1193⟩,⟨(R u108 Z2267 108),(R (R Z7431 u16 16) u80 80),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z554 91),Z4424,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1422 91),Z5383,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2432 u103 103),(R (R Z7851 u52 52) u116 116),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3296⟩,⟨⟨Z765,Z4688,Z765,Z765⟩,⟨(R Z1631 u16 16),Z5872,(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u101 (R u85 Z2736 85) 101),Z3545⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1077 85),Z5067,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u121 Z2109 121),(R (R Z7197 u16 16) u80 80),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u104 Z386 104),Z4180,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1232,Z5158,Z1232,Z1232⟩,⟨(R u101 Z2304 101),(R (R Z7476 u16 16) u80 80),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3206 u94 94)⟩,⟨⟨(R Z612 u80 80),Z4492,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u30 Z1502 30),Z5415,(R u30 Z1502 30),(R u30 Z1502 30)⟩,(R u104 Z2475 104),Z3313⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4753 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1712,(R (R Z6790 u16 16) u80 80),Z1712,Z1712⟩,(R Z2777 u38 38),Z3614⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,⟨Z1114,Z5086,Z1114,Z1114⟩,⟨(R u108 Z2156 108),Z7262,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 Z2974 121)⟩,⟨⟨Z471,Z4272,Z471,Z471⟩,⟨Z1250,Z5180,Z1250,Z1250⟩,⟨(R Z2351 u38 38),Z7529,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3257⟩,⟨⟨Z671,Z4556,Z671,Z671⟩,⟨(R u30 Z1519 30),Z5710,(R u30 Z1519 30),(R u30 Z1519 30)⟩,Z2573,Z3373⟩,⟨⟨Z922,(R Z4793 u8 8),Z922,Z922⟩,⟨Z1775,(R (R Z6897 u52 52) u116 116),Z1775,Z1775⟩,(R Z2805 u102 102),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z980 91),(R Z4887 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1880 37),Z6956,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2856 u103 103)⟩,⟨⟨Z247,Z4052,Z247,Z247⟩,⟨(R u85 Z1175 85),Z5113,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2255 108),(R (R Z7402 u16 16) u80 80),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z509,Z4368,Z509,Z509⟩,⟨Z1394,Z5326,Z1394,Z1394⟩,⟨Z2401,(R (R Z7791 u52 52) u116 116),Z2401,Z2401⟩,Z3278⟩,⟨⟨(R (R Z723 u80 80) u94 94),Z4636,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,⟨(R u91 Z1590 91),Z5803,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z2644 u116 116) u123 123),Z3449⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3820,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1029,Z5052,Z1029,Z1029⟩,⟨(R u104 Z2057 104),Z7162,(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R u104 Z2895 104)⟩,⟨⟨(R Z324 u8 8),Z4132,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1202,Z5141,Z1202,Z1202⟩,⟨(R u108 Z2271 108),(R (R Z7448 u16 16) u80 80),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3172⟩,⟨⟨Z565,Z4444,Z565,Z565⟩,⟨(R u91 Z1426 91),Z5398,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R (R Z2456 u40 40) u44 44),Z3301⟩,⟨⟨(R Z771 u80 80),Z4704,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1654 u94 94),(R (R Z6749 u16 16) u80 80),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u101 (R u85 Z2745 85) 101),Z3566⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3862,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5072,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z2134,(R (R Z7201 u16 16) u80 80),Z2134,Z2134⟩,(R u121 Z2942 121)⟩,⟨⟨(R u104 Z398 104),Z4204,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1236,Z5163,Z1236,Z1236⟩,⟨(R u101 Z2313 101),(R (R Z7480 u16 16) u80 80),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3210 u94 94)⟩,⟨⟨Z644,Z4508,Z644,Z644⟩,⟨(R u30 Z1506 30),Z5463,(R u30 Z1506 30),(R u30 Z1506 30)⟩,(R u121 Z2516 121),Z3317⟩,⟨⟨Z896,(R Z4758 u8 8),Z896,Z896⟩,⟨(R Z1734 u38 38),Z6820,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2781,Z3620⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z3988 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 Z1125 85),Z5092,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2168,(R (R Z7288 u52 52) u116 116),Z2168,Z2168⟩,(R u121 Z2978 121)⟩,⟨⟨Z480,Z4292,Z480,Z480⟩,⟨Z1347,Z5188,Z1347,Z1347⟩,⟨Z2356,(R (R Z7656 u52 52) u116 116),Z2356,Z2356⟩,(R Z3262 u123 123)⟩,⟨⟨(R u30 Z679 30),Z4572,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u30 Z1525 30),Z5734,(R u30 Z1525 30),(R u30 Z1525 30)⟩,Z2585,Z3380⟩,⟨⟨Z930,(R Z4807 u8 8),Z930,Z930⟩,⟨Z1791,Z6911,Z1791,Z1791⟩,Z2813,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z990,(R Z4899 u8 8),Z990,Z990⟩,⟨(R u101 Z1899 101),(R (R Z7005 u52 52) u116 116),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2861⟩,⟨⟨(R Z272 u38 38),Z4084,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1180,Z5125,Z1180,Z1180⟩,⟨(R u108 Z2259 108),(R (R Z7408 u16 16) u80 80),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u27 Z522 27),Z4384,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1398 27),Z5361,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2414,Z7836,Z2414,Z2414⟩,Z3282⟩,⟨⟨Z738,Z4656,Z738,Z738⟩,⟨(R u91 Z1597 91),Z5850,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u37 Z2703 37),Z3489⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3828,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1038 u116 116),Z5058,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u104 (R (R Z2061 u102 102) u103 103) 104),(R (R Z7169 u52 52) u116 116),(R u104 (R (R Z2061 u102 102) u103 103) 104),(R u104 (R (R Z2061 u102 102) u103 103) 104)⟩,(R u104 Z2905 104)⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z4148,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨Z1210,Z5146,Z1210,Z1210⟩,⟨(R u108 Z2275 108),(R (R Z7455 u16 16) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3186⟩,⟨⟨(R Z589 u44 44),Z4460,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1430 91),Z5402,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u108 Z2462 108),Z3305⟩,⟨⟨(R Z775 u80 80),Z4720,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z6775 u52 52) u116 116),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,Z2755,Z3579⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u30 Z1106 30),Z5077,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R Z2140 u44 44),Z7210,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u1 Z417 1),Z4220,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1241,Z5170,Z1241,Z1241⟩,⟨(R u101 Z2322 101),(R (R (R (R Z7484 u16 16) u52 52) u80 80) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3233 u59 59)⟩,⟨⟨Z656,Z4524,Z656,Z656⟩,⟨(R u30 Z1510 30),Z5503,(R u30 Z1510 30),(R u30 Z1510 30)⟩,(R u121 Z2529 121),Z3337⟩,⟨⟨Z905,(R Z4763 u8 8),Z905,Z905⟩,⟨(R Z1759 u102 102),(R (R Z6844 u52 52) u116 116),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2790,Z3637⟩⟩,⟨⟨⟨Z185,(R Z4004 u8 8),Z185,Z185⟩,⟨Z1133,Z5098,Z1133,Z1133⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z7304 u16 16) u80 80),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R u121 Z2982 121)⟩,⟨⟨Z485,Z4312,Z485,Z485⟩,⟨(R (R Z1356 u89 89) u94 94),Z5192,(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,⟨Z2371,(R (R Z7678 u52 52) u116 116),Z2371,Z2371⟩,Z3266⟩,⟨⟨Z689,Z4588,Z689,Z689⟩,⟨(R u27 Z1558 27),Z5741,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2589 u116 116),Z3388⟩,⟨⟨Z934,(R Z4812 u8 8),Z934,Z934⟩,⟨Z1818,Z6927,Z1818,Z1818⟩,Z2829,Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26911 ok26911)
