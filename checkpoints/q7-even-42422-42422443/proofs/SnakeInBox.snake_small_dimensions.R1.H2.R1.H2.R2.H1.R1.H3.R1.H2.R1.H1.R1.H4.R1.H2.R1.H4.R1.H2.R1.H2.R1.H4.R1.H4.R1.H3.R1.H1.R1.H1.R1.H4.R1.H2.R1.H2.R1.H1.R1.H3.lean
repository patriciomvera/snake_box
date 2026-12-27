import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s34724 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140203773386943) (lf 120959433146436) (lf 57349)) (node (lf 53328528793625) (lf 1026937276360065108) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325103) (lf 9298167925027583557696) (lf 12819325103) (lf 12819325103)) (node (lf 70925010313297) (lf 7305604282303086018568) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 110512261243017) (lf 3326223) (lf 8781713136357328388164) (lf 110512261243017)) (node (lf 33538393350157) (lf 837768496401563700) (lf 33538393350157) (lf 33538393350157)) (node (lf 98531217821735768159698950) (lf 12013633548) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778593321) (lf 6936669403027247153164) (lf 6778593321) (lf 6778593321))) (node (node (lf 954848893111255172) (lf 3375445) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1532083) (lf 6641602571436743295004) (lf 1532083) (lf 1532083)) (node (lf 1513262256791076936) (lf 12013928496) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 892977) (lf 120955809267726) (lf 892977) (lf 892977))) (node (node (lf 51129237069837) (lf 878304192388087836) (lf 51129237069837) (lf 51129237069837)) (node (lf 16845889723) (lf 9297942731852075089960) (lf 16845889723) (lf 16845889723)) (node (lf 6241869851) (lf 1112510067527876678) (lf 6241869851) (lf 6241869851)) (node (lf 17249018041) (lf 8781641055673546145818) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1597603) (lf 8658067577) (lf 122060555403356) (lf 1597603)) (node (lf 106113677893777) (lf 1035953271707844708) (lf 106113677893777) (lf 106113677893777)) (node (lf 96718788228421268288176160) (lf 9150620998433449492552) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1153045214564941984) (lf 96766150443016) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 95118293082253) (lf 3277089) (lf 999920069864292432) (lf 95118293082253)) (node (lf 91277957943850287122137102) (lf 1144024266179592264) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 4899512329) (lf 9529876494) (lf 4899512329) (lf 4899512329)) (node (lf 1958123) (lf 103363488743436) (lf 1958123) (lf 1958123))) (node (node (lf 7895918115861830975622) (lf 3318163) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417815) (lf 7084387479601361141788) (lf 417815) (lf 417815)) (node (lf 14295916741) (lf 14898937907) (lf 14295916741) (lf 14295916741)) (node (lf 2007267) (lf 990869989521752078) (lf 2007267) (lf 2007267))) (node (node (lf 12684894365) (lf 1026927928699289640) (lf 12684894365) (lf 12684894365)) (node (lf 35738221912093) (lf 9150620980841263448104) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725987057693) (lf 129750358917200) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 8117360113933724549152) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4764803079) (lf 141304224751809) (lf 8781541988576371720240) (lf 4764803079)) (node (lf 3154452519) (lf 1026906486611935260) (lf 3154452519) (lf 3154452519)) (node (lf 141300197695649) (lf 9298276032309361573990) (lf 141300197695649) (lf 141300197695649)) (node (lf 134156258156770) (lf 882780299124572168) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 927837190414786694) (lf 3440955) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 131404458745999) (lf 8264843990133075312664) (lf 131404458745999) (lf 131404458745999)) (node (lf 1794255) (lf 98416626106394) (lf 1794255) (lf 1794255)) (node (lf 1135037413930401964) (lf 8191237151226128269324) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12416393353) (lf 3449251) (lf 12416393353) (lf 12416393353)) (node (lf 9076653869361316282518) (lf 9298059818845317169180) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430134471) (lf 990888681219186736) (lf 14430134471) (lf 14430134471)) (node (lf 8121131109) (lf 8707583863400931000346) (lf 8121131109) (lf 8121131109))) (node (node (lf 52229017165839) (lf 878304193998700596) (lf 52229017165839) (lf 52229017165839)) (node (lf 103916399665309) (lf 9150611975841031946284) (lf 103916399665309) (lf 103916399665309)) (node (lf 8265136760400524181660) (lf 1153057309057876060) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224768237) (lf 1062937480238071840) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1122313) (lf 3383707) (lf 891820483728162884) (lf 1122313)) (node (lf 101716705222793) (lf 774711504548495400) (lf 101716705222793) (lf 101716705222793)) (node (lf 11953940565910847266882) (lf 891787497708085256) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1108012517094375590) (lf 8191345235418162102280) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 792721505079378056) (lf 3260741) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 106114751766697) (lf 9150296715071022415900) (lf 106114751766697) (lf 106114751766697)) (node (lf 7449747535) (lf 882803943993278496) (lf 7449747535) (lf 7449747535)) (node (lf 1076488969238724782) (lf 9445795892225754628108) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 120407194837147) (lf 107212988088350) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526441) (lf 9150620974244193681436) (lf 12953526441) (lf 12953526441)) (node (lf 16711950549) (lf 135802840023108) (lf 16711950549) (lf 16711950549)) (node (lf 16443547861) (lf 8707709964190497603610) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014032031887) (lf 1035935129564659776) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401697948) (lf 9150593965840568942644) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140202833862815) (lf 8707493781512778776584) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345131228) (lf 11811815472) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 548871) (lf 9445881518900173848766) (lf 140750642741316) (lf 548871)) (node (lf 53330676293657) (lf 1144030866671910996) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325167) (lf 9372081002112122585152) (lf 17114325167) (lf 17114325167)) (node (lf 12987084341976450695200) (lf 8707556831907562078216) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 7379454317793297612932) (lf 3490073) (lf 999907975236288582) (lf 7379454317793297612932)) (node (lf 11879686285) (lf 1026922979286351930) (lf 11879686285) (lf 11879686285)) (node (lf 8486430125394151096454) (lf 891811141905858572) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8120770601) (lf 8191048000041778364428) (lf 8120770601) (lf 8120770601))) (node (node (lf 954862087519273092) (lf 3539285) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1387141674337476658) (lf 8412490002516081475612) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 14430134419) (lf 16577429564) (lf 14430134419) (lf 14430134419)) (node (lf 1056849) (lf 140747018862606) (lf 1056849) (lf 1056849))) (node (node (lf 51131384602653) (lf 878296495940796446) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738222026805) (lf 9298023796645367906344) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846135515) (lf 1112518863621029958) (lf 16846135515) (lf 16846135515)) (node (lf 8389615723) (lf 9445795899922336022554) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 4630585349) (lf 70926889394241) (lf 129757271130206) (lf 4630585349)) (node (lf 123705863905425) (lf 1117019164512288870) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691421857) (lf 9150593983432754987092) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369789603) (lf 9127460872) (lf 15369789603) (lf 15369789603))) (node (node (lf 918828891648401540) (lf 3309873) (lf 1062971565098647632) (lf 918828891648401540)) (node (lf 16040468655) (lf 1008923973939626070) (lf 16040468655) (lf 16040468655)) (node (lf 13490512009) (lf 1112518859862933518) (lf 13490512009) (lf 13490512009)) (node (lf 8389501035) (lf 120955675049996) (lf 8389501035) (lf 8389501035))) (node (node (lf 1261025489527685128) (lf 3539297) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1515687) (lf 9297996768450533867548) (lf 1515687) (lf 1515687)) (node (lf 16443416773) (lf 15839158380) (lf 16443416773) (lf 16443416773)) (node (lf 2023651) (lf 8191345238716696985614) (lf 2023651) (lf 2023651))) (node (node (lf 121508719763613) (lf 1144021519011135528) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570810909) (lf 8264952087519248678956) (lf 68723570810909) (lf 68723570810909)) (node (lf 12839492374438441861148) (lf 140746078945331) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889492573) (lf 8781496943784004911136) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 4764917767) (lf 1157564759124410560) (lf 1071953475720052784) (lf 4764917767)) (node (lf 11342766215) (lf 774706006990356510) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933595545760) (lf 806221308240166920) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 134156258156740) (lf 9445615746041636225032) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 88520417992845) (lf 3277117) (lf 88520417992845) (lf 88520417992845)) (node (lf 3288719401) (lf 8265006119719660945432) (lf 3288719401) (lf 3288719401)) (node (lf 1925339) (lf 990890334647713818) (lf 1925339) (lf 1925339)) (node (lf 8523735147) (lf 8707754992490189996044) (lf 8523735147) (lf 8523735147))) (node (node (lf 10805780617) (lf 3219847) (lf 10805780617) (lf 10805780617)) (node (lf 3825639449) (lf 8486457122796149047324) (lf 3825639449) (lf 3825639449)) (node (lf 9076798001593970114710) (lf 891816085010481203) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566549) (lf 107762474844186) (lf 8389566549) (lf 8389566549))) (node (node (lf 86441664369572064459407374) (lf 1135014320561684532) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115557138605) (lf 9371846805035894243374) (lf 106115557138605) (lf 106115557138605)) (node (lf 9298167940976408625308) (lf 1153043558988234803) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139105067180221) (lf 8707854082677108604960) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 9740205152082650513412) (lf 3227913) (lf 8781541999571487998020) (lf 9740205152082650513412)) (node (lf 101166412513416) (lf 1134999474738790440) (lf 101166412513416) (lf 101166412513416)) (node (lf 125908377215173) (lf 135798813491208) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121016421) (lf 8707863076682223829000) (lf 8121016421) (lf 8121016421))) (node (node (lf 5570256915) (lf 3227975) (lf 5570256915) (lf 5570256915)) (node (lf 7084346957107568115856) (lf 6641584557038233780252) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 5302181903) (lf 87968916832288) (lf 5302181903) (lf 5302181903)) (node (lf 909421) (lf 8707556835206096961550) (lf 909421) (lf 909421))) (node (node (lf 120407194820755) (lf 116561319952468) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622825) (lf 9372062967922403770396) (lf 16711622825) (lf 16711622825)) (node (lf 16711852185) (lf 1112511166905303108) (lf 16711852185) (lf 16711852185)) (node (lf 1040503) (lf 9445615755937240875034) (lf 1040503) (lf 1040503))) (node (node (lf 122608365592719) (lf 954873085252239432) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592303) (lf 9371846811632964010042) (lf 4362592303) (lf 4362592303)) (node (lf 8265145767599913156766) (lf 5903597689503081414664) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9335178535360133824700) (lf 130853695766576) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1204357) (lf 70927023841377) (lf 129755660517446) (lf 1204357)) (node (lf 10625756967207516225560) (lf 1135024766928781398) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738222010401) (lf 9371900862525073948744) (lf 35738222010401) (lf 35738222010401)) (node (lf 123710025212065) (lf 6936696422425988169736) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 122891) (lf 3244315) (lf 8707854103567829532742) (lf 122891)) (node (lf 15906218125) (lf 1008911879311720512) (lf 15906218125) (lf 15906218125)) (node (lf 44535120453701) (lf 990890333708189708) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960547) (lf 6493974566855176880140) (lf 7449960547) (lf 7449960547))) (node (node (lf 5838725143) (lf 3539287) (lf 5838725143) (lf 5838725143)) (node (lf 16443187381) (lf 9297942725255005323292) (lf 16443187381) (lf 16443187381)) (node (lf 64327672045637) (lf 13288529990) (lf 64327672045637) (lf 64327672045637)) (node (lf 1007733) (lf 8781496933888400261134) (lf 1007733) (lf 1007733))) (node (node (lf 103914654638235) (lf 1008913529518686238) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064504365) (lf 9371846801737359360040) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967070875) (lf 1153030368271532102) (lf 14967070875) (lf 14967070875)) (node (lf 8255266875) (lf 108862389141536) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 13221568645) (lf 8657838145) (lf 140753327095916) (lf 13221568645)) (node (lf 8264866511433774596240) (lf 1144050657881211000) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 141300197744801) (lf 9298276022413756923988) (lf 141300197744801) (lf 141300197744801)) (node (lf 1876069) (lf 130851011411976) (lf 1876069) (lf 1876069))) (node (node (lf 9961448981879698046982) (lf 3506485) (lf 1153051255569743952) (lf 9961448981879698046982)) (node (lf 131404458762415) (lf 1144037460319125600) (lf 131404458762415) (lf 131404458762415)) (node (lf 876623) (lf 16577151002) (lf 876623) (lf 876623)) (node (lf 68726792429613) (lf 140746884644876) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1261038684137005064) (lf 3359091) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1466535) (lf 8412580074508629049372) (lf 1466535) (lf 1466535)) (node (lf 16443482325) (lf 15972884590) (lf 16443482325) (lf 16443482325)) (node (lf 2056403) (lf 8707863079980758712334) (lf 2056403) (lf 2056403))) (node (node (lf 121508719730829) (lf 900827139401121836) (lf 121508719730829) (lf 121508719730829)) (node (lf 95509714830349899919622172) (lf 9150422824656682041388) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 139103053766869) (lf 999920069864292403) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727329235005) (lf 8707745996286051516448) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 11208302727) (lf 1157563659344150720) (lf 8781713125362212110384) (lf 11208302727)) (node (lf 11745419399) (lf 954849992085504030) (lf 11745419399) (lf 11745419399)) (node (lf 565315) (lf 720650710592782344) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 8707754990291166740488) (lf 7449927751) (lf 7449927751))) (node (node (lf 97317584773263) (lf 3408193) (lf 97317584773263) (lf 97317584773263)) (node (lf 4362477609) (lf 8486511163792654336024) (lf 4362477609) (lf 4362477609)) (node (lf 13758931085) (lf 1071955127940530202) (lf 13758931085) (lf 13758931085)) (node (lf 8523735087) (lf 999876089399083020) (lf 8523735087) (lf 8523735087))) (node (node (lf 32437673631771) (lf 3441021) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120705081) (lf 9150548916650155622428) (lf 8120705081) (lf 8120705081)) (node (lf 14430150809) (lf 999902477677985843) (lf 14430150809) (lf 14430150809)) (node (lf 7852433461) (lf 122056126218266) (lf 7852433461) (lf 7852433461))) (node (node (lf 122606352326811) (lf 1008913531397734458) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472877) (lf 9298276001523035996206) (lf 139101174472877) (lf 139101174472877)) (node (lf 69825498701855) (lf 5682227753418909384712) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224719037) (lf 8781650066171335786528) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 92918464454791) (lf 3244301) (lf 1062957271447371844) (lf 92918464454791)) (node (lf 12550774947) (lf 900814493138354220) (lf 12550774947) (lf 12550774947)) (node (lf 8412670170696942895236) (lf 999897532694511624) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 843849) (lf 9445795890026731372552) (lf 843849) (lf 843849))) (node (node (lf 10403111059) (lf 3244363) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912512144) (lf 7822176177757792567324) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14966972615) (lf 999887084515123232) (lf 14966972615) (lf 14966972615)) (node (lf 1056879) (lf 8707583856803861233678) (lf 1056879) (lf 1056879))) (node (node (lf 981886983952629915) (lf 878294296514854936) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11585104751533025091634) (lf 9150449838557864919070) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711753881) (lf 1112519962998456388) (lf 16711753881) (lf 16711753881)) (node (lf 2089207) (lf 9445624763136495632410) (lf 2089207) (lf 2089207))) (node (node (lf 8191210140627843104910) (lf 1035937878545055816) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341791) (lf 8265042170506912530496) (lf 4228341791) (lf 4228341791)) (node (lf 9371950412022486253726) (lf 639585919246123016) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457138711704186634747966) (lf 12617121852) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1335431) (lf 70927023808577) (lf 14898937936) (lf 1335431)) (node (lf 106113677910169) (lf 1117015865977405536) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862567457) (lf 8486529204579442917448) (lf 70922862567457) (lf 70922862567457)) (node (lf 17248821469) (lf 8191075019440519381000) (lf 17248821469) (lf 17248821469))) (node (node (lf 1206988890263601156) (lf 3440927) (lf 9445732873716808532038) (lf 1206988890263601156)) (node (lf 130304812884109) (lf 1008916277358231624) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535120453641) (lf 1071955127001006092) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846266603) (lf 8191075021639542636556) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429642899) (lf 3342685) (lf 14429642899) (lf 14429642899)) (node (lf 516153) (lf 8264952078723155656732) (lf 516153) (lf 516153)) (node (lf 1531287651155091524) (lf 2023504) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 1007667) (lf 8191246159524894654478) (lf 1007667) (lf 1007667))) (node (node (lf 14832345243) (lf 878300894658461736) (lf 14832345243) (lf 14832345243)) (node (lf 68723570860061) (lf 9371900844932887904296) (lf 68723570860061) (lf 68723570860061)) (node (lf 1810525) (lf 135804450734160) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 129753110380576) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1105927) (lf 141304358969569) (lf 882802289357127728) (lf 1105927)) (node (lf 1335331) (lf 774704907478728732) (lf 1335331) (lf 1335331)) (node (lf 141300197728433) (lf 9298276029010826690656) (lf 141300197728433) (lf 141300197728433)) (node (lf 7852564549) (lf 8117414143935113560072) (lf 7852564549) (lf 7852564549))) (node (node (lf 81605370723245044522893318) (lf 3424567) (lf 8781713149551467921500) (lf 81605370723245044522893318)) (node (lf 12819226767) (lf 1135043455203901560) (lf 12819226767) (lf 12819226767)) (node (lf 1679555) (lf 882803943590625306) (lf 1679555) (lf 1679555)) (node (lf 130307497500845) (lf 7231970430594467725324) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 88520954929289) (lf 3252619) (lf 88520954929289) (lf 88520954929289)) (node (lf 2023615) (lf 8265042150715703230492) (lf 2023615) (lf 2023615)) (node (lf 52232641372183) (lf 846773490995847216) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 87971265249306) (lf 1728691) (lf 1728691))) (node (node (lf 52229017165851) (lf 900827139535339566) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187757) (lf 9150539918246993887276) (lf 106115557187757) (lf 106115557187757)) (node (lf 139103053717709) (lf 1071977664975962163) (lf 139103053717709) (lf 139103053717709)) (node (lf 114852675792889672658288700) (lf 8707755003485306273824) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 8707854098070271393852) (lf 13355835527)) (node (lf 1384489) (lf 1035914785378320414) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 16577003528) (lf 1728707) (lf 1728707)) (node (lf 127008828350631) (lf 999873890375827464) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 97317584773257) (lf 3547567) (lf 97317584773257) (lf 97317584773257)) (node (lf 97318524526737) (lf 6346391615862070296604) (lf 97318524526737) (lf 97318524526737)) (node (lf 1062970472097415308) (lf 12013797408) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 131407411994799) (lf 8191345237617185357836) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 85232590957989897477251082) (lf 3383707) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526453) (lf 9298167905236374257692) (lf 12953526453) (lf 12953526453)) (node (lf 16711868617) (lf 891820490371940420) (lf 16711868617) (lf 16711868617)) (node (lf 16712114357) (lf 792718202181648410) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606352326799) (lf 954870336271843392) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100905971869) (lf 8265006135112823734324) (lf 139100905971869) (lf 139100905971869)) (node (lf 105785658228184424664186910) (lf 7305541231908302716936) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 139104664527069) (lf 9445804910420125663264) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 110512261111941) (lf 3162383) (lf 8781641078763290329156) (lf 110512261111941)) (node (lf 128655344124076) (lf 1026915282704957484) (lf 128655344124076) (lf 128655344124076)) (node (lf 98531217821735768226848834) (lf 1153057303420731400) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 827465) (lf 639588118269378572) (lf 827465) (lf 827465))) (node (node (lf 12147957893) (lf 3211601) (lf 12147957893) (lf 12147957893)) (node (lf 483379) (lf 8486258964412544385052) (lf 483379) (lf 483379)) (node (lf 14966972559) (lf 1112518861070893088) (lf 14966972559) (lf 14966972559)) (node (lf 8657952817) (lf 103363622961166) (lf 8657952817) (lf 8657952817))) (node (node (lf 18143888236557) (lf 1035935126880305176) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559963) (lf 9298194927933650157598) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117015867253129368) (lf 108859637760070) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 13872528070710259515448) (lf 1071941381092147226) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 18144022470681) (lf 1144024264971190339) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575611) (lf 8265105220901695832128) (lf 12953575611) (lf 12953575611)) (node (lf 53332690051105) (lf 8781289765007005958152) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358985919) (lf 130854501072956) (lf 141304358985919) (lf 141304358985919)))))) (node (node (node (node (node (lf 90117) (lf 9445881521099734106334) (lf 122058944790596) (lf 90117)) (node (lf 53330676293663) (lf 1035944475614822484) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819325087) (lf 9371954901322555981888) (lf 12819325087) (lf 12819325087)) (node (lf 53332555735073) (lf 693629114774667272) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 6198790635083801870468) (lf 3375385) (lf 9445795923012080205892) (lf 6198790635083801870468)) (node (lf 59926672416781) (lf 864790094165835828) (lf 59926672416781) (lf 59926672416781)) (node (lf 127008023060679) (lf 16577036300) (lf 127008023060679) (lf 127008023060679)) (node (lf 991305) (lf 7231817308207136849932) (lf 991305) (lf 991305))) (node (node (lf 954862087519273106) (lf 3391829) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1466531) (lf 6862963500321660567580) (lf 1466531) (lf 1466531)) (node (lf 5839167571) (lf 16577331248) (lf 5839167571) (lf 5839167571)) (node (lf 8657936465) (lf 122055320911886) (lf 8657936465) (lf 8657936465))) (node (node (lf 51131384569883) (lf 900827138327379996) (lf 51131384569883) (lf 51131384569883)) (node (lf 16845856923) (lf 7822257249148155150376) (lf 16845856923) (lf 16845856923)) (node (lf 6376087579) (lf 999907975236206643) (lf 6376087579) (lf 6376087579)) (node (lf 1153058410315284664) (lf 9445723842328297963546) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 873787397950718084) (lf 70926889590881) (lf 129757136912476) (lf 873787397950718084)) (node (lf 123705863938193) (lf 1117018065000661092) (lf 123705863938193) (lf 123705863938193)) (node (lf 96718788228421268019740704) (lf 9371981927318366765128) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7181475939) (lf 103363220307976) (lf 7181475939) (lf 7181475939))) (node (node (lf 112711552868493) (lf 3326241) (lf 1062970465587003472) (lf 112711552868493)) (node (lf 11879702695) (lf 1008922874427998292) (lf 11879702695) (lf 11879702695)) (node (lf 5436416009) (lf 12013649934) (lf 5436416009) (lf 5436416009)) (node (lf 1925347) (lf 107761535320076) (lf 1925347) (lf 1925347))) (node (node (lf 1253401) (lf 3342687) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123072213014) (lf 7379535384781250838556) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832804037) (lf 14899634270) (lf 14832804037) (lf 14832804037)) (node (lf 2007251) (lf 1062927584633421838) (lf 2007251) (lf 2007251))) (node (node (lf 14832378013) (lf 1035935127954047016) (lf 14832378013) (lf 14832378013)) (node (lf 68723839311917) (lf 9298194933431208296488) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725718556701) (lf 135805524607056) (lf 68725718556701) (lf 68725718556701)) (node (lf 9372081034554964132026) (lf 8707655924293503942688) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1543626759) (lf 141304224555201) (lf 990888681219424304) (lf 1543626759)) (node (lf 6912598055) (lf 1116978479159509020) (lf 6912598055) (lf 6912598055)) (node (lf 141300197630113) (lf 9372081023002843512934) (lf 141300197630113) (lf 141300197630113)) (node (lf 129757741859012) (lf 8191237149027105013768) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 927837191354318991) (lf 3522875) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8781505959783715618958) (lf 9297861658262689251352) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1925327) (lf 84670381948954) (lf 1925327) (lf 1925327)) (node (lf 9298226494919463764140) (lf 8707745985290935238668) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1253513) (lf 3506553) (lf 1253513) (lf 1253513)) (node (lf 1515577) (lf 9371846795140289593372) (lf 1515577) (lf 1515577)) (node (lf 14967038151) (lf 999895880608145456) (lf 14967038151) (lf 14967038151)) (node (lf 8121131093) (lf 9445453626350655242266) (lf 8121131093) (lf 8121131093))) (node (node (lf 52231030448159) (lf 878307492533633076) (lf 52231030448159) (lf 52231030448159)) (node (lf 139100906021045) (lf 9150620983040286703660) (lf 139100906021045) (lf 139100906021045)) (node (lf 9298167940976811344028) (lf 1062971569863491678) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224768221) (lf 1071944679627030560) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 40134926082057) (lf 3424519) (lf 8117459212916736180292) (lf 40134926082057)) (node (lf 828759099802173576) (lf 864783497096069160) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 11953868501719538221060) (lf 891811141637423112) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1108016365720617126) (lf 8707854069482969071624) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 792721505079361672) (lf 3342661) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 97318390276241) (lf 9371657643955939688476) (lf 97318390276241) (lf 97318390276241)) (node (lf 5436465167) (lf 891800691847618592) (lf 5436465167) (lf 5436465167)) (node (lf 1144045712696787118) (lf 9445804899425009385484) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 102814874558611) (lf 107213659177000) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526425) (lf 9298194926834138529820) (lf 12953526425) (lf 12953526425)) (node (lf 15101239449) (lf 990899676335603763) (lf 15101239449) (lf 15101239449)) (node (lf 16443547829) (lf 882790194729222170) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606218076303) (lf 1116999922857476160) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808194401632412) (lf 8265006138411358617658) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140202699612319) (lf 8781280757807751200776) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445872513900345131196) (lf 120958090969136) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 548883) (lf 9408965512754617893054) (lf 13288210502) (lf 548883)) (node (lf 10625612834976808796184) (lf 1008923977362178134) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114325151) (lf 8265096218100487585864) (lf 17114325151) (lf 17114325151)) (node (lf 12987084341976450596896) (lf 8781343808202534502408) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 7379454317793767399558) (lf 3522841) (lf 1062958370958999622) (lf 7379454317793767399558)) (node (lf 15906250925) (lf 1116994971833925690) (lf 15906250925) (lf 15906250925)) (node (lf 8486466154191170060422) (lf 76971183071244) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 8707556834106585333772) (lf 1925227) (lf 1925227))) (node (node (lf 1237015) (lf 3359063) (lf 1237015) (lf 1237015)) (node (lf 11363716799950966136882) (lf 9150359765465805717532) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8043744303020015894674) (lf 13154803780) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1056817) (lf 792711605111881742) (lf 1056817) (lf 1056817))) (node (node (lf 51131384569869) (lf 878307491057238046) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026797) (lf 8412616109902717845544) (lf 35738222026797) (lf 35738222026797)) (node (lf 14832853147) (lf 1071965570347876403) (lf 14832853147) (lf 14832853147)) (node (lf 8389615675) (lf 96767761055776) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630618117) (lf 8658034785) (lf 130856782774366) (lf 4630618117)) (node (lf 123708011454617) (lf 1135033563021803622) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744829) (lf 9298185950421209350228) (lf 141300197744829) (lf 141300197744829)) (node (lf 15772475619) (lf 120955406614536) (lf 15772475619) (lf 15772475619))) (node (node (lf 918828892453732493) (lf 3375413) (lf 1071978764487606352) (lf 918828892453732493)) (node (lf 97318524477583) (lf 1144031962760986710) (lf 97318524477583) (lf 97318524477583)) (node (lf 13490495625) (lf 1153057303823384590) (lf 13490495625) (lf 13490495625)) (node (lf 8389501029) (lf 122055186694156) (lf 8389501029) (lf 8389501029))) (node (node (lf 1261038684137005078) (lf 3309933) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1515671) (lf 7379562406379015110684) (lf 1515671) (lf 1515671)) (node (lf 1745093) (lf 15838666860) (lf 1745093) (lf 1745093)) (node (lf 2023635) (lf 8707854072781503954958) (lf 2023635) (lf 2023635))) (node (node (lf 12684861581) (lf 878300894926897196) (lf 12684861581) (lf 12684861581)) (node (lf 95507501207548606221221916) (lf 9150395803058917769260) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 12839492372788973043740) (lf 140749501890640) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889492541) (lf 882793493264105504) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 79187223900077411688054791) (lf 9482770506747171569856) (lf 8191345257408394657840) (lf 79187223900077411688054791)) (node (lf 15503532199) (lf 810734804009386014) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595480224) (lf 630578722608611336) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1892455) (lf 891787498379329544) (lf 1892455) (lf 1892455))) (node (node (lf 97316511015053) (lf 3309885) (lf 97316511015053) (lf 97316511015053)) (node (lf 4362477615) (lf 9298023787849274884120) (lf 4362477615) (lf 4362477615)) (node (lf 1053962173398220994) (lf 1112510064575086618) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 7449960495) (lf 8781541968785162420236) (lf 7449960495) (lf 7449960495))) (node (node (lf 12416458905) (lf 3375485) (lf 12416458905) (lf 12416458905)) (node (lf 8120639541) (lf 9150539909450900865052) (lf 8120639541) (lf 8120639541)) (node (lf 15101255893) (lf 891816092325429308) (lf 15101255893) (lf 15101255893)) (node (lf 8389566517) (lf 108861986488346) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521357615255) (lf 1144021519816441908) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557138589) (lf 9150539919346505515054) (lf 106115557138589) (lf 106115557138589)) (node (lf 1826911) (lf 1153052355081388083) (lf 1826911) (lf 1826911)) (node (lf 139105067049149) (lf 8781641058972081029152) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 9740205152083657170950) (lf 3326217) (lf 9445624786226239815748) (lf 9740205152083657170950)) (node (lf 828759099802173576) (lf 810742500590780460) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8412670172896167502018) (lf 990866690986631176) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913040457) (lf 8781650052977196253192) (lf 6913040457) (lf 6913040457))) (node (node (lf 1237139) (lf 3342663) (lf 1237139) (lf 1237139)) (node (lf 864788446912544936) (lf 6862945485923151052828) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 7449862223) (lf 135800424103968) (lf 7449862223) (lf 7449862223)) (node (lf 8657952877) (lf 8781343811501069385742) (lf 8657952877) (lf 8657952877))) (node (node (lf 120409073901723) (lf 125357412974692) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622809) (lf 9372080982320913285148) (lf 16711622809) (lf 16711622809)) (node (lf 16711950537) (lf 1062957276212330564) (lf 16711950537) (lf 16711950537)) (node (lf 974951) (lf 891797393983979546) (lf 974951) (lf 974951))) (node (node (lf 7010483411371519295630) (lf 963880284506996808) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592287) (lf 9150539925943575281722) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918371161194654) (lf 78074452492296) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445872510601273245884) (lf 140749300564016) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1335429) (lf 70927023841345) (lf 130855172161606) (lf 1335429)) (node (lf 10625756967207516209176) (lf 1144031966183538774) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 70922862567481) (lf 9371909869724328706120) (lf 70922862567481) (lf 70922862567481)) (node (lf 17248821471) (lf 7231844327605877866504) (lf 17248821471) (lf 17248821471))) (node (node (lf 221195) (lf 3277083) (lf 9445723866517553774662) (lf 221195)) (node (lf 103915728511117) (lf 1116998270368809024) (lf 103915728511117) (lf 103915728511117)) (node (lf 4899528773) (lf 1112510063635562508) (lf 4899528773) (lf 4899528773)) (node (lf 8255299691) (lf 6936696424625011425292) (lf 8255299691) (lf 8255299691))) (node (node (lf 10671562903) (lf 3178845) (lf 10671562903) (lf 10671562903)) (node (lf 16443220149) (lf 9371729701549977747484) (lf 16443220149) (lf 16443220149)) (node (lf 12544308438262509879364) (lf 655411) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 958547) (lf 882783597659455502) (lf 958547) (lf 958547))) (node (node (lf 121506840682651) (lf 1035935127282958366) (lf 121506840682651) (lf 121506840682651)) (node (lf 33539064504349) (lf 8265096200508301541416) (lf 33539064504349) (lf 33539064504349)) (node (lf 14698569883) (lf 1153057307581481030) (lf 14698569883) (lf 14698569883)) (node (lf 17114833147) (lf 10738073632) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1155205) (lf 141304359002361) (lf 140753461313646) (lf 1155205)) (node (lf 8265006124671624773784) (lf 1144052856904466556) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557171377) (lf 9372062998708729348180) (lf 106115557171377) (lf 106115557171377)) (node (lf 6778806341) (lf 140746616209416) (lf 6778806341) (lf 6778806341))) (node (node (lf 9961593097067773902854) (lf 3522869) (lf 1153052355081388112) (lf 9961593097067773902854)) (node (lf 131403519221903) (lf 1117018061578109028) (lf 131403519221903) (lf 131403519221903)) (node (lf 876635) (lf 792718200235491354) (lf 876635) (lf 876635)) (node (lf 13429788191944845590572) (lf 7231916387398939181068) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10805780631) (lf 3391859) (lf 10805780631) (lf 10805780631)) (node (lf 1466519) (lf 9150449837458353291292) (lf 1466519) (lf 1466519)) (node (lf 16443416773) (lf 16577839214) (lf 16443416773) (lf 16443416773)) (node (lf 2056371) (lf 8781650056275731136526) (lf 2056371) (lf 2056371))) (node (node (lf 8117414157133615939724) (lf 1026927928967725100) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 95509714816837451367415836) (lf 8412616112101741101100) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 139103053766813) (lf 999920075568562268) (lf 139103053766813) (lf 139103053766813)) (node (lf 68726792364093) (lf 8781532972581023940640) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13355786375) (lf 3162371) (lf 9445795912016963928112) (lf 13355786375)) (node (lf 15503581351) (lf 963857191340261406) (lf 15503581351) (lf 15503581351)) (node (lf 581699) (lf 806232303356608520) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 8781541966586139164680) (lf 7449927719) (lf 7449927719))) (node (node (lf 88520417976457) (lf 3440961) (lf 88520417976457) (lf 88520417976457)) (node (lf 11215908654132681343016) (lf 9150593950447406153752) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15906611405) (lf 1112519960179884058) (lf 15906611405) (lf 15906611405)) (node (lf 61030076833839) (lf 1062926485121794060) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 32437673615379) (lf 3506557) (lf 32437673615379) (lf 32437673615379)) (node (lf 3825541145) (lf 9371909845535072895004) (lf 3825541145) (lf 3825541145)) (node (lf 15101255881) (lf 1062952878165819452) (lf 15101255881) (lf 15101255881)) (node (lf 16980582645) (lf 129752707727386) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521357582479) (lf 1135014320964337722) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472861) (lf 7084387492795500675124) (lf 139101174472861) (lf 139101174472861)) (node (lf 69825364418591) (lf 5903588682303826657288) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224653533) (lf 9445732852826087604256) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 110510650499207) (lf 3260685) (lf 1071964470836330564) (lf 110510650499207)) (node (lf 12550791331) (lf 954857688666898476) (lf 12550791331) (lf 12550791331)) (node (lf 8412670172895966150788) (lf 1062947927477813256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843817) (lf 9445804897225986129928) (lf 843817) (lf 843817))) (node (node (lf 14161240211) (lf 3260747) (lf 14161240211) (lf 14161240211)) (node (lf 864788446778294416) (lf 7895963154052764991516) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 16040714439) (lf 1062937480237834272) (lf 16040714439) (lf 16040714439)) (node (lf 909393) (lf 8781370833098833657870) (lf 909393) (lf 909393))) (node (node (lf 981886983818403986) (lf 878307490654584856) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 94905178124558541550665754) (lf 9371846796239801221150) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117015867253227720) (lf 1153029268759904324) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2023655) (lf 990876586591518746) (lf 2023655) (lf 2023655))) (node (node (lf 8191210140627843072142) (lf 1117002671837872200) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341883) (lf 8412616123096857378880) (lf 8523341883) (lf 8523341883)) (node (lf 1843297) (lf 8117206978352254140424) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634616894) (lf 120958896275516) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1597575) (lf 8658083937) (lf 15838576720) (lf 1597575)) (node (lf 106113677910161) (lf 1135030264486920288) (lf 106113677910161) (lf 106113677910161)) (node (lf 70922862469153) (lf 9150611991234194735176) (lf 70922862469153) (lf 70922862469153)) (node (lf 15101304993) (lf 8707583853505326350344) (lf 15101304993) (lf 15101304993))) (node (node (lf 1206988891270258698) (lf 3178785) (lf 8781713137456840015942) (lf 1206988891270258698)) (node (lf 1062952877965025420) (lf 1026930675867746376) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 4899528713) (lf 1153019920293822476) (lf 4899528713) (lf 4899528713)) (node (lf 1941739) (lf 8707583855704349605900) (lf 1941739) (lf 1941739))) (node (node (lf 10671546503) (lf 3162463) (lf 10671546503) (lf 10671546503)) (node (lf 466967) (lf 8412526031313100505116) (lf 466967) (lf 466967)) (node (lf 14832804051) (lf 14764703795) (lf 14832804051) (lf 14832804051)) (node (lf 111830139851395718072385586) (lf 8707754993589701623822) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103914386186381) (lf 878307491728326696) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221977645) (lf 9298167911833444024360) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332555817045) (lf 122052099571763) (lf 53332555817045) (lf 53332555817045)) (node (lf 17114816747) (lf 130852622024736) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1006706695) (lf 141304358969537) (lf 8781532981377116962864) (lf 1006706695)) (node (lf 1368227) (lf 900805697045331996) (lf 1368227) (lf 1368227)) (node (lf 141300197728417) (lf 9372063005305799114848) (lf 141300197728417) (lf 141300197728417)) (node (lf 130307497681093) (lf 8707709954294892953608) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 96217938927759) (lf 3522871) (lf 9445795936206219739228) (lf 96217938927759)) (node (lf 16040583343) (lf 1144050654458658936) (lf 16040583343) (lf 16040583343)) (node (lf 1794253) (lf 891797393312735258) (lf 1794253) (lf 1794253)) (node (lf 1135037413930598604) (lf 8117414146134136815628) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10805780617) (lf 3375481) (lf 10805780617) (lf 10805780617)) (node (lf 1368215) (lf 8412616103305648078876) (lf 1368215) (lf 1368215)) (node (lf 12618104422856248672278) (lf 882803945067020336) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9224480056518695862450) (lf 6936696432321592819738) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18144022421519) (lf 1035935128356700206) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187741) (lf 9150593961442522431532) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103053717661) (lf 1071977669606621276) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672121417788) (lf 9445624766435030515744) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 8781641074365243818044) (lf 13355901063)) (node (lf 2751782921) (lf 1116979578671136798) (lf 2751782921) (lf 2751782921)) (node (lf 1859779) (lf 846751500763291656) (lf 1859779) (lf 1859779)) (node (lf 131407143297191) (lf 1062924286098538504) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 720655664502898824) (lf 3178821) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 106114751783081) (lf 7895918118056491204636) (lf 106114751783081) (lf 106114751783081)) (node (lf 1695823) (lf 16577200160) (lf 1695823) (lf 1695823)) (node (lf 140203773452463) (lf 9445723834631716569100) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 85232590957988797898440714) (lf 3408255) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416622761) (lf 9371954881531346681884) (lf 12416622761) (lf 12416622761)) (node (lf 14430052505) (lf 1112497972765573188) (lf 14430052505) (lf 14430052505)) (node (lf 16980549861) (lf 8117360110635189665818) (lf 16980549861) (lf 16980549861))) (node (node (lf 122608365609119) (lf 963877535526600768) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100905906333) (lf 9150449850652492824628) (lf 139100905906333) (lf 139100905906333)) (node (lf 105785658228184424664121374) (lf 630578719991365640) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139104664527037) (lf 103365904662576) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 92919001391241) (lf 3211535) (lf 9445723865418042146884) (lf 92919001391241)) (node (lf 128655344107682) (lf 1116987275252531244) (lf 128655344107682) (lf 128655344107682)) (node (lf 98530627489893313900199942) (lf 806229005090111500) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 827433) (lf 8707502790911056789516) (lf 827433) (lf 827433))) (node (node (lf 14295670937) (lf 3244369) (lf 14295670937) (lf 14295670937)) (node (lf 417827) (lf 9150341751067296202780) (lf 417827) (lf 417827)) (node (lf 16040714383) (lf 1153009474127421472) (lf 16040714383) (lf 16040714383)) (node (lf 7449747505) (lf 107761669537806) (lf 7449747505) (lf 7449747505))) (node (node (lf 33537319477275) (lf 1116999920173121560) (lf 33537319477275) (lf 33537319477275)) (node (lf 12685107355) (lf 9372080983420424912926) (lf 12685107355) (lf 12685107355)) (node (lf 1117015867118911640) (lf 135802974240838) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17249018101) (lf 1153006175592775706) (lf 17249018101) (lf 17249018101))) (node (node (lf 35736342749213) (lf 1144024269602144328) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575599) (lf 8412724209487914467392) (lf 12953575599) (lf 12953575599)) (node (lf 70925010329681) (lf 9445372551661757775880) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358887647) (lf 140750105870396) (lf 141304358887647) (lf 141304358887647)))))) (node (node (node (node (node (lf 155653) (lf 9445881521099734106302) (lf 129755526299716) (lf 155653)) (node (lf 53328528777241) (lf 1117009268907638868) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325179) (lf 9298276011418640646208) (lf 17114325179) (lf 17114325179)) (node (lf 70925010313249) (lf 8117261021547782684680) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 7379382255801213173892) (lf 3408153) (lf 9445804930211334963268) (lf 7379382255801213173892)) (node (lf 59927477723149) (lf 1135006071808557108) (lf 59927477723149) (lf 59927477723149)) (node (lf 8486466157489772093634) (lf 846775145632071692) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 991273) (lf 693631313797922828) (lf 991273) (lf 991273))) (node (node (lf 954862087250788484) (lf 3424597) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1466515) (lf 7084324429206577840156) (lf 1466515) (lf 1466515)) (node (lf 14430150867) (lf 12616958003) (lf 14430150867) (lf 14430150867)) (node (lf 8657936433) (lf 129751902421006) (lf 8657936433) (lf 8657936433))) (node (node (lf 33537319477261) (lf 1035935127148740636) (lf 33537319477261) (lf 33537319477261)) (node (lf 9224227824150620029082) (lf 9297996775047603634216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967087323) (lf 999907980940656710) (lf 14967087323) (lf 14967087323)) (node (lf 2056315) (lf 8781650062872800903194) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1089541) (lf 8658067553) (lf 130856648556636) (lf 1089541)) (node (lf 123708011454621) (lf 1135032463510175844) (lf 123708011454621) (lf 123708011454621)) (node (lf 96718788228420168508112928) (lf 9372081006510169096264) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 15504023779) (lf 107761266884616) (lf 15504023779) (lf 15504023779))) (node (node (lf 774704907479523460) (lf 3359023) (lf 1071977664975962192) (lf 774704907479523460)) (node (lf 12819243183) (lf 1026937272937513044) (lf 12819243183) (lf 12819243183)) (node (lf 13490512069) (lf 16577052686) (lf 13490512069) (lf 13490512069)) (node (lf 2056427) (lf 108861046964236) (lf 2056427) (lf 2056427))) (node (node (lf 18143619768329) (lf 3490145) (lf 18143619768329) (lf 18143619768329)) (node (lf 1515699) (lf 8486340029205837201436) (lf 1515699) (lf 1515699)) (node (lf 16443482325) (lf 14899142750) (lf 16443482325) (lf 16443482325)) (node (lf 2007219) (lf 1071934784022380558) (lf 2007219) (lf 2007219))) (node (node (lf 103914654638221) (lf 1116999921246863400) (lf 103914654638221) (lf 103914654638221)) (node (lf 33538661785629) (lf 6862999537914772619308) (lf 33538661785629) (lf 33538661785629)) (node (lf 12839492374438441861204) (lf 130849266335795) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2072701) (lf 8117414157129253093408) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617368583) (lf 141303956119745) (lf 999895880608383024) (lf 2617368583)) (node (lf 11342766243) (lf 1134992877669023772) (lf 11342766243) (lf 11342766243)) (node (lf 7121298999747529801888) (lf 9372081032898448162936) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 134155788370116) (lf 8707745983091911983112) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 927837191354310790) (lf 3178813) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1450033) (lf 8264898033328603856920) (lf 1450033) (lf 1450033)) (node (lf 1794243) (lf 135800021450778) (lf 1794243) (lf 1794243)) (node (lf 1135037413527748780) (lf 9445615748240659480588) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1515673) (lf 3539321) (lf 1515673) (lf 1515673)) (node (lf 4362543157) (lf 8265096193911231774748) (lf 4362543157) (lf 4362543157)) (node (lf 14967038103) (lf 882808893070671932) (lf 14967038103) (lf 14967038103)) (node (lf 8121131061) (lf 96767358402586) (lf 8121131061) (lf 8121131061))) (node (node (lf 52228882915343) (lf 900827139937992756) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399599773) (lf 9372062976718496792620) (lf 103916399599773) (lf 103916399599773)) (node (lf 9298167940976811278492) (lf 1071978769118249054) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224768189) (lf 1153009474127659040) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 9740061028098481635332) (lf 3178761) (lf 8191246189211708604484) (lf 9740061028098481635332)) (node (lf 101166882300070) (lf 900812294115098664) (lf 101166882300070) (lf 101166882300070)) (node (lf 11953940559313576148996) (lf 74772159815688) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870067985174806694) (lf 8781641045777941495816) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1204243) (lf 3162439) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 6346436651858344083484) (lf 106114751766673) (lf 106114751766673)) (node (lf 6375989319) (lf 891811143248035872) (lf 6375989319) (lf 6375989319)) (node (lf 1144045712428351662) (lf 84671925010446) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 120409073885339) (lf 107215269789760) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711688377) (lf 9371981903129110954012) (lf 16711688377) (lf 16711688377)) (node (lf 16711852233) (lf 990899682174271556) (lf 16711852233) (lf 16711852233)) (node (lf 16443416757) (lf 8707745992987516633114) (lf 16443416757) (lf 16443416757))) (node (node (lf 122608365592731) (lf 1135014321366990912) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298023808193998979228) (lf 9150449853951027707962) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140202699579551) (lf 9445363544462503018504) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513900345000124) (lf 122057602613296) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105473) (lf 120959567364166) (lf 77978150488493595035746308)) (node (lf 10625756950164884652056) (lf 1035945575126450262) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1581121) (lf 8412670170690432434248) (lf 1581121) (lf 1581121)) (node (lf 15101321437) (lf 9445426594857286320136) (lf 15101321437) (lf 15101321437))) (node (node (lf 7379454317793767399556) (lf 3162395) (lf 1071965570347958342) (lf 7379454317793767399556)) (node (lf 12684992653) (lf 1135009370343440442) (lf 12684992653) (lf 12684992653)) (node (lf 8486466157489704943750) (lf 76973800554508) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449976939) (lf 9445426597056309575692) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080579607) (lf 3408215) (lf 2080579607) (lf 2080579607)) (node (lf 1387172460663054386) (lf 9297933718055750565916) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1744981) (lf 13288128563) (lf 1744981) (lf 1744981)) (node (lf 663601) (lf 8781442890692871716878) (lf 663601) (lf 663601))) (node (node (lf 10805813403) (lf 900827138461597726) (lf 10805813403) (lf 10805813403)) (node (lf 35738222026781) (lf 8486403086197690269736) (lf 35738222026781) (lf 35738222026781)) (node (lf 14967070931) (lf 1071965574978715718) (lf 14967070931) (lf 14967070931)) (node (lf 8523833451) (lf 103364830920736) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 9463472261) (lf 8658034753) (lf 140752387571806) (lf 9463472261)) (node (lf 123708011454609) (lf 1144040762276560998) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691323553) (lf 9150621005030519259220) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 122054918258696) (lf 15504007331) (lf 15504007331))) (node (node (lf 918828892453707908) (lf 3391797) (lf 1153043558988234832) (lf 918828892453707908)) (node (lf 131403519221927) (lf 1026943870007279712) (lf 131403519221927) (lf 131403519221927)) (node (lf 110514207752328) (lf 10335182874) (lf 110514207752328) (lf 110514207752328)) (node (lf 7315693613) (lf 129751768203276) (lf 7315693613) (lf 7315693613))) (node (node (lf 1261038683667218440) (lf 3285391) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 2023609) (lf 7822284264148849655836) (lf 2023609) (lf 2023609)) (node (lf 2007253) (lf 16577822828) (lf 2007253) (lf 2007253)) (node (lf 2023603) (lf 8781641049076476379150) (lf 2023603) (lf 2023603))) (node (node (lf 14832345229) (lf 878304193461829676) (lf 14832345229) (lf 14832345229)) (node (lf 95509714830349899919687724) (lf 7084387488397454164012) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 12839492374438441811996) (lf 140746079264848) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889361469) (lf 8117450185926272122912) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 9597689991) (lf 1157564759124213952) (lf 8781641067768174051376) (lf 9597689991)) (node (lf 11745419427) (lf 837756401773658142) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933327044768) (lf 693629112828510216) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449927779) (lf 8117459179931387346952) (lf 7449927779) (lf 7449927779))) (node (node (lf 88520417992841) (lf 3350935) (lf 88520417992841) (lf 88520417992841)) (node (lf 3288703017) (lf 9371846792941266337816) (lf 3288703017) (lf 3288703017)) (node (lf 14832738501) (lf 999883785980239898) (lf 14832738501) (lf 14832738501)) (node (lf 8523735143) (lf 9445624755439914237964) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393353) (lf 3391869) (lf 12416393353) (lf 12416393353)) (node (lf 4362543145) (lf 9298113862040845713436) (lf 4362543145) (lf 4362543145)) (node (lf 14430150857) (lf 990895278289027123) (lf 14430150857) (lf 14430150857)) (node (lf 7852564565) (lf 10335420442) (lf 7852564565) (lf 7852564565))) (node (node (lf 88521357615247) (lf 878307492936286266) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472885) (lf 9371954891426951331886) (lf 139101174472885) (lf 139101174472885)) (node (lf 69825498701911) (lf 1153057310265835630) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224719085) (lf 9445723845626832846880) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9740205152083657170948) (lf 3178765) (lf 990899676335702084) (lf 9740205152083657170948)) (node (lf 101166882300040) (lf 837764098355052588) (lf 101166882300040) (lf 101166882300040)) (node (lf 7822338331541218279556) (lf 990890333439754248) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913040425) (lf 9445732839631948070920) (lf 6913040425) (lf 6913040425))) (node (node (lf 1269907) (lf 3162443) (lf 1269907) (lf 1269907)) (node (lf 797232803100295312) (lf 7084306414808068325404) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6375989263) (lf 990879885126164512) (lf 6375989263) (lf 6375989263)) (node (lf 7449976913) (lf 87970459942926) (lf 7449976913) (lf 7449976913))) (node (node (lf 837756402579759250) (lf 126456924602470) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9150449853405299277976) (lf 9297942726354516951070) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15101141145) (lf 1071964470836232243) (lf 15101141145) (lf 15101141145)) (node (lf 974935) (lf 8707755000186771390490) (lf 974935) (lf 974935))) (node (node (lf 8191075032088930599054) (lf 1008916280780783688) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523358271) (lf 9298113878533520130106) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161129118) (lf 6936615357632695353352) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2089087) (lf 107764756545596) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597573) (lf 8658083961) (lf 140750776959046) (lf 1597573)) (node (lf 88521357631633) (lf 1026943873429831776) (lf 88521357631633) (lf 88521357631633)) (node (lf 35738221944865) (lf 9298167929425630068808) (lf 35738221944865) (lf 35738221944865)) (node (lf 15101321377) (lf 720650712538939400) (lf 15101321377) (lf 15101321377))) (node (node (lf 1155085) (lf 3326235) (lf 8707863110767084290118) (lf 1155085)) (node (lf 130304812916909) (lf 1135012668878323776) (lf 130304812916909) (lf 130304812916909)) (node (lf 40136939708425) (lf 999897532962947084) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 720652911562194956) (lf 16040960235) (lf 16040960235))) (node (node (lf 14429659287) (lf 3195229) (lf 14429659287) (lf 14429659287)) (node (lf 1098981675520925874) (lf 6862999529118679597084) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1531287651155091538) (lf 1466448) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 958515) (lf 9445615749340171108366) (lf 958515) (lf 958515))) (node (node (lf 10537361549) (lf 1144021518340046878) (lf 10537361549) (lf 10537361549)) (node (lf 68723570860085) (lf 8486457129393218813992) (lf 68723570860085) (lf 68723570860085)) (node (lf 16846119067) (lf 120952453726259) (lf 16846119067) (lf 16846119067)) (node (lf 16980599019) (lf 120957017227296) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13221601413) (lf 141304359002337) (lf 8707709976285125509168) (lf 13221601413)) (node (lf 8265006124671624741008) (lf 711654512695427100) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115557171361) (lf 9372081013107238862932) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852630117) (lf 792708306576998408) (lf 7852630117) (lf 7852630117))) (node (node (lf 9961593105863866925062) (lf 3359031) (lf 8707863122861712195676) (lf 9961593105863866925062)) (node (lf 11745419407) (lf 1135032460087623780) (lf 11745419407) (lf 11745419407)) (node (lf 12175328519692063621130) (lf 846761396367941658) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 139104127639781) (lf 792710505600253964) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10268893321) (lf 3506547) (lf 10268893321) (lf 10268893321)) (node (lf 1564839) (lf 9298023790048298139676) (lf 1564839) (lf 1564839)) (node (lf 1761367) (lf 17180917879) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 8781713106670514438158) (lf 1859795) (lf 1859795))) (node (node (lf 1302559) (lf 1135014320024813612) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899516968988) (lf 9150485875051465343020) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 139103322218701) (lf 1062970470351863900) (lf 139103322218701) (lf 139103322218701)) (node (lf 114852675792889672658419804) (lf 9445615759235775758368) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 10134610055) (lf 3195139) (lf 8707746011679214305340) (lf 10134610055)) (node (lf 15503515783) (lf 1008893187614048286) (lf 15503515783) (lf 15503515783)) (node (lf 1614019) (lf 9127223304) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 9445624753240890982408) (lf 6912794663) (lf 6912794663))) (node (node (lf 97316510998665) (lf 3473729) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318524526761) (lf 9298194924635115274264) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832738445) (lf 1153006175592538138) (lf 14832738445) (lf 14832738445)) (node (lf 69826438324271) (lf 1071933684510752780) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 85231410240267290920763402) (lf 3539325) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120639529) (lf 8412724189696705167388) (lf 8120639529) (lf 8120639529)) (node (lf 16711950551) (lf 1071960072789655603) (lf 16711950551) (lf 16711950551)) (node (lf 16712114405) (lf 130852219371546) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606352326807) (lf 1144021520219095098) (lf 122606352326807) (lf 122606352326807)) (node (lf 103915996946589) (lf 8264979113515059462196) (lf 103915996946589) (lf 103915996946589)) (node (lf 105785658228184424664186958) (lf 76974940848136) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224653501) (lf 8781713116566119088160) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 92918464454789) (lf 3293453) (lf 1153029265336959044) (lf 92918464454789)) (node (lf 102266259734690) (lf 963864887921655852) (lf 102266259734690) (lf 102266259734690)) (node (lf 1630279) (lf 1071955126732570632) (lf 1630279) (lf 1630279)) (node (lf 8121016393) (lf 78074720927756) (lf 8121016393) (lf 8121016393))) (node (node (lf 12147957907) (lf 3342667) (lf 12147957907) (lf 12147957907)) (node (lf 1466419) (lf 8264898035527627112476) (lf 1466419) (lf 1466419)) (node (lf 13893165199) (lf 1062947929088426016) (lf 13893165199) (lf 13893165199)) (node (lf 909361) (lf 9445453619753585475598) (lf 909361) (lf 909361))) (node (node (lf 981886983952621714) (lf 900827138058944536) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11585104751532957909018) (lf 9298113863140357341214) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1008923978503880856) (lf 108857020432435) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2023639) (lf 999883785980477466) (lf 2023639) (lf 2023639))) (node (node (lf 8191210140077751713934) (lf 1135017070347386952) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 9371846814931498893376) (lf 4228243487) (lf 4228243487)) (node (lf 53332690051153) (lf 8190993954647226564616) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358985967) (lf 122058407919676) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1335443) (lf 8658083905) (lf 15972810832) (lf 1335443)) (node (lf 123705863954577) (lf 1144037459110920203) (lf 123705863954577) (lf 123705863954577)) (node (lf 96718788228421268288241712) (lf 9298185943824139583560) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 141302345474209) (lf 8781370829800298774536) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 9887652997285959254020) (lf 3211553) (lf 9445795924111591833670) (lf 9887652997285959254020)) (node (lf 1433647) (lf 1035937875122503752) (lf 1433647) (lf 1433647)) (node (lf 5436416069) (lf 1153057303689166860) (lf 5436416069) (lf 5436416069)) (node (lf 16040943843) (lf 9445453618654073847820) (lf 16040943843) (lf 16040943843))) (node (node (lf 14429708439) (lf 3211615) (lf 14429708439) (lf 14429708439)) (node (lf 516147) (lf 9150395794262824747036) (lf 516147) (lf 516147)) (node (lf 14295916741) (lf 14765416540) (lf 14295916741) (lf 14295916741)) (node (lf 2023669) (lf 8781541969884674048014) (lf 2023669) (lf 2023669))) (node (node (lf 121508719730843) (lf 900827139132686376) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738221977629) (lf 8486529186987256873000) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725987057749) (lf 129749620490291) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816731) (lf 140748226822176) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1543577607) (lf 141304358772929) (lf 891809488611885104) (lf 1543577607)) (node (lf 1859747) (lf 954848892573876252) (lf 1859747) (lf 1859747)) (node (lf 106115288670369) (lf 9372081019704308629600) (lf 106115288670369) (lf 106115288670369)) (node (lf 134706081079493) (lf 8781496930589865377800) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 783713206245908614) (lf 3359035) (lf 8781713150650979549278) (lf 783713206245908614)) (node (lf 16040452239) (lf 6346382606463792283672) (lf 16040452239) (lf 16040452239)) (node (lf 1925325) (lf 891811142845382682) (lf 1925325) (lf 1925325)) (node (lf 1135037413930598572) (lf 8707709956493916209164) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12416458905) (lf 3408249) (lf 12416458905) (lf 12416458905)) (node (lf 2023591) (lf 8486403079600620503068) (lf 2023591) (lf 2023591)) (node (lf 12618104419007622332438) (lf 96762392371248) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007157) (lf 720660608143589402) (lf 2007157) (lf 2007157))) (node (node (lf 52229017165847) (lf 1116999921649516590) (lf 52229017165847) (lf 52229017165847)) (node (lf 139101174472891) (lf 9298167914032467279916) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103053652125) (lf 1112519964609069148) (lf 139103053652125) (lf 139103053652125)) (node (lf 114852565098911132447113276) (lf 990879885126402080) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 8707863105269526151228) (lf 13356032135)) (node (lf 3288670217) (lf 1134993977180651550) (lf 3288670217) (lf 3288670217)) (node (lf 1613893) (lf 846775145363636232) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846534) (lf 1071931485487497224) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 792713258540826760) (lf 3195205) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97318524493969) (lf 8264852999531353325596) (lf 97318524493969) (lf 97318524493969)) (node (lf 5436465223) (lf 792721498770374688) (lf 5436465223) (lf 5436465223)) (node (lf 1144045712696983758) (lf 8707863078881247084556) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 85232590957989897410068490) (lf 3441023) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416622745) (lf 9150611967044938924060) (lf 12416622745) (lf 12416622745)) (node (lf 16711868569) (lf 107764152664132) (lf 16711868569) (lf 16711868569)) (node (lf 16980549845) (lf 8781442897289941483546) (lf 16980549845) (lf 16980549845))) (node (node (lf 87421577519247) (lf 1008913531800387648) (lf 87421577519247) (lf 87421577519247)) (node (lf 7084401006900703232156) (lf 8412616116499787612212) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 123710025195679) (lf 8117197971152999383048) (lf 123710025195679) (lf 123710025195679)) (node (lf 139104664395965) (lf 107763951239216) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 110511187435657) (lf 3244303) (lf 8707863109667572662340) (lf 110511187435657)) (node (lf 128655344124066) (lf 1135001673762045996) (lf 128655344124066) (lf 128655344124066)) (node (lf 98531217785703672605851654) (lf 806232303625043980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121000009) (lf 5903651734897633214476) (lf 8121000009) (lf 8121000009))) (node (node (lf 14295670941) (lf 3260753) (lf 14295670941) (lf 14295670941)) (node (lf 417811) (lf 9297915703657241051164) (lf 417811) (lf 417811)) (node (lf 1071978770998018190) (lf 1153057305031344160) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1056877) (lf 108861181181966) (lf 1056877) (lf 1056877))) (node (node (lf 51129505521691) (lf 1135014318682636312) (lf 51129505521691) (lf 51129505521691)) (node (lf 138001394393243) (lf 7822194198753371848744) (lf 138001394393243) (lf 138001394393243)) (node (lf 1794139) (lf 990900775847247923) (lf 1794139) (lf 1794139)) (node (lf 141303956283577) (lf 8191345245313766752282) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 53328528793629) (lf 963886881576763476) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575583) (lf 8486511185782886891584) (lf 12953575583) (lf 12953575583)) (node (lf 53332689952801) (lf 84671522357256) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304358887615) (lf 108864805060676) (lf 141304358887615) (lf 141304358887615)))))) (node (node (node (node (node (lf 155655) (lf 9445881521099733975230) (lf 130855037943876) (lf 155655)) (node (lf 53330676293661) (lf 1135023667417153620) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819226783) (lf 9372062987713613070400) (lf 12819226783) (lf 12819226783)) (node (lf 70925010214945) (lf 8191047997842755108872) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 7379454313395251101828) (lf 3424537) (lf 990900775847329862) (lf 7379454313395251101828)) (node (lf 12685025453) (lf 864793392700719162) (lf 12685025453) (lf 12685025453)) (node (lf 7896134315035445444742) (lf 882803942651101196) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 598057) (lf 8117261023746805940236) (lf 598057) (lf 598057))) (node (node (lf 954862087519223940) (lf 3490133) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1482805) (lf 8264916049926136627228) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 12617932860) (lf 14295916691) (lf 14295916691)) (node (lf 7315529777) (lf 130851414065166) (lf 7315529777) (lf 7315529777))) (node (node (lf 51129505521677) (lf 1144021518205829148) (lf 51129505521677) (lf 51129505521677)) (node (lf 1548349) (lf 8265006128515753967656) (lf 1548349) (lf 1548349)) (node (lf 14832853203) (lf 1062958375723958342) (lf 14832853203) (lf 14832853203)) (node (lf 8523849851) (lf 8781713113267584204826) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 872488965) (lf 8658067521) (lf 140752253354076) (lf 872488965)) (node (lf 106113677861009) (lf 1144039662764933220) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691421873) (lf 8412724220483030745172) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772459235) (lf 108860778528776) (lf 15772459235) (lf 15772459235))) (node (node (lf 918820095555379332) (lf 3457327) (lf 1153042459476590672) (lf 918820095555379332)) (node (lf 11879702671) (lf 1135023663994601556) (lf 11879702671) (lf 11879702671)) (node (lf 110514274869385) (lf 990869989521514510) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 9395896332) (lf 1941613) (lf 1941613))) (node (node (lf 31338296188937) (lf 3514795) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564857) (lf 9150422815860589019164) (lf 1564857) (lf 1564857)) (node (lf 1810645) (lf 15838576691) (lf 1810645) (lf 1810645)) (node (lf 2056439) (lf 1152999578523009038) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682637) (lf 1135014319756378152) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570810925) (lf 7084360466799689891884) (lf 68723570810925) (lf 68723570810925)) (node (lf 12839366271999406669852) (lf 135805658841168) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68727731888189) (lf 8707709967489032486944) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 4764852231) (lf 1157564759124410592) (lf 1062946276331094064) (lf 4764852231)) (node (lf 11745435815) (lf 756691608480841758) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595545776) (lf 630578718045208584) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1099008066820260036) (lf 8781532959386884407304) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 79724190736521) (lf 3195197) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288719405) (lf 9150395792063801491480) (lf 3288719405) (lf 3288719405)) (node (lf 1925315) (lf 990876586591281178) (lf 1925315) (lf 1925315)) (node (lf 1957999) (lf 891789697402585100) (lf 1957999) (lf 1957999))) (node (node (lf 101715631349897) (lf 3187075) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825639465) (lf 8412670146501176623132) (lf 3825639465) (lf 3825639465)) (node (lf 14430036119) (lf 1112496872717058108) (lf 14430036119) (lf 14430036119)) (node (lf 8389566565) (lf 103364428267546) (lf 8389566565) (lf 8389566565))) (node (node (lf 86441664369572614550765582) (lf 1008913530995081268) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 139100906021021) (lf 8412616113201252728878) (lf 139100906021021) (lf 139100906021021)) (node (lf 9298154428528259072156) (lf 1112519964743286878) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139105067180253) (lf 8191345248612301635616) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 9740205143286557491204) (lf 3211529) (lf 8707755023276515573828) (lf 9740205143286557491204)) (node (lf 96768366002312) (lf 1026913083681701928) (lf 96768366002312) (lf 96768366002312)) (node (lf 11953940565910645915652) (lf 98415418146824) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 843877) (lf 9445723832432693313544) (lf 843877) (lf 843877))) (node (node (lf 1812127763) (lf 3211591) (lf 1812127763) (lf 1812127763)) (node (lf 106114751733905) (lf 6420223628153316507676) (lf 106114751733905) (lf 106114751733905)) (node (lf 7449731143) (lf 87966299349024) (lf 7449731143) (lf 7449731143)) (node (lf 9372022478413690945710) (lf 8191048001141289992206) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 102815008776339) (lf 109964250185800) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416524441) (lf 9298275991627431346204) (lf 12416524441) (lf 12416524441)) (node (lf 14295834777) (lf 999906881429028932) (lf 14295834777) (lf 14295834777)) (node (lf 991351) (lf 8781532969282489057306) (lf 991351) (lf 991351))) (node (node (lf 122606218043535) (lf 1144021520621748288) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592315) (lf 8265042167208377647162) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161194702) (lf 5682236760618164142088) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445872513899808129212) (lf 129754184122416) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1106053) (lf 8658083965) (lf 122059079008326) (lf 1106053)) (node (lf 10625756967207516225564) (lf 1117010368419266646) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 70922862583869) (lf 9298113886230101524552) (lf 70922862583869) (lf 70922862583869)) (node (lf 141302345490653) (lf 87970057289736) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 106507) (lf 3195163) (lf 1153030364848586822) (lf 106507)) (node (lf 15906349229) (lf 1144016569598197818) (lf 15906349229) (lf 15906349229)) (node (lf 1646665) (lf 135799081926668) (lf 1646665) (lf 1646665)) (node (lf 8255283307) (lf 87970325725196) (lf 8255283307) (lf 8255283307))) (node (node (lf 5838675991) (lf 3424599) (lf 5838675991) (lf 5838675991)) (node (lf 12685090997) (lf 9150368772665060474908) (lf 12685090997) (lf 12685090997)) (node (lf 51132995625029) (lf 13289021510) (lf 51132995625029) (lf 51132995625029)) (node (lf 8657707057) (lf 8707709957593427836942) (lf 8657707057) (lf 8657707057))) (node (node (lf 88521223397517) (lf 963877533244899358) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723839311931) (lf 9150485872852442087464) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846151899) (lf 1112519963132674118) (lf 16846151899) (lf 16846151899)) (node (lf 8523833403) (lf 107762877497376) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1122437) (lf 70926620958785) (lf 130857722298476) (lf 1122437)) (node (lf 7084274890716363292816) (lf 1135043458626453624) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 141300197744817) (lf 9298194957620464107604) (lf 141300197744817) (lf 141300197744817)) (node (lf 8634112179769926238370) (lf 129751499767816) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1171471) (lf 3424565) (lf 1071986461069115472) (lf 1171471)) (node (lf 105015240155279) (lf 1135030261064368224) (lf 105015240155279) (lf 105015240155279)) (node (lf 745551) (lf 12013748250) (lf 745551) (lf 745551)) (node (lf 8389500973) (lf 130851279847436) (lf 8389500973) (lf 8389500973))) (node (node (lf 10330428900450345598984) (lf 3482023) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564851) (lf 8265006121918684200988) (lf 1564851) (lf 1564851)) (node (lf 14832804037) (lf 15972810803) (lf 14832804037) (lf 14832804037)) (node (lf 2056419) (lf 9445723835731228196878) (lf 2056419) (lf 2056419))) (node (node (lf 14832607389) (lf 878307491996762156) (lf 14832607389) (lf 14832607389)) (node (lf 95509714830349899919687708) (lf 8264979109117012951084) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 123709890977949) (lf 140754065293392) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329366109) (lf 8191237162221244547104) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 10134560903) (lf 1157564758855778496) (lf 8781650074967428808752) (lf 10134560903)) (node (lf 15503515811) (lf 900806796556959774) (lf 15503515811) (lf 15503515811)) (node (lf 9445602263833815416992) (lf 806229004821676040) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6913024071) (lf 8191246156226359771144) (lf 6913024071) (lf 6913024071))) (node (node (lf 97316511015049) (lf 3375425) (lf 97316511015049) (lf 97316511015049)) (node (lf 4362477613) (lf 8412724187497681911832) (lf 4362477613) (lf 4362477613)) (node (lf 15906480325) (lf 1062947928685772826) (lf 15906480325) (lf 15906480325)) (node (lf 7449927727) (lf 990868890010124300) (lf 7449927727) (lf 7449927727))) (node (node (lf 1269787) (lf 3416479) (lf 1269787) (lf 1269787)) (node (lf 4362543129) (lf 8265105201110486532124) (lf 4362543129) (lf 4362543129)) (node (lf 16711868629) (lf 990895284127760444) (lf 16711868629) (lf 16711868629)) (node (lf 7852564533) (lf 120956614574106) (lf 7852564533) (lf 7852564533))) (node (node (lf 105014166282395) (lf 900827140340645946) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557073053) (lf 9298194936729743179822) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332690001951) (lf 5239505895649074839560) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224719069) (lf 8707863089876363362336) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 84122371432583) (lf 3195149) (lf 999906875724660804) (lf 84122371432583)) (node (lf 12550791341) (lf 864785696119324716) (lf 12550791341) (lf 12550791341)) (node (lf 8412634141899923931268) (lf 999873890375589896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 991335) (lf 8781713103371979554824) (lf 991335) (lf 991335))) (node (node (lf 1728659) (lf 3195211) (lf 1728659) (lf 1728659)) (node (lf 864788446912544912) (lf 7379454319987958022172) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449731087) (lf 1112510064977739808) (lf 7449731087) (lf 7449731087)) (node (lf 7449976881) (lf 7231844330904412749838) (lf 7449976881) (lf 7449976881))) (node (node (lf 981871590655615122) (lf 136352529252472) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1531963) (lf 8265006123018195828766) (lf 1531963) (lf 1531963)) (node (lf 16711950489) (lf 1071964475467087940) (lf 16711950489) (lf 16711950489)) (node (lf 2040055) (lf 8781541976481743814682) (lf 2040055) (lf 2040055))) (node (node (lf 8191210140627843104918) (lf 1026930679290298440) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341807) (lf 9298276008120105762874) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918370892693662) (lf 7305550239107557474312) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023726687) (lf 108864268189756) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 1204359) (lf 70927023808609) (lf 14764703824) (lf 1204359)) (node (lf 106113677910173) (lf 1035951072684589152) (lf 106113677910173) (lf 106113677910173)) (node (lf 70922862567473) (lf 9371954905720602493000) (lf 70922862567473) (lf 70922862567473)) (node (lf 141302345490593) (lf 8117288043145546956808) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1206980094170578948) (lf 3359007) (lf 8781650087062056714310) (lf 1206980094170578948)) (node (lf 130304007577741) (lf 1144019868133081152) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436416071) (lf 1062947927746248716) (lf 5436416071) (lf 5436416071)) (node (lf 15906726115) (lf 8117288045344570212364) (lf 15906726115) (lf 15906726115))) (node (node (lf 10671546515) (lf 3277149) (lf 10671546515) (lf 10671546515)) (node (lf 466995) (lf 7084360458003596869660) (lf 466995) (lf 466995)) (node (lf 1531287650685304900) (lf 974928) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1007699) (lf 891790796914212878) (lf 1007699) (lf 1007699))) (node (node (lf 12684861595) (lf 878297596123529256) (lf 12684861595) (lf 12684861595)) (node (lf 33539064438813) (lf 9298113868637915480104) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224371956933029675162) (lf 120958292295760) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 122056528871456) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1613957) (lf 141304359002305) (lf 7305793455477668479024) (lf 1613957)) (node (lf 8265006124671490523280) (lf 756690508969213980) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115557105825) (lf 9298185957018279116896) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315693637) (lf 7231970428395444469768) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961593105864873598986) (lf 3408183) (lf 9445732885811436437596) (lf 9961593105864873598986)) (node (lf 16040452263) (lf 1135033559599251558) (lf 16040452263) (lf 16040452263)) (node (lf 1695949) (lf 846775146571595802) (lf 1695949) (lf 1695949)) (node (lf 139104127590573) (lf 8781442889593360089100) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1253527) (lf 3539315) (lf 1253527) (lf 1253527)) (node (lf 1564823) (lf 7822320292945868685340) (lf 1564823) (lf 1564823)) (node (lf 52232641470535) (lf 17181892736) (lf 52232641470535) (lf 52232641470535)) (node (lf 1859763) (lf 9445795893325266255886) (lf 1859763) (lf 1859763))) (node (node (lf 18144022454287) (lf 878307492130979886) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557187765) (lf 9371846803936382615596) (lf 106115557187765) (lf 106115557187765)) (node (lf 139103322218653) (lf 1112518865097424988) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658419772) (lf 891800692518862880) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11208351879) (lf 3227907) (lf 1062952873400860732) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 1026907586123563038) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630403) (lf 12013600776) (lf 1630403) (lf 1630403)) (node (lf 131407143526599) (lf 990866690986868744) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 97317584773261) (lf 3522881) (lf 97317584773261) (lf 97317584773261)) (node (lf 106114751783085) (lf 6198817663272125448220) (lf 106114751783085) (lf 106114751783085)) (node (lf 15906480269) (lf 10737836064) (lf 15906480269) (lf 15906480269)) (node (lf 140203773485287) (lf 1152998479011381260) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 85232590831888008332066826) (lf 3359103) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639513) (lf 9150593952646429409308) (lf 8120639513) (lf 8120639513)) (node (lf 15101255833) (lf 891820483057057843) (lf 15101255833) (lf 15101255833)) (node (lf 16712114389) (lf 140747824168986) (lf 16712114389) (lf 16712114389))) (node (node (lf 105014166282383) (lf 900827140743299136) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905971885) (lf 9150422829054728552500) (lf 139100905971885) (lf 139100905971885)) (node (lf 105784551419033653416149022) (lf 6936606350433440595976) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224522429) (lf 9445795903220870905888) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 110510650499205) (lf 3326221) (lf 8707854102468317904964) (lf 110510650499205)) (node (lf 128654538801314) (lf 1008900884195442732) (lf 128654538801314) (lf 128654538801314)) (node (lf 56630687899719) (lf 1153019920025387016) (lf 56630687899719) (lf 56630687899719)) (node (lf 991333) (lf 7305550241306580729868) (lf 991333) (lf 991333))) (node (node (lf 12147990681) (lf 3178833) (lf 12147990681) (lf 12147990681)) (node (lf 434227) (lf 8412471988117571960860) (lf 434227) (lf 434227)) (node (lf 16040845519) (lf 1062937480976498720) (lf 16040845519) (lf 16040845519)) (node (lf 8657952849) (lf 96766553096206) (lf 8657952849) (lf 8657952849))) (node (node (lf 1286173) (lf 1008913529116033048) (lf 1286173) (lf 1286173)) (node (lf 12819341499) (lf 9371954882630858309662) (lf 12819341499) (lf 12819341499)) (node (lf 1117015867253227672) (lf 108863664291910) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2039929) (lf 1062934181703188506) (lf 2039929) (lf 2039929))) (node (node (lf 1318945) (lf 1144024264971190283) (lf 1318945) (lf 1318945)) (node (lf 8523341871) (lf 8265096213702441074752) (lf 8523341871) (lf 8523341871)) (node (lf 70925010329693) (lf 8707502788712033533960) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358985951) (lf 129754989428796) (lf 141304358985951) (lf 141304358985951))))) (node (node (node (node (lf 1597587) (lf 70927023611969) (lf 17180917840) (lf 1597587)) (node (lf 106113677893785) (lf 1144037463741677664) (lf 106113677893785) (lf 106113677893785)) (node (lf 96718788228421268288241696) (lf 9371972920119112007752) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 17248821409) (lf 9445453616455050592264) (lf 17248821409) (lf 17248821409))) (node (node (lf 95117487743109) (lf 3244321) (lf 9445804931310846591046) (lf 95117487743109)) (node (lf 61026184060943) (lf 1135017066924834888) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535120437257) (lf 806229005224329230) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846282987) (lf 96766418878476) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429642887) (lf 3277151) (lf 14429642887) (lf 14429642887)) (node (lf 417831) (lf 9297969746852769595420) (lf 417831) (lf 417831)) (node (lf 1745107) (lf 16577691740) (lf 1745107) (lf 1745107)) (node (lf 2056437) (lf 9445624756539425865742) (lf 2056437) (lf 2056437))) (node (node (lf 10805813389) (lf 963877533915988008) (lf 10805813389) (lf 10805813389)) (node (lf 68723839311925) (lf 9150611973642008690728) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332555767837) (lf 129754385449040) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816699) (lf 792721500716531744) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2617319431) (lf 141304224751841) (lf 8707755012281399296048) (lf 2617319431)) (node (lf 1368103) (lf 1008892088102420508) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 9150621013826612281444) (lf 141300197695665) (lf 141300197695665)) (node (lf 1099008066820260036) (lf 7305793433487435923464) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 927828394321764486) (lf 3391803) (lf 9445804944504986124382) (lf 927828394321764486)) (node (lf 131403384938639) (lf 7084252369413516525592) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695939) (lf 84667764465690) (lf 1695939) (lf 1695939)) (node (lf 1067481769849749676) (lf 882782498147827724) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1319065) (lf 3424633) (lf 1319065) (lf 1319065)) (node (lf 2023575) (lf 9150485866255372320796) (lf 2023575) (lf 2023575)) (node (lf 14967038163) (lf 135801497845808) (lf 14967038163) (lf 14967038163)) (node (lf 8389599349) (lf 8117288053041151606810) (lf 8389599349) (lf 8389599349))) (node (node (lf 34636831121423) (lf 1144021519413788718) (lf 34636831121423) (lf 34636831121423)) (node (lf 103916399665325) (lf 8486529189186280128556) (lf 103916399665325) (lf 103916399665325)) (node (lf 9298167940976811344076) (lf 1153042462899437660) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 114852675792886373586534460) (lf 999887084515360800) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 7305658333200028598407) (lf 3358983) (lf 8781713131959281877052) (lf 7305658333200028598407)) (node (lf 97318121824393) (lf 1144001176435408926) (lf 97318121824393) (lf 97318121824393)) (node (lf 55531042054213) (lf 882803942382665736) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846502) (lf 1152996279988125704) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 792721505079378060) (lf 3227973) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 106114751783057) (lf 8412426952121298173980) (lf 106114751783057) (lf 106114751783057)) (node (lf 6376005711) (lf 846764694902824992) (lf 6376005711) (lf 6376005711)) (node (lf 1144045712696983726) (lf 8781713105571002810380) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 102815008792731) (lf 3539327) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622837) (lf 9298185919634883772444) (lf 16711622837) (lf 16711622837)) (node (lf 15101239497) (lf 107760126132292) (lf 15101239497) (lf 15101239497)) (node (lf 16980549813) (lf 8117414153830718210074) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606218076311) (lf 1026927930309902400) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298023808194401697964) (lf 9371846808334429126708) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 123710025162911) (lf 8190984947447971807240) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104127525053) (lf 108863462883376) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 110512261177481) (lf 3260687) (lf 8781650085962545086532) (lf 110512261177481)) (node (lf 1417261) (lf 1144008873016803372) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 1112477078286237708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8120999977) (lf 84671790792716) (lf 8120999977) (lf 8120999977))) (node (node (lf 810733705035399300) (lf 3342673) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1482931) (lf 9371702679952213475356) (lf 1482931) (lf 1482931)) (node (lf 6510223433) (lf 11811577904) (lf 6510223433) (lf 6510223433)) (node (lf 893009) (lf 9530114062) (lf 893009) (lf 893009))) (node (node (lf 33537051025421) (lf 1144021517937393688) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325083) (lf 7822203205952626606120) (lf 12819325083) (lf 12819325083)) (node (lf 6376104027) (lf 990900781685899334) (lf 6376104027) (lf 6376104027)) (node (lf 16712114361) (lf 8707854079378573721626) (lf 16712114361) (lf 16712114361))) (node (node (lf 35736342749209) (lf 1008922877850550356) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114341567) (lf 9150593972437638709312) (lf 17114341567) (lf 17114341567)) (node (lf 70925010329633) (lf 6936669400828223897608) (lf 70925010329633) (lf 70925010329633)) (node (lf 140204578824415) (lf 13153992772) (lf 140204578824415) (lf 140204578824415)))))))
set_option maxRecDepth 524288 in
private def p34724 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49560bf818b1ef9494e0e691e29e7f1e74403488d804e223215cc2b906813a1e026802f01050e161808403070939f673e818502f606247434e97857a434a73ece970316060c73e4e979d2e05fc79f52518b1e15642f3524f8f662a52926c72f0d3e1984373524b8c0a16a2924c3010709491e15e86a104ed4916352873aa3db18442c291eca437067c90d52438d4209e2920c5050e7548fe30691eca47b0974878493392661c6a91dc033032a48e60768106a43b0af4350921ca46f05ec74252358a5e11ca919c02b0c6e21628eed1f111f101b60f191dc80d701b4000806aa463102c403522f90e62284109490f9282243a916c45b0d46132a915c6a50d461cea914c01904e9489e15e91eea3cf1fec8f3519d8b0a4672912c6190b89228e46688a2a4471a7c34e873aa4431054107521f8a5e172290ec27d0032031290dc13f046148661b7827ca42f0d64222521588aa00c4255846ea42724c484684eb211124c627084df212d240e4988902a423163c34f84caa41f068c2e0520d82460402905c59102e1482611e827ca37f185c8df5207900217b2902c7210e5e1fa2901c7fb0dc548063a987e8a3ff116c39d48c79292231a8fec363088947ee2fb85a8a3f300648ef51f7802205ca8fac59102e9232649688c890ef233443b48a1925a22828f9c6a1053609e28f8c949122947be35086e2a3db149c2e051eb8d4209f401084caa3d31a8426551e78c2617b28f2c5850ff6183c2f651e381da1faa8f0c04d019a02fa8efc6a104f9477607691db8b2205ba8ecc4d50192069c05351d7804e02628eac7750ee217c28e9c4bb096e47463ba87710bcd473e31b902ea39b0cc439b865e911b025c436886f128e2524446886702ae001c03451cb81a2472615980c0a38f14943bf8576a38b009c03451c382020f2c0824893925a224a459c8b3038d47062a185e6a37f1fec2f651bd806202223e2c7c50fa21cea8ddc13f237314ac08051b7827e14ac0768037020146d62188441068146ce1828303004546c61828303235f00dc01151ad857a0302454c921115146ae47f89190a0212bc2d3517f805645fa8d4c4d70159460e01b84cd2305440e2699102a34f074c0eb83409257248449545ef89a202b22f5c5ef098217aa8a0c771080a4502403c771100d469601884ab08e1468e1b4826aa3431e1c3b4880f0da21fc243cc879128e21927d0ce9103023e828cfc32b064e07d28cec6110b8923d647a84b4a337237447c51998056465e04c8501232b21dc46688fea3270ffc2234869927221a2468c8d106153d6e0c38f5a86e70be40a88372a3230be41b9518f86560c9c0f5518d919e255e4ac89568f071dbc1b48782a317160c0e28156a31308842255187a2fa02628c2c87b11bb252446e51838a4611b28c0d0dd10d945fe04b846322fb21dc46688e2a2f723a449c887ca2f3246c4a388f6a2ef018409748d791ae23644aa517582860212457c941115d22f64ac88bca2e7092c33051718be218828b7c1110a0614f28a4d149061545b63b78782a2d70524042513d8ede44f28b4c5430bd1459e0a48232a2cb146c39d5163827e03fa888c76f06d244f2204c4090dc122ce19191111131217642e88b286170bdc18551618ee21e4c401515f929e240a8add15b0259450e3b99142927f250449f515d8eb61f928adc85b12854566456893ca2af102c0f541f18a4e041a0f6c1ed066e07c28aac20d22a721bc8a8c9491139453e42e88d6a27f44fc09748879282221a8a6c76f0eaa450c1948782a2971dbc3ac835f0f0545268a2812a9263253c442486190c224c438d51479216220a8a2c8ad1109450e312866091a32344456c94f115945063cf8806a1d30d1c17b825b21d20c3245ac861116a0c8a873c12b0646439c441513f910e2504469513d8ea61e0a89dc733068144e63c9873aa26f1244631488982420d0242dc85b111144d618087710f3e1cea18ac2ff062944ce0a18088a2630fbc3c5837185f20dc2485c959121544be3c98804a25b186c09f912b834608da3f5c58b02dd1f9e3f5871f0fcd44a63ad87e90e5e1902324c75d0fd1190e3b9824f0c5a197a227c6430e421922225c44f064e112a893c327066a09a2892c52f0b81448e0e8912181da05ba88fc035014d44763b0863ea2370d9c1355119833e445e01980a6887f10fc2178340a22b150c24348df9272237a889c4d5006606b405350d1806a4342888c9411171122622b8488925f00d426880a8914f24bc453426d8496198a133c267065209b2887c2530c4a197a878c49b21e1443615486e0a217114431b802908c9216604c887110b2237c232510990e6441e4968916a20b093c12686e0a2071a6c26551018d2a132a87fc2910d7d43f609d80fea1f7163439d50f986f2073c0b650f7853e02d287ac591099543ce12282648133023c04c50f1808201a205ac091016943be15380c0a1db14ec38d890d21d7253c49948e5928e2392874c3231156439e4ac88b4a1cb011c05a50e390da43864a38878a1bf04e41a050dd928e223286dc88f129221ea492c92712494366281853aa1af1dcc1258340a1ab10143cf8384a1a713ec06250d189a211ba867c7710db643361298664a197199c33d8ba0a193092c32f50c78496120c33050c581420a6a861c05b091943061a2838908392b1e1a2834f158d) (ReplayFast.packedGroup 6 0x4cc626986bb24af1f643e3920124ae1cea997c1cd25454cb69969254a6574cac04b532da4b6475a8ddc03723754cae438886900cd4ca60e280b2a64f135c01680d3264b0a44054532386d20992990c02f22d54b8e01892e2a63f4304041531d8f9a1cea98dc4d326331f4c35d531780620524971531590f621bc04d531381ae0a5c49753118f4a1aea987c86d01394c36428884f0f26202a985c0c1042a0312984c4050f3e202a935c4e724d54c1e312865ea60b12dc26186be94c3099c5305303817e01541a053018a5611ca97fc6950d7d4aae27792aaa5fb18c435f52fb84ba1284034927f08c54be60a48082a5ef03940ad5259a4b2025a294c51d0a521cea97ac58102b5437e2bf85a6828f051c86f52f390ee025a978c8e511b54bbe01884a700a64b8c237846d010e18ec864855109154bb62009248a5d7133c974c0310a564b0a973c8e725cb21bc04b52e3894e014c04252e18ff6179a96fc7a107094b7608b811b00454b6e87080b2a5b3224c43f80b2a5af186c2e252d5866a0992969c87b11ba4732968c0d705124b2c00980a4a59f005c04252cd81a64462965c28924b943d627b90f4a59349247af52c78a5611b2962c7610c814b0e255846ca583014c01152bf8a86121295ed27f08c94aee08092b98ec64ade1ae8314a56b052404552b381ae4ab2958d26501054abe14480a4a23f134488f52ad851224ba955c03b21ed4aa615486e2a54f110c06c8234a54b19e433d8068a547063489052a18dce17ac94fc64b0a6a120294ec2a701854a6e2c08158a533157c11b495f88860bc2461c8c312bd4a5e01b8472a52b14340805293896616a2948c18d22d14a3e0098276926f164449b528d8ff6213209cc13921814a2e191895ca4df1d9418a526b8ca211f2929c42d24d549360138096a46b133401b9234a46703649375227807602ca90fc28323ad04f615980c2826704cc09e8340a40f13cc24351e581a20acc27d80c2a37f00ec05a518b898609da8bfc4cd243d45be27a8059018945a60768100a2a30a7c8725115838a24c486cc0070165430612f82610681256627a8059017d253e01d886d21c202d24a4c4f11291253627d921c929316148b449478e4e49324a0c08f22fd2166015885892731144919493789ee46fa49ac4f7240d24ce3b6916e9263024c8c547f389e24452231c45108c5119e228846688c31144230446588a211921bac2f906e914ee3b6853a8ef31db486c47678ece1de229ec76d0a791da63b487f28fe31da43f8448188a612020aec09302b90556049815482b7024c0ad41598126056223cc45308f111fe229847e88fb114c23e41578126055a05bc091016d0c2617b8308861b0bdc18640b1812202c205cc091017102ce04880b288f7114c23d492787ce430204bc08f012d026e047809a813b023c04e4921831a494a482c90522a1246e27d9226920b137449848d989ee4792461c8d91185222e46c888a86472504191485592822152466c9411209225646688949103233444048639292218a006c9490019241e493890691e7253c49948f1929e253245fc94f117d012e4ac804a914b2564452489792b2225a465c9211195215e49c885691d324e4474485f928e217a429c94710a523be4a3891a8e3724dc38d48ed926a1c6a25ac8f3096922e647884b490c723bc25a485f91da12d2191c8b90645012e42f804a90ab218c025400d90aa003242bc8570019214e429800ca1cb13a404890e4a51300c423751a588aa46928d0c3f7234145ce3b99172a25f1dc4897510f8ee6443a136c77304d94736250910a891b115c246448588ae1212861c4572185200e3b88802958f0d44563480b8ee2202a402c7711009142e22c850a88db115423648098ee22022330c7730cc143363b990cc8ccb1dcc332465d8ee61972864c7732191197e3b9865e8cc71dcc331448b88ae122a243c457090d18be22d862e88d71154235447388aa11ca238c45508e111be22a846ea18f1dd486345498eea152215fc4fb057d1cb639691cca1a3115486852878a1a1702942c0d1125b016427a90ee923f24b448f4271803a09c40b9528381b24a06029813b005e12a4042527f91ba219a93ec61b224949ee27984caa4031624900518388ae12948c15125899a449293cc4f122d149de25b84c10b8149d61558340a46b115491a527389f649c615986e0a39313ec8e4526f829208da936c031099a115429184ab08d949ae21e9264a4d31e6413d52678122219c43d80670166048c0da8230a4cb013c932526181a64982932c0510681498e27b85850c2217a2930c4d5034e00b4053486b919a21aa92fc455230502360c987ea8117022c007808ca4bb1a841548276a46f1ecc2d450eb8082471245bc3230e3643ac45b42bf80ae0afc060521386b20d8c07f520986b603fa0eec1dd068148062c3873aa2a3484c27284e721553cf679e8185246d3cf674a817f1e7922ee19188d911753e964269201109d223e4a4888e9ebf1a8c9044f3b8682015c15a80c4922b454448a4ebb8e0a1c1c8474e938e0242ba740cf3b1d263a040be8eba9e773cec0bc81871ebd3cee7d281811e75496e433886f929221ba92cc86f1292219c92a525788b2132a92ac0272479435618090d4902f27744f3881713c5245e48b892d11c13b6600b80be9d13495476c81831d11)) (q (ReplayFast.packedGroup 6 0x1af635e84bd0d89221612382648e27222c494453b821e0d240958883110a242c456853b0e260c2aa59c023236609341a054b1821a080409747958f2a1e5c26552c7806e129496354af87ee1fc2a56c2c103ae030aa55c4910a0152a63c79190a94f0fe492454a5844a0f2c22454a380b213d406047878f0e1fc2a50c749069e0e7c185549f8ebe1e6492483270629107e1f5841ea93b057c1c2549b8d2a1b02a4cc793100d47ee2bf91faa92f161427b84ca9a13342471154958002025a684cd091fdd506600e8013020134266848fda9ff3114ca0c4d099fe212b468491b7091e0a2449780d70196010426e86f31ff24b2c15486a1047608f43308f8d1df23fcca2d86e111ee13dc870939b1fe946de1448035035a17ba684cd09004e3a82684c4ad091e3fc468491b6a9270a9c35084fb239647942658019039a524a8dbc4dd1fe63a84a4a9477030205dc7c691b71e8d3426256848f1fe21bfca4b84551fee341c684828b0d361bcc7fc82a925fe497413c86c108d208ec3e984f72286450436f54979fe205dca4ad44b1d41524e96f91dea89f061ca27945aa923102c40554538c32514aa47c0470165523634587a50d81522e285935ca82b21a4a0a5403a8064482092c0410052114443388e711f2019c23d8501024a17f41028097128221c49d888df0e9a1192a44c0d103b208d2a43c5852899521626486bea907015421f54818c1e4b82a3fc033035a02b2a3ec51b0a4a4d72a3dc59128f306548905477a8ea4654a2d5475804e51ce0c38096a8b3516428052e189ee4b82a38d2db10c951be2c085a6a2470634891546d90ae21c2a35c4f903b202faa34c1b511b1519e96d88f6a8cb180c0db84e328be1402a31c88111fd518606b9118a8bf23dc8709226a8bb06dc059545b8c061402a0cd26b0d1a5062a2cc86b11fd515e3fd85eaa887510c23e544b89ba512aa2acf611e1e01b482e54538fa616faa24c66708f94d7e26e802726be5122a28c8e911f5513e8ca8096a893010443388e72891513627c85e8a897010404b886d10e22394434944988fa19cc87554478b02218aa22c1d923c9510e33690f0a8831d9439d543f89da070405b543da1c2506aa1dc017011150e62c881f2a86f1344974543591ba118aa19c6950dc5461601484e9092a489c8c28464a57700d495d54318ec60c52a17c50d285b0514080542b82460412a14c52b02094c9626b9324a843032ca10542784b20bb2a10c289284150964358068a847005c0825421854e02a406084bd003209daa0fc6250e754fc62c793f0a83b163c2c693f8a837011c27480b2a83323a445c54178a8e121aa0ac02908c6019ca09c50d241945960f9832b02264d6a298c53122c950468a58576a47f16140d6923ea57703b495d923aa7cb14ac9f2540f8bae14d4243540d853e02daa05c05308ae12a43f953df805a4f7a87bc4ef21ed502614f90e510fa23a493554078a86197c24654058f3e10144025403880605ca9f6d3ed0159500606a93ff852e02a29d3c1c10bf24e9a9fec5950b264fe29fdc69d0a514fe631d863d0e7504f6065813ca7ef2194472926aa7eb437c9cd93f3910224629f8c6a509954fbe0da80b6a7db0a2407053eb89d24fa60db9226a7cf148c9f2c4a508d94f8e14480aca7c300d426893df81aa0a2405453dd91d222429edc4a724bd4a5694a8940a7b318342df53cb89a61afa9cfc04d279505360a6939ea7af16148815275817e49d406053d5a6c602729e9c58527a318342e042b9856a0ae29e7c1e703d20d0293ac40724e94f3628690df8bf2437a9e5c0cf21dd4f260cc93c781da05ca9e2c867278721bc92653bd8bf215fc9de53c191be47329dfc15f02014ef627585d6a77703940ab53b98372160c0ab53b78c3216fa9dac05500ae0d020eec1e103b923b648388eca7674d7426553b18a0614ec28a915f12194ebe01b92c7899e4b1a9d6c581036e4b640ab53aba44643d29d4c145026e0d02093c127117624428bdc45722f54e9e9cd93a5841a4e8e450887ea2d3050c8b45133805e44ca9d0c19922d14e7e09a8340a73b01741a0539b89da0704059539981da4e5e01793938a4e4e4a9cac02f2727050c08053918a7e142a9c7c04709d206dc0bc938d8166438c04b538b89a61f6429885c6a7131a5487a533fa67e1cea9c3c03b00cd4e16015863727074d8c04b53818d4243d29bdc4d726f503260649118a6ff00cc056537d84ee004c056537b852202b29bcc4d701ae0a5c0555377847a18ba9bad36121c94dce1518276a6e313b40e280b68ecb03fc3b28100a6df1e641c2536d83b213e48f0536b819a01348d6c4fb23594da62938102a39713ec8e5536789ce194423c536581324d8e8be8464a6c321ec9afc86f01314d7634c86970e754d6e07f926f02014d66360875b24ba4d5e11e8644a6ab1f4c360535388fa0a7432586e0a6a321dc47a534f8d321a5c294534da4021cec34c84caa69719f457d534990c624729a3c455099e132a9a2c5410a154d0e2ca838302e546e601b91b8a6830a2c35f532989da4ca299fc0ef0a154cf606e826714c945ee34a927a821311f48bd90e4820704240088102a67716242c59248a673475c92d91c4a66f1a6c14582768297052c11b533584fe026235ac1cd018911a6267863b0c7a11a490085c70d6a132a999c5930e75) (q (ReplayFast.packedGroup 6 0x2f8c22f92df22822fc45b78c030ab6554c5fc4bafaa82529c5d74bab97c20e741d28bff2a822eea5b8c75f0ea61c7c4158b71175620c45ed4babaa82529c5d5839717ad2dc61ce8393074a2dc4aa094a717612dc65f292df22822dc460381fd0ba23f3a599c75f0ea62c64599882b16392cce41887530e3e20ac5999541294e2c2c1c88b26a4731064aa54b458a06145258cc75f0eba1d6c3a9873d16ae2d545a28b190696117c59c855b169e140c484c515121221741864fb9a0aa3ec483e8f652aae10642ff81b9165e2b741fe954c965b1f6426690050fba1f3c3ad875d0fb21d7ca9a85b50ea6040c26a84bd097612dc091873d0b32050c06d9239266a3ee4596889d113e21bc43489291bc23b4c303849f16aa553c0354b2d8832048c109820b0bfe181c0da90a9290e44842f6855b165a0ffcaa64fb988a2386c7e08e9b093e24a48ec894110e221a4035952b007a01047dc954f0bf63f3c9d885430cfe2d42aa7c67f16ad4cd606d954f1c363f0474d8029093e05fc7a0912101da01b405d81071f9e004c26f85fb2669553e20c817b030a37847698e8b0c0e127c890806d036a3b7410884df28ab228447e8500a473036c0578fa71c763fc475e80290c0e127caa7817924723d84a2a80132242137c05d93358a0223e413b886f2669553e303892916ae21cc450882d04252cb620c8b2d02f6061474545b58ebe1d742db85b50205552e20b8fa2a06b3e9c20d9034aa93137c280527b88ae49ea598c41b03f640d40658f0f165700ec271922710f254aa2dac5b50b6e54d43af87d90eba1d6c3e787dd0ea608a40a195492a962cc482a8e45083215b4838954f2aae128c5955557830a05ec761923b1ec92cc62b68b30a0af05e44944b318fba1f643af95350eba050caa585f30c1a155c59881230e12415c72d90a90052555caac889b113e4384434939b00ce3c8c24a908b2aab0164aaa55598422084c0dc81851eee48ec7695557807200ec0208f232116555627a8486aaa7174caa8c1112761553e22582e729e92cc620c8ff6965b2cac596845f166155361b18448aa9708a43848fc0aa9315b4235523982f248e47b055479486290433f8a36aa8b12942355543893e1402aa0c2e5089554fe2578156aa7b0e2c541553b89d25352a9cc4e30a0154de0e29226aa6b1f643e79030aa6728ec51e845f1481542e54c8aa308be2ab25e9c1af02052ed63a18766974f102c4044b059df618dc7824b0389aa06c405643a187420e941cb8bd296032c0c1c68b0107122c121c6cb03071a0e4c5d34b8faa162e3c3378b8c975b00eca388068974b2ecc33b8bb483e30bfc18281f096072c0c5d2839d175954c62e793b091ab052406e48a7914e2352a97c029257a54aaa96d0d50dcd54ae24f802900cd54a60158098aa4f138c05a5525893a128c62f409f827e027a15bc2b705760d02a91c1a92a431f5c2e15115a1ba43842769114aa3b18dca8ac49d08c9027e0d1809ea70712748ec527f8eea1dbc2bb521da4fe43c28ecc02b2705046608c80228b630c0c11e9200813f16242c584c1013e0af4a8e952123b248743e9951125be54542d855218fae53eaa8fc6570919547626484c12a371dcc3b886e6aa330a147ed5517a4021f3c29285c2aa2b1f3c3b085c2816300ec05851f3880e100c8ef44838a4a480204fc5850b16120c26484c50a4e170c3e987d70f9e4b7c8f9951503ea0ccc19f811b022e48042d8823d0552008c13d85771082027c11b55158672101c2d8551389c602daa7cc04709d202e2861c657218538fe71f94f91c82124c72554f98942126c8304e3f893a125c2518e3ea9eb53e4a7a5511899212ec35d550f8e960ea418587bf10ba2552a86c8bd1295542e342867318412e8633886830d0e2e828c3c02b230e118aa84c4c90982541e3b987710db9541601d8068aa07132425d80ad2a03004c13d54ff82fe026aa7ec05b09114bee01492fa90b3114442c4483890653ee29385c2a1b743848724931a1b624c22d8d1df1ebe0c0c90044838466162c2c4843b294e110c11884c909821f4c2d887cf108220dc36e84830aed53e634186870cf22e7aa7bd265011153d6a7a867b0d0a306aa7acb8f0cee2e2aa49c011001e0482241c7730b0e161426484c509060ccc08f8119240208f413d8023013f027c14d44838a92120c2bd51f38eea162c2c2811d03ea4b7c19784071ebe48028ecc5890b1612ec26284c1057a524c90e92df23e6477c00991d8a43b08cca53921c8d531aa442f54f380764b6e96d886ca9e3123c3188470a9df0644a5d54ed836a17a2a75c0590fe553a686c8156a9cf06042c08156a9cb44242d354df8976184ca6f54e38afe137c43154e1a32a24a2a6fc54325c148ce2219232a9bb21c443788df11f2118c280850d0be6170a2e4c04708f9170e2e184bb0b9152f643790e1297a025aa6dc02b28e51b1601686c4a9b31fbc2ed54d786ce09a2a6ac04708f5534e2c881d10bd153460a3931ea99f0a44a66c69b04f5532e27d91e0922f245c2d554c98c3e10ec11b54c7827600bc2168437087a4d6c93280eb263d531626b9116a9871244a2d54c1828252fe18780fea63f036498f54bd800202caa5dc4bd09760dec0b994b9803a09eaa5bc3c3020552d6020847aa8030604494c02b012d22b6076888b86f605ca362c4d72801) (ReplayFast.packedGroup 6 0x569633d93c4ab0f137cac355a380764e6aad0c57f0b51567e430894b0f7147fe22c91feab3b0a0c49c559b89420974a1291cca56f1d7c95b559981964722acbc19500d9565602c8b86a84f0a74a135593804e495492d8bd4ab23114c2bf84e510bd563e2f088069ff3126c7fc5301806e4c02891c591224549f62c5819324f9563634d8276ab1713b45ed55898062129c23653e7899a4f9aa2fc4e328be516a96fc16b25bd561e2fe85009247070427685f90afe248aac2c5430ae9560e271945aab0313b40595425a84a238aabfc49724d555f624d926aaaf7013406791c8aaf3251c924557784325532372c3f30f1e0dc446187f08dbf1b9426186deaaeb03b40b655738a8a17a2ab8c80922820ffc1f1556f8f161ee2740c7470f161aac3db474f8e9e0c2a73ece7d1d0155b62e7831aaad7167c5a25569823a07d289fc10d069e44fc20f55678e960c2aab2c3592ac71d7c18a5561822607aa1a5c7450695557e0ea81db263d557627194f3a9e64932aadc9570fe146368c6841ea0bb160482e9181013555662e386310a1a119a3b4c78f0ed14f16013803b278a01a2aabc49b17b1554e31891d8aa9f19ec8ec554b87fa1122679c4e919e5552604e83b311932324439553f8faa1b02a9bc7df0d81464e1b2883b232545d60179174aa6b1d543c149239246175aa76c3b921a953ae0c3809aa9cb2334460488b8b16222aa6ac7dd0e75521e1bd816c915b065c45654858a8e196c1a05471832a445aa2cc4ed2a6d4bde1b792f6a47f135491f46e78d421b9a95fc4f1257d514e2a188b2a56b036495a54438a6a1232a10c04724d5503e15980cb294547768ee85a88b6b46fc120803b0166009c033810d07ea16d29fbc4c700454ec60a18e86a73b0acca514bfd85122ff29a9c45729d5010e02181bb01654cd6a388066a5e700643218488a45b1974331872f1ebe48b419a859124914b0e0298488a51f189432e492392462204059528784ea00740b952598b0206dc0ac52398082126c9fb90f0a4530134130825f234e02f28f3c1cf045d462614681a50149431e27b91e6a0bf065c036505d8302055a82ad1090135049626e8124a06b12eca424fb9806211c245dc2f907e222ea787c1bf244d3af627d80590cae122271dc02911f223dc47d88dd11ca21a4a21846499ef0dec13c4bd989d22f62679c04721c223949a980b497fb032c1538bfd0152003c009918b01812ff615384b7097a4a3ca104bfb89ae0a640554bf98b0205f40ab4bf7805a13449614bf1831217e42bf923697cb061404e4be38052127c2314be18056118a5edc57f11de43842fc939b038200e4a074bd991ca438402394d5016614d4a764bd7808211f25eac28301312eee0bb92869763009c0c39258975f061c5d5c5a925e624625d4c0f30a152e1e22b84a50fe52dc68c0809696df1f5435e4b33a9ca026a598c5850a33134ca29412b869204aa18dc1110ef104c62ce87490a3104a6098831b02510d2e1a58766965b009c2074b1980b64e72569c75906be0c52567c4d108d92b1688a886c9167161427885e6913f127c01d84e310da21c48708869016a02cc034952b021a0fd412085b586a6439a2d9c17f2229104e01a8472807b00f40d1875f0eba04fc081440f8076138c1cbd45900cd0e4e0a1857a8423010424a8066807b00f4a9a87d91f32181c80d403f89ce11ea01ec7d90fba3fdc3a987dd0f9e1d6c3ae87d90ebe54d42da8211007a1cf42cc803f07260e5c2258bd917fe2fdc5fd8349061a1c8439e88b1120e14645a2845f17f219fc3348bf1170e431c5fe43978ea61f743ad87d92a6a16d43e78393072e55041718bff17f619fc5c343978fba1d6c3ec95350b6a08442d983931f3205dc91a81ad03320e5a1d2c01d002604121cbcead1ea6401449488731142083c0da81b9036e40a478284f9054e17b406290d524510e4e20c8f98807f2b3c569803f105a2b2201fd18905ce19fc562403d833206b401f803d02460e4c0bb83a5072e10647e78f411d3624a4436886f222a23e4207439782ee0e5c494886d10e621bc45088f904263f3c7a09115081f3bc40678fc11c36137caa1439782ee3a6c76e8e8b0426227444d889f111e445443493b91cf6001c06783972a5637821d2c44b24722fdc5fd845f17e201f4071403fa46a401201ec123072605dc01e803f0426227443789290e120e5e0d68ed2807f048c0bb8f41035a3a6c494886d10e221bc86e886911f23f0401f8397019e386ca95849f0072001c28084af09c2055c7ea81b50566434a1cbc70f1f4500f62e581770826106420b840f1e823e8c0d68e9b125221bc47c887110d221b486e81231f8200fc067803d1c3654ac24f80072a7e140201fc0db00f601f4a7a403d99e633dc05780cf1c3654ac01e803f11650e4e0bb8fa7246a06b40cc90551d7a3d84494887110e621a44508213041a40d40da81b9036e417478784f9019e38ec7f8952b00721bdc06282b320bd08462da95350ebe1f643ae875b0f9e1f742cc810302462cb42e085850b1648d47dc83931f4e41747b085ff03722c640bc8ebd006602b4aa0839704222fdc5fd88a108be23f4aa48ff0872f3e9c81a80d51c762cc47f843938ebe1d743ad87530e3e2ccc5b88bab072620b45ec9541294e2ea41cb8bd487271c7c39e839d07260e945d78bf717f6)))) (q (q (ReplayFast.packedGroup 6 0x52a46538cbb298652b422e957b273e12fc26184f50d7e1b04318875b1aaa2244026802f01da4d5c0114d559b4a35546c584911b73062c8ec4ca7801a329cabd8db90de63652a61c00d1942346c65d939f09860a9c67b8caca33711948cd95a6a9831a6c15386c104f20ef417754ad896e4e7ca54c00d194152963d286bca93f033c060413981b204e2914c0cd24514eb60be93aca8ff4584ab8513f8ea255aa82ec1ff227d0e860c0905c871b0e841c6544b89ba530aa03c49f2a5d4f96013944aa5774aec209539989e2501a92cc17d24b12f960138be4a7270a14a7f4ba1850654625c7cba1171d4e4601794c0813f187404f535f89364d7a9bbc35929494dc614795b2a4d70ff4abb45c989d217223b4c3f30ed147b6279951ea18713cc86151e38c3a548a8c0c3c3293d37261f994a89b6313eca564d838b1a4e4209ec4fb027935f601b93e4926f074449b4d5189aa51fa6a4c3cd2ac92b3e01a8ace882713442094cf18d464dda17ac4c30d81003617a800d19c70a3caea4c6b89261192630c4d32a6d184606c843705e5003630882f5001a318463546118c220bd2635cd2f0de6344a630c4d30d2a32b46868c5b8b1649ea449c49324d522463798cbe90af466c2324611801a00ac228809105fa0bec02384e910ae51b443e8177016606d48f18cac85eb0bd468d44b583324e62006c2f50056114404882fd05f20bec308817702fe35340068d5109da07142c1815d1122224c42b887310fe12d401d868b18b600bc04c937104fe0a7413b801d2725003617a861102fe3534269817723da0032308c00d05ea114404882fd05f251b4494803b10da437488a815b0afa18446308db109a6366c8bd8d2f19c631ac30e86f71b91338e17a85271b6131ae494886d222a0bd46d882fd05f243740ad857d241d318617a95db281631aa308c2fd05f224a443690dd02b615f40aa81b5222a21d4465809108a251b401d8047001a0bd417b8d491afa31846c184d30c2204ec0d182330b8a10343d283ae9303184417c93d70bda43540d18980801b0bf417c8ce3001a06dc494918102a900360068ce699c705e40bf8cde801b003417a82fd05f224a443690dd222a05540db8ced19e2338caedc4f108ae4f5aa47c69b0fbe1b0a006c2fb0056024422882fd008e0034473885710fa214c47b88db09d20bd419087150922523c23195392a6211eaaeac4d30fbe572634d86c0ab7315fc2eb46d58daa176aadac37b297205b2a5fc86d11de176a8bcd1790bb50bd668982f50de634baa43c053095244cc22b802f01da008c12295b4a5eb03b40a38437031a22b41bd8287099255d413d83dd04f2072c00c8013061e52ca6bac5f729b131be0c092f498cb0514a5f4c51850256e20e7c18d039e55d41fc823297cf09fc92e42f5997632b46898d7518a231940488c6f290e127417a892910de23e4ac195a719c633c43f9c4570fe50bd6076802f05ea0be40bb818b030e337c67194c1028644cc22b84f3090e1fcc08084890a8e33c42a590d70bea0de45f3548788a200e4029946d030e338a6bac4e30056114404882fd05f6011c248885328da236c47b84630b3e1402637cc511a26319401595d72246143463780392642036424e846311be23ecad3870d1a8531be015845101220bf417d885311b612742314c519a2631bc65d8c511aea3132637c4e30056114404882fd05f600ec429946d11b623dca434c519a26138c015845101220bf417d8c6f10a651b446d88f7030e3144a43cbe30b3e550a637cd1309c6319401c804700763184628845709e6536c3f9886d17b631ba6bacd1308a202448918d75031651b4494803b10de31bc47c95c89aeb344c0158d752246114404882fd05f6214ca4388f718b6354424f95a6a90f063407684e308a2024417e82fb10ae21f405981b5290d56d601780ed264204ec0c680d9011203fc8f3c35b04c932ee0c0940123024bd209cc02f264204ec0c6813924a6479a632cc652baa061c0c5818102ee123c015845101220bf417d8d132b6a2f84286859f2a7223e40068047197645a60179168ab6b123c04882fd05f6236c46f885311f6011cad38cbb01da12a46a48ce32b6a360aaecc2a919ed5756247802b08a2024417e82fb1aea214c46d88f717c2167ca9c8d129aeb00ec62a4c65891e11440488d7528da24a401d886d10de319486e88f909c6569ca2d92f518de31448918c4c9aeb575424795d929b621bc47c9583095235d2aecc48f08a22504494850d10da437497a8cbb2bae12a467155d7805e04ec9484cbb895232ea97ac2fd05f24bd2aeac4510122011ca36c2fd05f600aca3689288813102436e55d388ae03b49798022aba3189486455cf8c221702ae6c4a92265572e1e18ad2ab931274ad355c783420f925ddcbe1177624a2ae2c4511281570e30185a68bdf00d42f755c18332478aadfc4a7251156f643a91d6ab730be417b81852b7156ee2c493f8ab7310541d5552b808254aa9ecc4dd09322f5a87cc58527b1051e0c890f88273051c0428139010d051e028804f028e430404555b583a256d2adbc28706ee0a9413a55b58b2206440b755b38d360ddc13c5409808e5022ad8c14d011145ae02680cd22d556be27884caab5b00b414480d5014956ae14e91bea4cf00ec93355a981ea008aad3c4df0bea14029e5c69b2795) (ReplayFast.packedGroup 6 0x30425f84c309f2008c13e80bd022f045c0b3434b837251b2184c30922b20d2a425c5e5109551b60bd9220a79707a49e4c2c122dd33fe27a8cfea70712742498d7a9db313e40f18ed902e94df619d8264a16f127485b534d8b024d326bbc4931aed06c626a81b1051a4df29a6c17d0b4d4d0620d85ff041d4c0e017814301da065c08045d78372160c2eb51f7851a0dec0cd94bb2a0647dc05652ed81da065408052758c32120a38cc0930e3147862c89302a33b0dec1f1517d836a45ba0b3c40302ce07ba884c4930942392a85bc4931d8d316e26a8c5a9f97120c2e087dd2401120e2e284830b853a1e0c2820e9c77162c9e44db98c0a366e20c820e9b2b0134a4f4d43830a062c7de4d41a60606ca69ed109013934e62c081810b51348622b84ad12cd346e25d84c90d81341602b927499ff1dcc3ba8059091933ee7d4818b1f95337e04e917d08c5335606882af03ae02f2666c5810afe381a65dc13b1d0d046e06882b3298636c434a84fb0dc6046c17787330886201a18fc295063d32ce34d9340995b17842f2857680ab01540f3854501d604dc0904ca18bea18047e94c558ee61232628c29518c13136269934c9243061c86f48c989a61aec26485be85eb12dc17a4897808238ea42bc4f905661a54901485590ae561a3dac4df0e33160c42f47158b0606e40ac43ad8d360a9c13c43218b5216b4257845f0a010c7634d82a719ed0726182830102e5071e7ca815b83023ce2025c5fd0c0e42da006c00d009632820aac6312661012e66a8cdf1a26012c13f802b013221d4465885502aa34143e987a505f20bdc6288cb3075a105c4908cfa82ab012c13f802b01320bf443690dd10ea232c42a84d30b3200341908719063a1c5417c82f70d4e07240fb8c4d1a0a0ecc1d584170f6a252c44b88c9195a056c0aa8583038d23260c988c8989b07240158451011e0bec17e804b04fe02644368853007221542698177233a34140bf88c9199a137ca6e848f1a7a127c626485599be012c13f82f905ee00ac04c8875119633fc66a8c551b2a3fc465d8855031632fc3d683ab027e07340c68da9081a32d630f823298ab32d40258d1b04fe00ac04c886f11f234e462a849f2b4e448c6904d39839a4784260932e99ff337c66a81c9809609fc015809910ea232c0e44cdf99fe0a2c0254cd7836a1fb42ed4cd5851e012a464c58b25ad012e006804b194122662c588ac86cf027446483aa839334146288cd68097344c66a81c9009618c41b38d430c6234e444c8d41093a36e266accd51a2533762ca933299ab072402586310056337426987df0352467466f8cd49a9b013469ec0cd2641337e26f8d2099bb072466f8cb499ab12743ef84d308ca237c47d8d3d0a0107260258367005633540e4863106ce33746a1c49d00561194471887701320a046824cdd8c6234e466e818527053356aea8cd49a7b17cc2e284c918c133560258d130c6200ac66a887111be545266acd1b29b6335a659c28105f20bdc3d287d307660eb40bf841719a9260613d92ed04ed226617e82f9005634e444c8cb302fe025c43690dd02aa056c0da857d0b06350c27c89809133053c2c58898839334f47f881c919cd33b60f195c099bf06440e68cc78d3656d265acd1b197632b218fc4d3291d0c5e25d84c90d8501b624787f280970d9c00690350d7a1e9403693cb063e0c5c0258d3d10aa3fc218fc31f1976226442a932f1969215617c82f70056215244cd32f1965012e17c82f700560c5c0258cdd19be2156140818b2a910c7e17c82f7005635346a08281013221d446583b302fe4cbc6634317805635346a08ced03930a0462888c9013101b635e806d206a072465d932f19590726a5486bc80db1f543ef87a5039236a46ca8ce71976536c0c38cbf10e6065c883806d23f6366a0e4c7a5001a52a466b804ba9b6061c301804b10e6127ca3b9107095e16a2025ccbb06420c5c18f831d08a2023ca6d81870c0621cc437946d1142441c47c85a9289615fc42a804b1132220c0e4812d041952a63ef8d1a86cf0d9ca5454ff8a821ceaa61c4f903b2030aa56c4f901894c0e0768174a34f12dc26186c29b971c7c3978644994f469c981411b856613ec34a927323921b8c17682ef0186046c205836121ad2c763ba811d06812c6e3ea949891230d64aa543678d360a9c13b823b11220d9c574c2ed05de0d84134436781a2335c653869b054e09dc11e801904f20bdc22e836705d62c6c322871f0eb61d543b186c1096e134c06294c3293a2c743428ae896370bdc35f86bd096e134c3cc8d49018a530ca4e8b1b0cf62ba21b3cca70d360a9c13b823b047a004c00c801d04f2224422e826906b60d9c1b48dcb0c8a1d840824dcb85ee1afc35e84b709a61e6406294c3293a53fa653c69b054e09dc00c8dcb194e03026e5c0d119ae0344153869b19ee09dc11d823d04f20bdc22e94ad05d60ef41dd83b70d7a1b04318864509a61d546e58ae9163a1a248ec54ad912209a41ad83692a3218c4a56551985ee1afc35e84d3078e372ca7fcb1b0cee2c72a61c185030e3532a60c49f28ed52b66898c5519ae32b424f817923b1372e0c38179198d369621f82ea9b171a6c9ab827a9aab1d6c3224ca7896e5302448c00d194255ec44884d3273e130c36087d3194e1bcc3788da8994f36943848dca9123)) (q (ReplayFast.packedGroup 6 0x2504436850d21ba4eec0805687854a4dc2b42c59111595a0e43d90e111ba23dc231859f2a715296a528320ad03138c01586eb2a8659fe0fe820525e959f63e0873aa84f236c47190e110d6509ab3dc03b2cf34e1c27195390166048c2f99636a84f5414a1391beacef00eca8284e3284e02d2b3ad5a71e0559ce12c82eaace3244439d54198d36040c8c0941904f559be0da943ca9b313bc2c181c529b159b69a1880719a559ae0e0941aabcb192caf256699ee62fc47ba5667880607cab32cad30209597e156965ea2a7065c8904939a2a624e2b31c0cf2761598627c81e3017d4436350910ca2a759849c28179005618dc23288e310ee536c37f9152acc30a8437f8f92acbf0ac41a0565dab06596e8ca94da911706744455659a1ca1b3c2e45655830a061c71c561d850e2f1ab04c2ff2c1147be15491dea2a70a147f8901711323d32884c61325c136563fd8cd29aef026443788f910da43842719649244e0804a9c4cd3855247ba5f9d25d0032434a01fc535007d2f760bc8f4c978f22b42648cf691a3454c04b4859854e45ba211c42324b91bae27188f911ee23ec43790e110d2493491381f9270d0a8642c82a1091e353442c80d10dd6528c15088a7893a4422452c49d1aed1d1625084931ca910f62508e5e8543216406882a1009a1bac05e81d31b2a130c66a957b298610f40688cba887b43043748d3288470acc8ef891b050e1e7c1c242a190b210f41508cd301a20acca51845d095a472c0078017057e47940fb82c50d4e00ac227863708ca2f1c4718877013a22941788bf304d20d6c1b483e906862f7460d84230e8a0e7446848a582ee5952150c45d10b2034437594a3095a1ba421e80af03ee0b14353844f0c6e40cc5e3844317e60fa44538b8b04da306412182a1114a233c2118421068a0d441c38bdd15a6306a453c3e904820d3415088a70845530e180830304f952260c5817f1ee551ae37486ff20391bae1538858887b1c0c42c843d2af61baa21ec703087a51ac42c82b301a2528cb0e546b8e061bae375901c887b1c0c1428ff1086e09fc42c80d1054e0bba0ecc0d129860abc30a81d92bea51ac02b84f90266329c21e9488acab10dc21e821926b5594e06882a72985334e13f91cb00324972668ccd119a60d0242cd6532cb20364b2a885909264a048055659acaa38a2678c65719e1595e143925cacab127442c565389422162b28c05309154cd60d194faa5eb00ec99a4859a5ea2162b1cc7710dbd4bd697a89388b4b15fc2d252f58dfe0a147f896390dfe18dc353845d089e25ac21b802b08ca238c43b8d1925ea3d34a00912d202d58e601586ff0c6e11944718877086e09fc06c8d191c524a547a69401202e186cb1c5295915a131497a48599dfe1a9c22e8b05252a21641428ef8ac9f0c3c1a052958d4e1174582885904fe1bcc783925d252a007400995f31e0159362f99538abd704fc0d185272bd653eab25c54503aa17aab24d1d724b64e1a9b2c63126c9591e3b78771109d59163798f06ac8707440c8837b241552162798851109a1e043fe8b19090e521424456398c6e00ac23288e310d6236c870803b00ce4e14034812302ee0964119963905d5590658c87f2ac7f18c4359563d99ba05d2895c13b225558ee7a6818127894a560d08ca51946114492e82a90d420074009823b04f257641bb8ee50266060494a54358a1a50d2b1cc1b5053a02c2b1bc1b504652eee43788dd177548c622b927b0dc6525c2c49230ac6b0514296857aac67061c925563182f206e49a0524b8f52492aa15d60f037250aab17c02b0b7e1714286817719bd58b667f8d80a48b09f47af9244ac5743544a655a18bf256828d1c247234558a60cc85c2ac4f06bc2e1562591323d4a8bec2bd22f9588e0bf81791f4d54860d7952098d700ac31b8c6aac4310ec0c88232916f0f9c45b55dd81d65772a7dc61b29f5587e09f861b0346170c1198d49020557ce09f85272be558768848938ac37139438c523984ba48e2b0cc1dd22dd2dc60bc8b712c1d585e31b849310b1585620d8212ac27124c80554578c26515ab08c58b02e9583e0bc93b8a9271514a4946a98d5216a2b06c75b0c8d582e0a185270af558261ac8340ac0f0c3c081560589d61c62b01c19f01fd580627c81d90189487601491cd04ba4872affc50d17c541463799050abfb14d40da95b8abf702fc00b80ff06b208baafcc6ff1fcd57de2708e6aaaf34354abc55f58eea1dc42f555f383460402af8c1cd011957be1f2826f07c157b63b78578abd7558c08155e7aa6e579c7f055e981d6008a20bc4171f89082e0dc817b0415579e380901aa1db144428790ec9223147c48855e5853a1b7aaf1c70d1c4157862a78846abbf196c24655dd81da07ba488c0ef1b0522ee45d891099af13ec15e891b19ae0312aeac2b904ed56d629a85d6a41b0654076920cab6714fc97055778bea3862ab8c0592ae123b628188ed168955c62a1848ca78f06549e3556b8dfe3ab2ab2c503116d50ae10680e52855552626488ac8dcf13ec3b88773057a1b9aa9bc6ff2a3154be0788022aa470c1417f8104aa3f00145fc55038ff6540aa8cc70d1fcd54560d580a4aa07184c4274135805e04d40758100a977013474b54a982820c3c5e9549f832e05caa47c7ed109145660898340824304d4075812082cf) (q (ReplayFast.packedGroup 6 0x3b41be949e8b5b06242d656d385b245baae9c4f5094a016401b95d2ada31f2c2df56cf8c56197ab66c7630e755b2e85385f921595b262508938833b0a9c143819cad8f150407956c58de6142c7c956c390ee026a5eec1af0b8d142e379850b17fa2f72b41c2a72c392f763798bdcace71e643f2566391323d225eecea72d862f741538287178e5a0cb394bdd9132598c013886d17ba025ab61cea72d863fc2b39c0272ce55b0e01381852ce759cc04b56c1899e11540d787df24be14bc91a84690982171ab12c23d2c495afe06596bd80660b52b5dc029092a026443781248a1701e471440f381e6142aa3ec1e30189119e2338870a89b16440f1944c919318643e984d3119251f435d56b98c622322b5bc5230c321f4c28c88c92b77161cadd56938fa61af2b39c86d2cc72394abec0412af9584e153828706f609d2af4c69b268d569627c93d6aaf743e46c187caaa2b0dbc0ba53ff89ae4ffaa6ac1e323c1530e0af81b2863b0a5418e52f181da527a945c58102fa492a7fcc04109ce3fe28f1c7ab23c54a1e020889325e247322d6c7b30b5906762c5819d250d1046208928aa6ab2ff476540cf832a447a03cc0cf009a4e7c9aa80792af6401a3dac455006246ca1d6c28b07591b262c181b902f2023c2758b71012e002c43688ef0f6a1b242ed5355809a033c9aa939f895645d29aac6f300f23ffa98fc4c3096e4d5203ccbfd00f10b56149951480f355ec03c8eaf00f23a9c37682d500f23ab2914c49d2c25469e8838bf0a3171274249908aa3030a9c99b4d5588b612e426386c11aaa1afa16ad39f08ba0134b31825f23020abc16a518188ba033cb3182610286130c017804d017a0a2c99b83ad003a08f4b1284032ce646048d342d5805e12fc8d9826105aa57a2233c8df08cd3a6630185f51d3133563848ee29977061cb4941d3830e071a03cc079009a033c65d802f03a6569449c939f054e12fc8d98d2d2451074ea6a80cf00f204ec01781d3052a0684b54855f020200748c541d380f205240268cd5019e0a9c34d828b266e02f4a6182790026074c0e692490e4e4c7a953c1490c3e4a9ab5ac1af272d33e667a8cf906815a5601588dd2d615a0e0bc81871ee54f4e26993d2abd312fc98282f50eb6191439486292bd20d02b40c6190fa62132b3dc11d0919596eb2d944aacf3149c28c567384f2057c67b935a80f34e7c26182a7009a033c05e84b729aa569449c845d2af6598c130825f00f202040b3801d047a5894b398cb30de640bab39c2a72986406c68c828b075a1b0c0ee840323031e648c056258c8a1d8c3b083a4a303460492483c701fd588e37995cd8e1240ca8c5d39f054e462aad2c48f29ab013406791748f971f2ca6a404b8c06012a850c605214154861438276a2771c9c89d4b3d967a19bc59f520f89a6483a940c87b10fa23744349059a54a11927d3c1a10fbe53ea693cfa72d2a349c49c9059127200ac04c887111be119443688e501b24a0480886670b913d8602995cc9e83588c7b081851e8151263798e6ea84f19ec57751e388320ec286cd43902e50f561ea8104a0b300ac80d8f99013221b4438886f11ca237c47c942708c93e9e49c8d271e0a00ac04c887110d2237c232867b2a0a38ba285c51b0a152fe60db90d917f134ae695818503163f22695cfa7030e4162693d6951a4e478c49c802b1f323fdc0c291d9012e21b443788e511f234ac717901b284f561c33385c92d2d34ae695901aa777149ca9051e392725a54693802b08a23e648f18097128221bc28688f920365974a9c90230be6181ca909030a3c724e46938f99030e05e4b1290229a575a04a134d27ad2a478c6958d2701b224e40158ff72036062c27191d9012e21b494088e52022011ca244d2b927234ac0d190229a57349c49c80d91a5a34a481194c72259349e49c8ff71c5e34ac69381f700564eec0c58097113e406a9ddc9391c5e4eeca13d5a523b14eee49c901b09c6408c7178ff704fe00ac9dd817f1ea65704a1381b508ca19ec5d653bb84fe24e40158e2f1fee408c80d817f09c63d4c37995c1205e06d410d82a92ce62eb28f1d695127211440d0843723c600bc06c813b045e06d4b3c967b2776250428695d71ea559ee01589392cf210dc06c81a1027608bc0da81812cf6368c94a8f76acf75a0ca0d9281202159e606c8437225a408a8f1c43703425a5449c802b23c6025c436887110de38bc870886911f259ec80d51e3a3c6060449c8d2d252a3d4a8f1c93920460684b4a89391c5e10dc49c901b005659e4231850d23c65ace3849030ad2b24e478254efa9de5a5435f56b188ca18c435e56af89ba52aab56d4b304a20d02ad5d0e12b55554e26986bd1a36554c2e2528786f64a1ab3cc03b11b6238c46f90e110d623ecb3c56958d365a529c5c181222949a69348980a1cf0d4c01d91bf01660904873533f89a64e2c2e387c7267d5aae14586c0ab9f16140d195ce9a7b00ac0c58d3d2d495aa60d08437046d5a9e30087ad06415a963d691faad47569c6fa55858c2a5612b50c29516dd5a7e26485c6ad3b138479950e7821a0fd4873569b847609f2b4cc7ad0b595a5e814940b2021554e0bb9552ad2b0dec36087db1b155a4e0bc8f7ead2303b4b47c18d01fd5a367e481811e815a2e11e811328815a260db8bf8a77716040c084512802) (ReplayFast.packedGroup 6 0x1cce65e91f51b090f7e27190e1016606d46578301060a05d425d93de83e331248708a4d05aa138c0f88c6d00760f7c91341f185aa292c5268733032a0b5452583310666313c0f88cb908aa00d48d98b1f00bd2ca62958ace963f13446be4733921e33246278733197207c624f81f08e67332466787330e4a0c0417f911f0bde0a4c17287e9196e1ecc0c48b29163e0e2459a4c49949a292c16a88f7189231d44878cc9189e128cac14c75832a1bfc6674c4991ee293452582d5189206544874c49805a4b046648cbd289650dc65c4a4dadc2292a16acc4905aa292e37f8c9685ab0cbc199814f03d61bfc0db8db505aa035463984a328c90b5601987330e4a0c0417f8a4d14960b546a987e9072a2972624d6e11891315e1448d509893325c6248c5386060c048f74c498dda32624a0c1251a01243e197833306020c140b694390391202e24793ae8e3350f443643dfa73606d409e41f18c0600a464f9583081e00cc47c812311ba57fca91413d86020c1466491f51b650496181830105165332067cd01019e04945fe8c7c824b01e4629813d19c2127c1818939024904f65fe807918a60bfc1828c7d004e04f4007803900b2339424c852b07be548a09ec455236104968c08cf4819f3404067813d024a1154181830503e201648d741f183e2128c38c41f183e21c664058c8483e307c422a8037236600e448783030a161c6464c490f806e0bfc18280270a5604141efc107024605dc99541f188aa00dc8d98039060232246c2802729aa32f40bc924d10e221a403381230a56548a092c13d019e340403c830107be38ec0928c5f1ace321c65c858502f24934436886f11ca23e40f88d5900b201b46b3858500b2175c181807918be0c0471d8cb902f2493443788f90a021384b778d6e8baf1cdc19885f30c0e35cc2a192e1273107c603c8c5f0a161374020849908f635bc28085350be6181c9708d72824b0c041ef8e3b00f207c40928c951892322428584dd19321bfc64b96f510ae23a464d88fb0c0e52aa092c0790b32243c2eb8124921f527c89b8938824b361c6398ccf092205e49e1812483e30c04181890f03e25bbc4a0495d89a645ea4a0c303128246046e1494180b21cdc1989398921f0c0c18085d7192e1ba4b7545d7860646021efcc81121e01e41ef8c5f1ace35ac6b2860328ea21bc47c85d71ab2137424c85008baf016439b83312732215c3848d7287bf243c03c8c5708a20c0c180849f0bae180c0c3965b29b651dc4a08873095e138428688a1220e16a41ef96ef1b190f7e3d282ff00b22574159916f036a08341078123081a040c691830105fe53540d983df052a34a24aec73706624e646e245d78e6e0cc46d98db512ba175c02c939892bb215c3848dbe921f01e4374890f1aca31b4a4f8c90921f01e41808603121e317c6b38c871ade51d4a6a818710e632e488385811a72492c3d287b31ae6351421c87fb0c262132487c30306025bac0f8c0792a4a24e209ecbfd1a01033e680832f0666172c06781ef1a9607c4065813d12b2444c2ebcdbb0a1635fa0f8cd4b065e0ccc2e581ef0bfa137c03c8303060a07c42eb880b190a31d422b8059004a008a405c3030e330c04b7745d786060c040738c912dda172c399832f12b245bc15982df101632643748c970dee5a0464d40e78b0606e42fe84df004e1b245b88179001603a4073924d10da21cc43790dd11de1c6445088f90e2a175c2ed8791041e561c1f3881d0fe212644ae890f0a7907c66648079189e31ec198832f064a0ccc6a78cd1056613ec8b780c5197a003c24c850103e223e40bb93c29a9f0c0c3749181199d352e19783330b9607bc26f807906060c145fe8d4f1a96115c02c916f00460acc01b91a718f6313ca608cb8a34f115c181830500b2008c012807902fa06e463a91a708ae17f426f9477091e4b9263ac5fd18ea1b246244d4f97fa01e418183010a165bc428584df06060c0424c94772dd5352e2fe84df05fe318c6448cbd28ee061c926849f10da21cc6ac90dd114200dc295942a990b01e463a850b18c5033e68096e91a9e352cad388f900f20c0c0678c85230231ca642d1f100f20c0c5f8961318b9033e68096e91a9e352cad388f711ca23e48f884df0b960c0ca3b91a724765bdc5f880cf2c263212067c0cb0066033c16a8d44adef5bd40658195019e53146b556f59912325c28593d91932192cb79c2b309f61a54370523b9a025ba46a78d4b09be51dc8d395a711f22374181830105fe2f8c286923b2ddb322428596ebadde32628d3c303060a115c02c8023006632026a5c07906060c1424796ed0932127cb7582ff060a356401b852b275e48ec0838d87191205dc0cb924d1a96469c43956ed80f20c0c18096ed18c6142cb78cc752ddf0acc8ef56ed86060c14b75c45700b2008c01b9524a5cb0c0c182955500b214d401195b9004a4b9448e56e9860238ea6a7cd012dd2353c64880cb032a445c25d81c89a9f01e463685fd09be0c0c013850111f221bc04b81852c26353ab74c079094631b2960c303060a115c96056e788ae0c0c182802f25815b9629596deadc7149cb6f4ed98b223b62b70c033035a07c2b6fc02f0286548ab6ec0530f695b6e3a5956eadb30c641b856d7915e0c2ab6ac2992351390e24e8e42990b32546488bf11909527e24f893886fb))))) (q (q (q (ReplayFast.packedGroup 6 0x1dfcb1a558188a6586aa92c5272c3d331e1478cc69943180c65052bb832a4aeaa01c0ed28050c363a8830c992f0fcc64b4961805e2582079c58701e553ee2c996c68243013c09051ef8d4247ba6cfcabf1b3d4a8627b92a088d31154234488d81262232a6ec79b0995533e2508d26a92b124c6934bdb97b6248c4369494a99b128ca3b54c1894a04fc2959584a97b155c2f854ab8b22078c86353e589324f92a41c037027e14ac948546780564e3aa1ec0ed032a16440da816ea87312a48ba542b89c600eca339542a55f035c0cf8033255d507e2e78ff48213011c3fd84f70dc61b7414e864b02115036276809121c2217c004939aa7a3469c9ad414b8882052a9e1c2bd03c632e2995c86d10e2239446f85c90cce1192972c19501492fe647c8bf911ed4b3e14886c2a58b3214b5d52c18196579a901c4fb24054a4e8e482bf29050e5e26e8499072d4a3636e84091e7d48ee20d8ffaa44b130c35d520b8a3a11b23f5c7eb11b5480e8d686a1057a006400d84cb01864b7c8ef51f589de50323f5c8e5112503c602d80f1090e04743f54897892a225a8f7c2872bb146c601884ab010946be3d487b31ff5469e00892ce845f04ec0d0822ea2c70f3c1dd827aa26f0a0c811512d880209ea5e0c82d1781445e40a881d101e301287ec40705852f064138c4488cf00ac233809c977f18dc7564bb3977e2ecc33a8bc09b8b01a48739386974f17fc3f78a55174e2ac2653c0bf0186003c12881332bf6329a6e1c58b0332170236cc6d904a65b3a6dfc921030e4fd448c800110ee51ca6ddc28d0bdd0df62ca837c9b6b1f4c9124db3a8621aea6cad12d0346318c6a494fa9b1b104c2f786b70b8d257e06882b312bd361e2c2852327a1361632b92c49a3b00c4944846d0ec234726bfc4f70dc135de3128528995f1a6426180532b1232bc28284869ae735049054d678b22115cad74d5385322c0a6a7c03326f5352e019819f26f52fe644790e117f134a643d88e72cb1348e34d8d1d8d461902687c1ab222d02360e8808c9a172e1c00793e69a0f078c2f64cf589ee3652672c0a900262602670c617251933662c6858f099213dc3fd949b0d7e1b743e6941e99a31f9c2258a94999f56fc9629588999306049264cbd841e0e3cad04cb9809a52b2590c24f0c5a198258bc1b728352c5604d887510e624ac88392930d65107e0ff841e861b0d241864b0185ea1b8a1c6cb01071a2c8458a838b162d2c861cd8391164130ee65c8cbd17fe207461d4cbd903620c46034cb9905a20ac40a8c028d2f1a5c3174cb78e063fea657d3f92b7d328e22a84cd292d327e0608407017d325e3c78370992b134c3e9949a9923067c0704c898302025a643c17f05020272642c49909ba51da63ec6052c2931ee01d958098eb017c6ae4c7387fe0fe43d14c718dfe2afa636c05909ea1222631c1a3027e4da2627c02f189d317e019819f189131761808305039a06340b64c4f85fe0c1409d968e98930bfc182916297f7138c8df4b2f805e43f255fcd29024a2afa564c4f724052afe3868d0095070bfc18280332c05032626b80c8949706945fd49898d2a134ca4b49618276548a4a0c0792bcd22961808305032205b22ebc02b23b202640bb94dc80bf1c3402f416182c206ca1efc27f05a90c0e14782d586060c04a6641fd858a579a0fcc331065e0c0c180827504f61a8416141f183e208040fc8b2e83e32b240fe8abe82af2a0c54383951529033e1818301299d017e68080cf19b2250402f413d893a349a02fcca309c607c409e81b702f255740ab83df091e017c2eb82d51252025c62f8001000a497c9d68c6c8baf09fc18183011a1e014c13a87b5053a342c05b8333a1c624a202fc4e303e204f40db832f0666053c0f5809508ea011c9c786a9000a00949d6805e87bf138c0f8813d036e05e4399955d065e0ccc0a781eb012a349cac183df08ea4e3c012805f80be342c9368d1c80bf0cc419980db00be175a1efc3df01b6318c62f84a5149d1cce47c94bd11ed0f7eac395830e663564a058d6682af0cbc199813d029e07ac0f88179036e138c04d886d10de438486e911511f202cca0d8bf9000e055c2be82d507be140469385f30e66356493c8d668e675b749368d7e87bf07c409e817901360b5427181b710da4384059803910e622841978333029e07ac017848f07be175c1718089024613fc10645d792c246ca1efc98923650b5609e81b703e205e443690dd09c64384059800702ae15f401c941b10de23e488a955d065e0ccc0a781eb012a036c6318c7100da138c2808d27149e12942eb413d914a0b5402381f109c60f7c43690e1027a02ca1efccaf013605dc487413d83e20b54452804708a606d40e083df027a32ba354c4911a4d04f6271809106020c144878177013621b443990e1220e02cc9cd81b50e6605d4354813c914b07c46948285195e341c0cb890e85ab32bc16a81f1121e05dc452886d21c21bfc52546a98afa180c3544a4d804e128c6bb4a4b98e600ecaae939b036a0f7a452c177249a026c6398197050a317216ac1f105aa21b4657890f02ee025c01292c11a1d1cce18083052c210b5687084e306020c1416a80b3273606d4b73873287bf0c041828ccf23ea370a16ac1f12dce00e46c387b51ab2229449c41f185aa292c62481f1005a4b041ef80471a1d) (ReplayFast.packedGroup 6 0x9a6040826906ba09923a0c983004509a63a080f71556020495c934b04d2551c5d9c07d044e038a38ecf5f0e392d76267929695f71d0c3a48b6695c3255c3b4474181ee1d04570822722252b863a0808101f6112c570884118312b863a08aab0102112c57d80fb0c32170c3dd8ae095f71d0407d835d0be630aa57bcaf70cee2bea5a8c67b16b92bce1aa8bb495c32d5c3428af48e834adc3a0471d8cc21c7432f4741973a03dc55583fd167e02040a1911b15a61d0256bcaf70d0e2cea3a0c0fb186e18c49a582690ada156c5d98a3f0e822d2c5708b6716a21d34a4947418e8219fc5788ad715fa2bcca49c59d2aa130de07d835d28624d2c5a38b5f15ee09a4893856d186d4d2ea4986812695524e5ae868915ed522e5388a7b0cfa29e255ccab5157219f454f426984d22cea61bc59d17672d5c5aa867f15e92aae5ce83fd02ce05dcaba8aaa8cf319e45d94aab81022aac115844b0c322e4e61b8b9302f6060c7ca4b939726062479c53458286098a61bcf471f1a05f45c94c2baac6170a18ac3151fed309e613859f0b4230aa613cc270b4630da5c9cf951e9e05ec7f94aaba56e04fc59f808108962b4c4234aa382ee2a8cb834aa99726168c5cd4a5f896e12ec2f64a5395522aac52f85cd14a53a267448ff49557173c2e88aaa973b02045ce522d81020d741fd8b8ca2e308641fe81eea1b30fec1289608953b086454e50cb854608ec9fb827ca193017427995de9673208459c4f41897a09e218acf4106293cf63588a44996f12f4b4f4c3f9e7a3fc2554cab11552174c52a4c219fee32dc7f84c1baca2121c2798642983321142e14b5b8ede1dc44234b41967220944078b5a96732d9c4158b58966f2cdc5a0859d16712f0e302922e974b115431f4af9974a1a143378af8974b2bec3398b60964b1b0468d948a953b0ff454e4b23964619d45924b8b88da497c25b84bb22e12cfe3b883ff2c112bbe1fd877304a6582254ecb5303d51c7627986e309924d1491146798cce19e433b8c2084ab18c433b8254862b3a2c0bd8e9a84d32bbc33f8b3e81030d7418a87210e3a2b4ca188167171658241ff8ba504fe02045cf96ef0cbd02061ae83150e422b4ca1882e704d243240408a9d17672ecc3388683187d2ece60d866f18312a76333867915392e961ff835d062a1c84569943121b20b841348081174a43245d986670cfa2f0a864d0c92196198286cc3ff06ba0c543908ad328622e7c330865f219713cc6694b8b86ba03d407c8ad32862059c5c58249049e2e7a5a9d0d902d9093e1278b52971700842638b8b05b609f25c5cb9f04a6131c12bc02104f909564d2867b1445059e1ae83f928620c5456980f901ee1c7438f9609294e08ec5c58b9d0546095425f801b09721314263912104ee49ac10c82e505c2059c12b81f3159248b212ac23b01ea03e4a49824904aa2e7eb7590cb173e30fa5cec35d171b04fc2224b8b86ba0bfc22b8b1929252d4e12a949282cf08ec02b8166969f009cb244aa38b4616845514b15962a2d3c339868718312d3e58a8b8b0ce22e7258ac6670cf619e45c64ae3850a1ecc5864add850a1ecc58a4adb893a597251fca3f15b62d3c2e98b5a95b717442e78b52947f2b7456d85cd15c50aae02b82ab017928f6b838a3f0b3a28f2b83ca45154e167c5575705ae0a40ec3769038ae0b1c1c3779072ab53156c2448548a92703e4ad442498492524a87ec247017643f22dac02909da4f1404b887110d221b487085b4a7a30524255808aa413022c8d3920927a11bae01386eaae070004b00557f808e55fa906c50d24195c060f1916eadff1f4c99a4bdb89da2f6a9b0c02b26c24e6ab7ec4e92a76042429a84c925c15bee33990f0a6c700a49b191d6a45f51d40c3922eadf3004c96540c7805a031c05456f7838247d2b7ac4e311b6237c87088e511f6506ca9d85cf0a015bc68a086deaddf0aa49215493848a008a3cdc79b1005171626985850fa62cc42e2850d02ee57121c9c52b07254ad60bb937aa4a700ac0c593d4a20313ec88051578fa6170a459c6ff1fed097e30685850a861fcc93c88b300b6455a042c149256a098412f808503b6075458e95ed2181021695a814901b257d411a9253085a0214a4990c0addb1a6c13c47a18f422602893cfe304ba38aa39ac7350e5e165a5bdd37702092db65b686d116f50bc689382f0973f19cc5cf56eb8d0a19bc33b8b9cadd33e6431b8f8ea6ff06ac9bf56e7866a0c9c13156e185223542acdc03b0052566a9d9c455283a4ecab6ec4e317f2560ab6dc02b26563222b63d41b28c65abaae7c5272b9d4b9e01392e70b915aee34a84f7268d5a3e3508ca2a82b2374a0a5681899e5622b33c53509da061c5ed40f1ab8238ec0cc80f12ccd59660bc96588d9317f401586c8acb344544369056a2ab06e40bc915520ad58d62608468ac3f452c2bd561b8fce2aba1cbc041072d58569118ca2ac274cac04b56118582434a9bfc4d705324dfa740cc8903022b1246bc827071e107446b8e80ac071e2c3db950d23211eee1ad95628db71eec38887be884b1b6c8874421884a0c64210524587064912ae8c053094e00c497180870aa25744b285601ab0e518c9cd55ff80b2528cb0080e2abf700c425380530111052e30f814aabb30e54b6d441f869e107a6aac4551aa92fce15e8bf2ab5f)) (q (ReplayFast.packedGroup 6 0xfbc49d8a8915fa29ee86b856d14fd0fbe3c783f3117a255c1f787f116221b345778b6294f31e2c35787b715f61cfc5a5493f85fe0d740408387076e0f2c520842b14fa25444a5893f117a29e412c8a890f161a141f78a7b161d2a26040880d0ac629041e583cd16ce2bcc5a64a799296255c17f835d01020f341db83cb14822034215883d14fa29e457e8b6b21ae0fcc3c787f10d9a2d8a53cc94b117a0bfc1ae8081070e0edc1e58a41085620f453e8a791296255c17f835d01020edc1e58a41101a10ac41e8a7d21ae15b453f8b6116d20fcc366878694ff1a0c59e4a7d964e1a1457590d70ada2c8a53dcaef15f129e664b8afe87df0fbc1b8476981020f341c383f30f1e09ac6e487690fe2053c2e5917116da2bbc3668b7894e31e3c45e895704d637243b48a7116e929de040842b07920edc07c80f50c3229fa538c14f0b9645c252dd37f0bde191a520ca4101020f2403780fb01ea157407c8571076e3d041e687630ede0f241db82ff164a11b47af864694830bfc04083cd079201bc3b1876f01f603d42ae871d01f20d741fd90d929651c7622a845b09722c9432346b1969216745b142f987fe20ec22641dd808e224a0b8c695160101be07d808103ba0be4037843905ce452ca7a406f8d6202041e483cb01f205c405681dd00de03d417c83cd06ba1c745208a5b0d022a9a52dc07b07e2098a520ca77166d1c7604083c9079603e40b880ad097612dc0ee822705f22d941ae8a39089a21140a1826729e91ac60b8808107920f2c07c80ad096e077403782f908e20f341ae82ff0e3a29e40a182270aae1ac471f4a3987fa0ffc2158b468d631214aaa84870ee603842138b1882e3077403782f901020f2c1e68a7102e21c742b794f482e303e417c847102e23a8c5458171177d077603782f901f211c404080f502e22a2c1e483cb076e0f341ae82ff014a296c5208c8303ba29ec51c8a9f2a661ac40be8e8a94f73a0c761817d1e7a28e2520c081079601bc1e68a41154a168c55a4a5b94b603e404083c9079602940b88e8e94f32cec60685a31839296e04083cb00de0f341158a3c83bb55d49788a9d03ba13042628a5a80df0be407c8471010203d40b88b6515160f241e583b706ba3aa405684bb25e2400405684bd09720294960822702463e5480b8f4f1e02138c0db806f1c5600a424f92f480df347c0378b8c94ef29dc2d1859f182929de60785a11815294e61c859f186105c60b88a7114a529ce65d968c94e301ec173826694a70be452994f49047038c4a080de82e30be45b28a8b01020f241e583b7079a0d740b8822b104628e40a1855701f203d42388a71030e074caba83fd153a555453982831f163e3c7078a4394863e42539c25119f129c65228a412a661ac48024a3994fa28e42d18a729487125449c482394a6025417c80810792522c5b28a8b01f22aa4411417194a60be404083c9291602041e583cd147a05c2411cb9d1fc505c60b88a5305f22d94545808107960edc1e68387104641dc07c84709047290c4118a4094871ac455c4823955a2acc5528a8910462ad20b8ca5305f22d94545808107960edc1e683872a1654cc54f817107fa290c3588ab3154a2a24411c8230e7e1e2c1348951129624fc45e96d91769290e5b28a8b01020f241db8db72c12233607c88cc82e30f241e583b7070e29c43588a4302e205b426494b8948702541e583b71efe05e45218fc910462e7421b843b20a529c65598a8914ae208c39f878b04d654341344a5381020f341e582f90ade29dc51e855d0ede2d941e480f908e2294c5388a7914e6117c8004a53810203d407c809516ca2a2c1e483b7173a094459f960907fa109c2f58a53209529de3b7808107920edc07c80f514f6109c53b4a7b8286089c04a80e285f315c404083cb079a15b453d8a3d05f203e4554c08101ea0f242138b65076e29fe68f8a7694f70be407c8081079203d41db842705ce29dc3b98b9e94ef0944b044a7599b634dc62c8bc319050be654582f9044e01f45548bb2919b03d412842f981020e1c1e683b7079215b42ad83cb147a0be459f88cd15e22d9454580f9014a2e72466ca7514fa29b453b8bc514f629fc4a585cd15c10be604083cd079615b451e8af10ab62d9454583c9076e0e1c1ae8335027e03e422680a5101a2e7453c8a7514fa29b45398a7b0eda140c3a382f90f162544acf88cd0c66144a578c13f01020f345b28a8b079615b47f18af11fc6388403e8a3c95e3018451e80e315534b04070471d984e1c72128caa90476094413a4aa797362a9c2d0859d15e12e6e5cb8b9b0b3e2bf25e2c82310222f125ced1371d512bd6978837d26652aa611d93f704f52a9e5548af494f729f45368a7b0e7e55ba54fcaa7156a117c54f4b8d84f20feca594b65828602042e1822b06ba15b42b782ff0c3253d45aa842721ae19e25aad6e70899170e04083cb079a03ec2e14b15962a11325a3d4bd0c412c561fd937095470cf46824a8b81020f341e486bc94b7015c58a4a3d954628f2521ca431516054452d4b15866a0cf4a5980c09557133c239471d96be2d1c2ce8b5487e312e41244373822254c2135c3f106e509a61cc956e82cf1b443678b6481030d740408167066a2e320b3c08102ce03ec1ae82ff167e48b45ce833901ea09a43ac8571028650c4135871d1629) (q (ReplayFast.packedGroup 6 0x2d0612080fa967f01fc1334b3d86b20f2422342538ee6094c1a04b3b8dba094c3714b398ff64b842ac884e966f133c2364b2f9642198422d8022964f1814b4c4b258eea57b2591c6a123be5484abc4b158d2a134c27d950723fe4804880425fa6a6097a45fc247117d2c4e31896a0962312a432b92c28a3709fcb77448389063f2c28d87ca890b1dd43b98484961f56ec18b4b0b86560c9c0f943d587aa0402580d41d2d752bfe22a844e95fb0fe41fd827c95e72bcc3604afb8f821f348ff4af98a4e171a579c7c90fb647fa578c23b056a5632577c2910d3613ec15e958d04f2006401080c525be29d2575c4d700660654a388aa501c12b9626e849928b52b860cd82930bdd2ae613f92fc956f17fca6c4ab580561f7c63086bb04fe4d9208ac1152b512ace87982768f130ff40f9471b81a257c40e680170179188e3a387890c461c6a556c4e30166518cac14aa991c621ac46d90e12ced218e8f88863291a16a2552c29723512a7e590952c80d300a402080690ce64f6254ec4ab010b18540424a8d89f6488c9384a8b8332162cae0940303e52a262ed829d0fda1b8a542c28b263e440a53fc0cb27fd29f615e95fe94f703b40ca8033282929e693486c094ef06546a74a758d36135c265480590762012135c78b04d529c624888db11be2f6447d85f32d5d296e3868f9294a74454489460f86f609ec11e8af48b8b183c2e2424d849a0b0a520cc9f03dd28f601492bd2a09017602e865b091128e6318931a818f135c14880c690f300eca82887921ed274e24f80292501256e2a281ea92af1a54628494f892624e249fd1df2a42435247ac7b317550ef61fc8843077a1122466c36522d9230e1ff8f3e917f101c8ac430d8a06145a095c30d228a04aa448c031049246f22c7c58f0bcd1c5e3a983db0d6e481431f47118e221c5c28a412f821e04ba08fc3cb1121046608f8118907b0434100812a8f73043c096479b821e140c29e914702591e1e3a4830b1162217448389550a2a1c5c3dc47698f3645843604743888633821aec6450d7504961ae81251a011c7624a8bd68aaf1a3427788f486bb3454680805f05421bb41ae8556824b04946cf46e5839a4792358c7fb1f4919d630991c08c8f05e40db8a348b8731c468a45638aca157c428455798a63262213d117178230221fac94f23ad0f3617f8305165d0d7662f805e84a32afc68a424f8cea288a0b3ca8507122a3207dc3f5021a22d207cc63d276503d601d9406810318043028faa80df02041e583c900de1d8c520824f0b8603e407d80f502ce09443ba87290ae6296c5d941678286170c11380fb0ac602041e583cd081a048c21c82df06ba109c32387730ee233f46e08c790dbe061c9178dcd0d621b340b38b12884f0d742e182df0102109c21c8143044e03d407c8563049e290403783cb076e0f34206812304a21dcc3b886df16821b94677817919962d4c67f85568dcb025453a435d8b86020421c822701f6158c1278a4100de1d8c1e483cb079a191c3948771127e296c6498c9d0c0a0d743728a530b4630a21aec35d16722d5a372c821102a30f2323c08101f203d4128806e8b8702041e580f901ea03ec2b1824f00de0f3451e8d1f04a31d8c1e483b704a258241fd83548ac7093c2e143f380a2021a1f8c45508b619121aec82b104a2d9a1aacd2304f1098e3d191fe849f050c1aa806f049e03d407c856d0ac6098c1f8846d089d098e1ae824f010201bc115826316aa109c16d80f907920edc2b683550ac61d8cb04872907e50d5604083cd07960f24115856306ba098c12783551a360bd41db8a39089a0b6cb76455799de36f42858d8087df1644978424f8ada03e4131822b0ac62904037876306ba1b94127844d07fa0ffc1f786250e3a191c2ab8b8a8e3b0d74131822b01022904372824f16291b963b98b8e849f020407a82ff079a0f2403787630ac6109c2ab96090e3a093c1f7442b88aa12e4360864687e709e432384bd08d90fbe5208b8e86ab32dc63042cd87f60b7c226426384c629dc1f783550b4620f40408439101a08ac2b18a4107920edc1c387430d5e0b3437283f317061a145f543f387e61cfc619842b1b9230b445f8aef12b646845e543f3ac060fcc619868517311b960be81811d224dfc7d142cd859a0b1c5cc8b8316fe2bbc37286cd17291d0e5be86851771098e04084390ac601bc3b183c9079a0d7417f80f901ea050c1318557067a1c74124442b87e61b346e488c30f0d0d5641e8081085620342b183b7079a0e1c1ae82ff0e862fb461a8355172e435c61786cd0dc90d560408387079a158c40683ef0e860edc5f6883d186a29c449d8a4106aa30c23a1c08114820edc1e6874317de1da43428b848ed302041e683b70e86274c21c835d01f203d412493448e8720f4040842b14820f343a18c450ed258243b9866f18851da604083c9076e23323a1c3ef107a02042158439101a0e1c3a1893b0ed21b9249fc7630e52296c63f4769948202041e686d10d9a1da45798bd115de31023b4c081079a0d743b48bcf1746091c131807b156d1da617f8aef21ae2e023a1c8bd12ae1da21aac3550ada1d9c3a1873f0d12303a1f7c2ff06ba02041e583c9148210ac1f78b0b0d0a29ec57243ef927e0bfc1ae8081070e0f341db83cb1482158c406842b107a29f453c8b6716d6) (ReplayFast.packedGroup 6 0x233445888bf008e13a47f588ab0056131c26284b9004212fc00f88d512524e3443681b521c205bc87291511ef60a7485981c523d609dc85686150bda53b411948d58f7e23547f88dab1b5e233400a801f2be61d9485391ff03020df47bd48d58f7e005400f818b2be6429a3dfc8cd117e3fac45888ab002a007c46987bf092200ac231918711b60b1c86d48d3892200acb0948cd812a22c405788d50fd122fe22b908f11771c347f548b1916222d67f5870d203d22c63f480d11e1122ae22a900890f333cc694908490bb131c25c829515e520f622a84571c7e34823f4c4552012116c00a801b08ae1fa497c917312da199c337896b2a6a25ba3f4c45508ae1d1469047bf8a1a05dc08047bd84ba21e23dccecd1bca3b8c9438ee08f6f21a491e478980560a0496d80988f0f13e490840f9899e03e23bcc02f01aa4b923a7d0c11b491d2e087835722b61d9a38dc4bd1a391c4e26685232a891c462c5895c8c571c4c094462385522c8a304c02104f516ee00f816f078a05d22bac4e5008e0704059855da746488229dc86311f11456a11913287d715fc1f5441f8e123faa1fdcb3b22861b721f5c5f717550f2e2988d8287531dbc2b943a78eb6362a1cecb01099e11ba191cedb1d1a05f474e43198cc2198c315880109ee1b8a185c10507aa2b4a184c2b115910bde153871a85b713ec15e8b4c84d30aec350827d04ee0ddc14d425b9baa24e471742418f261d4c41987e2847f0fec16f817084330d5c1844171844e47f2098c7990fd104ae3aa863e82230c9c1948325065a0caca68404f809e54ba086c59109f2341a085c5030f72240c28b40fb81f62334095810d10823094098810b154205c45db86af1fee3fc410c81111721086617382058e1a3f6a0b8c12b02162a84086836505ca086422292d51721044610c86f305be05c47d4410b8262211460b8841184a2034095810d02222b3421c820517be0f2c1e483b716862edc5f485a10d5e1e2c36d89511296254c44388bd124a09ac8988b73179218242e58aa10176042c0f68319029e4642085c6090b961e24070810b22ed0816088823f159904c64228c1702222b341028b4302620f2c5ef823f869209a2098c845182e0444566820116e60ff45508841184a04ac08683650ede111417382e505be2e445db86af1fee1af40b88ff100be17f47fa9641251e19cc611412b870e04341b2812b108230940988bdf072a0e9c5f48bb707f21edc2224131870e2b4a086c0fb119a04445668aa104362dcc0868221168607dc420843b184a04c45698bde82630d243a583a92291044e12088b4822304c40888bdf026e01ba088c56f182e044c5c88111108230943a583470aba15a46098c110a06167448441118222044c5c883470ade305c1b2856908921574608838718261d4418588b1120e44fc5a28b430b3a0f4c612411182262e441a3856f182e0fec1fe83f917922dcc5f482410ad215740888c11182655b43b688ba8227044c095c0fb1199044e1b28113154201ec17396e70889044e4208c2502561d2c406856f182e15742b48c131822140c2ce8515120e254c3df95d90d5e044c5f4421996ca3f6a098c227154104ae1c383a7072a0ea45db8be916860b841fc88ae82270ee45db40fb8eb22f7c3ab8c110ea6309438f877b0efe044c566813117ea03ec1c3839507522fa45a183f9293a11245b981f7022204aa098c75917be044c56683490eae30443bd82f70eaa307c3a98c2504b60e7ca5088ab116221744858907047e155460b859d10521e1a089c7571822044c5b98753184a15bc60b859d0aba304c39e81112a61044e3bd877f0eb22f7c3ab8c110e7a044c0988bf507fa0864935844d070e0c2c1a38b6082631d5c60881130ea630943ac8bdf0eaa307c1a2839f0e9d044e089855d1826140c3a98c250ade305c2ce877f0eaa307c3ac8bdf0e7a1c943b788ab1162217445e890712aa44fc2898b4305b604c45e48253117e308c3368b9085b71dec3ac8bdf0ea630941fe840317ea2fa45ba95d882631dec3aa8c1f0eb22f7c3a98c2502622fd41cf8b750c6e1b6a098d26b070e0eec5b440fb85b62f243ac8bdf05ee1d5460f8c250e922b341a4830b115622c442e890b10b6241c4aa80fb047e155460b859d02621c4431b87bc847f2b343a4850d13ee27e460985750eda140c08787790a7a2d142f9862309ca15fc9a485da81f7242c3ac8bdf06920bdc3908b47107a308c60b855518261db449980fb08ea08fc330425ba2962f7c1a482f702220fac0ff8b7918221d5c2b0854f0f06305c6098b910eda173c1ce8c25073e20a420f905d11a6096c191439d8a760e1c1ce838916862fa42dd967296f3452c0958bde822304340888acd0aba304a16dc365119a1d545bc8b9105b622125bcc67b183d2dd61b5856f227a305c4148c2496db16ec3244b6b821e04aa3ddc3d70f752da68988be896cf00bc9044b6586ca11141fd82c9179122be10f91fc8f6f0b94550441d86c20b842224269901a0e1c4228841182e30943a58269176e1abc20e8b4307762fa43c587b72dae2542134c74b070e0f3c1dc8b4317d216841348951115e559a20ec5a12a1d0fa61f4841c96c70d641e4844496c32e441738aa096af2c642464b558eae23325a6d3b501892d2e00e91de968f1dac5a34b498e3e23325a3c24301f5)))) (q (q (ReplayFast.packedGroup 6 0x3bd21eac8b51d62007cb5a901f1156596c248802b078a017c0aa84c7097237041088f8302f24e3c8ec8f2f064718c435f89408423005400f8143032e0df43b291fe82ab084445a850b1db6115c76683c51d3a242c0aa8015003e0c8c76b944b07aa23ec091814310d254ac6f243238a1a242c10888b50a163b6c22b8ecd193a326c1e28e9d02aa3b5c301944b0a5a23e48ff91f106fa3a34191946e8a1705540d7815508b6116445a8211193a326c3e584c509722be2108c155042216ec28684c5002a007c9788197077e041a108c2110a1624cc492827f121654a443788f902aa131c25c8f7b258a512c2488e0d1f062ad44a045bb921609fca94887111be2f84499815508ae252c3a24211842224cc0aa894b121609fca94887111be14345f084570e890846485802b04fe54a443888690a16005400f815507aa048c10884c50972116c22c85bb12a231e47338c77120d254600a801f02aa050c1ea49078f962f722ddc143121609fca94887311422494499850b005621c443481230422241c2f984bf098a05e42fc85bb23a221b486e84c70042006c09b814512a203140da92192535254663b82b8920f05e409184c5003612fc1069155036a03142dd91d5028631dc09b8145057116ee0a18e6c8a17242c0aa8015003e115c28585bb0a1a0f540a187448b77249422b89072126061c485893304fe54a4439910702aa248484c85bb1ee216045998603211d16ee0f185ba920f149c483494b80f20a3caf3490782aa116c22c84571b22364c3e584c509722f72285c457211e242c015827f2a5221c446f84650c62461c2868933124a055426384b908ae252c8cc84af120e424c0c38bab0a161e9435d95e6920f115c13f890b02aa24948c3850d2a5221bc47c95872132364c6c889069297115c6c98d91098a12e422d84590be6180cb6890929267242c0aa827f098a12e422d845908ae24cc6c88d931e3e423c271894b21261f2c4a891990be658ba4a8c4571266423c24e890a9297115c4998f1f211e249413f890b2a5221bc47c849d2b0524ce499827f121654a443888df02aa0a3c6358f369267249413f890b2a5221c446f886d21c200ac0aa938f283606d42dd828f18d63e222ddc4c50b7524961e284571f7609fc485952910e2237c4928c6b1fad2496147815492170554147890988aa420c37f9074920f12e422d801f2af5240e3378673134922ee33389e090f32f9492d90ea85931a1caa741559ff609fc45a83c508aa115c80f805f059222ec46a8feb02aa3b348358f1f030a21e4b2e91d9127218c4484487988ae115424e906a82ab407c16488b504fe22ec46a8feb1ff611540aa8ec51e2a061404d886d10de125c22a84c7097e21e20aac27f116a22ec0aa828b0dfe3b820aac491078a017c263845b097e0614b2d86a911a647647978cab02a922ee45a83c508aa115c74e8fbb1f6a1efc776802b265654a2164c3c5203e09fc22a890305923ed4a94886d11ca22ec1e284571f76131c25f80792d8a387c7ec890b27b10b2680f8903078a22d47fd827f08ae061404d887310de228447c850b1fd6112c20a896501c6241c37d82c90176262c49296af057a427a492c4ff0402275c03e8972859310544b2801b097e0b22483c455203e240c1e288b504fe3fec0c2809b0a163fac225841512ca038c43988a1003612fc37d9085057a0b2606289b7036a0b24910899b09fe01fc4eb450b84fe026c43688e5098e115425f845700f2241c8358e490a164f64842890b8c9649c2483c09b10e2237c22b802b0e8a119449c8631013621bc47c8873220e131c25c8457120e180cb2d832126224272483c3c500be24249628c79120d2426263845b097e115c6c9909d2662424a483c4c708b612fc73893311ccd240e45a8eb091ab3fec45a83c5058a105422580df12c922d645a901e919b21eca0a887c917f26843428a22916b0f1422a801508ae1c347f588b527fe2a943628297019622fc8358fb51c923c5424c8d51032a41eca328f68917f1c347f58015116a4ffc06582970d8a115c45f88d51e3e37ec01488cd11be23eca258d511e5d23563868feb116a1b1414b801527fe032c45f84570e8a138c46a8e550052233446d88e311be438443588fb244e4e1c100954291ab138c3868feb116a1b1414b801527fe032c45f8aa511aa23340148d51032a399c7068bf92895235622b8745008e580426284bf11b6238c46f8a7121c221ac47d8e6d28365abc100952a919b1c347f588b50d8a0a5c22b8745098e12e497e8464917f115c3a283c50972387c7768029117e119431892ff0de63f6245fc3c508ae3eec26284bf2dea29c47e948b58e1a3fac01092cb20621bb481948b1916226bc1c889c291630e2c1c489aa8c13131c30447e988ae40523dfc3c508aa115c7dd84911f690f1645a83c50fd2035c75843c588ae405480f84570fd20f1406c88b1015e22ac3a28d270056131c25f86f30f7e22fc7398cf311b619ec23248bfa6be09fc6aa47bf88aa115c3f483c501b222c44558745095a131c22d84bf133a45cc16e89f10dc2199c51e8e728cdb4f14973866d23b10f1645888ab00561fa426384c50972008425f8feb117e13a402387bf119a05dc111821512524e3443690e121ca454414e90b323d609dc1e292a3098a12fc7bd90d5038a17b485648cd8f7e) (ReplayFast.packedGroup 6 0x241c4b5483d87ce235a043c8b512de20f400a801b010d22d63428962810f22d404345cf8b9e284a367c6cf1459227e36689ba90bb0e7c1c789c0903326641cf899a902719cc51042d78d0a0b5a404c3cd298d098e1ff8262900b17cc55047b9852a54fa3cdc05318350e4e25583928f0720745e04745805611921ccc4f3162109ae1cc826a823f085c08f46818c1a25222ddc03325d911de16e90fc80bb13cc02e4429824a34ea031c7a500c50f1600993248777128c940439589e648c21a3d64729090cde014889e821313a408442f9897a32ba170c493265508ae25d8cd883a713346c641d18b32074a09cc1891b71029e62781388107116c22b917280c7055441081d102aa0d2403180a707fe020c115844d06520d8416bc45b08ae240c3308a288457018c4b7822b03a2095e263802101f508ae03181d104560b7c4b7422b80c607440aa8349014e0ffc041844d08ae116c8678a2906c2240a07dc2e504ed029e4108a3080c708ac2b081d106ca1dbc04183491156018c3dc8449065e0ffc8ff87550ad6289a031c22b0ad608ac2b081d1069222ac22b80a70f3603ec5138a09139654d48a685550ade26a45168a1312fe0d1c03140a783a20d9404182f904ae06ac053425781060744115836505f21dbc45582c5024a217416b82e10ac20cdc4fb8256866f020c0e883650456006c25f82cd01b603145a48a1485c3005400d89e685af1584455953505ce095e4b5896708be25a2115c1d116aa055411585bb010607441b2834912fa0be43b783ff089222ac162812510ba27dc4558155104a204c4ff422b8ae215940aa822b229620944e3422b860e20a210fc571043d089622b922883a30c8c0aa81d1104a277210fc565020907461e283230ac2276440c88aa811b071479c408388ee452c1918477010607440fb808c83a3241c4ef88ab0ad2276422f857113ad02364e1890713be22ac4b9808d13b2117c4eb855916d6276a046c90713be1d5c2b2878313ae1a044cd408388ee020c1128561003e00541158100810711dc1a484c508b212fc22b8083066e0cbc1ff83fd07f2098c2148a1f13aa26542f687590a92272c5098395283d020e041847706ca111c2638021011a09ec1dd84c70042262c4d9408d810611dc1b28447079e2cf44d94083810605541a4897d085a11dc1b280150036007c046880510120744865913a83a3131425f81d52ae5023626389af05ae095c041c155069225f421b88ab098a115401080150036007c22b90d522825014154808d03a2497499b816f05ca0b8410f80830e8a12b42dd497d904a287a3a2c7450f5a1eac731849521211d167fb8ff10f52124424f8e4c88ef11dc410815488ef055419189e312fa1d121a4c155069211da4bec22d12dd20461ac83f9076e1122131c4c7098a0ce41fc826288ef20544078a2e86931fb40aa881114361584566879b08ee272445584570aaa15ac2b78a1113ea25f422f8349144a54d48a689a700c628aa3cdc56105fe27e223bc80f02a9018e03184770f352b364078a069437203c40d8a1a93f31dbc26384c5002a007c2b7875923fe1e8c1fc9377020120463f6832311560554408856113b22066483856b13be117c4eb43238646241c4fc88ab02aa289440c856b13ea117c2b08a06944f27ec513845f14110c8e1918154942b102cac749e78ade0222409c45f1429204640989e713ca20444ee4aa1903e206c4f34a718ea61fa63f486689033209c4188a1a902f206440b43c5878a0552417c28d21a91f8e3af879907861f8a40fc831103a287a108c8310421206640f8a1f1032286240fc82f103e28c24fcc82702a927de22d8455025526de22d8ba49367055400a801f01fe041c11585690e8926be010925c8d571aac4d948bf832a065c0cc84492a960fe46a040a78972005405382e5015922ae0aa88ab08aa26ba12ac255117d26be37e870920e126ae147827a93170edc13d4829802a007c0824813902628cc40f8a1a902720a44098a1e92cb131c25c88d588b6115446a86ba92ab102c89749538182086c06246898d021a24511495188b6115c51091731341252e5148677144122ae0aa88ab08aa1c2c38490388cd72afc6ae46698ee21e4c8ff424f8cd2093c4f746698cd619a2499c4ad124b01f4082490b88aa115c03f84ac9213115422b903b0ca240da483c45b08aa23563aa8644916b15c404146698cd227ca455c28b1aa91fa6192872522d91f2e4f987bf8d0a2672040c08120da181c7d647b9898e13141b28c7308911d163a28a191042286a3a2c825105628ba2ddc9ed104a27d2285c50b103a20b4518450b93ce20544f143c58646279441089e2864720b44138a2e842320b450c4155842240c40aa8d548423084422b8323078a22ac3a2893887ab07049c643c586460554010925d08aa22d476282110d4e115c3dc43238fd2084445a84551fd60c8c762921d1bc90c8e35389090422115c3a2959d1fd5084622b9015116a3ac422a9009064608447fd8185203e055426384b90922476431886bf1282349c46a8fea864708447fd88b5078a3a74191817f1e86062c25a8fcc864722d41e28e9d203e1efc22a8fb502aa131c25c88d3064508461e2801f07aa0844b5a8fcc8423407c45a83c507aa3a743df84551f6a33f402f8155098e12e41088f3903025b6c191d1d90646)) (q (ReplayFast.packedGroup 6 0x9ae7048e631c365b746fb411f8142054404384c7004209ac10880fb014205441358211098e008457e80a102a209ac10882cf059a047c4e18444859f02840a883bd002a007c0aa82cf0aca15c4080426b877a00540438455003e115c256856500fa04020e4c325024a0b14222411f88aa115c1de8087023e034c256411f823e04c400f9396826319bc1de411f814205441de8087023e055409882270ae2205a098c0a102a2047c0988233003e00544da413182aa021c10d8804823f02840a883bd010e131c26284bf023e04c4af387c10faa0724108821b0bda0cb457d87750ee6541c1358e891b8e261c3668984865b005462441c9802a31242f34131810e115422b80d90959047e04384c5003e07240b9816f0f32086c2f382108143007c09883d10cfa047c17f808704460284285832d07da08b2285c3bd0cfa15ac08f83d70f7650c412a43d1877a15ac08f855f0ada05440438015003e0554080822307a2142a1ecc90b010d047e00f811f02630ef42b680150abe040208fc11f0cfa1d7c2db83d9098e008409882ff098e12e457d86bf065a50c208fc67d0b6e021c11183bd02a2131425f81550c4215ac2a985f1023e142a33ec3bd0ada005400f855f020919be22a84570959199622682548bcf1dbc3a991fe87a30f44aa045cf9162273440f89c0889b116c22a960c87b7021c1ed90c482a30ef4043890b089a173c0a882548b9f005400d801f08ae0cc42bccb2f05ad11363a988330fd1111e0d08ad28843131425f87f70bcd0fc61f88491093e393a1f8c9a921110fb604384c700422bec3cc882305b30b6413e43e99b961b0a1dec22501ed0b1e0cd96d482e305c407b801b08ae44cc4534171858e03dc22a8457270605c407b82c708ae021c453807b002a007c08283458ec20fc2197c339065e2bea168c29f00564dd2167c9b3133228c2108c211109e0552163c0f7049f116c22b8689049e22d44a891730cfa2692135c257143e173c4ca425784ae26442e6898e84af17442e98a0a845b116c22c8926840f0b2c1f441719b9625a20a8c75b0cd104ae4c6894913d503de0a889d7045a27b404384c7097e20c40aa812b109a27ec1f680f705a20b2c167899d137226c404182c704de1eec36e89cf138a11dc3c787bf068a26343f88203231903de11689ed02a2275c418815502562134427875313f60fb4b23845b08b2049457d87c50e761e143cc89cf119e27140b889ef01ee10843df826a81ef008400a801b003e081c104874101ee25d20b8c753136d04ae0a8822d13da275c4188155098e12e40b8885111aa054411689ed13ae20c40aa817110a2116c22a812b13de095c135c67b1339095e041866713e105c60b8815113ae08b44f6883102aa20cc392866882e308b44f6815113ae20c40aa883313e60494168835682a308b44f680870042005400d801f02e2086413583ff106e055412b8301064a04944e7844d088e1c3c10d8221114a33044c681510e810d5e4b5899c859b021c25c801507a60f443ea843b015a208a135c17113f608b44f6881b02aa210413587ca858f116c22b86c70d9a43344f8426b90360554420899a8433086404340fb85be03ea12bc8370cd205543a9882b13e505c6043817104330b7c12b4171859a05c44dc89f500c620ec4f9845708b6433c33789f082e315e44fa8063059a20ec4f9873f07fe2034043821902e225d41ab893b117a09ac222832906c20b1c16b426b810e131401080150036007c10d8221131a1d040b7826b21aa273a163c45b08b2115c19583290a921fec332421993ea018c166883b13e61cfc11684b907fe20344f684c7070e10ec1de897506ae086449e86c1136223c43578f99058e411c30186da877b27d403182cd10760ffc1de457993ea018c166883b045a0ffc2bc83bd877a1f2a12bc257010d15e64fa8063107615e210cc38716c608644e243bd810e0b9c26384b900f6089c8fe80e32bce0a6436042cd877a0b344ce49ad931627c21dec9f500c608b41de88468f7f0e241c589c50f7626c2116c22d0f7e266e4f9896b88b6115c337917313e11efe11683bd810627c4483866713dd08b64ce87bf13e608b44fa806310720b364c5867313e108b63df89f3010e131c010883f02aa29c44fd881d13ae08b41b282cd077a09f2392c45b08ae1c943ad896b1335249e17f875f0e75207e1cd89ac88433fc440f8420919f0e244938ff1103f3fdc46786ed2ab504c6098827a842308444ee882b13c52016402881f13b9270e00a801f242526ee1968339088926d66a480fe9367206c40a8a18935f1d7433449a9892a39624cdc45b08b225bc12a877313161d6c89c4999902a20ac50f498b88b6115c4b6865c8d9f1b44367433d867a0cc457d497f898e12e46d9497d80564f524b9c3cf098e12e43608afe903320644d3496f9206268c3428a2885af0b5c48189a292db131c00a801b097e007c22b8b3b165e1b724b5d173129525a622d845905fe5b323a5c97313c61d2c4ed49678ede1dc4424494b9296258e333866f1445252622c8457023a15221abc3570ecd235e834849720e522d6127895113e219f451443718f160f9c1c7837090970c8c22c8457023a1524309884a86470c8c03189e48693018c1a48a328d5722d435589b4916b1abc3568a24810f115c22d808722e625b4337866712de) (q (ReplayFast.packedGroup 6 0x20c8a18254829b021c0a682e712dd053603188ab0036131c41b84bf0dba084451682250faa210c22a814d15f610a437a8d6e829b018c04384c508aa12fc3ba91d1137635a410d82568037089403780870602006c59f896e803708fc25c84c7044a018c45586bb049e0ffc3b8830108b6005400d801f08ae197459787f5066247fc0a681c9010e08844b988af05b108fe037808708aa115c1678225047e093e1ac84c709721b041e4897e847f20a403780631156157c423422588aa115c03784ad00de021c03f8455089e0952108c21108aa113c4b1421180de021c6aa890305c62cfa0e4c06f002a007c083856701fd053626384b90eba1d8435d413180c6131c22a84bf2a0e35c2095c06308aa358203dc06311561f5422a8d451a8e2bea037c12b00f60724037812b00c622ac04384c7098a115400a801b003e115c3b7877b0f0215bc2aa8839107e47fc71f898b12da1e8c04482250422091c23b8401111103f601380fb830e0f5203dc45b08ae1a0c3388687145245cc4d2406f81fa018c4558131039201ec037877b23fe03ec3fc8263109903ee22d845701fa04c40e48063115601bc3bd91ff044e19740958225098e008422c814d01f608420a6c0fd0262072403188ab00de1e0422b8455025638fc04380150036093c0a6823f0111093e22b8455025638fc00d8247226501be25c812b00c622ac07e84c50262072403d93b70d06018c22a82d7143201bc83641c98256018c22a84571ab2125c6ae41318eea0ea203dc12b00f647fc2f3875b049d01ee22c80631156116c3e28afb0256021c22a80150036115c38f8793026207243c08e3f0c7e25b44c5807b011208941088247047f0b74132422580c6115422b88d684231b3c44f89be80f7115c22a8e3f010e01ec0b841c9897e04ac07e8063010e131c22a857b04220b5c518823f0dc626f4368907282631a0c095c345044a116c22a812b06461914166412b8262018c455822503922bec334844d02550c8e4f68225039204c48ff80fd13d2018c45584c5097211544fa93b70b3a0c8a166c063115620e4095c12b13dd089603188ab0ef60d12095c667135903f603188ab059a03f43bd876113e619dc4f740fd859a03f42b0834481fb0894166813123fe018c22a89ed01fa26bc4fd832d065e41bc2e685d102550cbe031834911550cb61668225026247fc07e806311562bec4f6832d0bea0cbc1a4c4210a9e0d164f9868506ad0cbe03184550dfe41f207ec2cd13da089409891ff065a018c22a8227065e03f42fa86f320fd03f611282cd026247fc1978455065a27b44fa85a1130603f403188ab010e41bc2fc8fab044206340d089d7109a435442e8ff0865f018c45584210fee5782196c06308aa149c191d06d00c6115411386f320f10b36196845700c611541668d59044a116c2b0824f0ec2447419191fe865b115c0318455059a1a0c6ac822520c20b5c3ab91ff06461bfc83342d789fe2862166c08708b6115422b82d70ad238fc03d82cd044e19745c742cd844a018c22a82d708ae38fc0a48c750ad20b348ff42d788aa115c71f849705ad0c8e03188ab098e12e422d84550f820d7216bc45b08aa14b4322845500c63574112852d23fe005400d808911560b5c4d78afb20e225b403184550dd241ca16bc4b900c6021c26384550d7641c435582e32e0a089e031822711550b363b0824e844f1fd44b6422580c6115422b8d5b0392125c6b041c980c6131c22a84bf0ee61dc4a8389f113f61b346b8413180c6115408fcc711ab9018e0438063026201fc1de40f785ba468a050c4dd2d5e514423e4063823e089407b80630ad60952031c0a100c60c8c4b3811f08b6115c428884d0ef605c4330865d06621fd48ff41718392199c33d89a2823f241c0b8845b08aa19143b18761010e005400f8457126501be502859d145d018e1de832d023e01bc11383bd010e0cbc11080a1059a018c196884707fe115c1a282e5079e1074222832922860b5a1a2c4c70972116c22a86c122390cbe03783bd0ace028400a801f065e1d8407f89c32862131c22d83c908550cbe1de811f065b159403742cd80de02841668a2f0aca0ef2166c0a100de1ddc0b883d9134e0d1433f8a24844f01bc2b0855f02e103ee89a827c80df021c263802101f601ba0aac3ff06ca20ec224406f80de089c16683ff002a006c00f84572326111419483610af101be2638021002a007c0aa813700de458c0834227810e088400f8015044e0402180c087098e12e417286c0859b02840438349059a21140b8890b131625ba16cc015003e04140aa9216859b0ef4043845508ae0b34167c07d09590b3605082cd108e0d22166c0a1002a007c0a8c1050ede131c26282ff0eb247fc3d183b702a1072640989a082ab005400f91c282a3005400f9664823f116c22b894b22e60952050c08708aa005400f8457077a054405081c9023e055440b8565095a452c492411f839202840a883bd0422591c337811f15f61594b6f411f814205440e482110432047c263802104f6021c263802105b20f6a10cc3010f32179a0e4c1c9023e0f4c043822105ce0d84af3844b065e11120e4c11f07a6021c1108219058a112c4dd82cd065e072457d42cd810e047c11083d304320b1422588410cc9086608f83d3010e08840928219089626ec4208afb0cc9) (ReplayFast.packedGroup 6 0x3e7408083d50a1a3e5cb7a8462888b1374222827f230e46642eb850d0be65ae2222d69511f25abc2f9955287cf3e3c222842503a60f9c21544579c36115603c86a887cf383c7c680791dda234c0bf83e6889b00544c44445888a3e3a224cfaf07aa3ed2222c42503a610ac7078f8d1f2a01e40c588d31dd910ae12b8e8e8853007407595d4884b296c7c54421922e11821f4d26907d11076498932884af0ffc14696bd06ca0a342008365051a095c14492cb05521a849ef96ef096e2a7a12bc3ff06ca095c146440185121de212bc02d27fe095c3768f9a87ff0a3406a836487db49d4a8b87c30a6217021f3c4b51e710f6ea3195a687b3445447b43d58d2a04221e9c7ad0c024774a9c43d18f4209ea1e7d2d92535093613d840704990f269bf8aee877b1a9caf343a9818e25021b2c1d31c1d0d86325927286bb1a6c53c4357a1aa5bba1a8c2932df22c0a1a6c015044a4e0486a43498ee658e21a2d6f31642460219ec3a524b90cbe14b8d50865b24449fc42cd91ee23ec47288692df64f620e9c2cd051a3e440e98e8f05f61bcc7cd935f04fe4f9426786950e123e7464a87b91f2a062c7c641d3859a0a347c884dd0932114c12a832d1dda0bec048803509a2336c02f829725fe2a9458081771f2e074c1678f94865b2ff414643238082438447295272bca4f62166c2cd05f50b5e2f981fa859b3e4414682d71d1e4d7c379870904fe3e6c7ce8c9505990c363fd83fa86034f3c5a642d785ae0bea17ec4c9218d0bee37f8f9885af0a3416b82970de61c247cd8c951f390b66b7a846485af0a341668f90859f15fcad385f50a750b3626e84991f2a3e3c3798709112e3e6c7ce95a70d2a3e5c08488571dd90a363868f8a84e31614a4042639fd618640fd41d399b6497c29781ad246a58d40e942578de63f5212ac6f31f3501fe00a84cf25fe526c15984fb2de64404580879522864fe419d8329066a164c03f424f831648da11fd0e121cd08b63e0931c844f190c8c0422589ee334a110c18d2ae9087e34d827c84330bec17e88528423092c8a14207802a2a120fdc7d309a6554c13f962f0bae132451c41f1838a13b40c0938c839307c410181ff03f62b020b8c761248105be146892e82a314347dc414d802a03b4019816f280607cc13892dc8263172c0e08ba6825f011c27493ad000a4e3a095c015280a4e048a040f786b650c2043cb8f221e53d2041c0151e7e5374403407f83de2d3203ec17900f74c5458b406f80de05e47ad406f9f423ce2031d39124c9008602984f30952121a00fc27d077e09da00dd35704ed005600a873d00c6021c00f86a7136e01ec00d80f7131625b40108a2102e21c0417189088043007c31a80148037005439e806f0036007c35389b70aca008203dc0150e7a01bc00d801f0d4e26dc03188ab107620cc2b18021802a0084512874d140d008600a87490e8e280200fc01b00c622ac00f8021106625b2010c01f002a1cf400d876f00c6131c25c845500421aec6b5822723fd007e00d876f00c622ac26384b908aa007c8408d6f15f61aec010c9070035007e00d84c70972008446a806308aa007a010c45500c619ac00d876f11562bec00fc6f320e1005600d80631156008400a8833108201ec4ef898b1175005600d806f00c622ac00a801f00fa01fc41d856502a101fe01089e500361dbc03780631156131425c845b08aa116422b85650ad61dec2ac85bf13b2277442689db0a06167489a876d0a26418c6b28d63139a24048ff878b10c2089c327865d13c101f600d857100dd00860378021069a0d3c1ec801b00de15c44b8402180fa006c10c806f010e131c010812b00fe020a095c01b00c622ac419898b081a01ec0b840f780360864304407b80361d4c10c876f00c622ac4db87c100f61adc11685ce80fb01f417f801b0ede1d648ff8785081a01bc03188ab08b611642b58559109a1084113913500de006c2b2856b0ab203dc3b6845b08ae197426284b90b7e018c22a812b20f241a46b6907f0a6e14e409785f520e504be50b89d10caa193c45b412b80de006c2b2856b0ab203dc3b6845b08ae197426284b90b7e15c403184550256194432686531aae4194831812f13a225dc4ff83e7021e5592097c06308aa115c2fa90608257131425c85bf0036018c22a8a2b142e280c374859d12ca41da07bc45b08ae197426284b90b7e018c22a8a1113fa282c506859d20c6194483c408381ee09f203ec06f0036005400f821e803701bc03188ab101a131c25c845508ae089400d812b026201f43b9812f0ada1aec424928f0aa61fd425691ff12d201842af873d0e962b1c0a6808312f6042c502408380fa1dcc25c84c7044a04ac35d80631156006c424845700de4a3c3fa8969025e15b44068455095a01842a9813123fe1cf43a58ac7084a020c3b38945229e1a144cb8819040d0536037812f0aa601f4041899f0d0a283a097c12b0036018c42888aa80fb04ac00d821100de018c455880d010e115422b8a291456278439f8351029a285c256876700c201f44a1897910b60824a58812f1326212c506414d842228a400d89e106a2018c455880d025628ac39f806f0aa628343b3893d22be0c342af8a0282630894353806308aa19aa095c22500c622ac35384550cd62bec09886f30255006e11280631156115c00d833d029a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54631881508c7f38bc31f8e2c8f271324564478f8fbe526a26ac4d50f0f5be49f142c380a20b0a3bcc8010dc51976590865c8d630bf4358477789ee132c35083d087d34ffc00982970d360fa4672476786de5bba3abcbfd1bd91d1e1b796ec8cef1bfc82846718c060202334c1a51b7518fe1ea8e32883b0f64ad3406991ca21ac03443c5808e1072001c6ff000606b426a803327c60f14a8c45c9835a444c26a803327d90f16b70800281eb573c065d525233e57aa050c2910d360f1453c4003892e17245fe85c9014203d4780800301aa4ab41628676800719a45fe80030dfe3c12049c293035617ba001c4dd08ea1344a30808128b600cc55293ff052e05dc0ca80cb11f211d4040860309a2137422986710126000c166863e8ce31bcc43184b30afa16043ab96bb1dd519a65fe8efa8c9b1bcc81245c9aa6e03d49bf870d1dee1bcc5778fe887ff1c347ee40f58dfe0ffc07a902287ff03d4019847509ae4dfc3268aa527fe0a5ca30819507fe1bcc7a78b1710fa23a42e4864b204a197615496ef21aa1b7a326c64d09ae4ba42b8464d81ea028480045e78dfe401207ac0f5008e11d42f392af0102580455696dd036a1bfc32e45e7aa6e03d605085e709ae11d436292cd01ea02022f3c0470de61a9c55f84d7015e00cc23a8571154a4ffca30819507fe5804b6e864d1962179c7a8865396024c022b8c0af024f00cc9bd819f0ae10286050812706471bfc81140a181421b1409382198e1a3f8a093c0a1024e086437f866a8433028409384750432095c040845d0dfe19c212bc19f2b590866a9b8127814211d426b92cd0d8a095c07a937f0de61c3436284d71dee0f9c7f440f589ba516c47b88e5008e2ab4b6e96012afe06d43868709024e3fac1ea8fe481431bfc10c876708ea194c02f8081014213747318db7112e1bcc38495872d5e42e485d90b50be613dc3fd80f51e564b0415982bf2d7a4a4c4a38fa481eb137444b96af0052010407a832310ca4a9210cc7670ca6028437f847501021374a2d88970432137423a808128b6225c22e80af0e8e011cb008e688ca7028423a87770ca6035c33490228eef067c050845d08ea12b426e876701ae5af43348a3b1fee060c7a98e2f2246225c3b7d5a720511d9e0509536861b1bfc71740a18066137423a84d726fe02846a580810ede1d9c9ff8297019637cc44b86f30e12561c7968f2f1e521a5497f84f706191d9e23a845d095a1d9c38686f315de41323b7c4751a960204050803309ba516c44b876f27fe032c6f5476f88ea352c04084dd28b6225caf140a1a6fe135c22e8475095a02bc0238d4b01022bacb0086f301421d9c14b876f1cca3e0401483bb162d1dbea4d92ff0c621d6c3b78e611efa06dc8c2476f87aa0bf43f2476781c2099c8938a6487a700cc55280e12989028602386f32c02135c22e84dd28b65b7444b80a11bfe381c2bc869509ee0f542158e0d0afa0f4a3acc19f25a11d5ea7183651dcd1d2e27c947c89331f34a88449189a2131a121c5912211049e7ae947b209d028602380a11c8e3d9c24c945f2c0206d4a3d907e8143180c02380910922512c05096c72c0223e447b876b036a06ec0df88dd21c22394872953b0486049c705947b1cd51d1e3018df71c8a5b1c24881b528f609aa3a0c02910a91cfe27d84ca8e7b13ec366c4cd0d991c9622689408db7162c22446d18cee3892367c69526311b362c284ca8d6f1a8425c46ab8fa62d6c46446898bae3fac20c8fda8d0f0cfc19c81eb2be91a0e30385fd217d19fe30385fd205919f60a180ed032e46e20bacb4b02e904862a281208cef3bec03c8fdc8ce3011c301900509225b1cb0096dd0cdf06d432e466b92823c1223bc6a109ee11dc2e6466988ba18dc22784ad1535066e570819b01c2447a332d66b27e62fc232ecf5328f640a232ac2b306910e5e286934c863713dca8491d084332ff46fb40f5a30a080407a412788a600a41cb8be30432049c18d46539fc61c1c811464f802250ea326cefb2dba2bac7a4463f95d6379a31ac4f7097e1732304c1b5297517b60c48b268bcf3d54815959715d5177626b869b21fd050609a83410282581a2ebc4152475174615e82768b9f4e8c09c45cd89ee541c87d842a8b4339d4023960119e613dc7554579831205f46ff457181c24c921b2c093288d0bf627b8476810302047c842fb85fa2b22040c2fb01020d922b7c28b192915b614a87c9293515ae2558143234e46e22b4c1b5053a4a822b3c4bf0b2d013e2ee85e3109d005600a804e8ac700543c34559802a22422aac0152d59046600a81188a9f005453a4249802a092229dc015220114e600a93888a6f0054ad24513802a3132285c01527ad132e00a91e8898f00549c044c5802a46ca25fc0150f2912e600a949688ef00549f8445b802a4eaa22bc01521e9112600a9102885700542654023802a008a1f3c0150d2a013427d9101057a3a5c96f91df03a72c8437041c78bc6020a040d2eb0dfe074c215828d0102115c7d8408183a6071c709828d07ce01e477786f31f661a5462884970d2a011c26e80810a0223dc8708cf32836130427b81b522a63ebc9948f3881033eb404085f50891071e248842b07ce071c3ef8444838f10ac146836500f2071c12a445999423f320e3c02f0056124477688d302ee071c384814301da) (ReplayFast.packedGroup 6 0x16842e0863501022b9444b85b08b83154c0018069004a3aac24b85c08c6b51142cf45b19d46133c32945a18aa6000c0348695092e137423a8dd50c6a0204a2d88f70b4201a400185b11ba918d62a9800300d20094755849726da170673a83d500d500960018069004a01ae3848eb0804b125cad388f711ca13742e08bd70ce6000c03484dd092e569c2e088971d4623dc4728bd70c96154c47d886921c21a5423a90f100d60094091852b0c7e020431a85a08c7f4a4473f94591cea18d638696f31d3d170603480031baa154c24b95a711ee438434a8069000611d42e08e750b42506c04081b5254e167a2e0c553092e569c47b88ef0afe17d426e87ca8b6301e42cfc70d1d3d154e034800308f31bcc75744558d360a3c67b4445a7f211aa1f6c6f30e1a3ada166c4cf2429098e269869505520a2c659958d293632543ad8b21047a2112084d4d504e632e207ac1cd299501a624b84750de60424013935f27ca09fc2e1806901ea32140c0808104c60fb4267869529364bfc3ad863b059a569c2958037027e4a4431a8f5087db11d408480f5190a02049f28181004e125c37f82cd103e1dba167d4831e89098ea418f5481eb01a408493e50b8605dc9af827f0de611d413184cf088a1a541f6949b25fe03d468f8709204e1ee43e08ff327f2061407791bb010103d69af827f099e4bfc31d949b0eb61c349f285c300c211d43c787c7162a0b3c0c2808124fa03d21f6c70d27ca170c0bb8d031fc6148c92f923508d218ec26083ed24ed111626793e50b8605dc69990250a46497c91a863d0c7648042e083ed8aa64cfa131c06902124f942e1817726be09fc13195370dfe1c248118d2d2062133430c83ed224a1c842d8925c859f1334684925e84c71bcc37f902e80d304249f28027092e137423a8263190a060404082cd0a02569c2cf82cf00d22f82167cf492246400a131c10926be09fc01386f3092e137416782630e120b3428085f3088a1a5422a8c512002409c5b786310e8a01a646d806911c5115626e84970de60b3c3848109004e0b3428085f3088a098c9f2817726be09fc020847508aa0614040813f023611dc80090271e020eec2219637283511de26985271b8603d222ac8431fe51116803902503f640ca131c2cf0e1a098c7f142cf82124f9423a95370dfe1c24802902320621aa430c8839010206149dd8ff682131bcc047849709ba114c22284550b8611e40848e310dfe38bc26786950c7e09fca4d92ff0eb618ec3848e330f72388c0c58477059e38b231fc6f3021238c437f8e2f0d2a1114267847908aa170c24b84dd08ea1c2471987b91c46062c04d886f11f2569ca2d8e2d0c7e2064040410988aa111425584790de64ebc38486ff00f212ac24b84750e3640bc7829031008e042481485f52c02020406c88168b372c5c7a74479888a170c23c8c591c561bfc3848e2f2d6e38ca23cc44524da12ac37f93af2045115622295e309564ebca9b4445892e11d442487f108f209fc36886ff08aa1114b2d80810f0a234cb6d817703161c242cd8e231c6618fc5b796f50c621d122cdc14901b2166c69b8f571ff600bc05392910abe5aa23c2c27f023637ac333c0d9107d11163f888490da21bfc22a8445092e11d44148e2b008e234c0bb8709204e0f5481096010102166e30f923288f31fc42e184451092023c24b84dd08a611d4368802b0dfe54a48cc918708aa1c24436887110de0b842f9800d11ca237c47c88290e8a569ca25859b0c62199c31988370102217c23e847903b213dc40d80490a6a1db48768f0901b2534c3c2878d0f22515cb5087fb070a2a3a368c7f1058a1114424849708ea1b448008e25008e1bfc22a870920120f5480196012b4e020447b966f254d1fc638488492a6e1a54222849708ea1fc413f83ff0ff21c347f18e211fd6596c3ea8b6f01020bd431881430876068430f8745046e236c0668cf31ded1fe613f84750e1a3f8c7ed965b0316020446987f91ded1fc6222849709ba11d41ff802b0e1a54a48cc8fe31c420b842fa86031dee1fc47f244458e12217437f845510921a54628849710d611143e98e331ff601e478488d302fe12d47ab486b90ba1bfc22a8849058a125c23a86d12012011c1ea87d32006580499a808088ab401422a8e2e90bb579c131c70904c5216e15b801e84c7125c26e870d04c63f72425c61922ad2126379849709ba11d48038e3100562124812944f0102052438687091fd240cc03c80d90c3e110c783823702ee234a424c6f30dfe40bc24b84450fa65732422c2a92dde18d4b7847d78fae45fa421c695192a31447fd42bf81a20afa420d1ef1fed20fe154828b24ba5bbc1778b21085a110c88686df09ee1e7c403483b81b205248d842bfa3ca472c6d882bf09f6073400c862287030a2c1c0483981a2365241bcf0300f238b2414cf0100f238aa40fd1231ea5206e716881983b237aa1c0c0d1075a4604153801905de030405e843705ea07349b7435585160e041aa48178c3e2a62409c7ed28652016b15891a8ff313ec34a82bd12361744b7690d500321ad23fbc4b509a63e9c6a680f48fe34db404047e9a32a569a3e5c04d19ad1efe43684f7008e438447280b528360a740da86e1253e498a3ddc44d20051e8e0da92a28f43062cb5247958d2a2b222b4c04721c2239405a85692835)) (q (ReplayFast.packedGroup 6 0x49841488c951e9a3e4c80f817b26810b8614c8c60811b07040464035806a0b8400a83459f4e0cb630d8476862f3d349949018806b00d49b582e1806a0054170800324da3ffa170c035002a00ac00184751f2648a41708eff271e12d47a642e18006345c006802b09a6166429d87250b1640647a684e520ae05e45b8886d2b8a476400390dd11ca560431c863308f61c543c888ec806b0b8401a42ff8c36134c63181a3027e0c0c29382ff24fe12b493b8469252d0b8600182e11c510c0e30d933518c604fc29387d32c3d0b8600a8303012a0b840718015000634547c982671a323ffc36796b72d82175c2258a62860712540019255265a219c13f82812d2a1f7c7f842e1802a000c7d38ff105024cb211fc23f10d9069629683110209056ea7595291f5503f60ed89348177106c302820e80eb13ec0da80bb1026176a00ac0150006405a00ac00308ea01d4023815b0b8600540d280fd062e03fe7148f4d2032009c0f840fd899e4c042e180fd031a1a54001880b09ba21b443280ed006e133c7148d19004e475c9c393fd012e09fc09181730316526c07f83c31fe103f62678539008e13a40018e291f2603f480c42db991251cc79c401582b601d40d2801505b6000c170804709d2000c7538f931e9a0a5c0db817d06050c5e26793010d2a13dca8383fb0ffe0cb216dc00305b60b869898ea685b702bc5758ea6834b4bac0adc07508ea00540d282db1c7e000c0ad8fff00060b8418b81811e990c5e01580470d2a000c26e886511b61d149528e2885c300ac170892882b7000c0ad8e411f56061c973867327890b6e0d2801500ea11d433380031ffe056e02386950006124c0ad8ff1031624a48ec886d0c6233cc27b930504fe3e4c9b0901882b7124c34a8295062e4384679941b098213dc98281b50c62454c8ec82db02b50c5e001886d29b63e4a0d2c015034a194c0e9c4d728c106960e9801500ea011c27480af0006069475f8fab052e0f4c57581771ec606dc181c767079d069623a81d31c7e005403a8695034a135c14b935925fd0b6e023800327362c5c7ba41a5808e000c6ed8e950052069443288db20b1074e00a80030d8a3a9a0d2c04700064384679939b09ee3b420b1c18f07d104ae0d2937880ff06dc1e74077851601fa00ac003002a3f8203ac015000600d41a28efe806b000c7f040158006405c00a8077006a133c03a80af058a4dec99292e9192101de03a82c50ca6005402380af0d2a000c03b8ff10502062c996809b10da4384872829d25d6037413386cf146e1c2c72f87951cb24e6c9948e15031a380a03bc28f0606133c16280031a3200dc97493af00e21b3c714848f2c7500560019017000604ac00a4073805e03b40c6935b01fe0d64119401580ea0b1400a8653015e000c03b80731fe23ffc140818b013600ac1704073800601cc7ff4077800611d425680dd0f4501ce0018d1900560c0c14780470d2a050c01780711e9a50040c0812f03e221b4ae291d91f2640642868631034213dc30a8bd928320c5a038c8ad0c1e0df42c8852d0f1900560018475002a38fc2ee86311ffe17047144015805a135c34a80770522033c2ee932526f6526c6e5875b0c8a362c00d87e50e5218943148981002a058c15b80230f0201c40398b8e80ef135c34a82992daa1afca4d83c7074d01d603a81d30d4e0f24001849b25d637c403b8e5683a71f2c03a412b89263ffa03ac0031dfe01d497586a70792000c23a81d300ee4cb472b4077899e14ec34a84fb2a0e11d400181d3058a1b3c133932d18ce246c15e879d0dc22c842e8827d051e10149248ff125be04ac344816503160b6c3c08af680eb1a9c1e4800308ea3bfc0e9932d1c52405c00186a707923bfc27d869508ea013448d82bd26d652ec8d686e10c122c843fd87f50ba209f4147949d022e3fc41f3802303161ae403a8077284e2b5a0e9c4fb0d2a09fc15e81d32b191f2e24980031ffd1e8e13386cf14c9182677f901f202e3ffc7c994db030e181420d887311421824107478f9b961cd639a85970e4619123c6c7230626165c0768197020d1e1639a842a8edf03b40114721906a52621e4c3c90c7d1a269fe842a87930f24001901a87930f2432944179fe21a2420b8f9e868b11d41a246cf8d9e38a2368c76702b11b3e12e8fe08d53097474f465380063a9a03fd6f302361dcc03f463f80063bfa31ac029284a119230ec335228610222e0c029257a48f22d8c6190fad16962698695192a13ec946853a8a631a6429845a1899a131a2a9c52b0286040a288c187030a416a26ed0e119e6506c26087a2892f1a5436e44618c72144423043d58a521ffc2c742d989a61b3a034c5f50b4900963c0884e8007000c034956b000601a46418c81092e11d40128ea905b2020426e86f31d5e1a541ea8eab0e123ac498d86310e825adc75144dd88ea0b640408069000600947548dd50aa60f5475585fd0e1a3a7c03c8e7503825b1c9368ea287ab01a40018025089a3aa216cc0690006009475484970de63abc34a84dd1cea16846ea87091d620f5498d8eab0c6216c4751802905b116c66418c812d6d16860018069004a3aa438687091d3e3ac406c861d088644aa26ec00300d21bcc7578695004a3aa423a870d0e123a7c75896f312be084498d4025800601a46418c8109ba11d42a980251d56) (q (ReplayFast.packedGroup 6 0x123cad3417189523d84903805d04ca151c19381ef29750506166822d02e21c4414681410d8a00b46a9895d089a3fc42be8f4d1dfe40647f0817b036e13b42d383a6828305c42268141059a1d1c1668171053313cc0c7c56f08ed05c61169017059a502c17382cd0d2a0ac426b927b0afa1b140b8845d051a08b414c8ff11e9a3bfc7f0818f20310b9e53b82b1845a405c166940b02e20a3411682cd09e63a9c77f901900560f64a394171845a0b340b8851d1ffd063e0be81b709da17e42d3834a82e308b41ff8fff059a014c0b887b5056105c616684cf2b12014c2539207028206cc2a8822d1fe20b3427984a7090a014c90384cf2b7e18ecac4803102824b8cafd80df031e0b8c17396e529360e343cc817087ff08b416684f30d2a0d547ff43d990da12a4ac5435580a6133c3da83d9268d0a360a08f93045b0b340a083550d8a00b41ff828d045a1c446a9844d1dda127477b8f031dca3be426f85fd083908b60a082cd06aa0ffc1468eed0d2a135c93d857d0d8a08b477b940b093a117414c8ef91e023c0c772860309be10760dc841c845b00b436284d7045a14e477b8f03093a17f4ac388f911fe3be478091f1114610540c495c3241a084a2d3c89d1136223c87094e8883b5154a36428d851a0b3420e871106aa11340168d5307fe1b1438685a68cff06dc0e08f508b4f3f6c7f2849d2b0e23dc7a2817b22290a360a083550d8a0a3214cc4d70531107620e83ff06aa1b1433f870d0e490a6614c85a68e4b3f8c24e96dd1e8910761ff82cd06aa050433f940b1e7212740168f951f2e4ad420e467f94ee0d522d3c69524f61e3c81a43ff859a0d5428e86c507fd14762538b2887b356fc253848527f90d5616681410a3a0d541ec85a70e223bb4772849d02f20fa61f485c08b4f0d5473a43d98b4e0d5628e844d07b20d54166851d0e221c942698695093a2ad424e84e30e9e06dc0bc873307d219fca9c474f89c63d1c7a8818503821cccac3472587b20d54166851d0e22050479c84d30d2a127455a8f971f1a05fc339cac512510f6628e844d02820b3428e871106aa07b4747849d07b2255c06f8eab038212a452743d9893a3aac73f8ea12b0e05ec1ec43558a3a11341aa4639800e4e321aac2cd09e6147431c872502820d543a7848f090a017402992070d4e2afc32985470ce6037a3a7c71109c6400c7a481c12b0e05e439947258a3a1134166851d0c721c94166851d0282255c3a3c0df0ca51c96388872524da3a0c0bd8eb88e4b1c449368e831d823ae40db85fd222a226ca3683c91d6615bc762463982820b3428e93db1f1d1476166940b0c7214740a08eed0e4a3c04a6d886f11f21274b3a47258a3a39d2329c053287118e628e85a786aa3bea28ec2cd28160b3428e85a70ca63aa439284e30d4e2afc2798053093a12a41cc9207090a150481081c12cb2561c3998f4f02ee18e2392c2cd2816169c28e86531d521ae624e86b911f21b7eac390208d7321bc49481851fe5194e2d3851d059a2b6c3294673855211dc669828b0ffa1d3a333c02f0edd194e27984a9093a560c47b958b1d5518e6017814301da0df4a20461da8e6513c436848f2b15169e166940b0b4e40041aac2cd00a612a4903854709e612141cc86a7157e050426795892b7e14a43b0855125c657ec06f82dd06aa43022d3c51d059a13cc02984a9240e14d42d3818717b6184696390028b4f4b1c751451d859a502c0a08f950c2214740a08e8f1f2e127401595a711f2296c43785a71f1518463538abf0a3a0ac40a08f8e85630b340a082b08b4f47bc16d42b189e612a42428053240e133cac482b10aa2037c971451d82821a9c55f82cd09e61a5466d8f951d1e3e5c7c685f5031614747c7849d0fd224a228ec57f099e562428e850d1e72294c2d3456d894e4eba28ec4cf0d1256fa234cb0b2a950d26b818854864b181c2fe9098859b005480582cd05eb005421642ef882a3a1a166c6a7157e0aa414596ef06924cdc590823d221a1b7c27b82f5260a1e7c8a087cd0c8a0bbc9fc42c78c625292158c4cf059a0bbc2b693f8845b00b41634141a64e11a425487f708d2014c25492070a8e13cc242805d045a0ac419281408563170c06c829505621842116c46900a612a490385410a8e01741cc940b0a3a4bac7f8861d1ffe0c941168ea7202e407c7f09019050234f2314c22302050c9619282651ec1187602984a9240e15042a384f30732502c2e1822d08ed0ac615890c0813f027c2244141a8160502304c181158a50022ebc30f04c905067b081a1290e09941938435233e05042a591668ba30a743a345c18e123c2228ec4690d4e2afc029928309520e6490385470a8208b420f44dd9fc60a047f9441f8e1a107a116c4f3090a017430f91b5045a0d1a23bc28b2dde45046694469802a402c00a8667085b1c347ef441b89be138c78c42ef806212ac28e8b3685630ac421682ee87f70524a6443e985b23254318827f12f901a63d2806887cf1a5427b822b085504860ea812087a7372c30e880707f5063e13080f724de2aaa055c24904c90286269858b0a7500d626b8291006a063c055403589ae028200ac0350b8611d41318014879317fc6cd407f89d2011c03f43c5878a4454002930e878f060c7424035802a00d4b70865283631a5415e81b115dd0e9e0168d531fe2) (ReplayFast.packedGroup 6 0x5c63538abf04c503d667f84f30d2a33c499840b3a7f21c4a03ac44d053101ae27986952a0e134c02c96f3056614ec8e4865722de161c289925726620e543aa86c105ca18644284069814201a400a8e272bc601ac9638e2480d713cc6ea8e2b005601ac03a8deb07fe383c24e85f50afe137c01586952a72465c47c88f704fe21bc46e82e7191211940da8dfd00ef18c481a92a280eb15fc2fa849d00ed01ae6ea84f31c561a9c55f86951c5a01ac6f58543093a59747079123027e18546fe81812b8a14342bb87091c660c243fd879528ae1e0424b81d504a501ae7168dd5005638ac24e817080d301a4754807500d6086400a900d014202cc800838d002a4034279847681674084780803b004e13cc34a849f0b1e58041dd827f1f2a2fec63d9459053a06d47a794330dc2196c0599141044102ce24f87fd08860bac12c93c5147a05dc31883d90e421af2035c0691a3e005480686a7157e01ac193900080d701a403a8f0100763aa401383bb17f60a743ca806a80eb01a47548015201a01d410c85cb0946016401384f30d2a0acc8e5916f28663e540da87ed01ce17f4ac385391e9e23e42be88dd268e400423286b925e218c4b50914080eb01a400a900d0142408453e80692042215c035c709204d01a6050801500d23a9403a8e7500d602cc74f80dd01ea3a8c133825d09460e7207ac5f509c600a424f954311f621a43549504816713cc64186a7157e1a540598ea3099e128cad388f721c2516473f8689196502ce2fa85cb0076138c014849f01ea50acaa1840f2c0239fc0da88f702463a3c8709527053a08840c69433083a4502035c0151d4a3aac73a8c830d4e2afc03583271d4501ae01d80290776549c14e879500d501d603480151d4a128c03a85f50afe167c03bc4f3056645bca1981b50fda14e203ac01500d23a940508eab14fa3aac42b806a80d301d417a801500ea01dc77e80b31ffa128c271803b004e08ac80780fb010207c47a585f5099e465ca9c8b2d04fe23e40918037293647c403492908457133c34a84571e96332443690e117f60a743ca8709202902ce77e803b09c6343468880270d2a117424f858f2cba0eec19b827f010202cc09f924d199206d40bb8f4b254610742c884c107a640d203bc075002a08ac00a8ffd0d4e2afc03b422b89f60acca1987ed004e127c115900f09be17d42bf853928ee06d48f280808457215ca22901501021804a39818710e621bc8ec910711f25a9c16382951fdd01d603a822b0562137c25195a728ee23e44378cc90e1a0b3a158c70d05621a9c55f8d0305d90b3e7ee82cf1f150bb61938fdc845701d427980270d4e2afc0508695045612642e584df0bea128cad3919711f223dc47d827f10de4384434924d1992062c2b78bfb2a0a0a7412c82ed28660bac06d8443086e230c9a38fec8adf1a54a838efb1dca133c34492fe893301d424c8cf509e61a54a8386a7157e0c9c3849008893301d4308422b89e60acc8b79433036a1fb4251822b0bea15fc29c422b8e12184442b851d099e402203ac027093e01d411584df0bea569c8cb88f904fe21bc46e924d08ca062c318820516de107a115c56f0562126413f84f30d4e2afc34a841f0ff6541c11586748933163c65284990b8115be0508a7d05631c347f24075893e009c2b782b109be17d42bf95a728ee465c47c88f711f609fc43788dd11de21a49268cc917c6119403a81770316143431890350d7a16bc01d92a48b5f3bb47728ef9027e52dc978456f893e13cc34a9507001a009c3538abf014205c42b784e3007659741dd8bfb01660a740da879528661b84400865b0b1e09fc57480db0b5e493466481770316150c30a813329a608cc21b8f468b5f0cdc3848d348b1f00ec24f93630cf64ce22b7ccf50b81126627987fb092e195c24f80270d4e2afc8eb887111be150c488861308ca4b842c7873b0c6212620b8c05910ae0acc8e5916f03c60b6c0e8887310de441c47c87091f3a180c0b842b1893e003427980271a4a0ac478184e3007659741dd83371f2e2fec059813f249a332414e81b502ee3d44a19841d228255d2158c49f004e01648e582b11f2d1476279851c8a73137c8bc85008a3b0acc29d916f0bc650ca034c50d00d110762218cb487ff138c30e43d98466535c175417182e247621d3c1810b02223203ac0590566472403a916e873b12945324399a7f22d721c6c4cf09e61a9c55f86950f720d5626786952a0e334c14596ef19661a2486a4327970e1294007839c85cf138c87088ef1512544a166c18322290ac63019473030e21cc43791d9220e23e40b8c28b058d050601d80fa81eb07142fa942a81430504063814100f213ec35382cd19fe0284128895d0b0e12a41cc8f6102860174289826506b656bc2d79368814303d40a082cd014207dc026807902e1028617382b101ea0b34050814100f203b480b94db10e6441c19393c320310c9e01789210a1a12a47b08143020a01748f34171a81605c2173c0a11d4d0ac616680a10ada3ffa07ac0a102824dac7c940a18282031c00a81410e1a01e47ef8e9f01423d142b68fdd093a03d42268fe526d63e2c0bc94e12b0d03d603c8fdd00563f8ca0584a91fca137c6a6944f1f15028603c84fb0d2a03d405083551f163f8c7ee802b093a513c26f940b1fc90a3652080be845b)))) (q (q (ReplayFast.packedGroup 6 0xac5d54251a0ea54a476b422b905620c46024219843230e44168c008433209c412882117fd020e041843d20e908560158cde840b14b408141f183c258420d8c77518a9069e0d383912a79069e540839b150d063e5498815152d05ce02c817318d9059e58e95690bca2cea0abc15702ce0e3c1cf8a80824f049c7f841478816101c3714127a9120f1c767411b8946127471b410f8ff6185c42740a195ee1a145a84083894612747244077a22e109c3c18821180d01ae58e8b19240d012e0258458802b00549bf806b014200541488aef00ee046c04f406b802a01ac34a82e10142005403580830d2a316c26b917b028e00540d8806a8107170c093406b802a4dfc00a806b002a4dfc00a85c309ae13cc14b949b097e4bfc8bd8083021e0d5439a41738a9a12320a3c58909ae0a441e88ce5002603840d3937a824f135c8bd84f3089a1a5414b949b2a0e325492b86572519020e26b869509ee10ac17e82972a0e020a08dc65d24b9043e00a80ff852e01d2054c1db100217aa035c06b0142049a04fc03309ae46a464880a881070f9c35f915d1a3501de53b801480eb00cc0ca91a880d72bbc00a40698c0655da00ac0a1002a01a48058ea71c5213cc01380770e223d340358eff007601d43ef808301fe346404e89291ffe027c224408390da4384285831680eb02840348e2900d63bfc01d80751d4e3f8400a900b00ee1c447a680271fe2321c43690e1089a0c5a035c0691d4e005480580770e223d34035808301ff05e47d38f92810701dc034801520161a9c12880ff01063ffa07fc07709a614ec2be8069014201d400a900b0d9e3a9c71487111e9a12848be888c80d701a400a900b00d601da03ac069002a402c03a807780d200548058077258e3ffa03bc069014201dc087869501fe3bfc06e8e2900763a9c7f09017004e346435382510d9e099c10a84a125f6219c9e285a310de060453491d71e9a1f6c13f860e81ff01a475380a11c5201dc80b8015201613cc36784a101fe24a4436887121ba21a48e28007057a45bc10c81b529ce3d3207fc0691d4e00548058059202e061c0c08f931e9a073474b4077821e01a480b8ea7014238a400a900b09e6346435382510d2a0a5403b8fff099e4bfc3dc949b0d12046c77f803b064e03fa08dc4f3056614748b794330816526203bc0a100d238a4250806902363bfc0508e29021e0a547539017004e34643538251031e05dc0c381811f263d3421b80ed2246051c80c84ed00ee0964175829d055a46fc43d88dd08ca2f84318850d206a1af40b983c30266040a03bc03b175a18d40da8076831f01a408782951d4e405c68c801520161a9c1288695125247644398631220e5a8435e901f0f4a1f6c3e491fb2032150c488873b0cae18bc00c91ec8237043c14a8069202e005480584f3014238a47538d190d4e094415996f3023645bca1986571f261284205818723b218c435e87db0f9259c458d410f80d23a9c80b80a11c52009c7f8818b021e025c436887121c221a41028fff0d9e07c477f818f2a0907c603480a11fc2005480586cf04ce133c279805903e1081603490171d4e3fc40c580a11c52009c087809710e221a41028eff042b38a436784a12a09081603490171d4e3fc40c580a1021e3f8400a900b00b21b3c13382052359043e0348015201613cc3538251021e0d547ff418f814201a4714803b1a32005480586a704a2123c0c78327062d043e03490171d4e3fc40c580a11c52009c087809710e2237c4348eff094254149c3846517c2096409186310a1a0a2c154925d05d61af46a483a4821f01a4753818b014238a40138015201613cc6898d1700b20acc8e590d328663e4c0da87ed012e21b443988ef1142441c09c901f10ae40642bf95a10bf2437c3d387b10bb2083410785350a06043c1d195550a7a4b1c247890d1ffe494c31988f2816729ac536838914dd027e13f83df161d020e269853b0b0e162467f80b280d7134c90180a100d6038c279809f089a134c15e808280d7170c035408389e645bca1981d70105081615e8e9701c6086c10a820483e3480c15e8e9701c64c2c573821b03e1086602c94a30d6a038a102cae703e30b2c576418f899e13cc34a95070d124d1c35d846f08d6003c3ae84890cae33720b8c059239503d63d68139083206d4a8a83b080d3005407a806902e210b207ac0f50432167a07ac069014203d4af180a109e61a9c55f8957031e0d54712418f81421a9c55f806b1bd61c446fe89571c4605fc494886d222a113471640f580d2063c07a84f30d2a541c3868fdd0d4e2afc0f8841e81eb01a40c787110d2a03d425184d3156a08143868f451dee05fc2c78ab923b103d625186a7157e113467f84f309a61a5407a86310e8a238c43b952904fe1b042d2865724ad063e279822b04fe255c26996ef069a063a115c4f30d2a541c3538abf00d6475c43690e104c60a645fd829d0dc2195c11542998d4e2afc38481f11e11098e13186a7157e01ac3888efb1e9251643dd42638d4e2afc035895709461c4427984d30d2a1174131827f29364bfc3ec86310c8a1d148ec862511b61b84870829d17f63b940bf8ef884c71a9c55f806b12ae128c388858f1dca3be40bf83e884a707040c283c8845713cc269869522f64cc431e9200843301d403441f185b218f431d920112b9) (ReplayFast.packedGroup 6 0xe9412380ef0d2e030439d87c1073d0336017861f029200541e68231046e052c218926525624c84247937d236a07d41238953096e130c0669039039f1bd483940cd9d4e033413f8ab2819b08544be850d0c62040cab186ba811301cc00a80cd078a05dc0d08ff10112073a1e2c0730c3e033400a81cb08761f544269309051e0f8a0e5cff1024e072c0e7d0391d7e41847b18f1305020f120e5c1270113107c04490b71d6a3b54a048ec6811324a443690e1222a3d647b591511ef101ce00a80731b4e1bd469f407381da0634017814900e653240a5935a80e7313c30f8149039e575c076802f2d220054039821b03964c341af856524ca0d040448245004501ceb10807288231c6404d43f7891240fa022c4ed0bf215fc5f8804512261a34a064045838215fc5f881891226246487088ef281a228c9cd8043016e176c347820f008a52bc1fb8410892f034c0cf813b16cd122e95286b28913208c329447780063f7a237c773091511a624d94b488b3127c933444d99fe356a21ec5b310da4e4a216cde90372379a213c0031ced07ce8909403026a07ca20fc63f1e2d106e2519600881f4f342dd43f38c3e0fca1ffc4ed02810fce0c6823087d7000c80843e98bea17f47e44141804e05021f3c00320190f660018ea487a75554afe916e87a306848dd43cb80a6141c282879b00450f1e14d8a60849f062c82a824e878715fc0c385f9166508468a1821107e50eee294857a80230074008436b8006403a197c61927750cb644082ec85f31294aaa42f38de21c241144263899e4bba0e4d2c70101031e27793e8810f005404387090de242aa043c087101a0f2a043c087065e031a0b6d6d312b1031e00a870905e6021c17c8ce31fe21bc420c85ff1daa0614494887311423a1c0da81b92b823de2043c2f30bfe1c2400d880d002a18840438ff1083207240b6844b065a06243d682632d4a300426b89131232458447288a3180630ec3f787530fca12fc26d836b1e4a13d484683bb018e39721ddc495296a174c1e4436b83820f22196d0a50df2410a131c4190bfe20342bf87ad1802458460187ef065a3b520b6c1c905e61c240438ff10832006c40686210bfe005413184d7052e1da40b690a50fde300c5fe8f21038211a45bb416d852e203400a84d70ed211447f884190bfe15fc0c496a5122605b43f784eb143a300c42f86cb179a0b7c558416d83121b1400a8e5d02da2ff4792426383920bcc38480871fe21bc42ff8015214a3b542bf81890f5a098a0e4c7091ffd05b60e095a327460f22043d37f0e120bcc00d836b002a0eec406862102da13ac3f785ff0df2410c1478eb50afe061c00a8087123a17542ed8535036a06e47ac819728fe28fa0b6c5ff002a4294824857f26fe3b540c3832d29b61e9443988a12c6202ec63e8f79036a048c0cb80ed22a607240b683b91a350eee81c86f920e50dae9bf82f905e61c24378801506d60a542ff90a51daa15fc015818707763c9403c8e5d28ea2eac43987a5104e228468d820f036a06e48a98f78877713b40e094bf12510dae2ff87ef101e429476a857f065b00ac5d742f98e1200541e142f380361c247c942c799fe363a158c4d3005654a4494827f02ee1af468d9558844758f400e82f8810f21bc494401b810e1be4111801b1fc1088e37b808683a7000c713408784521c3c00a8fe900370e040e986f9003501de753901700ee18247a6401b8036021c7f041d38452021e00d86f7002a021a0d4c003209a4104a4386091eb9021e3878fe880ef0a3c34d94ee8037074c00d832d09a61f7c0d482951a364b5a00dc01b00ee00543788ed4803701dc80c80770446006c7f890170056021a119c7ad058d08a600a901c84473ffc03bc077002a1bdc06c8003043b194c809401b901a006a0c7c08f21c2217c36591be80ef203400d87091fe201dc71490191d4e405c014808783161eb41f54077a0da3afc158906f0f5a15fc1e382c68037005403b9161086e08cc61d818f0446087411482950fb6005434d8cc72832157c04395210036190c33c4233886e0a5403b914b227a44441b582f3077601dc14a8437227a0dac8a581a107ba08cc1bd919e877715843144077802a01dc1dd84cf052a572203bc077079700541ddc41f077501de00a8295086e1af46e5880300ee452cae343c7804e00ac72043c38de241ca0d8c1b129fe1232043c2dd010d0eee378870b20910e7e25b9224873b184cad942c189f60b043bc439b99fe58620e3c4c1038d01fe0be807e872b127c3a04391898e1dda1c7c6190d5501be04a806e871b063445f43198e720c6217cc73105f104662888cfa8023004408c4035949600d215fd285057d0e2626483d08663134c6da42e786620b9a1aac5272c4d0d363b690ec864f126c33643198e560f2a18bc61316710be6393924485eb0cd418c405180a21562176c0910aad0b9e19d8aa285c3062c57142d9894e0be2167c41b211213b478b42c783162eaa15ec0811f6d046628481190a91012e02582bd058e42847df42cb89e6014c0d884a900ba56c20a3c147100217c2115c8250455069e279805d090a069a025c04b2d963f12163c5ff0bee3ef215ec607194217ec7e342b1a0da17dc83742ad88064f2214cc53517b5069e58c94170681063e0c7882d103a2aea059c1a7016501ae02e806a84c7)) (q (ReplayFast.packedGroup 6 0x8c479a8003258e07e2118c0151cf6128c00a8ca901523cc4ad388f910de00dc09f852b19924a4477441f5850a093a054c4a500ba13cc30a8543257e02a432b813307aa56120e4c20501b61bfc0fa8231048e07247ea4247802a3e62118c23109c65334123424ba58e42f2123c0031d9608de9638ede8463138ca6680150c0600ec0018ec9094a128cb008a991dba184c3848ee083eb000c0fa81f90462180c00181f9002a39eca3a886f11f2005425284a30e12569c54c8f370c263cc210bc5430c2615ca102d2b3040a1bfc11b8216848b4b1c7ea42378c0608dc27196dd27d2123c43d8acf23e20e5a11bc003163e07e2118d2c71e6908a667a8f36842f2c7c0404215894a2b3c86884d1257e0bf46bb420589a2170c37f8205000608546be8f6e842b000c26880151afa3db2102cae100062c7c04081f900760814575909a840b134400a8ff71b12062495d850d0a6614849fa845b212907e678e80151e3507d677880151de5059614496ef0f0e059426541d789ea01642a385430519058e2bf940c825704ac26b816326f1072e113957083530a2cb764167836a0bea0a5c0150bcd052637985e7002a401a084c04d03c6042433340d3831217e4069412187f20ff48f040fd8b2235ca069c1c10aba5bda03bc4df00ed0336a5c93428113000c8314073a1c647d2012c0031df9006e00d95e70ada01ca00dd5e700e60094a05801a80e701cc23b8fe100e7579c97580732bce009400d936d002a107c80e8fff201648a4a0440738e1e0092016c7e706fa1f82012c025000600b4066801500e6502c04440cd805a009403980cd0006502c81f40cd8dfe009201ac1810742001431c402d8e1a009601280d3006a009403980cd24c2429c85880d3005a448c0cf8f7b23123fc43f391af03062912066c02501a600b48c4802500e6052430b80d3005a486c5419119224604840cf849703b612dc25e91d3046e052c05291b52562091c122827d105e4dbca539251108d00967f080250dea08a2012c025019a411c3749048819b00940668ed30dd23b52066c0cd004a01cca05936d01fa1ba4791908b214649b4838918b281103f68578283215e4234852926d2c2e41ca066c025019a3fac85886ef216503360128073019a05dc07e8eb5034241248238ba1281640f4229936d1e16448c7ac85812d860bb207ec0cd034200940d48ff1019a05dc01280730502502c9b681671d250336066802500e61854a05936d2c8610ec8b381b501fa411c824903d1e163d64346845309ce072ca0d40fd80e6185421d9167036a590c012940b26da03f47698e791d8e3b5474284e923ea114c34681cb86ca21ea07ec0730c2a10ec8b381b52c86502c9b681cb01fa1bbc791908b1eee060420840fd9ef2060407e41cb8506406a07ed08d08223c92066c0730c2a05242e581f71fe203f475a818b1d6a411c5d080cc81fb009403986150292172c0fb81a901fa3fc2066c0610199059e0b3809a83533b4c3778ed482cf21b487086ef1e46454484540fd80c20a040c580cd85360332012c0fd00e61a840d48167004a236425c82170b7a33820d4c0fd00e6502c9b68feb2162429c8478ed71e4e0a0c93684e90f7e09420b3c6a109ee502c9b687fb126e2b240e58b3b057606a446c82712dc6059a0d4c9370ff618548518ecf2086365c8438f21024e06a41418a5f036a10420eac4e90ad1073e264839d2445059e0ea8615063613dc0b391b50f02043a0e5c6a10c2a0c6c27b940b0ff62b2421d86dd1676459c087866103aa1e0439b82b68353185418d87fb0d621104b25834081fb166401240cd960e2af4315860a804b01cc090802f0c2a0c6c27b81490d42009425592e90a560e4c25d896101fa03341a082b729ee092c37040cd805e0d7c1b48514804b01cc26c84f709960bf435081210c2a0c6c0a480cd03420f340e385cd035208f413b82b7086a0c3c8b380252bdd071e1898204835303340d083cd09ee132c17e86a10242185418d85cd047a09a40d4826f056e10d4187916707c200962f180250fc106a627b84cb0d4218547af8ac90dc60ee40e39166819b0bf435081210c2a0c6c27b940b02924db414d81f90722441411e85cd0a5a0e941888341056e0bd42044073abce4c9c03940b38006404a03bc4e32d3901ceaf392eb00e601dc25483032bcd01de0668eb1019a3fac3868073095235340668feb2bce41d48568f2700ee02ca066c0732bce005406683ed2bce01cc25481cb0606033400a81a90de640ea0d4c0cd002a12a46a686f31e1a06a482741cbabce01cc38680cd8c3e00540e59039019a411425483031fe23ad425490430316353478594870ce63d620e5c01503961bd476a41cb802a073c25483030c3e005405980cd88761f54428884d0ef64c241478d8b0d7902ce7f88281005612a400a8d4d290e026443686f51e4a3de485282cd215501ceaf380730e1a005400180898de64102039d5e7203e5bfc30f814900e602cc04490188167323c6628d611b3234fc5ad927f164a06043ea850d091e3fc414082148113022405981a107f502ce0448073005e187c0a480151fe2049c06681cb276245ac026826d046208d40eb930d088e15940fa8dcb29220e144268717016508c62208217110a02f20fac02f009a13149d8861f029208d40eb930d088e1dec3c08265020a) (q (ReplayFast.packedGroup 6 0x3f3cb74919a82cf000c040909509be51da027c5c30166009424f8015022e349c0b882bf0566000ca4f804f0102061c12882c90e123db484e8167074d013e2e180250166045c0b8849f002a349c15f84fb0566527c014845d19fe45bcab881b503c6196c53982db279e4764436887310de0d0c86e88a1220e23e4b74860328ee083c19084af081a20f441381591f124d4c027831682e3000c24f80151a4e527c848817103e209c426f90b483e3527c00a849f1a4e000c84882b322de58b427d81e72ae2196c9e785430e1242ec30992e1087e013e3c0804e822f02cc08ac0152ad502ce0f886ff004a07e408a86f3022e02cc0e5817389ea016442c83ad23020f6c20195dd0026190c9798173091a156ca618100822f1bcc1024115893e045437981171faa061c8e791d8822f000c942909a822b408c001900d04fa072c27a805910b20eb48c08403022e004c3218173091a151c2a08115277e07ba13ec003250a4032138c3e1068e550c47c886f04fa24a20fcc1f10dfe00947548271059a3abc0018ea509ea016427081cb1d32550c47b88ef1d5621648c081b50c86510c0fc41cb89ea072a166c1f100064a1475242718052127c76f84e104e23a6ca2d88f911ba2efc232427180064a1476441f1804a1bcc23c90251e0e34bc271803b13a6489c0da849f2cba3e6c6988709066e04fc819892902ee1072012c02506260094054c6f31fd1009601280a91c49052e94283d52bb60f6a054c02503a6009405491831c5502261668de2804b0094054814b03e2315c04441f1a36e0f9a0a5c02501522c7c62b9000804b09c41b6800303e2170c05480251ffa00540b883dd0dfe3ec483e84a301ce561c7b288f910de052c92643dd856645bc02c8003089a150c9e590c9279e150c8f690c920020f143ff82ad8c1a24449d491c70e7507c6138802506da000c00a80a90b860afc0f880810dfe424439e909501ce0f747b641f1857e005402c8cff094a3af402e82ad03e200dc29593a901da11c408287630c810f867e48f7f01ce42d2156c2b322de0ab426683e0855b0acc8b784a52aaa151caca81ef055a3e541f1886f11f2128c36f43e38a36475a0a5c18510810096138802502950c8e00a9004804b0db413880a906460f8c1f48081004a000c013801509c600ec37f84a30dd654e438496012cfe427484a94692ab90fa68c183e38646036c001900d1e02129402e83e304fe0aa457443e3802a1bfc5268fc886470c8c8c1802523060f8c13f82a90d4209dc00e80132be50f8e271927d099a000c00a91d710da438491386ff1eda071435b909486470054191436d815209c41b68ea287c34f9c00982b30e7e595c8ef91f326750f76266858b0e7d0db61b680150dfe0bfa1edc4f500b221648c0831d2d0e190cb3d81ee87ab13d442c83ad25be11221e6c7d3056d0f163069452877306d4340427184e21bcc803427184e20ee217fc0031d9109c617f80a923060eecaca8271051b1bcc85c427dad0634aa138c4cf09ea016442c928504fa09c414643bb8dd2409217fc2ff0773000c379901285ff02a417f8d0b0c990e5e00b888a86d7576c73d42ff81520e5c37f80031dfa0f9c01d836b05fe106c04042ff80060bfc808439781520e5a1cfc77508dd0e5e8c1864c87231bcc66a436da3063aa21b4c08d18f505262668148868f0fa485a41498a5e370a054c149015211da0a4c0a902923f72189c0152bcd060e0c481831e710c462678699269e1112181c3db28b105260548149002a57e20a4d2c70ced02a6054814903a50116381804485f7000c72942f590de223ca8f947285d71ba470442cd8dd2378213ec4f504fa21620a4c14901524b1c18642c78dfe3782118c08d085903360c88437050e0dec11883dd0ebe1f8435280cc85771bb46f042b78d365aaa054c6f301510a36146968703dd0a6e17182e506d903e6267863d01f10a3619d811d091a197cb67878484fb0eb496f95e884e30eb4136c16b2bd1093e39792c8849708f413b4245894a482a118c191233903e69ae868881530524054824f01f208c437f824517fa08da122c2452b2a09b412540f9849e02a40019355049e052405482310102000c33885c301f209be37f909a81f3000c163826d212e13e4001826d212e51d443b8187094646ac2868b5d122203e2136d47510de23e42519586849f052405486ff049d09a627d82b3018a099600c9656849f0acc00a8231049e0164acc82651d3609a4aca8edc84d3128c30184df2b0e23dc47784a507a509961598231049e0054132822d2b2a0054814422d8bea137c436886f11de23e411683d284cb009c2cc924d23ae0b6c695827f178d0946a3a8873114221d4465818700060acc27d801503c6164406280172956427482f8ff701ea09fc5f9424f802a0faa118c2bf040902f61539181003202f2102d285016507e626f85f52b71072626884bf16da043e8948412815305240fc80a90dfe02cc963902e8153072410286ff0b86005400180a92d6608c408790108463128c01384e3232e17d4814410f8c3e1294221834709e6121402e827f0552334c88682eb0fea20cc32b94d7077502a600a800309c602a46c48709213a110c3a18937021e3db43a98cc9039e21b4ad58ac8815313dc05484a50909081600a82052ad507e60a481c9040a170c00186ff03f2) (ReplayFast.packedGroup 6 0x37dc0008aac81ff052c03480ff0089028670e8a770dda386a022c229009e00940228e171bba00acb2a892910e2237c0fc80152a3a398a022c0690452052c027802508ba170c05080451c22375c6f6811b2cb90116050845d02c2005435084d908ae05a40a68c4b188e377c6f080451b9d05a66e9814d893a05320b0cdd5014212740f440a1800611740ec860302e6005435084fb09b2115c2659203116615f40c480a11bb207d472840a189f61b9c35082a710b207840b5816102d2113cb778f5f2d360b8c66e839b2cda1df4050417383b205cc15380030112536c0f38859045a078c73586e91cd1079e17d86e91ca105ce0018e27054e460400c874b02e507661538dd31c2202040c5885903c609f20c1c4e1289d01a60278229029600940f3825117fa0b3424e818304d607640348ccd05d61ecc2d4910711fa54e4b5142eb9c2237fcb6e8756859b09445fe818309ae127416681d99c2e381473081d911ee561a166c01500d2333412d88f923e216a43d282b684a3060c0d982510463036c0f68a350462386470381b71be909460c18251040909c617586e90d9239a2128c015075a0dbc001827104a2385c70282cd1cc90946247836f04a2247400182a700d209f417b8e6b05f6137c1e942f780d2123c15384e1059a381c1e98e00859b123c16683f10d923762166c8592aaa100c2a381ee84fb374c0408e19045a24a2138c25111f2096c70b95871cc1096e03495a72bee1402128c86f111e24a46e88ddf0e2a374a0f3c04f0452052c01281e704a212745fe826b051209f412d84f72dde4354669425b84e21c0c12d427d97fa33d413e4183830638e470b817b1c09060e0c185791c2109f613e86ed1cc909f6376827c84a3052c0f38251004909f66fc8e0b2dba3872138ce650dee399a12dce1f1bf65b74706425189ae0a2422e8cb3056e0d743ad935683cf08a40a5804f004a12740f38dd5005624e47318ff71c12386c2c08603289e08cc2708e7119ea39ba0f3ce7d036600540f38dfd03d23774127cdcf2dba374a0f4c6f31cca37e4b2e8e1c83cf0a2c00a84f9054e0eb48c08af1003a0064009823d018a07a40f38385000644ec12793991bb1093ea1795c482ff05fc6fe414d829a349a114c14b255e00940cec04f02960674102c49d04b507e63798e6483e337e488a8e6a83b3398488a8df2833b013c0a6c0150de638c20a5ce21009f013caf3804f01530054054412b8b0a134c1e286812cf2149c09540e780660654a3880a509760532038c07106f65402037c06f1251035e00a8fe8809f035c5fe804e817b1f4cb4986190d82346c5ad85bf0c4e14c2027c0d7009e0094014849f01ce005429b80bd0006052c4828117064a550c47c886f11ba119431883d91252061418f8fee82e321bc46e892908ca0614318831f1ff502f60a5808108ba0344153828b0d360bdc13b83ad017a006411e80c10982186c0b887df26dd05c626986c30b7e1494322414b802a052a073c025009e035c0b881d9093e07c40fc902901ce561c47c886f125206147fb819d1ea507e676e8bbf072907c60f88637072907c6a4f8eaa83b31bfc41c8f9882e300940b880032022527c1ec417181ae33fc0278ced02e207dc27c8025093e170c153885903d20764143824f0dfe0c5475691d903e2108c112823b0bca1ffc156830083e31bcc8e741d981ae21640f48cff009e33b42e181d9035e07c41538cff09f255c43218277097a1a8c306848283e306bc15384f90b0a595c265801d002608ec180830f086650b42dc83e483b3035c02781d9054e13e4ab88643078a435413a41d9adde43541e2417181ae00942e181d91f32527c7474167a1c20da206bc0d70512013c6a880d7809e009424f80d702ce349c00a807702e2036c0f881f90de63bccac385fd11f24664437827f12525a540c287df1e2107e600a86f31e6507c6014849f0076163c4e9827f244e2aa40da84650c625a4c0f895c106d107c600a86f30e1242fa0b8c49f068a349a0b3c04f2ad600541c8811789a60f3206bc04f004a035c24f8d270b8a0054b1140d78dfe013c06b81168257255487c411786d6109a06bc04f004a000c752803b09c6274c1dc922681670054757404f809e2ff4059802501ae045c37f80150052127c22e812b1e622c148cd412b802a1c24114411781ae02cc02780250dfe0054957803b093e04ac0b39601022d059e014849f03e104ae24f85cb022d035e059804f004a3c0401d8015093e035c95786ff0255035e01d84e3002a035c0b386ff1f923dfc4e993e882cf138c014849f28f606d45959227024621eca1a85ba81af005406b819f02ce408c24f910a82cf138c014849f11be237447d964d08b102ceb2280b3009e009424f803b255e059c37981f91fa20c0cad381711e7107e601d849f2dba560cb008f8502e323e453d88fa82cf009402780b3255e1bfc3798167093e2bac7cd96dd1ea9059e24f8fd52dba517ca1e8f86822f3e64b6e866f28bd02ce78080b3009e009408b803b093e3e54b00902082573f24b0090b481670094027811701661bfc8118f010006403401d84d71f2a274c9f4869b1ace3d3a08bc0d708ba1bfc09590228167138c2708f2c809f009424f85c30166005408b949f1a4e0acc0b882bf009e059c0fc9475045a40a20fcc49f002a527c01481f188ba))))) (q (q (q (ReplayFast.packedGroup 6 0x9fc47c96950fa605c2001c6f300be0054029907909a6000c043813c8007017c00a86f300a6000caed90688167009402f86c50de602ca06bc0d700bd05ae001805f002a0094a059012829b05340b540bd89a602f20b5c05f002a09520a6c02500360364001805f002a0094379821c827b0f348424081812a122202fc1fd00bd01b60db938c80bf02040fb80250dfe017c04a800307ee017c012816b128204f202fc6ff1fce020401286ff0cd600940a680d5000601b402f414d82d6127437f802502d60bfca058edd177e0d22040c02502d625040b7813d02de0094ab580d5029a0204012416f8dfe009400d8fa282d71bfc029900482d3014c80340818ca602020a6c257004904ee06c8d9480c7170c017806282374b2c54f96ee80bf1bfc808405380a60c4c02f406d8ca60092031c0d9086e08bc0d0813b03b6018caaf4053804a01e437f805f002a3c14036802502d2014c253839f00be481cb728031022a046a036c02502d2129c02f84f3002a014c903853502d601b40a685990dfe34ac1238bdb281640a20b5c02501b24c5c0b4c05f002a1bfc1f5414d8dfe017c00a802524da408a08dc54721820b2a031c01700c5045614383772ddd01b601293e1022a017e012926d00be4bac012405f8de6017c001826e80bf4b1caf3802502d2017c08d806d0dfe0a32036c06d004a05a437f805f029a1bcc0b5811b1fa905ae01280790236061c02984a71e6a42f46df850d2b1212dc14c84868237129c26792890c7a18ec131968100a60e7c16c803105160f2c08d873b2ca215448de82dd03521e6415b414d804a053437f86f3046d05a601280531076006a0a5c71b029609da0a6c4a701aa4344ae88ace8297129c11e92f3096e333a08dc64326e64c1a036d40b004901163348044809f16341ce404581c205ba012c0450e1a0092022c70d02d205ac057804f029a052c022811b00da229c001817280db046c022814b02d20d4403641739a4e0d446ec4169809e38ac24e8169023601140a5817302d6013c8f78e0f2dba37f20b9c1730e0e08a208dc6f3023505ce0a6804f1c5d05ae0b4804f029601140ce800302d65afc6f7416b809e052c3798045033a05aca078dea82d75afc6fc4169829a07f2039d057036e01ca0b0c1cd04424cbc0c6837f0982329a0a6c003029a013c713414d829a013c00a8e30829b1bec0a6937f00890536386806c826313d436d411b809e38c2050c69b051e01c2044c69b259d013e386804e80db08a4022814b009e00942e1806d0112081405080151bc6134c14a86f7017a3792050c7df052a028424e80152d2a23e4ac38e6b09c21bdc28082d71cd9028600a86f31c3902260368229008a052c0278025040a375424e802b002a028406d8e0f029a398473280891be620343108130814300ac00a811b01420536a6d919504b5046e00a8e1704b623e4437831d05b5028673286f7011339847338b1310a901b611480450296013c01285c30236576c0368089093a0282044c54321920f143ff868108161dc402c93cf23da0ab2036d5db00da0224693848f04be0e5c3f9406d80b2022403689392891046e11480450296013c01285c3093a117408d84d9029a02844888543219213c467f8059273a4f2c1598563275247b4180873b061e14b43bf829b074a491a0a6c14d011200ac49c8e1b030639ba08dd685002a058470b8ddd1c0a39940bc811a82c300540b08dfd03d2093a0b0c015039505366ee89391cc5046e37b91d91626399a050cd27058d01a68f98622808b013c0e98025009e052c0228069061a162c22e95db040e021c71940778ff60f12034c14b008a315c0a5804f004a02840348015058e005409e40698006013c7138229014201140a5804f004a11442e1807700d205a40b0814d023637fa0b4c2bb1bc50536228816102fe053470586ed1c110536494886d1a4e11740f886c91c8501a62e18025009e052c1148045014201dc04480691a4d01deaed8077029a384203bc28b00ee07b406d81691ba2374c6ef8dcf02f6160c0dc85fd0462169c52a8a49041e16dc1d18a5c82d305fc494886d02d205ac3798e0a82d724a443684d303e21b2437b80bd1cd905a66f48f39222a3862050c14b009e009405080150409028602282290296013c01280a1000605a417d80811c0237643648e4e82d311441ea808902c209c47058e6f1cd6415c49c84df0bfa21b424788ef2b6a55520b0c08f1c3a384479c8e1b1c321384346858326a24e4a0a6cdff1bae046e71e86c91fe902860018045009e14dc0f3814b009e08a40448045004a512449c8069891e097a022c04f1c5601140348229029602845fe80fe81430094027814b045201a402280a10b860a24154924306fe4b2c11d8013003a13dc350951b002a33d43f38e0f17fa51ec0ca81df068250b4610819528f64b2c00c860309ee000c0c4811b0f662d642ef855f090e389a08dc18928f606d49658019002a000c6fb8e5109c601b408d40a1808a01a4114814b17fa028407fc03301da06549f184bb28f2500c8b240a181fe0094027814b045201a402280a117fa058471e8df909c60624a3d81b50299058607f8025009e052c1148069008a02845fe8169031205820b4c6ed1fed0586a3d81b509c2053624e811b8c06516c47c88ff23e22374451820d024616ec28685ad08c6) (ReplayFast.packedGroup 6 0x10841634225ad6a089209bd3a1026e2a2a21bd4db14b5104e2568e3f082510862498401ab3a05c21abc54508ed0b3e07b864e80df00ac5ea806e858f00ac04a830d060610dc21840fb862e0c3407d82d8852724440cb81c708b508960a1802f0c1a149cb32960a83d7025420683f92719059e05784e9059d028e051816702f6005419081eb2b3605c20f5c01b02d506b622682f682cf028c3ac813c814f063409f80d91012029c94c95d6814705ec00a80a32bcd039e3808246817318dc23740ada212256c86340a381ce04f405c832102d2028c0568224828f33d43f340ada47e028c0a684f702ce00cc1628125015e06ac14980ad097612f411081b70b0205f40f4844f0c6e2c2456f918f0a86051c0f59561034e1abc075848f02021434210416788ea046c0d58167036e08820b3c03302ce007496540a3864205a4a3d81df03ca06d40768195006648fc162812502ce07a42a190c9048605340d683d9098e1f9c0c487b3148a028c58686ad089e2d7a0d6c0ed18ca02cc1a0416780761254466941a817304f407384f702ce02e40d6832481730b1c0c1923f0352081405c81f108020896112828906ad10062a1803303560a4c05684bb22121bf40ce40b98c6e13a402384930172236c4898465251600140ce96890c264f74b7e42c789ee06b6a0580d52d7a046e35082a90512046a0b3c13d080205aa05cc1b721c2437405c9259053a0dbc144924281cf00540d6848b0906039c16381670619039e05780e700c203fc0704483890606b224bc1ed04ce0ff4523448382e6120c190448b9d1e06b475595a310f62374244d1cd0795059e8e6816711b506b600a81ac8587050c0cb81c7058506b60d6813d0912579a1adc35b01551226057848903060c9415d81a9038217e42bf848b03da08140be849707b206ac1498ad9222a244c35785a8892f05f42bf8bf11226437414486d0891702bc07fc2a501fd122606a8653015e035407396bd090f0a2432e92ca835b04f40d684d52bcd120e96995a288f35b2412344778ff613dc3718b3b2cbe10fc3c0950288e702bca4a446f889e0ff41338a66881b19fc20644598f561ecc16b4435850a10d2203c6a103aa21b21bdc0270f66122a0bac37b02e90ce62b3842a858703b40cb9391121e0dec19c95750e5208f47af8407058511560be928b122a02ea226d59b035111260bc821c886f57040da83cb05320c7427480470f1210da223d41b03f9111625e869f0d3a14a42394441977a0b94600443b804e4e3a21bc89907b110d68f783d882a32b740a885ac867f1374168424d8d360a3c1bd8455049a331a161d2650ccd09de13b8981225a0b0c3b7433981da065c1bd890f15ea0cfc19c8b52886705f40c38348854b0a1c1bd88ad032e1324487827b00260a1c07688ad2c3a0df40cb837b0992164c1528b532aea09ec19f968a88630c749c7822c84eb09ec36c8274885b4e949134429836a0dbc07e442786ca21eca2e4423808e1faa205c40b06d10d76145835c82c331740b043198e620c62194c23b26e5022626b808885cf0ca4173441f8b262ea207ac18901e901c644c80708837133c3444305860a10a2180c4f90601051e27b8146882f18f42998b5c811b06d4ae0808c88270ff499e440d811a0b1a205c32505420ab2204c0d902d10cee142809c824f0cec32f94fc8007000c09343fd80061b3a1fdc003082d056e001815a87f3000c61f43f7800659a21f8c0031a850fb60018cc287d7000c65f43e98006319a1f3c0031b410f9600190ae87c7000c63443e1800633121eec0031b450f6e0018d9887b3000c7f843d58006322a1e9c0031da90f360018c8c8797000c76943b9800635e21d3c0031f850e7e0018daa873b000c6ce43978006344a1cac00319cd0e460018d16870b000c674436d800636a21b5c0031b590da60018dda86a3000c74a434980063a121a3c0031dad0d160018dae8687000c6d34337800633aa192c0031cb50c86001901a863b000c8454317800642a218ac00321610c360018fc08607000c82342ff800640e217dc00320910bde001904285d7000c76742d98006428a16bc003214d0b360018ed08597000c85642c780063efa15dc0031cb10ab60018e408537000c6af4299800641c2146c00320c109f6001906c84e3000c837426f800641d2135c0031f55098e0018d6084b7000c8394257800642aa12ac0031cb9094600190a4849f000c859424780063e7a11bc0031f8908c60018fbc845f000c7b1422d80063dda114c0031ef108860018f4c843b000c7b9420780063dea102c0031c0507f60018f6a83f7000c7ac41f9800642320f8c0031c9507a6001900a83cf000c76341db8006421a0ecc0032079074e0018d7a8397000c84741a98006395a0cec0031cbd060e0018e1482ff000c71a417b80063ffa0b9c003203105c60018fe082df000c80f416b800638a20b4c0031f2505360019016827b000c75340d780064072059c0031a3102a60018ebe80bf000c75a40538006323a012ceff00071bcc001802500f21c3406b40038de6000c02f80151e0d008e13d92f70045000e386805f01520534059800315b6017c00a86f302d1000e379805f002a409400184e3029a02cc029805f02d6021c379816f093a04f20b7c05f002a17cc27f81fb0d0505ae379816a827b00ac02f91970a02)) (q (ReplayFast.packedGroup 6 0x51d4a79887510e606d4465910701fa431c1b787e7062a181420c87ad0bda48bc54a83b10a1a048c408827f0679019e023802d012a0194000807723de0f6405181870b32164414287b329d6104443a8871036a232c43480fd218e0dbc8f183b1033a080c0ff802715ba019c01b852b29e101de032800123de0f6401680a3030e166404a80150b86502c03b831d03a60a1405c94eb097a21d443980fb119622840e5811ba3c610a409c407780ca12ac0188061000247bc1ec802d0146061c2cc8095002a170c08583dd07ce0e7405c84bd01f61f9c18a84190f5a01dc0da81bb0a5603b40a180fd234a04141b7830701ee20441d78b89159623141a990e1025a43945a088828217061c2cc8095050a1ecca75841110ea21cc0da88cb220e03f41b783b104060542051c0010126053203fc3d9002a0b641428591012a03f4863807e81271684032407f85ae0dbc163402d80ca00042e184f7005a0cdc1a88215021650dc08d809300c900b6032800109ee00b403f84d1014635f408d40a380ca50dc049c0af012501fe01680a30b32005400080af079610cc03f83d903661ecc08f80db0243051c522411f80ca00c4255852b0286154c8d282cf020101fe01680a300ca000403f81e7022709945c3407f869201fc1438766805b000401680650217134427b8164805b00b4051801500ca0004057805301b600dc295810b19ea0f2c1ec87b3031203b42cc83470fce181420c8aaf148a2a54090954d16f5042e076852b006e16442e183ef032e454c201942d2372041c0ef965f27520edc1df824905d100b60518599002a01942e1800100c200c4a0584ab0a5603b497481430cfa2ca48d28105097a46e41ec83cb079a0f5402981e7060e1d8c07b80fb02ee1ecc2748047068e00b420c8077036a06fc0dd91e106de20441d78acb171223141a990e1025a02d4089888281f70d5c12140b9895600c422b846d05fa4fea051c0650b86000427b80af014602e407882eb07b6024c10a811a81e3000427b86cd00c902e6255926d16520baa051c00100ca02bc051852b01e20bac306814881470054255926d05d6134438d8456800305a40b980a3012a019405781c10002036c07d81ed0172042c0bc8220821713b451a8021002a06bc1ec832109da10f4a79820481f714ac01b80af026e03ec0c3814c81f70704276802101730ffc0b54021a9e606a2000c0a3012a019493680fb004200042198448804301949368015045a0b64097802106390006032926d00c2070422e814d0bf236fc010810b10da226c48982db041a083cad08001069e1ebc05c410ba1c24e2c22340fb80ca4ba425d852b234a12ac0a180a3006e025405780ed0cfa07cc082817701ee44cc04580190072037c9cd887b10de2f9c04d402180ca00c42558dbf0a1a11b425b96670041028e03280af014614ac09e84d117ee35f40788169015e01940498b93029a05cc1ec80150bf203ec18e8575090e0c0a07dcbf112264384ad1866503e1024e268809301c2343a078c19b257502e6085892281470194057926d0b9204f203bc5cf28350196032817a80df2d3c11f93c480cb0c4c0518065002a02e2032c01500ca03ec05180952bce4a0c2054065815e03ec0d3806f00ca0ab42a190c90146025400a82630536047c135832301b601dc26c827d28ea010c436887307b2438488380f1045e06dc94580b104de0a743c9910881e31644978829306f24ea203bc0150a864324293860d00ee0f1434087ff10024ea42bb914b17a64da41ec8155048252740ab4065814601bc09280f0808751d4439910710e221a443690e110ea232c4958187004e00ec14287b306f612c425994f31e1e010c0fa85ab040608041da80650ea243a2092c26b04e2070427694f3028206140bc827d2cc60f62078c1a700de0ab205cc0af299d01be00a8321014602bc00a806f091e349c200406f81e2069c05780a3012a036c00a80fb09e612140d284d900de4afc32b82fd0172244401582c51272098409282db0e7621cc2969107035a020c0f2928b06fd0796b648204835b1dec10b406f834a03c40d380af0146025406d80fb09e607b42068a4f04be01bc43681ad03ca12840c1425f815e07b404a80db081a293c279802b058a098416d886d06fe0796ac584a10575069605181a7015e03c407d825f03da025406d840d149e149c528845f14ae005422740f18146069c057801501f603c40d2848f1a4e11320d2c0150146025405780fb034e03c426c84f3090a01741af85910a86359c95f87f304861b5c007805b0be207940d2839f0e0a04920d2c91101da116c1a093a903490d7e05780a301f6069c07880152bce0b141af837f88f2060a1afc4f304c2536c43688712b16237c8e682ba84c35b240d440f1812a036c00a80f1091e349c05c40f18332162ca01890f2b82149c279848500ba03c403593a9078a32b41af9368834f05ec07d86530146025405780df01f612a47b086532816028c13082e30b86069c209837f2ddd104e0b984092cb2088207dc0fb02f50b1e0c291e281f707a400a80a3012a02bc07d94950036104a07dc0a3012a119407d802b002a0b1c26c84210926567418684c708611196051801508e511360d6959d048e061c9c240fb81460054239804709d200ac16384930842567407d442188420c0a163c0150146) (q (ReplayFast.packedGroup 6 0xeb48c08859080607bc195811d0c862d5a016cb7100165812011c28f0045008636582d2802304fc29584d1033e51842f7810307fa099c0214001802a000419040038036036402781a10ad500060108015000207dc03280af005a025400880350c2a014402d83d900060a14295813f2982017c0a687b302d6019c06e83fd078d019e1ec828523ae21d4465886d004e00ec04a8003055207a4350809108a610440ea90d523be08e41d28853060e054c1d9405f87da0fac10281fd23ae13a424d806e80b7019400080350c2a00dc2958911027e06841e8927f2a46040c0e3801d01d60c3c911885a80a3006cb728a9c806b05cc01a802d07b2008421e8220809f04fc29580370036036425593d1234a469c07b8104806b00b4000806507a20074027803502e5013e141965702e100d602781c509da004401680350299013e0108220808b0a1cb77401180ca5a3c0084043954e0f5c087402d8626000403292b3027900460328021000202bc266861b0a4600dc6318d7d027e068caf980cb0b620044a0840218002520c03240058a82107a000c02d002a013c021802d000a00540008065004201141168303063a06dc0bc85431a160b6417a889d1afa02ec25d91090629011638080050042010c016800100ca07ec0ec8d0b05ee04946be94df1fd500860218045000a005400084f700ca13a4028822d036e05e409786cd004101460218045005a0014028828300fa564c102405183f610ec0bf404f81ce0c32021c043005a0054000804f06060c742a182430e160c52027c043000200b438081d90a86090c37e8fea80870114002802d002a010c18682472b26060a021c045000a00b400a8043009e0c0c5d88324809f001402181870b3200042c88095005a02bc06f8015009e0a0ca75841110da06d487090c721ca0a740ba83d907f6112c3f3924e809f001402181870b3213a40008591008a025401680af01be00540bf947529e621b40da90e1218e43947f5829d0f5205d41fd8cd080870054021805105b1010e02784e900021644022800500ca0a0c3508ca30352487c1fa887510da0a7446590e10086506a028c0930001013e016800101260bda022c005012a00b405780df002a0004032940b095649b4022804f057a076c0ec831d03fa3aec14181b70c260e84072814307260144991808a809f0114032926d09560004a058031000a025401680af01be0054027830d0462091c79c82830302026c43686a121c2439414e852b234a08446bf404f808a0194936802d000a0054000804f025e08b40fd87050506081ca7586130ff6101a027c2d905ee0874051828300f50116000940b03d205a400a832100ce00140c3804f0002164403284ab050653ac208886d036a4384872829d02ea0112027c02d02e1011608583d8808706d40ba807e800b05a400a800100ca001402181e9094a4afc5678d8521a1010e002804f005a0054021800100ca0f2c02f81e70692150c0db8455068e35f425d9108800b02bc016805b01c200540218599000213dc0328005223e099c1fe804507b20724534806b8f660c82022c0af0089001602384e9009e00b402d804300be0da41a493eb275a21f400287b680b70004032940b0956016c59481e680b70194255805b1652019202dc04709d2013c03284ab0062010c2cc802d015e037c1a493ad01ca14ac0a1856b020a022c0d9830f0155013e09e800109220192021c015005a03c417b870105b100b60b4802d012a019400080150b8602bc021804f07b20fe402d8599036601dc05680db01620f74116831d0c8e12945c3918f00d600648f940b1812a16640d983f901b60f6400a87b3024102b6a05831d03fa0a140db83a101ca050c8dc4077805a0004021804f07b202541fc811b00b7019400a80b900ca0a1404d886d21c2437402d807701f606dc05694f3016212bc14e815906de044c8fc8b86822713dc36681da815b06a468581f080ef0194870805b09ee2c5c10e82050c1a1614aab405ba81649b42cd81da809f010c01680650002005403b804f045a04bc089831c809f0004016804300ee0194056811b009e06dc08981fc809f01dc2e1805b05ea21ec08f8613009e1fec21c831b109a1f443e281cf08ee2b242a290c3053a02c40f8411f824a019408981ca80b7061c03285c307c208140fe947529e62e1c6be8873095e016c25e91072c6611dc10340ad800200b4021807700ca02bca05811f03fa4ba425d84bd024a072c18480ac824b16040c386050f5258cc5d58913000a4374b44411f805a00040218077023704bc11040b9845a0b649368d0b064a10ec18e407781720194051806700ee046c08981da823718342c281af224903ee10e8d0b03f902e603285c309ee06d40db83e1043a133430685850a4643e42f487dd0a7e5852051c17702f208742668d8680ef13a4a79816a80cf0194936814c808700b40328001002a164405191ef07b201dc0338043064a0c74a3a8b870a8621d443980170032090c46588a1062a2f9c07a4043800247bc1ec802d0146061c2cc8095050a53ac43a88731196228408d800100861dd41218344808700b40518065000247bc1ec828529d621d449587b300ee170c01b804301f61a2cb1f8444808706741b5804280cf00b404a80af000201dc06d91ef07b2028c0c385990b2200542748067064a) (ReplayFast.packedGroup 6 0x4f2023c6f51a964acc181400380c602e427786c70006020c032891100e606a41f183e90b0a04ac269860d0a4e483c87c81f11b86060c3e38047040a01dc03682ac80e70194001808300c602e4363807302560532039c5c30076000c041891100c602e427780af00e6134c30685272b9e370c87c86870f8e01dc03d81fd057a01b4146407b815e018c001808300e6183426995cf0a4e370c34385c3122243e43e3807727a605dc0404073829a0196039806480ef14ac1cc4073815e000c04180b900c600ec03b807b00e601f4a3a886d21c213bc8df829d0442009c0c3938d036a170c36380b30d360a2c19493370032004c11e939900fe07a4040c32702f501ce03d800300e6020a03ec07b1e720e541c28077004e018c05c84ef0d8e000c04180af0d360a2c19482a507b2062c04b886d10de438405891bf091e0a749d7933704d6006411e849527320af203dc0b909de009c644886d21c246fc14e90dd18de00ec0c0938d036e2394437807700c61b1c00180830d360a2c1949337003208f49cc80a30162123c9d78e3e80ef05c401380b90006020c955887b10de3224a3a8a5b00e7448c110406d82f201b2032c00302d5018e19086e90171000e05c800100ca000c2548f610ca60b8c16e807b0006194c031807700ca05340bd80730811000e031807700ca02bc00180b3029a07a40bd802b013605a40539495044207741458181038a239c475888f11024a6c2e894f88007018c03b84ab275e000c0a681e9064205a42bf8453008e0cb49cd406380ee02bc0a68173281607a40318169025e088416183d900fa05ec25593af02160c8203ec17300ee0534a0581e900c605a405694da80c705cca0581e908a601dc0a68397072202cc0a1802f09de000403285c300c202bc0fb8003014e018c30a808502f608842478651284200aca4a88e705161a6c46e83650652118c23086930d22198c286850f10c2220c0948ad10b3a2b549348019074a0444ab1407ba75e052a03bd26d02f601ec03b940b096a0884b2c817280f7019409d816880ef49b425a807700ca10240bd81e928ce088203bc65300ca04ec29384b509de000404880af00ee1144015807b091e349c269807d017606bc3ef8295063e18342e396b12d2a4a3c04681ed0afa236c43d8a5910be1b4c05b407d812a0fe4494886d015607a203dc065027612d40a19175234e00e4b5a822503d501de936817a80e700ac04d406d805601b2032c01b00ee022c04a80af01be194c04981e908ba01940b880d714b601cc03d82d1016602041ef80a080e701cc03e81708127006c04a80af01be194c03b808b0056166425a852709a601cc0238493012613a430693d30b0a2cc405d817717760fec225938d2b8a47644738a910e9a0dcc23d409380e6011c015808d02ce506c0f5887b0fbe21bc46e82b080e7117403281f903b20af40398f4a810311740328187067e046203ec02b14b64e3c03e807b03a23d3a03ec02b08ba01947aa938f1f3501de00d80770116025441184250ca6020404981d900fa0c0a049d52910da43843778092810305c4141832080ef022c22e806500c201dc045808101961174032828307c9032e045845d00ca0bea040c08b010254a443888df08ba01941f28c6b03f1022e05780950036037c0bd8143005e4e7c255852b002e022c1ad81048163009c01d886710f63712002c51f000901c6aa480708107025405780cd016203746ca80d902e6025405780b101ba07140418496816305cc0b580d928b221fc450887b10de033404180b9015e02c41ec80cb272605a4190811704a605ba058c0b30b86516443f891f065e05bc55b81691f4e0c8405882a102f503660418220819b020c110816b02e6009c740814c811b06d4a92840c80ff03b499b8417047a01fa041c17302d602e42778083019a03b4046888b07b253cc0c28168819b02e4363861b0326162c2938e3b2b82318c6ca93352806483c10d95cb261a1f8a041c14d02d6009c05c857f07fe03341ec818b012e21b404180d908a2114c13582bd258e1ba418640d989de063a041c16b07fe062c013809710e6441c3d080d906da0daca41826f010616d206cc0af012a05ac1ff80b909de062ca7981b5004e025c43690e1255621cc88387a101b2063427794f3036a039a06cc0dd048e3fac09f83f2819b05ac1ff80cd084a02e405786c703220934af340cd82d602e43638095015e03640da80ef01c21fbc2fb80db0322331c06640db81b618841be8803156103be05782a50322039e09f841c81b305ac05c84ef18f621fc48f80d901c203bc30f80e681df02bc15240e7817205ac2778c7b10fe247c06c80e10872591c94a40e187fe08dc1a2929481b315fc6ba40b18a5604fc1e882870342071c00e80ef01d6040c91595b7061e02c205dc7df06a902e600080d6813751cc04d886c81630ca41a0409b91de4384277809a815b21b4055c8e503b9028e3b5876d09020ee204dc5f90afe07040b186d5287d024e00083e525560a7c192943f21ca5a5a03fc4cf00fe3374294873b2bd209146c184fc80ff1c7c3978383044501f62118c6a80f70ccc8a8407780360952037c0ed054e0a2c1d6918110b22bc41cd815f002650b2033c3e52d8a0c7202fc3cb0dd20f4a02dd68307b1013e27a83ad04da2162021c3a72d8a0af201accff09ea)))) (q (q (ReplayFast.packedGroup 6 0x4e400183e50076016c18b405580f216640b58bfd03ee01441e5947510e6228443a88cb000606d402a885901da5a0c18e83d92d8a0f9401d8bf3062e09fc2c880f500b501560da885900c207dc0288055063a5b141f28bf3050e201202ac06103ee01445fe80030dd2015401d81b90691015637481b503ee01840018051058a004429580370b860a9c03183d9050e2fcc1a1801300b213e402a83771e76031418781452845018e0da8bfd00c207dc02883870f6606cc031880d08321f9c59a8a4505ca2014170805e80c72ff40fb838703661ecc37481b500c2000c02882c5002200dc0359475050a21cc0329107040634e4031406580ca232cade406b87a60b3467a834680cb0a9c1d883b506de0c1c4a681070026005ca56406387ee08a467a820680b733d40b74059808a035a01dd47510e6441c450886d21ba17e4ad089210e9200ec1f28bf107b25a0c114960f0e2a06e4074820f0a2e53941b8403ba8ea21cc88395a110da437401d806b07b100ee37382a72d060a1c0228bf306de06d438a800504590046131826b05320bfc5fe82a7002202a426c86e928ea096c439873f220e15f4925826f19ea00ec1384051800605ec00a92c70052011c0b84029802a002e37a80d68007000c0b8800b0006579c0b58015005207a491c80d68017000c0b5800b02e2579c04a80e3086e21d44368873115243744508169002a016427a80c1053a014413f828f07b2105412e82d280a3061c2e1805909ea02fc0da8cff00a201c4b3083d902e617e4177405180b213d405f81b503ae0884246929b0c860dbc13a400b8006579c00582910279002eaf3800b09ea11740288273027a4dfc53b83890a9d01460058015027a0ad402c869b04f608f49cc82d509ea29dc2a780510f2e01ca028c4f500b2165c39186430361002e27a869b294645bc071937f0a9e0a4496f82788007002c02d805919fe170c1538051064246041d6828b047608f49cc80030069016e005804700a30054190404783d25b1406b400b82d60044005887311c224a43538bfd091100465fe801106a210cc0c4805a8023062c02d81d08017441c0b5801108ba2ff435384d9058a05ac023873f19ea15f4028924b00150146b648346808f1a9c02f8939091e12549a986e903f100463538bfd00225b2402f40138dd2095a008cbfd00225b2416640118dce441c1538bfd0022004c01dcbf1000a0f640da82688027290c1a840118dce0a9c5fe82c510b206d4002800b88f20d42002c6a1220e22842e185f917e2437c10683d90a1a048c1439521008a04541948013074a0f040084003800a01bc1c1852d00a100060318001029a315c1de800280134dfc1ec4003864200040a680032dc204f2000c06300ca4abc0328033001600241ec81ab2d7a03540b491f7017201d400040118202040c075964e800302e42778325045a000401d817d062e4eb49d393f501ca504a004c009031205a2004c169017201b40048221008e01dc05c803300ca13bc05780ed01fe4f8c8ed81b5244e21fc45081390022474c30983448023019400880b880ef0194ad6816a80eb0024110406d808e002c032806d2b5a0c92036c00b00020c5c2fc81c1008e02e427795a3085a21ec09191f1081e000418b81c10bf2568c43f88a1041e00ec03280b909de02bc11681ed079e0e2c1448ad8808f065402382210016019405c84ef015e160400481b70b4e0004144831703da17e488a8a49041e244c03b4047832a002c03280b901aa01d41028325001301b4004804680eb065400580b909de00ec03a822d000216040db80c7062e169c1e7887b0bf247c465e4075832a02e401d8221008f13bc023806c801701940198aa502ee0a5c03a86c509ae1a9c05c84ef012205a4110816b0b02031c01d800110f64eb40b9800b0bf2218a03bc3a32b410196af3817126fe0f643538d4b00c901b62c0868d09de109c1768007112a5a22032c0b902d2034c0008172808f002c9d6401180c60a24000804707b2170c0c487b309de16443538599006651ec9e380ed032a500c03281df0706029414e82a305be155400893a9285a21ec286864923e22cd456182090b5901961448591122200cc9e380ed032a500c1c193e300a212f43b2832927510146915824b0e75011e8fb806280234fbca3d40018642018c05c805114ee00ec0088063008e1a6c14884ef0b322e4c000827906de08841e781b702d1000634d8063052202bc0308011008e027c19484d700664c941ae8019000208f49cc891100760f6406784ef053a0b7c05a85dd056e21f443f875b11d222840b4806d2afa0192036c6132c8e59f2032c1fd039606dc09c40518022018c05c80470d360a442778001015e0144488803300ca1b14975806d04ee49a4039c71f0e5e1914044406d8022018c2778047122201940a192eb2c4a1772032c599015e2e4c1ec8291019e135c1f18183040a027c2c081b706ba169c09c823d033a32cc15b875b2cf9014653b8062808f4dfc031401180c6352c0328051255e0c0c3468011003605fc27784510122448c02381fa80cb000402892af05f50146032801100021284028406580020b1400d86f504a9014601487bd01ad011e2c093c1117100460bd80630c2a014402386a70b320042023c0510002000c02383d307ca4c4c001857107a5011e02380638006) (ReplayFast.packedGroup 6 0x1e40b5803100be1ba401b82d7049e0d1c0fa8033056615fc0e59701059500de0038051005a002401887e7027a000402883d900f205ac003802d00be106422c801b004e0a1419d887510e6232c45082c7041e0dbc0da80fd0c421102018c00100a20f64016801b00b20c32004c00100a2001c3f383d9005a006c03c816b001200c41e5830d062a0b6402984190f5a15f45228a95245e0e341ac812301da00dca1440098002001c2f9804b09f20022018c001000e0184018862080c3001c02883d908b2586a02fc6fd046d006e1f8801b06a101160008007008a093a010c0070042093a02ec22b04310136026800080a7009c0c588f504660c52022d6c5039500ee1dd82d880431ba418a401380260c5a003c02d00761864003814902f5001e000803b00421f3c3e180070b8601e40b5804500a6017ca5582cd0912236c472805d03ce53ec39d92230cae49ca02ec0010b8601e40b584e508d21c7429a864b01e62a32022c0070089012602486e9129e07e2022c00100f205acb648320804300ec30c80208083000403c816b058a0d4423c830c8043149cb1440078076162c16285c3029e001c05e8519071e0cc413f850d0a4618c40bb817b08ce008201fc04105b100ee022803f064200040a6803b02d10106000817b00f2000a01fc03f005a0114000807902d605ecb64800305d500fe000802d008a00fca55806300ba0104000807902d6126c0f4405d800200b40318061008a00fca5582b3004a170c17c805d22de14d42a3839b087e06d43c0813d029a05cc000843500f205ac013809910e6441c43688ef02d215fc0c385f92b4217643d2948e80c70004022803f002a00b41e582d9061a061c00840618002011401f94ab002a00b424784a50642010609e8435000201e40b5808f23ae21b44728173029a07a4ac8804109ca11f43458360808b00042e180d1039a110c30f82ab2c8e08d40228132807f000401f95d300a9016600882d8807f000401285c3007e010c00084cf09ea129417c85410a9603e4235403f8002009426780590b86018427a84a505f231b42a38541062203e435f934708d605b42ca852903c2196401f40618002010e021803b00b7000412896c503b5016600084f90b225654af4800b00ab51ac0244051ad060002012c001004a5b1432a8342809b0094b6283428093019c0004045800201e4157842f05e100fe1a0843f0f024c32004c1e301860acc00440338312126c14288790cf62b72018c1e309f24a72016cbfd0001002e000800b2ca605c2005c02d001500be43788c723ae0ecc3d982ea805b0054a2295e6805733fc31d910f024e197c396916f066a106c0f7402391ce11fa004ced9280a0432003c033004600040648009048e001c03082911aa2014417b402394fe0002003c16b000e008a012ccff03a5001e2938006804700040a68023075204f2011c00100f205c4003850d050253ac1e1887102e6237c295940b02f648a45f0401f89f60a9c173892d21de030c00c8068803706140c482ea801b1a8449f4007800201540008079003605a4000804d008a007c00680790036001c0d9810907b2016c02c828101da00bc0a18105060e01840a6803102ee10540ad887510e622a446588a107560ed43c5817306de105414081b3029e05dc2fc82ef042606d40e181bd1a820dd426088c1018a221c14e812d06a60b4a003c00100f2006c0038168804306641a44007803e001c0cc8220800f035c022805b001a0f6400f8025009205dc003886d125204f2003c045027a012400f802302ee00ac494887510e622a4450817311ca43740068001003e00bc1ec805b082a05dc02693b9005a082c1a580e5000e008409185f3020a096456991331ec215dc247803f03d10126018817a8047000429b8940801b007c0d7803102f600044a0828f15e201e40a1801f032e00bc02c814d02ee0134494886d21ba003489982210b02008c2eb83a4801b000403c801b02d2016400f8177091e57148ec8001095224a443688e521ba25040cb800d08a205340478633044207a406b858109ce4d9c449885f000e012434993b906990166022813c803f00c40bd8045027a00040318143020605344a09395003a45a4026802f098a04d402c8065061e007c2c0802b00022504026802f00f2006c16d886d21ba008e34d8022803f0f8434d82b9003d0196031814d07b2016c00080590286040c9ca801d00ca10544a0828100560c1c1b3836f013a21d4454821f053a0b241694065800201e400d816880c7000403c801b02d200044a08079003601148b4939501ca14dc00e806300a60b341a4806521ba226c03583d907f206e402283c910960d1a035c69b051e52a418240658372160c34d93b902ba0fe41b789aa80c700044a09169272a039429b80310056018c5b8884b010e081a031c001128214dc0b9405b800201e40b84059800201e400d81d107e24c0c1ec404587520002018c03100b212ac59b804480b3000402ac07906250116a358320804b0a0409e40018002009201dc0790b3207dc028401180f216640b58bfd03ee01441e5947510e6228443688ef21ba000c162801100aa016c1f2803b00b20c5c1168cf525360c541b78139008a0f6202dc1f72d8a0c74aca82f9062e14d49de405980f216640b58bfd03ee01441e5947510e6228402a968307b2)) (q (ReplayFast.packedGroup 4 0x2b240098015001e025400e80190c5a2c848698b870a864d4c00d85e102f6123c26c893906320c5439d877f238e00f41b1805c801b000415984f92552000c006401f800213e4939865b000d006e00084f90856178c95440178b063fe2009c0010006007a007c02d027900260238000800f00041598003221a334c590800c800700b409e8001001200b402883d9000e01e40b5802700060054007817b0082061404b88731142004c0da81e32d920c541e48316802700040018015001e00240bd8079056645bc71f89392b8200fa007c6e50001000e000800f039a000c009804502620082009c0010006002400781cd02f6078c0da807902d6009c016805107b2005c27a86db002601040c288d10791005e0008009001e07340bd81e3010e0122001c0010012003c0e6817b00f2000c0a6400f80125704007817b000201e4001885900b5003e00080d101660582004d4830012460c00080090b16133439f8055000200242c584cd0e7e0bcc02240098002002400a804f00850026000805107b200b400d80070b8601e40b587e7001200c42f9804b289a043427c81e30b2249e407e91d10a6a5014202836f17e63a5c13f9541002e003c01c80570642443432591430a564ea423881050616123c183822b005e008c0e54031800200b402883d9000e) (q (ReplayFast.packedGroup 3 0x5cc00b81e8800f00041c0800582d200140018220800b001400a8008800b0c84004800f02f200340dc800109f601e40b5800f2d9205ec0038001016601e40b5800f004e025c43982b3230600140a6400d801a05ca004c0d700061b1c374800900260064008822c803300042528c6d00060be42a0959509ea01342e184cf062200ac38983390d750046000800f02f21ba43638019002200ea00cc01323060022009c6e906421b1c2e1801300120004001803480131b1c0044013800213e4007817b00264d4cab8848f12720c84000800d044d004e004800d8d42003400082b3004a170c160801f060213e495487ff24e6) (ReplayFast.packedGroup 1 0x80290005000600095e6800705c4000c001000a0afc0008005250a035c0008007000a002c007808f000601e40b583210442)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34724 : (runProg 6 (evenMask 217) (s34724,get4 s34724 0) p34724).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6685 := (m.poolC false [46, 63] [24] 0 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h38 h52 h56 h74 h82 h85 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s34724 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3257,(R (R Z7525 u18 18) u82 82),(R u1 Z3 1)⟩,⟨Z784,Z4600,Z784,Z784⟩,⟨(R u91 Z1590 91),Z5736,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2449,Z6770,Z2449,Z2449⟩⟩,⟨⟨Z187,Z3390,Z7766,Z187⟩,⟨Z1109,(R Z4826 u8 8),Z1109,Z1109⟩,⟨Z1791,(R (R Z6046 u18 18) u82 82),Z1791,Z1791⟩,⟨(R u52 Z2663 52),Z6921,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u74 Z507 74),Z3707,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5089,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6354 u18 18) u82 82),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u56 (R u52 Z2872 52) 56),(R (R Z7089 u18 18) u82 82),(R u56 (R u52 Z2872 52) 56),(R u56 (R u52 Z2872 52) 56)⟩⟩,⟨⟨Z680,Z4144,Z680,Z680⟩,⟨(R u85 Z1488 85),Z5338,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u37 Z2285 37),Z6580,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u108 Z3097 108),Z7386,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u56 Z3275 56),(R (R Z7552 u18 18) u82 82),(R u65 Z33 65)⟩,⟨Z817,Z4676,Z817,Z817⟩,⟨Z1630,Z5780,Z1630,Z1630⟩,⟨(R Z2485 u104 104),(R (R Z6794 u18 18) u82 82),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨Z287,Z3472,(R Z7803 u104 104),Z287⟩,⟨Z1173,(R Z4867 u8 8),Z1173,Z1173⟩,⟨(R u52 Z1834 52),(R (R Z6113 u18 18) u82 82),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6948 u18 18) u82 82),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z560,Z3756,Z560,Z560⟩,⟨(R u27 Z1369 27),Z5127,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u74 Z2152 74),(R (R Z6381 u18 18) u82 82),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2932 121),(R Z7146 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z709 74),Z4292,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1514,Z5409,Z1514,Z1514⟩,⟨Z2345,(R Z6619 u104 104),Z2345,Z2345⟩,⟨(R u121 Z3150 121),Z7428,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3303,Z7658,(R u1 Z92 1)⟩,⟨(R u27 Z941 27),(R Z4762 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1651,Z5866,Z1651,Z1651⟩,⟨(R (R Z2589 u82 82) u116 116),(R Z6840 u104 104),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩⟩,⟨⟨(R Z349 u69 69),Z3593,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1194,Z4914,Z1194,Z1194⟩,⟨(R u101 Z1895 101),(R Z6262 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2803 u120 120),Z6996,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u74 Z605 74),Z3861,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1393 91),Z5155,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2198 108),Z6469,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2948 57),Z7304,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z733,Z4424,Z733,Z733⟩,⟨Z1532,Z5496,Z1532,Z1532⟩,⟨Z2377,Z6672,Z2377,Z2377⟩,⟨Z3186,(R Z7465 u104 104),Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z141,Z3341,(R Z7733 u104 104),Z141⟩,⟨Z1032,(R Z4784 u8 8),Z1032,Z1032⟩,⟨(R Z1733 u38 38),Z5993,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2644 u116 116),Z6869,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R Z404 u104 104),Z3637,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1238,Z5070,Z1238,Z1238⟩,⟨(R u37 Z1961 37),Z6310,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2855 u120 120),Z7035,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z648,(R Z3984 u8 8),Z648,Z648⟩,⟨(R u91 Z1425 91),Z5184,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2261 108),(R Z6540 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2980 121),Z7350,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z764,Z4536,Z764,Z764⟩,⟨Z1549,Z5635,Z1549,Z1549⟩,⟨Z2418,Z6728,Z2418,Z2418⟩,⟨Z3205,(R (R (R Z7504 u18 18) u82 82) u104 104),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3262,(R (R Z7530 u18 18) u82 82),(R u1 Z11 1)⟩,⟨Z796,Z4620,Z796,Z796⟩,⟨(R u91 Z1597 91),Z5752,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2458 u44 44),Z6776,(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨Z191,Z3437,(R Z7771 u104 104),Z191⟩,⟨(R u85 Z1124 85),(R Z4843 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1814,Z6066,Z1814,Z1814⟩,⟨(R u52 Z2667 52),Z6927,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u74 Z511 74),Z3715,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R (R Z1328 u10 10) u18 18),Z5096,(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R u121 Z2106 121),(R (R Z6360 u18 18) u82 82),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 (R u52 Z2876 52) 56),(R (R Z7094 u18 18) u82 82),(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩⟩,⟨⟨Z687,Z4196,Z687,Z687⟩,⟨Z1501,Z5371,Z1501,Z1501⟩,⟨(R u101 Z2310 101),Z6592,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3110 57),Z7396,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3280,(R (R Z7558 u18 18) u82 82),(R u1 Z39 1)⟩,⟨Z821,Z4700,Z821,Z821⟩,⟨Z1635,Z5799,Z1635,Z1635⟩,⟨(R u121 Z2523 121),(R (R (R Z6798 u18 18) u82 82) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z296 u69 69),Z3550,(R Z7809 u104 104),(R Z296 u69 69)⟩,⟨(R u85 Z1178 85),(R Z4876 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z1853 108),Z6160,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u56 Z2755 56),(R (R Z6953 u18 18) u82 82),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z3764,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u91 Z1380 91),Z5136,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2157 108),(R (R Z6390 u18 18) u82 82),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2936 121),Z7158,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z713,Z4312,Z713,Z713⟩,⟨Z1519,Z5436,Z1519,Z1519⟩,⟨(R Z2353 u38 38),(R Z6625 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3172,Z7442,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3312 u120 120),(R Z7665 u104 104),(R u1 Z103 1)⟩,⟨(R u91 Z970 91),(R Z4769 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1655,Z5954,Z1655,Z1655⟩,⟨(R (R Z2593 u82 82) u116 116),Z6847,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨Z381,Z3602,Z381,Z381⟩,⟨(R u56 Z1208 56),Z5005,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 Z1901 101),Z6270,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2808 56),Z7006,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u108 Z609 108),Z3868,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1397 27),Z5160,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2222,Z6497,Z2222,Z2222⟩,⟨(R u57 Z2952 57),(R (R Z7310 u18 18) u82 82),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z750,Z4464,Z750,Z750⟩,⟨Z1537,Z5550,Z1537,Z1537⟩,⟨Z2381,Z6685,Z2381,Z2381⟩,⟨Z3193,Z7476,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3353,Z7739,(R Z164 u8 8)⟩,⟨(R (R Z1039 u82 82) u116 116),(R Z4797 u8 8),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1752,(R Z6000 u104 104),Z1752,Z1752⟩,⟨(R u52 Z2649 52),Z6875,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u1 Z424 1),Z3645,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1248,Z5075,Z1248,Z1248⟩,⟨(R u37 Z1971 37),(R Z6319 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 (R u52 Z2860 52) 56),Z7065,(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩⟩,⟨⟨Z657,(R Z4016 u8 8),Z657,Z657⟩,⟨(R u91 Z1429 91),Z5191,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2265 108),Z6552,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7361,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z770,Z4556,Z770,Z770⟩,⟨(R u27 Z1558 27),Z5671,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2430,Z6733,Z2430,Z2430⟩,⟨Z3209,(R (R Z7510 u18 18) u82 82),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3267,(R (R Z7536 u18 18) u82 82),(R u65 Z21 65)⟩,⟨(R Z802 u8 8),Z4644,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1618,Z5760,Z1618,Z1618⟩,⟨Z2465,Z6782,Z2465,Z2465⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3445,Z7784,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1131 85),(R Z4852 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1819,Z6078,Z1819,Z1819⟩,⟨(R u37 Z2712 37),Z6934,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3724,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u74 Z1349 74),Z5113,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2134,(R (R Z6367 u18 18) u82 82),Z2134,Z2134⟩,⟨(R u57 Z2915 57),Z7126,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z700,Z4228,Z700,Z700⟩,⟨Z1505,Z5381,Z1505,Z1505⟩,⟨(R u101 Z2317 101),Z6598,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3123 57),(R (R Z7402 u18 18) u82 82),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u56 Z3284 56),(R (R Z7565 u18 18) u82 82),(R u65 Z65 65)⟩,⟨Z825,Z4728,Z825,Z825⟩,⟨Z1642,Z5814,Z1642,Z1642⟩,⟨Z2541,(R (R Z6804 u18 18) u82 82),Z2541,Z2541⟩⟩,⟨⟨(R Z321 u8 8),Z3569,(R Z7816 u104 104),(R Z321 u8 8)⟩,⟨Z1183,(R Z4888 u8 8),Z1183,Z1183⟩,⟨(R u37 Z1880 37),(R (R Z6240 u18 18) u82 82),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2771,(R (R Z6958 u18 18) u82 82),Z2771,Z2771⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z3833,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u91 Z1384 91),Z5142,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u74 Z2162 74),(R (R Z6395 u18 18) u82 82),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2940 121),Z7164,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z717,Z4332,Z717,Z717⟩,⟨Z1524,Z5451,Z1524,Z1524⟩,⟨Z2361,Z6653,Z2361,Z2361⟩,⟨Z3177,Z7450,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3316 u120 120),Z7685,(R u65 Z117 65)⟩,⟨(R u91 Z979 91),(R Z4775 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5969,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2600 52),Z6853,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨Z387,Z3615,Z387,Z387⟩,⟨(R u56 Z1219 56),Z5037,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u101 Z1938 101),Z6286,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u56 Z2815 56),(R Z7011 u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z621,Z3876,Z621,Z621⟩,⟨(R u27 Z1401 27),Z5169,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2253 108),Z6513,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2956 57),(R (R Z7315 u18 18) u82 82),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z754,Z4488,Z754,Z754⟩,⟨Z1541,Z5584,Z1541,Z1541⟩,⟨Z2392,Z6715,Z2392,Z2392⟩,⟨Z3197,Z7481,Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z173,Z3375,(R Z7745 u104 104),Z173⟩,⟨(R u85 Z1073 85),(R Z4803 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1762,Z6010,Z1762,Z1762⟩,⟨(R u56 (R u52 Z2653 52) 56),Z6882,(R u56 (R u52 Z2653 52) 56),(R u56 (R u52 Z2653 52) 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3665,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1252 u120 120),Z5079,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u101 Z1995 101),Z6329,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 (R u52 Z2864 52) 56),Z7079,(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩⟩,⟨⟨(R Z668 u69 69),Z4060,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1469 u21 21),Z5265,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u108 Z2269 108),Z6564,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7369,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z774,Z4572,Z774,Z774⟩,⟨(R u27 Z1565 27),Z5710,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2434,(R Z6740 u104 104),Z2434,Z2434⟩,⟨Z3233,(R (R (R Z7514 u18 18) u82 82) u104 104),Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3271,(R (R (R Z7541 u18 18) u82 82) u104 104),(R u65 Z26 65)⟩,⟨Z809,Z4664,Z809,Z809⟩,⟨Z1622,Z5774,Z1622,Z1622⟩,⟨(R u108 Z2473 108),Z6788,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3463,Z7790,(R (R Z270 u8 8) u38 38)⟩,⟨Z1141,(R Z4861 u8 8),Z1141,Z1141⟩,⟨Z1825,Z6094,Z1825,Z1825⟩,⟨(R u101 Z2734 101),Z6941,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3749,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1363 27),Z5120,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2143 u10 10) u44 44),(R (R (R Z6372 u18 18) u82 82) u104 104),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u57 Z2925 57),Z7140,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4264,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1510,Z5389,Z1510,Z1510⟩,⟨Z2329,(R Z6608 u104 104),Z2329,Z2329⟩,⟨(R u121 Z3138 121),(R (R Z7408 u18 18) u82 82),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨Z88,Z3296,(R Z7644 u104 104),Z88⟩,⟨Z830,(R Z4753 u8 8),Z830,Z830⟩,⟨Z1647,Z5850,Z1647,Z1647⟩,⟨(R u52 Z2555 52),Z6833,(R u52 Z2555 52),(R u52 Z2555 52)⟩⟩,⟨⟨Z326,Z3575,Z7840,Z326⟩,⟨(R u85 Z1188 85),(R Z4901 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1890 101),Z6254,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2798,Z6982,Z2798,Z2798⟩⟩,⟨⟨Z596,Z3854,Z596,Z596⟩,⟨(R u91 Z1389 91),Z5150,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2188,Z6449,Z2188,Z2188⟩,⟨(R u121 Z2944 121),(R (R Z7293 u18 18) u82 82),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z728,Z4384,Z728,Z728⟩,⟨Z1528,Z5478,Z1528,Z1528⟩,⟨Z2372,Z6665,Z2372,Z2372⟩,⟨Z3181,Z7458,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3322,Z7720,(R u65 Z127 65)⟩,⟨Z989,(R Z4779 u8 8),Z989,Z989⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5976 u18 18) u82 82),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2636,(R Z6858 u104 104),Z2636,Z2636⟩⟩,⟨⟨Z396,Z3620,Z396,Z396⟩,⟨Z1230,Z5058,Z1230,Z1230⟩,⟨(R Z1957 u104 104),(R (R Z6294 u18 18) u82 82),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2845,Z7022,Z2845,Z2845⟩⟩,⟨⟨Z642,Z3881,Z642,Z642⟩,⟨(R u91 Z1421 91),Z5176,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2257 108),Z6534,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2976 121),(R Z7335 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z759,Z4520,Z759,Z759⟩,⟨Z1545,Z5601,Z1545,Z1545⟩,⟨Z2405,Z6722,Z2405,Z2405⟩,⟨Z3201,Z7488,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z183,Z3382,Z7757,Z183⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4807 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1786,Z6028,Z1786,Z1786⟩,⟨(R u56 (R u52 Z2659 52) 56),(R Z6893 u104 104),(R u56 (R u52 Z2659 52) 56),(R u56 (R u52 Z2659 52) 56)⟩⟩,⟨⟨(R u74 Z499 74),Z3690,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5083,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z1999 101),Z6340,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u56 Z2868 56),(R (R Z7084 u18 18) u82 82),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z673,Z4104,Z673,Z673⟩,⟨Z1476,Z5305,Z1476,Z1476⟩,⟨(R u108 Z2274 108),(R Z6571 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3075 u44 44),(R Z7375 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z778,Z4587,Z778,Z778⟩,⟨(R u91 Z1580 91),Z5725,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2439,Z6746,Z2439,Z2439⟩,⟨Z3241,(R (R Z7520 u18 18) u82 82),Z3241,Z3241⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3258,(R (R Z7526 u18 18) u82 82),(R u1 Z4 1)⟩,⟨Z787,Z4604,Z787,Z787⟩,⟨(R u91 Z1591 91),Z5737,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2450,(R Z6771 u104 104),Z2450,Z2450⟩⟩,⟨⟨Z188,Z3432,Z7767,Z188⟩,⟨Z1111,(R Z4827 u8 8),Z1111,Z1111⟩,⟨Z1799,(R (R Z6048 u18 18) u82 82),Z1799,Z1799⟩,⟨(R u56 (R u52 Z2664 52) 56),Z6922,(R u56 (R u52 Z2664 52) 56),(R u56 (R u52 Z2664 52) 56)⟩⟩,⟨⟨(R u74 Z508 74),Z3708,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5090,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u57 Z2067 57),(R (R Z6356 u18 18) u82 82),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2873 56),(R (R Z7090 u18 18) u82 82),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z681,Z4152,Z681,Z681⟩,⟨(R u85 Z1493 85),Z5354,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u37 Z2291 37),Z6581,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3100 u116 116),Z7387,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3276,(R (R Z7554 u18 18) u82 82),(R (R u65 Z34 65) u69 69)⟩,⟨Z818,Z4684,Z818,Z818⟩,⟨Z1631,Z5782,Z1631,Z1631⟩,⟨(R u57 Z2493 57),(R (R Z6795 u18 18) u82 82),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z289,Z3475,(R Z7805 u104 104),Z289⟩,⟨(R u85 Z1175 85),(R Z4869 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u52 Z1837 52),(R (R Z6114 u18 18) u82 82),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6949 u18 18) u82 82),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z565,Z3757,Z565,Z565⟩,⟨(R u27 Z1377 27),Z5128,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2154 108),(R (R Z6382 u18 18) u82 82),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2933 121),(R Z7149 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z710 74),Z4296,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1515,Z5410,Z1515,Z1515⟩,⟨Z2348,(R Z6620 u104 104),Z2348,Z2348⟩,⟨Z3155,Z7431,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3306,(R Z7661 u104 104),(R u1 Z99 1)⟩,⟨(R u27 Z954 27),(R Z4765 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1652,Z5868,Z1652,Z1652⟩,⟨(R (R Z2590 u82 82) u116 116),Z6843,(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩⟩,⟨⟨(R Z350 u69 69),Z3596,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1199,Z4919,Z1199,Z1199⟩,⟨(R u101 Z1896 101),(R Z6263 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2804,Z6998,Z2804,Z2804⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z3863,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1394,Z5156,Z1394,Z1394⟩,⟨(R u108 Z2201 108),Z6473,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2949 57),Z7306,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z734,Z4428,Z734,Z734⟩,⟨Z1533,Z5500,Z1533,Z1533⟩,⟨Z2378,Z6678,Z2378,Z2378⟩,⟨Z3187,(R Z7466 u104 104),Z3187,Z3187⟩⟩⟩,⟨⟨⟨Z161,Z3343,Z7735,Z161⟩,⟨(R Z1036 u82 82),(R Z4788 u8 8),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z1734 u38 38),Z5994,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2645 u116 116),Z6871,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z405 u104 104),Z3641,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1239,Z5072,Z1239,Z1239⟩,⟨(R u37 Z1962 37),Z6313,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2856 u120 120),Z7036,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z650,(R Z3988 u8 8),Z650,Z650⟩,⟨(R u91 Z1426 91),Z5185,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2262 108),Z6545,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2981 121),(R Z7354 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z765,Z4544,Z765,Z765⟩,⟨Z1550,Z5656,Z1550,Z1550⟩,⟨Z2424,Z6729,Z2424,Z2424⟩,⟨Z3206,(R (R Z7506 u18 18) u82 82),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3263,(R (R (R Z7531 u18 18) u82 82) u104 104),(R u1 Z16 1)⟩,⟨(R Z798 u8 8),Z4624,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1598 91),Z5754,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2460 u44 44),Z6777,(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨Z192,Z3439,(R Z7773 u104 104),Z192⟩,⟨(R u85 Z1125 85),(R Z4846 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1815,(R Z6069 u104 104),Z1815,Z1815⟩,⟨Z2700,Z6929,Z2700,Z2700⟩⟩,⟨⟨Z512,Z3716,Z512,Z512⟩,⟨(R Z1330 u10 10),Z5099,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2112,(R (R Z6362 u18 18) u82 82),Z2112,Z2112⟩,⟨(R u56 (R u52 Z2877 52) 56),(R Z7110 u104 104),(R u56 (R u52 Z2877 52) 56),(R u56 (R u52 Z2877 52) 56)⟩⟩,⟨⟨Z691,Z4212,Z691,Z691⟩,⟨Z1502,Z5376,Z1502,Z1502⟩,⟨(R u101 Z2311 101),Z6593,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3112 57),(R (R Z7399 u18 18) u82 82),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u56 Z3281 56),(R (R Z7559 u18 18) u82 82),(R u1 Z42 1)⟩,⟨Z822,Z4704,Z822,Z822⟩,⟨Z1636,Z5805,Z1636,Z1636⟩,⟨(R u121 Z2525 121),(R (R Z6800 u18 18) u82 82),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z297 u69 69),Z3563,(R Z7810 u104 104),(R Z297 u69 69)⟩,⟨Z1180,(R Z4882 u8 8),Z1180,Z1180⟩,⟨(R u108 Z1859 108),Z6168,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u56 Z2764 56),(R (R Z6954 u18 18) u82 82),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3816,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1381 91),Z5138,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R (R Z6391 u18 18) u82 82),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u121 Z2937 121),Z7160,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4320,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1521,Z5440,Z1521,Z1521⟩,⟨(R Z2354 u38 38),(R Z6626 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3173,(R Z7445 u104 104),Z3173,Z3173⟩⟩⟩,⟨⟨⟨Z113,Z3313,Z7673,Z113⟩,⟨(R u91 Z971 91),(R Z4771 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1656,Z5955,Z1656,Z1656⟩,⟨Z2594,(R Z6848 u104 104),Z2594,Z2594⟩⟩,⟨⟨Z382,Z3603,Z382,Z382⟩,⟨(R u56 Z1210 56),Z5010,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6272,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u56 Z2810 56),Z7007,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u108 Z610 108),Z3873,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1398 27),Z5162,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2250 108),Z6498,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2953 57),(R (R Z7311 u18 18) u82 82),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z751,Z4468,Z751,Z751⟩,⟨Z1538,Z5556,Z1538,Z1538⟩,⟨Z2382,Z6709,Z2382,Z2382⟩,⟨Z3194,Z7477,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3359,Z7740,(R Z166 u8 8)⟩,⟨(R Z1040 u116 116),(R Z4800 u8 8),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1759,Z6005,Z1759,Z1759⟩,⟨(R u52 Z2650 52),Z6876,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3651,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1249 u120 120),Z5076,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u37 Z1972 37),(R Z6320 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2861 56),Z7066,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z660,(R Z4028 u8 8),Z660,Z660⟩,⟨(R u91 Z1430 91),Z5192,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2266 108),Z6558,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7362 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z771,Z4560,Z771,Z771⟩,⟨(R u27 Z1559 27),Z5677,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2431,(R (R Z6734 u18 18) u82 82),Z2431,Z2431⟩,⟨Z3210,(R (R Z7511 u18 18) u82 82),Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3268,(R (R Z7537 u18 18) u82 82),(R u65 Z22 65)⟩,⟨(R Z803 u8 8),Z4648,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1619,Z5767,Z1619,Z1619⟩,⟨(R u108 Z2467 108),Z6783,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3446,Z7786,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1135,(R Z4856 u8 8),Z1135,Z1135⟩,⟨(R u52 Z1821 52),Z6080,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u37 Z2714 37),Z6935,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3742,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u74 Z1352 74),Z5114,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2138 u44 44),(R (R (R Z6369 u18 18) u82 82) u104 104),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2917 57),(R Z7129 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z701,Z4236,Z701,Z701⟩,⟨Z1506,Z5383,Z1506,Z1506⟩,⟨(R u101 Z2320 101),Z6600,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3132 121),(R (R (R Z7403 u18 18) u82 82) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3291,(R (R Z7566 u18 18) u82 82),(R u74 (R u65 Z66 65) 74)⟩,⟨Z826,Z4732,Z826,Z826⟩,⟨Z1643,Z5815,Z1643,Z1643⟩,⟨(R u52 Z2544 52),(R (R Z6805 u18 18) u82 82),(R u52 Z2544 52),(R u52 Z2544 52)⟩⟩,⟨⟨(R Z322 u8 8),Z3570,(R Z7817 u104 104),(R Z322 u8 8)⟩,⟨Z1184,(R Z4891 u8 8),Z1184,Z1184⟩,⟨(R u37 Z1885 37),Z6245,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2778 u38 38),Z6972,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u74 Z592 74),Z3835,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1385 91),Z5145,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u74 Z2163 74),(R (R Z6396 u18 18) u82 82),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2941 121),Z7165,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z721,Z4348,Z721,Z721⟩,⟨Z1525,Z5467,Z1525,Z1525⟩,⟨Z2365,Z6654,Z2365,Z2365⟩,⟨Z3178,Z7451,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3317,Z7686,(R u65 Z118 65)⟩,⟨(R u91 Z980 91),(R Z4776 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5970,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2601 52),Z6854,(R u52 Z2601 52),(R u52 Z2601 52)⟩⟩,⟨⟨Z390,Z3616,Z390,Z390⟩,⟨(R Z1222 u8 8),Z5039,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1939 101),Z6288,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2819,(R Z7013 u104 104),Z2819,Z2819⟩⟩,⟨⟨Z630,Z3878,Z630,Z630⟩,⟨(R u27 Z1402 27),Z5171,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2254 108),Z6522,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2973 121),(R (R Z7317 u18 18) u82 82),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z755,Z4508,Z755,Z755⟩,⟨Z1542,Z5587,Z1542,Z1542⟩,⟨Z2401,Z6716,Z2401,Z2401⟩,⟨Z3198,Z7482,Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z174,Z3376,(R Z7746 u104 104),Z174⟩,⟨(R u85 Z1079 85),(R Z4804 u8 8),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1763,Z6018,Z1763,Z1763⟩,⟨(R u56 (R u52 Z2654 52) 56),Z6883,(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3666,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1253 u120 120),Z5080,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u101 Z1996 101),Z6337,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 (R u52 Z2865 52) 56),Z7080,(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨(R Z669 u69 69),Z4080,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1470,Z5276,Z1470,Z1470⟩,⟨(R u108 Z2270 108),Z6566,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7371 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z775,Z4580,Z775,Z775⟩,⟨(R u27 Z1566 27),Z5711,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2435,Z6742,Z2435,Z2435⟩,⟨Z3234,(R (R Z7516 u18 18) u82 82),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u56 Z3272 56),(R (R (R Z7543 u18 18) u82 82) u104 104),(R u65 Z27 65)⟩,⟨Z811,Z4668,Z811,Z811⟩,⟨Z1626,Z5776,Z1626,Z1626⟩,⟨(R u108 Z2474 108),Z6790,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3469,Z7794,(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1147 u82 82),(R Z4862 u8 8),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u52 Z1828 52),Z6098,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6943,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3750,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1365 27),Z5121,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2144 108),(R (R Z6377 u18 18) u82 82),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2929 57),Z7142,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z705,Z4272,Z705,Z705⟩,⟨Z1511,Z5401,Z1511,Z1511⟩,⟨Z2330,(R Z6609 u104 104),Z2330,Z2330⟩,⟨(R u121 Z3142 121),(R (R Z7409 u18 18) u82 82),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3297,Z7650,(R u1 Z89 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4758 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1648,Z5851,Z1648,Z1648⟩,⟨Z2573,Z6836,Z2573,Z2573⟩⟩,⟨⟨Z334,Z3579,Z7841,Z334⟩,⟨(R u85 Z1189 85),(R Z4902 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1891 101),Z6257,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2800 u120 120),Z6986,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u74 Z602 74),Z3858,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1390 91),Z5151,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2193 u44 44),Z6454,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2945 121),Z7296,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z729,Z4404,Z729,Z729⟩,⟨Z1529,Z5491,Z1529,Z1529⟩,⟨Z2374,Z6666,Z2374,Z2374⟩,⟨Z3182,Z7460,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3337,Z7721,(R u65 Z129 65)⟩,⟨(R u52 Z999 52),(R Z4781 u8 8),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5985,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2639,(R Z6860 u104 104),Z2639,Z2639⟩⟩,⟨⟨(R Z401 u104 104),Z3632,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1232,Z5065,Z1232,Z1232⟩,⟨Z1958,(R (R Z6296 u18 18) u82 82),Z1958,Z1958⟩,⟨Z2850,Z7026,Z2850,Z2850⟩⟩,⟨⟨Z643,Z3882,Z643,Z643⟩,⟨(R u91 Z1422 91),Z5177,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2258 108),Z6536,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2977 121),Z7337,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z760,Z4524,Z760,Z760⟩,⟨Z1546,Z5605,Z1546,Z1546⟩,⟨Z2406,(R Z6723 u104 104),Z2406,Z2406⟩,⟨Z3202,(R (R Z7501 u18 18) u82 82),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z184,Z3384,Z7758,Z184⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4810 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1787,Z6038,Z1787,Z1787⟩,⟨(R u56 (R u52 Z2660 52) 56),Z6898,(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩⟩,⟨⟨(R u74 Z501 74),Z3691,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5085,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2000 101),Z6345,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 Z2869 56),(R (R Z7085 u18 18) u82 82),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z674,Z4112,Z674,Z674⟩,⟨(R u85 Z1481 85),Z5312,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u108 Z2275 108),(R Z6572 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3090 108),(R Z7376 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z780,Z4588,Z780,Z780⟩,⟨(R u91 Z1584 91),Z5732,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2443,Z6747,Z2443,Z2443⟩,⟨Z3245,(R (R Z7521 u18 18) u82 82),Z3245,Z3245⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3259,(R (R Z7528 u18 18) u82 82),(R u1 Z5 1)⟩,⟨Z790,Z4612,Z790,Z790⟩,⟨(R u91 Z1592 91),Z5750,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2451,Z6773,Z2451,Z2451⟩⟩,⟨⟨Z189,Z3433,Z7768,Z189⟩,⟨Z1115,(R Z4836 u8 8),Z1115,Z1115⟩,⟨Z1812,Z6058,Z1812,Z1812⟩,⟨(R u56 (R u52 Z2665 52) 56),(R Z6924 u104 104),(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩⟩,⟨⟨(R u74 Z509 74),Z3710,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5091,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2093 121),(R (R Z6357 u18 18) u82 82),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2874 56),(R (R Z7092 u18 18) u82 82),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z685,Z4172,Z685,Z685⟩,⟨Z1496,Z5361,Z1496,Z1496⟩,⟨(R u101 Z2304 101),Z6582,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3105,Z7390,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z35,(R u56 Z3278 56),(R (R Z7555 u18 18) u82 82),Z35⟩,⟨Z819,Z4688,Z819,Z819⟩,⟨Z1632,Z5788,Z1632,Z1632⟩,⟨(R u121 Z2516 121),(R (R Z6796 u18 18) u82 82),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z294 u69 69),Z3536,(R Z7806 u104 104),(R Z294 u69 69)⟩,⟨(R u85 Z1176 85),(R Z4870 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z1846 108),(R (R Z6116 u18 18) u82 82),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6950 u18 18) u82 82),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z570,Z3762,Z570,Z570⟩,⟨(R u91 Z1378 91),Z5133,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2155 108),(R (R Z6383 u18 18) u82 82),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2934 121),(R Z7150 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z711,Z4304,Z711,Z711⟩,⟨Z1517,Z5431,Z1517,Z1517⟩,⟨(R Z2350 u38 38),(R Z6621 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3158,Z7438,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3309,(R Z7662 u104 104),(R u1 Z100 1)⟩,⟨(R u91 Z964 91),(R Z4766 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1653,Z5872,Z1653,Z1653⟩,⟨(R (R Z2591 u82 82) u116 116),Z6845,(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩⟩,⟨⟨(R Z352 u69 69),Z3598,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1201,Z4945,Z1201,Z1201⟩,⟨(R u101 Z1898 101),(R Z6264 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2805 u120 120),Z7000,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z3864,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1395 27),Z5158,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2203 108),Z6494,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2950 57),(R (R Z7308 u18 18) u82 82),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z739,Z4432,Z739,Z739⟩,⟨Z1534,Z5507,Z1534,Z1534⟩,⟨Z2379,Z6682,Z2379,Z2379⟩,⟨Z3188,(R Z7467 u104 104),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3351,Z7736,(R Z162 u8 8)⟩,⟨(R (R Z1037 u82 82) u116 116),(R Z4789 u8 8),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R Z1735 u38 38),(R Z5997 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2646,Z6872,Z2646,Z2646⟩⟩,⟨⟨Z406,Z3642,Z406,Z406⟩,⟨Z1241,Z5073,Z1241,Z1241⟩,⟨(R u37 Z1969 37),Z6314,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2857 u120 120),(R (R Z7054 u18 18) u82 82),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z654,(R Z4008 u8 8),Z654,Z654⟩,⟨(R u91 Z1427 91),Z5186,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2263 108),Z6546,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2982 121),Z7359,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z766,Z4548,Z766,Z766⟩,⟨Z1552,Z5660,Z1552,Z1552⟩,⟨Z2427,Z6730,Z2427,Z2427⟩,⟨Z3207,(R (R Z7507 u18 18) u82 82),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3264,(R (R Z7533 u18 18) u82 82),(R u1 Z18 1)⟩,⟨(R Z799 u8 8),Z4632,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1606,Z5755,Z1606,Z1606⟩,⟨(R u108 Z2462 108),Z6778,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨Z193,Z3441,(R Z7774 u104 104),Z193⟩,⟨(R u85 Z1129 85),(R Z4847 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1817,(R Z6071 u104 104),Z1817,Z1817⟩,⟨(R u37 Z2703 37),Z6931,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u27 Z518 27),Z3718,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1331 u10 10) u18 18),Z5100,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨Z2117,(R (R Z6365 u18 18) u82 82),Z2117,Z2117⟩,⟨(R u56 (R u52 Z2878 52) 56),Z7116,(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨(R u74 Z698 74),Z4216,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1503,Z5377,Z1503,Z1503⟩,⟨(R u101 Z2313 101),Z6594,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3116 57),(R (R Z7400 u18 18) u82 82),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u56 Z3282 56),(R (R Z7560 u18 18) u82 82),(R u65 Z62 65)⟩,⟨Z823,Z4708,Z823,Z823⟩,⟨Z1640,Z5808,Z1640,Z1640⟩,⟨(R u121 Z2529 121),(R (R Z6801 u18 18) u82 82),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z298 u69 69),Z3564,(R Z7811 u104 104),(R Z298 u69 69)⟩,⟨Z1181,(R Z4883 u8 8),Z1181,Z1181⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z6237 u18 18) u82 82),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u56 Z2766 56),(R (R Z6956 u18 18) u82 82),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3823,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1382 91),Z5139,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R (R Z6392 u18 18) u82 82),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u121 Z2938 121),Z7161,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4324,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1522,Z5443,Z1522,Z1522⟩,⟨(R Z2355 u38 38),(R Z6627 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3174,Z7447,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3314 u120 120),Z7676,(R u65 Z115 65)⟩,⟨(R u91 Z973 91),(R Z4772 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1657,Z5965,Z1657,Z1657⟩,⟨(R u52 Z2595 52),Z6850,(R u52 Z2595 52),(R u52 Z2595 52)⟩⟩,⟨⟨Z384,Z3613,Z384,Z384⟩,⟨(R u56 Z1214 56),Z5020,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u101 Z1936 101),Z6273,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u56 Z2811 56),Z7008,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u108 Z611 108),Z3874,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1399 27),Z5163,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2251 108),Z6509,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2954 57),(R (R (R Z7312 u18 18) u82 82) u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z752,Z4472,Z752,Z752⟩,⟨Z1539,Z5571,Z1539,Z1539⟩,⟨Z2388,Z6712,Z2388,Z2388⟩,⟨Z3195,Z7478,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3372,(R Z7742 u104 104),(R Z167 u8 8)⟩,⟨(R (R Z1041 u82 82) u116 116),(R Z4801 u8 8),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1760,Z6006,Z1760,Z1760⟩,⟨(R u52 Z2651 52),Z6877,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3661,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1250 u120 120),Z5077,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u37 Z1973 37),Z6325,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2862 56),(R (R Z7068 u18 18) u82 82),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4032 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1446,Z5233,Z1446,Z1446⟩,⟨(R u108 Z2267 108),Z6561,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7367,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z772,Z4564,Z772,Z772⟩,⟨(R u27 Z1560 27),Z5678,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2432,Z6737,Z2432,Z2432⟩,⟨Z3211,(R (R Z7512 u18 18) u82 82),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u56 Z3269 56),(R (R Z7538 u18 18) u82 82),(R u65 Z23 65)⟩,⟨Z805,Z4652,Z805,Z805⟩,⟨Z1620,Z5772,Z1620,Z1620⟩,⟨(R u108 Z2468 108),(R Z6785 u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨Z247,Z3449,Z7788,Z247⟩,⟨Z1136,(R Z4857 u8 8),Z1136,Z1136⟩,⟨Z1822,Z6082,Z1822,Z1822⟩,⟨(R u101 Z2729 101),(R Z6938 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3743,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1355 u82 82),Z5115,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R (R Z6370 u18 18) u82 82) u104 104),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 Z2918 57),Z7136,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4252,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1507,Z5385,Z1507,Z1507⟩,⟨(R u101 Z2322 101),(R Z6605 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3136 121),(R (R Z7405 u18 18) u82 82),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3293,Z7640,(R u65 Z68 65)⟩,⟨Z828,(R Z4751 u8 8),Z828,Z828⟩,⟨Z1644,Z5816,Z1644,Z1644⟩,⟨(R u52 Z2552 52),(R Z6821 u104 104),(R u52 Z2552 52),(R u52 Z2552 52)⟩⟩,⟨⟨(R Z323 u8 8),Z3572,Z7834,(R Z323 u8 8)⟩,⟨(R u85 Z1186 85),(R Z4892 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6249,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2784,(R Z6974 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u74 Z593 74),Z3840,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1387 91),Z5146,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2170,(R (R Z6399 u18 18) u82 82),Z2170,Z2170⟩,⟨(R u121 Z2942 121),Z7170,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z724,Z4364,Z724,Z724⟩,⟨Z1526,Z5470,Z1526,Z1526⟩,⟨Z2369,Z6662,Z2369,Z2369⟩,⟨Z3179,Z7452,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3319,Z7694,(R u65 Z125 65)⟩,⟨(R u91 Z982 91),(R Z4777 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z5973 u18 18) u82 82),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2604 52),Z6855,(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨Z391,Z3617,Z391,Z391⟩,⟨Z1228,Z5049,Z1228,Z1228⟩,⟨(R u101 Z1940 101),Z6289,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2821,(R Z7014 u104 104),Z2821,Z2821⟩⟩,⟨⟨Z639,Z3879,Z639,Z639⟩,⟨(R u27 Z1403 27),Z5172,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2255 108),Z6525,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2974 121),(R (R Z7318 u18 18) u82 82),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z757,Z4512,Z757,Z757⟩,⟨Z1543,Z5591,Z1543,Z1543⟩,⟨Z2403,(R (R Z6717 u18 18) u82 82),Z2403,Z2403⟩,⟨Z3199,Z7486,Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z179,Z3378,(R Z7747 u104 104),Z179⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4805 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1765,Z6022,Z1765,Z1765⟩,⟨(R u52 Z2655 52),(R (R Z6887 u18 18) u82 82),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u74 Z488 74),Z3670,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1254,Z5081,Z1254,Z1254⟩,⟨(R u101 Z1997 101),Z6338,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u56 (R u52 Z2866 52) 56),Z7081,(R u56 (R u52 Z2866 52) 56),(R u56 (R u52 Z2866 52) 56)⟩⟩,⟨⟨(R Z670 u69 69),Z4084,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1473 u21 21),Z5283,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u108 Z2271 108),(R Z6569 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7372 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z776,Z4584,Z776,Z776⟩,⟨(R u27 Z1570 27),Z5716,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2437,Z6743,Z2437,Z2437⟩,⟨Z3239,(R (R Z7517 u18 18) u82 82),Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u56 Z3273 56),(R (R (R Z7544 u18 18) u82 82) u104 104),(R u65 Z31 65)⟩,⟨Z812,Z4669,Z812,Z812⟩,⟨Z1628,Z5777,Z1628,Z1628⟩,⟨Z2477,Z6791,Z2477,Z2477⟩⟩,⟨⟨(R Z272 u38 38),Z3470,Z7795,(R Z272 u38 38)⟩,⟨Z1148,(R Z4863 u8 8),Z1148,Z1148⟩,⟨(R u52 Z1830 52),Z6100,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u101 Z2738 101),Z6945,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3752,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1367 27),Z5124,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2145 108),(R (R Z6378 u18 18) u82 82),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2930 121),Z7143,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z707,Z4276,Z707,Z707⟩,⟨Z1512,Z5403,Z1512,Z1512⟩,⟨Z2341,(R Z6617 u104 104),Z2341,Z2341⟩,⟨(R u121 Z3143 121),(R (R Z7410 u18 18) u82 82),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3300,(R Z7652 u104 104),(R u1 Z90 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4759 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1649,Z5852,Z1649,Z1649⟩,⟨Z2584,Z6837,Z2584,Z2584⟩⟩,⟨⟨(R Z347 u69 69),Z3589,Z7846,(R Z347 u69 69)⟩,⟨(R u85 Z1190 85),Z4906,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1892 101),Z6258,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2801 u120 120),Z6989,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u74 Z603 74),Z3859,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1391 91),Z5152,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2194 u44 44),(R Z6461 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2946,(R Z7299 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z731,Z4412,Z731,Z731⟩,⟨Z1530,Z5492,Z1530,Z1530⟩,⟨Z2375,Z6668,Z2375,Z2375⟩,⟨Z3183,(R Z7462 u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3339,Z7724,(R u65 Z130 65)⟩,⟨(R u52 Z1008 52),(R Z4782 u8 8),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1712,Z5986,Z1712,Z1712⟩,⟨(R Z2641 u116 116),(R Z6861 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R Z402 u104 104),Z3633,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1233,Z5066,Z1233,Z1233⟩,⟨(R u37 Z1959 37),Z6301,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2853 u120 120),Z7028,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z644,Z3883,Z644,Z644⟩,⟨(R u91 Z1423 91),Z5180,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2259 108),(R Z6538 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2978 121),Z7341,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z761,Z4528,Z761,Z761⟩,⟨Z1547,Z5611,Z1547,Z1547⟩,⟨Z2412,Z6725,Z2412,Z2412⟩,⟨Z3203,(R (R Z7502 u18 18) u82 82),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z185,Z3385,Z7760,Z185⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4811 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1788,Z6042,Z1788,Z1788⟩,⟨(R u52 Z2661 52),Z6917,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u74 Z504 74),Z3692,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5086,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2009 u104 104),Z6348,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u56 (R u52 Z2870 52) 56),(R (R Z7086 u18 18) u82 82),(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩⟩,⟨⟨Z675,Z4116,Z675,Z675⟩,⟨Z1483,Z5318,Z1483,Z1483⟩,⟨Z2276,Z6577,Z2276,Z2276⟩,⟨Z3091,Z7383,Z3091,Z3091⟩⟩,⟨⟨Z781,Z4592,Z781,Z781⟩,⟨(R u91 Z1585 91),Z5733,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2444,(R (R Z6765 u18 18) u82 82),Z2444,Z2444⟩,⟨Z3246,(R (R Z7522 u18 18) u82 82),Z3246,Z3246⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3260,(R (R Z7529 u18 18) u82 82),(R u1 Z9 1)⟩,⟨Z793,Z4616,Z793,Z793⟩,⟨(R u91 Z1596 91),Z5751,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2455,Z6774,Z2455,Z2455⟩⟩,⟨⟨Z190,Z3434,(R Z7770 u104 104),Z190⟩,⟨(R u85 Z1123 85),(R Z4838 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1813,Z6062,Z1813,Z1813⟩,⟨(R u56 (R u52 Z2666 52) 56),Z6926,(R u56 (R u52 Z2666 52) 56),(R u56 (R u52 Z2666 52) 56)⟩⟩,⟨⟨(R u74 Z510 74),Z3713,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1307,Z5095,Z1307,Z1307⟩,⟨(R u121 Z2100 121),(R (R Z6358 u18 18) u82 82),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 Z2875 56),(R (R Z7093 u18 18) u82 82),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z686,Z4188,Z686,Z686⟩,⟨Z1500,Z5366,Z1500,Z1500⟩,⟨(R u101 Z2307 101),Z6590,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3106 57),Z7395,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u56 Z3279 56),(R (R Z7556 u18 18) u82 82),(R u1 Z36 1)⟩,⟨Z820,Z4692,Z820,Z820⟩,⟨Z1634,Z5796,Z1634,Z1634⟩,⟨(R u121 Z2519 121),(R (R Z6797 u18 18) u82 82),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R Z295 u69 69),Z3540,(R Z7807 u104 104),(R Z295 u69 69)⟩,⟨(R u85 Z1177 85),(R Z4874 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1848,Z6145,Z1848,Z1848⟩,⟨Z2753,(R (R (R Z6951 u18 18) u82 82) u104 104),Z2753,Z2753⟩⟩,⟨⟨Z582,Z3763,Z582,Z582⟩,⟨(R u91 Z1379 91),Z5135,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R (R Z6389 u18 18) u82 82),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u121 Z2935 121),(R Z7151 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z712,Z4308,Z712,Z712⟩,⟨Z1518,Z5432,Z1518,Z1518⟩,⟨(R Z2351 u38 38),(R Z6624 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3168,Z7441,Z3168,Z3168⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3311 u120 120),(R Z7664 u104 104),(R u1 Z101 1)⟩,⟨(R u91 Z967 91),(R Z4768 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1654,Z5953,Z1654,Z1654⟩,⟨(R Z2592 u82 82),Z6846,(R Z2592 u82 82),(R Z2592 u82 82)⟩⟩,⟨⟨Z380,Z3599,Z380,Z380⟩,⟨(R u56 Z1205 56),Z4988,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 Z1899 101),Z6269,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2806,(R Z7001 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z608,Z3866,Z608,Z608⟩,⟨(R u27 Z1396 27),Z5159,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2205 108),Z6496,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2951 57),(R (R Z7309 u18 18) u82 82),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z749,Z4444,Z749,Z749⟩,⟨Z1536,Z5545,Z1536,Z1536⟩,⟨Z2380,Z6684,Z2380,Z2380⟩,⟨Z3192,Z7474,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3352,Z7738,(R Z163 u8 8)⟩,⟨(R (R Z1038 u82 82) u116 116),(R Z4793 u8 8),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R Z1737 u38 38),(R Z5998 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 (R u52 Z2648 52) 56),Z6873,(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩⟩,⟨⟨(R u1 Z417 1),Z3644,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1244,Z5074,Z1244,Z1244⟩,⟨(R u37 Z1970 37),(R Z6317 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2858,Z7063,Z2858,Z2858⟩⟩,⟨⟨Z656,(R Z4012 u8 8),Z656,Z656⟩,⟨(R u91 Z1428 91),Z5190,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2264 108),Z6550,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7360,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z768,Z4552,Z768,Z768⟩,⟨(R u27 Z1554 27),Z5665,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2429,Z6732,Z2429,Z2429⟩,⟨Z3208,(R (R Z7509 u18 18) u82 82),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u56 Z3266 56),(R (R Z7534 u18 18) u82 82),(R u65 Z19 65)⟩,⟨(R Z801 u8 8),Z4640,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1610,Z5759,Z1610,Z1610⟩,⟨Z2464,(R (R Z6779 u18 18) u82 82),Z2464,Z2464⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3443,(R Z7775 u104 104),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1130 85),(R Z4848 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1818,(R Z6072 u104 104),Z1818,Z1818⟩,⟨(R u37 Z2708 37),(R (R Z6932 u18 18) u82 82),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u27 Z522 27),Z3719,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u74 Z1345 74),Z5112,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2122,(R (R Z6366 u18 18) u82 82),Z2122,Z2122⟩,⟨(R u56 Z2879 56),Z7125,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z699,Z4224,Z699,Z699⟩,⟨Z1504,Z5379,Z1504,Z1504⟩,⟨(R u101 Z2316 101),Z6596,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3118 57),(R (R Z7401 u18 18) u82 82),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3283,(R (R Z7564 u18 18) u82 82),(R u74 (R u65 Z63 65) 74)⟩,⟨Z824,Z4724,Z824,Z824⟩,⟨Z1641,Z5809,Z1641,Z1641⟩,⟨Z2537,(R (R Z6803 u18 18) u82 82),Z2537,Z2537⟩⟩,⟨⟨Z300,Z3566,(R Z7815 u104 104),Z300⟩,⟨Z1182,(R Z4887 u8 8),Z1182,Z1182⟩,⟨(R u37 Z1879 37),(R (R Z6238 u18 18) u82 82),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2768 56),(R (R Z6957 u18 18) u82 82),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R Z590 u44 44),Z3830,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1383 91),Z5141,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u74 Z2161 74),(R (R Z6393 u18 18) u82 82),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2939 121),Z7162,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4328,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1523,Z5447,Z1523,Z1523⟩,⟨Z2359,(R Z6628 u104 104),Z2359,Z2359⟩,⟨Z3175,Z7448,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3315 u120 120),Z7680,(R u65 Z116 65)⟩,⟨(R u91 Z977 91),(R Z4774 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1658,Z5966,Z1658,Z1658⟩,⟨(R u52 Z2597 52),Z6851,(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨Z385,Z3614,Z385,Z385⟩,⟨(R u56 Z1216 56),Z5036,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u101 Z1937 101),Z6282,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u56 Z2813 56),(R Z7010 u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z618,Z3875,Z618,Z618⟩,⟨(R u27 Z1400 27),Z5165,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2252 108),Z6510,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2955 57),(R (R Z7314 u18 18) u82 82),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z753,Z4476,Z753,Z753⟩,⟨Z1540,Z5579,Z1540,Z1540⟩,⟨Z2389,Z6713,Z2389,Z2389⟩,⟨Z3196,Z7480,Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z172,Z3373,(R Z7743 u104 104),Z172⟩,⟨(R u85 Z1070 85),(R Z4802 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1761,Z6009,Z1761,Z1761⟩,⟨(R u56 (R u52 Z2652 52) 56),Z6881,(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3663,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1251 u120 120),Z5078,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u37 Z1974 37),Z6328,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2863 56),Z7072,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4040 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1447,Z5261,Z1447,Z1447⟩,⟨(R u108 Z2268 108),Z6562,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7368,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z773,Z4568,Z773,Z773⟩,⟨(R u27 Z1564 27),Z5705,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2433,Z6739,Z2433,Z2433⟩,⟨Z3219,(R (R Z7513 u18 18) u82 82),Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3270,(R (R (R Z7540 u18 18) u82 82) u104 104),(R u65 Z25 65)⟩,⟨Z806,Z4656,Z806,Z806⟩,⟨Z1621,Z5773,Z1621,Z1621⟩,⟨Z2471,Z6787,Z2471,Z2471⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3460,Z7789,(R (R Z269 u8 8) u38 38)⟩,⟨Z1137,(R Z4858 u8 8),Z1137,Z1137⟩,⟨(R u52 Z1824 52),Z6090,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u101 Z2732 101),Z6940,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3746,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1362 27),Z5116,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R (R Z2141 u10 10) u44 44),(R (R (R Z6371 u18 18) u82 82) u104 104),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u57 Z2924 57),(R Z7137 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4260,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1508,Z5388,Z1508,Z1508⟩,⟨Z2325,(R Z6606 u104 104),Z2325,Z2325⟩,⟨(R u121 Z3137 121),(R (R Z7406 u18 18) u82 82),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3294,Z7643,(R u74 (R u65 Z70 65) 74)⟩,⟨Z829,(R Z4752 u8 8),Z829,Z829⟩,⟨Z1646,Z5841,Z1646,Z1646⟩,⟨(R u52 Z2553 52),Z6829,(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨(R Z324 u8 8),Z3574,Z7836,(R Z324 u8 8)⟩,⟨(R u85 Z1187 85),(R Z4896 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1889 101),Z6250,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2797,Z6980,Z2797,Z2797⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z3841,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1388 91),Z5148,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2181,(R (R Z6400 u18 18) u82 82),Z2181,Z2181⟩,⟨(R u121 Z2943 121),Z7171,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z726,Z4380,Z726,Z726⟩,⟨Z1527,Z5472,Z1527,Z1527⟩,⟨Z2371,Z6664,Z2371,Z2371⟩,⟨Z3180,(R Z7453 u104 104),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3321,(R Z7709 u104 104),(R u65 Z126 65)⟩,⟨Z985,(R Z4778 u8 8),Z985,Z985⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5974 u18 18) u82 82),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2632,(R Z6857 u104 104),Z2632,Z2632⟩⟩,⟨⟨Z393,Z3619,Z393,Z393⟩,⟨Z1229,Z5057,Z1229,Z1229⟩,⟨(R u101 Z1941 101),(R (R Z6293 u18 18) u82 82),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2843,(R Z7015 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z640,Z3880,Z640,Z640⟩,⟨(R u27 Z1404 27),Z5175,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2256 108),Z6533,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2975 121),(R (R Z7319 u18 18) u82 82),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z758,Z4516,Z758,Z758⟩,⟨Z1544,Z5595,Z1544,Z1544⟩,⟨Z2404,Z6720,Z2404,Z2404⟩,⟨Z3200,Z7487,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z180,Z3380,Z7756,Z180⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4806 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1773,Z6026,Z1773,Z1773⟩,⟨(R u56 (R u52 Z2658 52) 56),Z6892,(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩⟩,⟨⟨(R u74 Z497 74),Z3689,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5082,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1998 101),Z6339,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 Z2867 56),(R (R Z7083 u18 18) u82 82),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z671,Z4096,Z671,Z671⟩,⟨(R u85 Z1475 85),Z5297,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u108 Z2272 108),(R Z6570 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3052,(R Z7374 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z777,Z4585,Z777,Z777⟩,⟨(R u27 Z1571 27),Z5718,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2438,Z6745,Z2438,Z2438⟩,⟨Z3240,(R (R Z7519 u18 18) u82 82),Z3240,Z3240⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3274,(R (R (R Z7545 u18 18) u82 82) u104 104),(R u65 Z32 65)⟩,⟨Z815,Z4672,Z815,Z815⟩,⟨Z1629,Z5778,Z1629,Z1629⟩,⟨(R u108 Z2480 108),Z6792,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨Z285,Z3471,Z7796,Z285⟩,⟨Z1158,(R Z4866 u8 8),Z1158,Z1158⟩,⟨Z1831,Z6106,Z1831,Z1831⟩,⟨(R u101 Z2740 101),(R (R Z6947 u18 18) u82 82),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3754,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1368 27),Z5125,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R (R Z6380 u18 18) u82 82),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u121 Z2931 121),Z7144,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z708 74),Z4284,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1513,Z5405,Z1513,Z1513⟩,⟨Z2342,(R Z6618 u104 104),Z2342,Z2342⟩,⟨(R u121 Z3144 121),(R Z7426 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3302,Z7657,(R u1 Z91 1)⟩,⟨Z936,(R Z4761 u8 8),Z936,Z936⟩,⟨Z1650,Z5854,Z1650,Z1650⟩,⟨(R Z2588 u116 116),Z6839,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R Z348 u69 69),Z3591,Z7848,(R Z348 u69 69)⟩,⟨Z1193,Z4910,Z1193,Z1193⟩,⟨(R u101 Z1894 101),(R Z6261 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2802 u120 120),(R Z6993 u104 104),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z3860,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1392 91),Z5154,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2197 108),(R Z6464 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2947 57),Z7301,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z732,Z4420,Z732,Z732⟩,⟨Z1531,Z5494,Z1531,Z1531⟩,⟨Z2376,Z6670,Z2376,Z2376⟩,⟨Z3184,(R Z7463 u104 104),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z139,Z3340,Z7730,Z139⟩,⟨Z1021,(R Z4783 u8 8),Z1021,Z1021⟩,⟨Z1726,Z5990,Z1726,Z1726⟩,⟨(R Z2642 u116 116),(R Z6862 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R Z403 u104 104),Z3635,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1235,Z5067,Z1235,Z1235⟩,⟨(R u37 Z1960 37),Z6305,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2854 u120 120),Z7034,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z647,Z3886,Z647,Z647⟩,⟨(R u91 Z1424 91),Z5181,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2260 108),(R Z6539 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2979 121),Z7347,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z763,Z4532,Z763,Z763⟩,⟨Z1548,Z5616,Z1548,Z1548⟩,⟨Z2415,Z6726,Z2415,Z2415⟩,⟨Z3204,(R (R Z7503 u18 18) u82 82),Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z186,Z3386,Z7761,Z186⟩,⟨Z1095,(R Z4812 u8 8),Z1095,Z1095⟩,⟨Z1789,Z6044,Z1789,Z1789⟩,⟨(R u52 Z2662 52),(R (R Z6918 u18 18) u82 82),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u74 Z506 74),Z3696,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5087,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u56 Z2028 56),(R (R Z6353 u18 18) u82 82),(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u56 (R u52 Z2871 52) 56),(R (R (R Z7087 u18 18) u82 82) u104 104),(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩⟩,⟨⟨Z679,Z4120,Z679,Z679⟩,⟨(R u85 Z1487 85),Z5331,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u37 Z2278 37),Z6578,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u108 Z3094 108),Z7385,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z783,Z4596,Z783,Z783⟩,⟨(R u91 Z1586 91),Z5735,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2445,Z6768,Z2445,Z2445⟩,⟨Z3251,(R (R (R Z7523 u18 18) u82 82) u104 104),Z3251,Z3251⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34724 ok34724)
