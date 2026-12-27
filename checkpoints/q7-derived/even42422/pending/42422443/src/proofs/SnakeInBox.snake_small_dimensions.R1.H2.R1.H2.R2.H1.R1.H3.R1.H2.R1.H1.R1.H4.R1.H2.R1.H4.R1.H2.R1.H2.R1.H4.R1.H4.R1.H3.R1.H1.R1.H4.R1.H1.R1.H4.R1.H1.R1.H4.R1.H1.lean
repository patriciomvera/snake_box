import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s34164 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889590849) (lf 1062971568856858718) (lf 57349)) (node (lf 15637749925) (lf 1116999921246863400) (lf 15637749925) (lf 15637749925)) (node (lf 1712209) (lf 8855301942174068244526) (lf 1712209) (lf 1712209)) (node (lf 108807456308923179341512744) (lf 882795696448110606) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 270351) (lf 3408159) (lf 9445795923012080205892) (lf 270351)) (node (lf 1515699) (lf 1008916274136809483) (lf 1515699) (lf 1515699)) (node (lf 15101255881) (lf 9371954901322555981888) (lf 15101255881) (lf 15101255881)) (node (lf 1135039063399366828) (lf 8707583860102396117012) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 85232590957989897477251082) (lf 3424599) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11658900736126092673052) (lf 8855247886883911794712) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 1135030266232520860) (lf 9372026979807314968678) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007715) (lf 1071946881603321882) (lf 1007715) (lf 1007715))) (node (node (lf 35736342749209) (lf 3473791) (lf 35736342749209) (lf 35736342749209)) (node (lf 57729796874311) (lf 8486367051903113101342) (lf 57729796874311) (lf 57729796874311)) (node (lf 15504007331) (lf 990899682174271556) (lf 15504007331) (lf 15504007331)) (node (lf 8523833451) (lf 8781532972581023940640) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 873787397950718084) (lf 141304358904033) (lf 1153029265336860714) (lf 873787397950718084)) (node (lf 61027123585067) (lf 878307492130979886) (lf 61027123585067) (lf 61027123585067)) (node (lf 6107619411) (lf 8412580087702768582708) (lf 6107619411) (lf 6107619411)) (node (lf 128108474212521) (lf 1152999578522697742) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 83417800140907063963435012) (lf 3424565) (lf 8707854109065387671632) (lf 83417800140907063963435012)) (node (lf 3825639465) (lf 1135023667417153620) (lf 3825639465) (lf 3825639465)) (node (lf 1117015867253227720) (lf 8486466154184659615816) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 140203907735759) (lf 999880487445282836) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 6241361947) (lf 3440993) (lf 6241361947) (lf 6241361947)) (node (lf 17114341567) (lf 8855392002071987912728) (lf 17114341567) (lf 17114341567)) (node (lf 140202833862815) (lf 98417297752084) (lf 140202833862815) (lf 140202833862815)) (node (lf 1859763) (lf 7674737332057157451802) (lf 1859763) (lf 1859763))) (node (node (lf 123708011454623) (lf 963877532842246168) (lf 123708011454623) (lf 123708011454623)) (node (lf 15638077641) (lf 8265006128515753967656) (lf 15638077641) (lf 15638077641)) (node (lf 134705812644005) (lf 1071971068510322768) (lf 134705812644005) (lf 134705812644005)) (node (lf 8658067565) (lf 8560280130087163756576) (lf 8658067565) (lf 8658067565)))) (node (node (node (lf 11208351879) (lf 3195139) (lf 1062970465587003434) (lf 11208351879)) (node (lf 16174817455) (lf 1026927929504596020) (lf 16174817455) (lf 16174817455)) (node (lf 12544308434414017740820) (lf 9372026952319524274228) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16040960235) (lf 8560226076996030562318) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230220957683957892) (lf 3350935) (lf 9445732885811436437596) (lf 7822230220957683957892)) (node (lf 16711622825) (lf 1144037459110920203) (lf 16711622825) (lf 16711622825)) (node (lf 14832853203) (lf 9298239987019668127816) (lf 14832853203) (lf 14832853203)) (node (lf 62129856913489) (lf 8707800032884510294036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 18144022454295) (lf 3244397) (lf 18144022454295) (lf 18144022454295)) (node (lf 17248559265) (lf 7084324429206577840156) (lf 17248559265) (lf 17248559265)) (node (lf 53332555735073) (lf 936836691409895456) (lf 53332555735073) (lf 53332555735073)) (node (lf 16712114389) (lf 8560289133987883630618) (lf 16712114389) (lf 16712114389))) (node (node (lf 99517413499043) (lf 1026927927893983260) (lf 99517413499043) (lf 99517413499043)) (node (lf 1925327) (lf 9298167911833444024360) (lf 1925327) (lf 1925327)) (node (lf 131407277777095) (lf 7231790287708884205582) (lf 131407277777095) (lf 131407277777095)) (node (lf 1153060609204256988) (lf 120957285662762) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1278084) (lf 3195157) (lf 8117504248913009967172) (lf 1278084)) (node (lf 1466531) (lf 1135009369000796218) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248672326) (lf 9371972912422530613306) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 110016824881924623630630956) (lf 738675011216424980) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1253401) (lf 3162443) (lf 1253401) (lf 1253401)) (node (lf 3959857181) (lf 1144046255204073483) (lf 3959857181) (lf 3959857181)) (node (lf 105181121531399715726983244) (lf 9150666047623862812768) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16175194345) (lf 720660605593452570) (lf 16175194345) (lf 16175194345))) (node (node (lf 87421577519247) (lf 3506547) (lf 87421577519247) (lf 87421577519247)) (node (lf 954873085387358340) (lf 9371720695450234617886) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 141302345490593) (lf 122057804513374) (lf 141302345490593) (lf 141302345490593)) (node (lf 2023639) (lf 1071946882005975072) (lf 2023639) (lf 2023639))) (node (node (lf 11342766243) (lf 1080971123556745246) (lf 11342766243) (lf 11342766243)) (node (lf 6375989319) (lf 7084387488397454164012) (lf 6375989319) (lf 6375989319)) (node (lf 62129454243913) (lf 8559982882616152113166) (lf 62129454243913) (lf 62129454243913)) (node (lf 9445881521099733975230) (lf 1044943976207810630) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 548883) (lf 70926621089889) (lf 1071984265669754984) (lf 548883)) (node (lf 90067113590792198824411146) (lf 878307491996762156) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6510223433) (lf 9371846805035894243374) (lf 6510223433) (lf 6510223433)) (node (lf 128108608659625) (lf 999889286759956494) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 149538950348814) (lf 3457321) (lf 8707800060372300988486) (lf 149538950348814)) (node (lf 2023609) (lf 1080973869248479243) (lf 2023609) (lf 2023609)) (node (lf 14430052505) (lf 9298185939426093072448) (lf 14430052505) (lf 14430052505)) (node (lf 69826572574823) (lf 882795696850763796) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 120407194837147) (lf 3195229) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592287) (lf 8855274908481676066840) (lf 4362592287) (lf 4362592287)) (node (lf 69825498701915) (lf 9372081032898448162936) (lf 69825498701915) (lf 69825498701915)) (node (lf 2056437) (lf 936833390257455130) (lf 2056437) (lf 2056437))) (node (node (lf 53330676293663) (lf 3309953) (lf 53330676293663) (lf 53330676293663)) (node (lf 5436416069) (lf 9371846796239801221150) (lf 5436416069) (lf 5436416069)) (node (lf 59930162520133) (lf 1153029268759904324) (lf 59930162520133) (lf 59930162520133)) (node (lf 16980599003) (lf 8191246169420499304480) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4630683653) (lf 141304224751809) (lf 1044943972181000234) (lf 4630683653)) (node (lf 16040452263) (lf 1008913530592428078) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 9371846808334429126708) (lf 14295916691) (lf 14295916691)) (node (lf 136904835670185) (lf 8191237152325639897102) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 83418980840616371656237060) (lf 3359031) (lf 8707863116264642429008) (lf 83418980840616371656237060)) (node (lf 4362543129) (lf 1035945575126450262) (lf 4362543129) (lf 4362543129)) (node (lf 1117015867253129368) (lf 9298167929425630068808) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 140203773452463) (lf 1153002877057581076) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6241361941) (lf 3391845) (lf 6241361941) (lf 6241361941)) (node (lf 12819226783) (lf 9298167903037351002136) (lf 12819226783) (lf 12819226783)) (node (lf 9371954918371161194654) (lf 891811142845382682) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 8389599349) (lf 8781541976481743814682) (lf 8389599349) (lf 8389599349))) (node (node (lf 123708011454617) (lf 1080971123154092056) (lf 123708011454617) (lf 123708011454617)) (node (lf 876621) (lf 9150449844055423057960) (lf 876621) (lf 876621)) (node (lf 9003074085041039229092) (lf 1044957171353976926) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304224768237) (lf 8560289137286418513952) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 891803995751956615) (lf 3326211) (lf 1062971565098647594) (lf 891803995751956615)) (node (lf 16174817449) (lf 1135014320561684532) (lf 16174817449) (lf 16174817449)) (node (lf 121510330785989) (lf 9298023806540972556346) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846282987) (lf 8560280120191559106574) (lf 16846282987) (lf 16846282987))) (node (node (lf 5838675991) (lf 3522881) (lf 9445795936206219739228) (lf 5838675991)) (node (lf 4228341803) (lf 1080989267981631588) (lf 4228341803) (lf 4228341803)) (node (lf 16846151899) (lf 8855464092651374805076) (lf 16846151899) (lf 16846151899)) (node (lf 70926084186193) (lf 8560280123490093989908) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 52229017165839) (lf 3162479) (lf 52229017165839) (lf 52229017165839)) (node (lf 581699) (lf 7379535384781250838556) (lf 581699) (lf 581699)) (node (lf 12986944728738600452128) (lf 1062947929088426016) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 16980549813) (lf 8707908122574102265882) (lf 16980549813) (lf 16980549813))) (node (node (lf 99517413499013) (lf 1135014318951071772) (lf 99517413499013) (lf 99517413499013)) (node (lf 128657491869890) (lf 9150611973642008690728) (lf 128657491869890) (lf 128657491869890)) (node (lf 131407143297191) (lf 8191020979543525720078) (lf 131407143297191) (lf 131407143297191)) (node (lf 115457138711704186634747966) (lf 130852890460202) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1171471) (lf 3227927) (lf 8781587035567761784900) (lf 1171471)) (node (lf 7852171285) (lf 954870336271843392) (lf 7852171285) (lf 7852171285)) (node (lf 14967038163) (lf 9372062984415078187066) (lf 14967038163) (lf 14967038163)) (node (lf 110016824881924623227781164) (lf 8191048004439824875540) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 31338296188949) (lf 3293515) (lf 31338296188949) (lf 31338296188949)) (node (lf 8389091357) (lf 1144052856904466556) (lf 8389091357) (lf 8389091357)) (node (lf 105181121517887267174711324) (lf 9372063005305799114848) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 132507057856721) (lf 8191075029336124031002) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 122606218043535) (lf 3408249) (lf 122606218043535) (lf 122606218043535)) (node (lf 56630687899719) (lf 8486313008707584557086) (lf 56630687899719) (lf 56630687899719)) (node (lf 141302345474257) (lf 130853897535598) (lf 141302345474257) (lf 141302345474257)) (node (lf 13872528070710259515448) (lf 990879885126090784) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 15503515811) (lf 1144021518340046878) (lf 15503515811) (lf 15503515811)) (node (lf 6375989263) (lf 9371810775139363586092) (lf 6375989263) (lf 6375989263)) (node (lf 57731273269289) (lf 738678309348704270) (lf 57731273269289) (lf 57731273269289)) (node (lf 70927023841401) (lf 990906278237405264) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1204357) (lf 116061638510497148659695712) (lf 1153052357497454702) (lf 1204357)) (node (lf 90068884532267569981440010) (lf 1008913530458210348) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132505178595529) (lf 9298239972726016966702) (lf 132505178595529) (lf 132505178595529)) (node (lf 136904835915977) (lf 1153011674090831886) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403094675) (lf 3244331) (lf 8707854103567829532742) (lf 10403094675)) (node (lf 1564839) (lf 1135017070347386952) (lf 1564839) (lf 1564839)) (node (lf 15101239449) (lf 9298194946625347829824) (lf 15101239449) (lf 15101239449)) (node (lf 69826438291503) (lf 999889287162609684) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 981886983818403986) (lf 3342685) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8523341883) (lf 8265006119719660945432) (lf 8523341883) (lf 8523341883)) (node (lf 52232909938719) (lf 720654013691068430) (lf 52232909938719) (lf 52232909938719)) (node (lf 2056439) (lf 1062934181702877210) (lf 2056439) (lf 2056439))) (node (node (lf 6509830169) (lf 878294296514854936) (lf 6509830169) (lf 6509830169)) (node (lf 13490512069) (lf 9298167906335885885470) (lf 13490512069) (lf 13490512069)) (node (lf 13134604255219359170628) (lf 1044943977214443590) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 17114816699) (lf 9445624766435030515744) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 11074183301) (lf 141303956250817) (lf 990906273405468714) (lf 11074183301)) (node (lf 131403384938639) (lf 1135014320159031342) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 8855446060660679245876) (lf 46734814781461) (lf 46734814781461)) (node (lf 9150666052579047833768) (lf 9445615749340171108366) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 117108525703317) (lf 3506487) (lf 8781695128555888640080) (lf 117108525703317)) (node (lf 12953526453) (lf 1144031966183538774) (lf 12953526453) (lf 12953526453)) (node (lf 6241869907) (lf 9150611991234194735176) (lf 6241869907) (lf 6241869907)) (node (lf 9372026984762365821102) (lf 8560172037099036901396) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10537361557) (lf 3359079) (lf 10537361557) (lf 10537361557)) (node (lf 8657575969) (lf 9298194924635115274264) (lf 8657575969) (lf 8657575969)) (node (lf 1843297) (lf 90170691313696) (lf 1843297) (lf 1843297)) (node (lf 8389566565) (lf 8707800036183045177370) (lf 8389566565) (lf 8389566565))) (node (node (lf 1008911880453079196) (lf 878288799225069596) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 876623) (lf 8486403086197690269736) (lf 876623) (lf 876623)) (node (lf 9003074085041038983332) (lf 1153049059969204328) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304224719069) (lf 8707908125872637149216) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 598041) (lf 3211529) (lf 1153051255569743914) (lf 598041)) (node (lf 131954281660584) (lf 954870335869190202) (lf 131954281660584) (lf 131954281660584)) (node (lf 16443416773) (lf 9371846811632964010042) (lf 16443416773) (lf 16443416773)) (node (lf 68726792478821) (lf 8560289127390813863950) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10671562903) (lf 3227973) (lf 8781713150650979549278) (lf 10671562903)) (node (lf 137451705688242) (lf 1144039658134208579) (lf 137451705688242) (lf 137451705688242)) (node (lf 9224371956933029675162) (lf 9298167937122211463254) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13577380161132323209296) (lf 8707863083279293595668) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 88521357615247) (lf 3285391) (lf 88521357615247) (lf 88521357615247)) (node (lf 1859779) (lf 9371810766343270563868) (lf 1859779) (lf 1859779)) (node (lf 123710025212113) (lf 107764153352260) (lf 123710025212113) (lf 123710025212113)) (node (lf 9298276040562678857908) (lf 90170691239968) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8412490009117514285188) (lf 878300893987373086) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6241755205) (lf 9150666016837537234984) (lf 6241755205) (lf 6241755205)) (node (lf 9076870068535266164902) (lf 9445399576558056931342) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304358887647) (lf 990899681167638596) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 81605370723245044522893318) (lf 3490073) (lf 8781641078763290329156) (lf 81605370723245044522893318)) (node (lf 828761849185206420) (lf 1026927930309902400) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14430036119) (lf 8855337980866691924032) (lf 14430036119) (lf 14430036119)) (node (lf 139104396091621) (lf 9445426601454356086804) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10805780631) (lf 3244369) (lf 10805780631) (lf 10805780631)) (node (lf 4362444829) (lf 8264843990133075312664) (lf 4362444829) (lf 4362444829)) (node (lf 121510733455517) (lf 9298194966416557129828) (lf 121510733455517) (lf 121510733455517)) (node (lf 141303419314385) (lf 9445453626350655242266) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 8191210140627843104918) (lf 3506553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7896134315035445444742) (lf 9371756724247253647390) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15101206689) (lf 108863664209962) (lf 15101206689) (lf 15101206689)) (node (lf 16712114361) (lf 1071944679626719264) (lf 16712114361) (lf 16712114361))) (node (node (lf 1384489) (lf 878307491728326696) (lf 1384489) (lf 1384489)) (node (lf 16040730831) (lf 9298239971626505338924) (lf 16040730831) (lf 16040730831)) (node (lf 66527500738633) (lf 7674566188674247294990) (lf 66527500738633) (lf 66527500738633)) (node (lf 70927023808625) (lf 1071971071530221648) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 1335431) (lf 141304359002337) (lf 999906875724562474) (lf 1335431)) (node (lf 15906218149) (lf 1135014320024813612) (lf 15906218149) (lf 15906218149)) (node (lf 131955422773448) (lf 9150422829054728552500) (lf 131955422773448) (lf 131955422773448)) (node (lf 132506789388489) (lf 990869989521440782) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1220629) (lf 3359023) (lf 8707908146763358076998) (lf 1220629)) (node (lf 2023591) (lf 1026937276360065108) (lf 2023591) (lf 2023591)) (node (lf 16711950537) (lf 9298276011418640646208) (lf 16711950537) (lf 16711950537)) (node (lf 110621361578709332299202606) (lf 1153011674493485076) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 2214830107) (lf 3293535) (lf 2214830107) (lf 2214830107)) (node (lf 96114251527134608856825886) (lf 8412616101106624823320) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 105785658228184424664121374) (lf 891811142040076302) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2056419) (lf 8191237158922709663770) (lf 2056419) (lf 2056419))) (node (node (lf 88521357631641) (lf 878304192119652376) (lf 88521357631641) (lf 88521357631641)) (node (lf 15638012103) (lf 9372026940224896368670) (lf 15638012103) (lf 15638012103)) (node (lf 134706081112293) (lf 1112511167710609488) (lf 134706081112293) (lf 134706081112293)) (node (lf 2072701) (lf 8707800039481580060704) (lf 2072701) (lf 2072701)))) (node (node (node (lf 581639) (lf 9482770506747171569856) (lf 1071971067906097194) (lf 581639)) (node (lf 12953444525) (lf 900827139937992756) (lf 12953444525) (lf 12953444525)) (node (lf 64327135043605) (lf 8855464075059188760628) (lf 64327135043605) (lf 64327135043605)) (node (lf 7315742763) (lf 8707754993589701623822) (lf 7315742763) (lf 7315742763))) (node (node (lf 6641530511650192507012) (lf 3277117) (lf 9445804936808404729936) (lf 6641530511650192507012)) (node (lf 12953526441) (lf 1117015865977405536) (lf 12953526441) (lf 12953526441)) (node (lf 6376087579) (lf 9150620998433449492552) (lf 6376087579) (lf 6376087579)) (node (lf 62129856946281) (lf 8707754996888236507156) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14832378013) (lf 3539303) (lf 14832378013) (lf 14832378013)) (node (lf 17248559295) (lf 9371657643955939688476) (lf 17248559295) (lf 17248559295)) (node (lf 70925010329681) (lf 135800423792672) (lf 70925010329681) (lf 70925010329681)) (node (lf 7852564533) (lf 8560280126788628873242) (lf 7852564533) (lf 7852564533))) (node (node (lf 2886000675) (lf 878307490923020316) (lf 2886000675) (lf 2886000675)) (node (lf 876635) (lf 9371846801737359360040) (lf 876635) (lf 876635)) (node (lf 108203214782563847118798886) (lf 5682263785514463297550) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 1153060609606975724) (lf 9445804910420125663264) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 122891) (lf 3260687) (lf 8560181070686570725444) (lf 122891)) (node (lf 417827) (lf 1026927929907249210) (lf 417827) (lf 417827)) (node (lf 134704470204565) (lf 9150593969139103825978) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722662957) (lf 8707908115977032499214) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10671546503) (lf 3211591) (lf 9445804950002544263272) (lf 10671546503)) (node (lf 4362559533) (lf 1135033563021803622) (lf 4362559533) (lf 4362559533)) (node (lf 53332555767885) (lf 9150612004428334268512) (lf 53332555767885) (lf 53332555767885)) (node (lf 132507192107217) (lf 9445777882225291624468) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 122606352326807) (lf 3482023) (lf 122606352326807) (lf 122606352326807)) (node (lf 97926090784102505085681668) (lf 9371846795140289593372) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17248821471) (lf 114361223118928) (lf 17248821471) (lf 17248821471)) (node (lf 974935) (lf 990882088713158688) (lf 974935) (lf 974935))) (node (node (lf 1368103) (lf 954870333990141982) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 9372080988917983051816) (lf 5436465223) (lf 5436465223)) (node (lf 66527500755045) (lf 7231817309306648477710) (lf 66527500755045) (lf 66527500755045)) (node (lf 140204578824383) (lf 1071964474460454980) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 113260302033030) (lf 3244315) (lf 8707908145663846449220) (lf 113260302033030)) (node (lf 1098977826827436180) (lf 1135014321366990912) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101255893) (lf 8412724209487914467392) (lf 15101255893) (lf 15101255893)) (node (lf 1135039063399416036) (lf 7305631310497920057364) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12416458905) (lf 3473749) (lf 12416458905) (lf 12416458905)) (node (lf 8389042221) (lf 9297870665461944008728) (lf 8389042221) (lf 8389042221)) (node (lf 139103322218653) (lf 9298276031209849946212) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445818464107210014928) (lf 990882088310505498) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 18144022470681) (lf 3416479) (lf 18144022470681) (lf 18144022470681)) (node (lf 1646665) (lf 9150422816960100646942) (lf 1646665) (lf 1646665)) (node (lf 6913040483) (lf 891820490371940420) (lf 6913040483) (lf 6913040483)) (node (lf 16712016057) (lf 8117450185926272122912) (lf 16712016057) (lf 16712016057))) (node (node (lf 11342766245) (lf 1008913530189774888) (lf 11342766245) (lf 11342766245)) (node (lf 13893165199) (lf 8264979110216524578862) (lf 13893165199) (lf 13893165199)) (node (lf 66528037642281) (lf 8707583856803861233678) (lf 66528037642281) (lf 66528037642281)) (node (lf 70927023743041) (lf 1062970469345230940) (lf 70927023743041) (lf 70927023743041)))))) (node (node (node (node (node (lf 155653) (lf 70926889525345) (lf 1071978768111616094) (lf 155653)) (node (lf 128105521160357) (lf 1135014319756378152) (lf 128105521160357) (lf 128105521160357)) (node (lf 6510223439) (lf 9150449847353957941294) (lf 6510223439) (lf 6510223439)) (node (lf 132506789404901) (lf 891802895702867982) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 663567) (lf 3178785) (lf 8117504250012521594950) (lf 663567)) (node (lf 1564857) (lf 1008916280780783688) (lf 1564857) (lf 1564857)) (node (lf 16711950551) (lf 8486529200181396406336) (lf 16711950551) (lf 16711950551)) (node (lf 1957999) (lf 8781370836397368541204) (lf 1957999) (lf 1957999))) (node (node (lf 85232590957988797898440714) (lf 3490135) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564735) (lf 9150395792063801491480) (lf 1564735) (lf 1564735)) (node (lf 1135028616763703452) (lf 9298276037806919712880) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 811091) (lf 1153011674896138266) (lf 811091) (lf 811091))) (node (node (lf 53328528793625) (lf 3506559) (lf 53328528793625) (lf 53328528793625)) (node (lf 5436416071) (lf 8855301933377975222302) (lf 5436416071) (lf 5436416071)) (node (lf 15772442787) (lf 999906881429028932) (lf 15772442787) (lf 15772442787)) (node (lf 8523833403) (lf 9445615759235775758368) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1089541) (lf 141304358772929) (lf 936857579513495594) (lf 1089541)) (node (lf 61026049810447) (lf 900827139535339566) (lf 61026049810447) (lf 61026049810447)) (node (lf 5839151123) (lf 9298023803242437673012) (lf 5839151123) (lf 5839151123)) (node (lf 136905372803273) (lf 7305793436785970806798) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 83418980732527781374738436) (lf 3473717) (lf 8781641085360360095824) (lf 83418980732527781374738436)) (node (lf 3825639449) (lf 1144030866671910996) (lf 3825639449) (lf 3825639449)) (node (lf 1008923978503880856) (lf 9371909869724328706120) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 140203907735727) (lf 1044916484390076436) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2214830101) (lf 3490145) (lf 2214830101) (lf 2214830101)) (node (lf 12819325103) (lf 9371900836136794882072) (lf 12819325103) (lf 12819325103)) (node (lf 140202699579551) (lf 1044933529773604884) (lf 140202699579551) (lf 140202699579551)) (node (lf 1728691) (lf 8191246166121964421146) (lf 1728691) (lf 1728691))) (node (node (lf 106113677893785) (lf 1008913529116033048) (lf 106113677893785) (lf 106113677893785)) (node (lf 1044949476249747652) (lf 8412580081105698816040) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 128108474179749) (lf 1112519963803762768) (lf 128108474179749) (lf 128108474179749)) (node (lf 8658067549) (lf 8707854082677108604960) (lf 8658067549) (lf 8658067549)))) (node (node (node (lf 13355835527) (lf 3227907) (lf 1071977664975962154) (lf 13355835527)) (node (lf 12953428137) (lf 1035935128759353396) (lf 12953428137) (lf 12953428137)) (node (lf 12544308438262509764628) (lf 9372080995515052818484) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 15906726115) (lf 8707800029585975410702) (lf 15906726115) (lf 15906726115))) (node (node (lf 7822230220957885309060) (lf 3375425) (lf 8707908158857985982556) (lf 7822230220957885309060)) (node (lf 16711622809) (lf 1144037459110920259) (lf 16711622809) (lf 16711622809)) (node (lf 16846135515) (lf 9372026963314640552008) (lf 16846135515) (lf 16846135515)) (node (lf 70926084202577) (lf 8781587009179482718228) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 18144022454287) (lf 3260781) (lf 18144022454287) (lf 18144022454287)) (node (lf 1153027620231119008) (lf 6862999529118679597084) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 70925010313249) (lf 1112503467907874848) (lf 70925010313249) (lf 70925010313249)) (node (lf 16712114357) (lf 8707863086577828479002) (lf 16712114357) (lf 16712114357))) (node (node (lf 99517413531813) (lf 1035935127148740636) (lf 99517413531813) (lf 99517413531813)) (node (lf 1794243) (lf 9371954888128416448552) (lf 1794243) (lf 1794243)) (node (lf 131407277777063) (lf 7305577264003856629774) (lf 131407277777063) (lf 131407277777063)) (node (lf 2089087) (lf 122056797306922) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409156) (lf 3227925) (lf 8191291225207982391364) (lf 1409156)) (node (lf 1466515) (lf 1135014320964337722) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672278) (lf 9150666026733141884986) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 110016382146554406048989228) (lf 693635709294297108) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 18143619768341) (lf 3195211) (lf 18143619768341) (lf 18143619768341)) (node (lf 8389091381) (lf 1144046259834699888) (lf 8389091381) (lf 8389091381)) (node (lf 105180088500219139439820828) (lf 9298240000213807661152) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 141303419363537) (lf 7231844337501482516506) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 105014032031887) (lf 3539315) (lf 105014032031887) (lf 105014032031887)) (node (lf 1026930679425286276) (lf 9297942726354516951070) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15101305041) (lf 127555362652264) (lf 15101305041) (lf 15101305041)) (node (lf 2039929) (lf 1153011675298791456) (lf 2039929) (lf 2039929))) (node (node (lf 11745435815) (lf 1116999920575774750) (lf 11745435815) (lf 11745435815)) (node (lf 7449731143) (lf 9297996777246626889772) (lf 7449731143) (lf 7449731143)) (node (lf 62129454243881) (lf 8707556835206096961550) (lf 62129454243881) (lf 62129454243881)) (node (lf 9445881518900173848766) (lf 1062958374717325382) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 548899) (lf 70926621089857) (lf 1153049058962571368) (lf 548899)) (node (lf 90068884478223274941366282) (lf 900827139401121836) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7583965257) (lf 9298167915131978907694) (lf 7583965257) (lf 7583965257)) (node (lf 136905372803303) (lf 1044925283033743374) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1543675923) (lf 3522857) (lf 8781587036667273412678) (lf 1543675923)) (node (lf 1564851) (lf 1080973874818842696) (lf 1564851) (lf 1564851)) (node (lf 16711868569) (lf 9371972915721065496640) (lf 16711868569) (lf 16711868569)) (node (lf 62129856897071) (lf 891802896105521172) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 837756402579759250) (lf 3244381) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8523358271) (lf 9297996766251510611992) (lf 8523358271) (lf 8523358271)) (node (lf 69825498701911) (lf 806225706689396750) (lf 69825498701911) (lf 69825498701911)) (node (lf 2007267) (lf 990876586591207450) (lf 2007267) (lf 2007267))) (node (node (lf 35736342732825) (lf 107215269134347) (lf 35736342732825) (lf 35736342732825)) (node (lf 7047028805) (lf 8412724190796216795166) (lf 7047028805) (lf 7047028805)) (node (lf 59930430971973) (lf 1112503470458011718) (lf 59930430971973) (lf 59930430971973)) (node (lf 16980598971) (lf 8560181050895361425440) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1220741) (lf 141304224686305) (lf 1062958370958917674) (lf 1220741)) (node (lf 12819226767) (lf 1026927929101942830) (lf 12819226767) (lf 12819226767)) (node (lf 14430134419) (lf 8265105214304626065460) (lf 14430134419) (lf 14430134419)) (node (lf 9150666052579048063176) (lf 8560172033800502018062) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 117108525670547) (lf 3408183) (lf 8781650092559614853200) (lf 117108525670547)) (node (lf 8120705081) (lf 1080981571400237142) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867118911640) (lf 9371954905720602493000) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 9372026984762366017742) (lf 7305793440084505690132) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 88521223397525) (lf 3424613) (lf 88521223397525) (lf 88521223397525)) (node (lf 17114325167) (lf 9371954879332323426328) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161129118) (lf 936847139119169562) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 8121131109) (lf 8117504225823265783834) (lf 8121131109) (lf 8121131109))) (node (node (lf 864779649745649816) (lf 1116999920173121560) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 630795) (lf 9298023796645367906344) (lf 630795) (lf 630795)) (node (lf 8707908163813707907236) (lf 1112516666208354398) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 141304224768221) (lf 8707863089876363362336) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 204807) (lf 3514795) (lf 1071978764487606314) (lf 204807)) (node (lf 105564794618024) (lf 1144021519816441908) (lf 105564794618024) (lf 105564794618024)) (node (lf 14832804037) (lf 8265042167208377647162) (lf 14832804037) (lf 14832804037)) (node (lf 1126030764565946594) (lf 8707854072781503954958) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 5838725143) (lf 3547567) (lf 9445804943405474496604) (lf 5838725143)) (node (lf 3959775259) (lf 1117018065000661092) (lf 3959775259) (lf 3959775259)) (node (lf 14967070875) (lf 9150611997831264501844) (lf 14967070875) (lf 14967070875)) (node (lf 70926084153425) (lf 8707854076080038838292) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 17044242358287) (lf 3211631) (lf 17044242358287) (lf 17044242358287)) (node (lf 1614019) (lf 8855274910680699322396) (lf 1614019) (lf 1614019)) (node (lf 12987084341976450695200) (lf 1112518861070893088) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16443547861) (lf 9445777885523826507802) (lf 16443547861) (lf 16443547861))) (node (node (lf 125906229502117) (lf 1144021518205829148) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436448837) (lf 9298185926231953539112) (lf 5436448837) (lf 5436448837)) (node (lf 9076870068535266394310) (lf 8559955861018387841038) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 115457138711704186634616894) (lf 140748495257642) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 3154370575) (lf 3375385) (lf 8191345268403510935620) (lf 3154370575)) (node (lf 11363716797751741530132) (lf 963877535526600768) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14430134471) (lf 9372080998813587701818) (lf 14430134471) (lf 14430134471)) (node (lf 139104396091627) (lf 8559982885914686996500) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10330428900450345598996) (lf 3342667) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362510381) (lf 6862891440528599253016) (lf 4362510381) (lf 4362510381)) (node (lf 105181121531399715324264476) (lf 9372081019704308629600) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 16175177961) (lf 8560009910810986151962) (lf 16175177961) (lf 16175177961))) (node (node (lf 122608365592719) (lf 3424633) (lf 122608365592719) (lf 122608365592719)) (node (lf 98530627489893313900199942) (lf 8855247890182446678046) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709890896033) (lf 140749502185600) (lf 123709890896033) (lf 123709890896033)) (node (lf 13872496543863466164280) (lf 999887084515049504) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15503581351) (lf 878297596123529256) (lf 15503581351) (lf 15503581351)) (node (lf 7449731087) (lf 9371846803936382615596) (lf 7449731087) (lf 7449731087)) (node (lf 66528037642341) (lf 720654008523685902) (lf 66528037642341) (lf 66528037642341)) (node (lf 70927023841393) (lf 999913477492162640) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 1335429) (lf 116061638510497148122693696) (lf 891820483057057834) (lf 1335429)) (node (lf 1417261) (lf 1026927928967725100) (lf 1417261) (lf 1417261)) (node (lf 132506252353737) (lf 7084387492795500675124) (lf 132506252353737) (lf 132506252353737)) (node (lf 136904835915945) (lf 882783596853936142) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10403111059) (lf 3260715) (lf 8781641079862801956934) (lf 10403111059)) (node (lf 1564823) (lf 1144024269602144328) (lf 1564823) (lf 1564823)) (node (lf 16711852233) (lf 9150666030031676768320) (lf 16711852233) (lf 16711852233)) (node (lf 110621361578709332567834702) (lf 1044925283436396564) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 981886983952621714) (lf 3162463) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4228243487) (lf 8412580072309605793816) (lf 4228243487) (lf 4228243487)) (node (lf 69825364418591) (lf 1112477078420455438) (lf 69825364418591) (lf 69825364418591)) (node (lf 2023651) (lf 1071941381091835930) (lf 2023651) (lf 2023651))) (node (node (lf 53330676293657) (lf 878296495538143256) (lf 53330676293657) (lf 53330676293657)) (node (lf 128106595147973) (lf 9371954882630858309662) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307766132963) (lf 1112518863621029958) (lf 130307766132963) (lf 130307766132963)) (node (lf 16846250171) (lf 8117504229121800667168) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221666949) (lf 141303956119745) (lf 999913472794427434) (lf 13221666949)) (node (lf 131404458745999) (lf 1144021519413788718) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327672045637) (lf 9150593965840568942644) (lf 64327672045637) (lf 64327672045637)) (node (lf 9150666052578913616040) (lf 7674737325460087685134) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 117110136316053) (lf 3522871) (lf 9445777915210640457808) (lf 117110136316053)) (node (lf 12416622761) (lf 1026943873429831776) (lf 12416622761) (lf 12416622761)) (node (lf 8255152219) (lf 9298185943824139583560) (lf 8255152219) (lf 8255152219)) (node (lf 9372026984762097385646) (lf 7674737328758622568468) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14832345243) (lf 3408231) (lf 14832345243) (lf 14832345243)) (node (lf 70922862534689) (lf 9150666008041444212760) (lf 70922862534689) (lf 70922862534689)) (node (lf 53332690051153) (lf 98417297850400) (lf 53332690051153) (lf 53332690051153)) (node (lf 8389566549) (lf 8781587012478017601562) (lf 8389566549) (lf 8389566549))) (node (node (lf 1008911880453079192) (lf 878296495806578716) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 647179) (lf 8855337967672552390696) (lf 647179) (lf 647179)) (node (lf 1892455) (lf 1153057309863182440) (lf 1892455) (lf 1892455)) (node (lf 141304224653533) (lf 9445777888822361391136) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 598057) (lf 3227913) (lf 1153052355081388074) (lf 598057)) (node (lf 131954281644200) (lf 963877535123947578) (lf 131954281644200) (lf 131954281644200)) (node (lf 14295802005) (lf 9150548933142830039098) (lf 14295802005) (lf 14295802005)) (node (lf 59930565189677) (lf 8707863079980758712334) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10268893319) (lf 3260741) (lf 9445795937305731367006) (lf 10268893319)) (node (lf 1126004372998078618) (lf 1144039662764933220) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810525) (lf 9298185951520720978006) (lf 1810525) (lf 1810525)) (node (lf 13577380161132188991568) (lf 8781650059574266019860) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 105014166282395) (lf 3309935) (lf 105014166282395) (lf 105014166282395)) (node (lf 1613893) (lf 8412616103305648078876) (lf 1613893) (lf 1613893)) (node (lf 141302345490653) (lf 135802840711236) (lf 141302345490653) (lf 141302345490653)) (node (lf 991351) (lf 882795697656070176) (lf 991351) (lf 991351))) (node (node (lf 8412526037914533249156) (lf 878304192522305566) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7315497029) (lf 9298239969427482083368) (lf 7315497029) (lf 7315497029)) (node (lf 9076870067985174806694) (lf 5903651735997144842254) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304358887615) (lf 999906880422395972) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 96217938911367) (lf 3522841) (lf 9445723865418042146884) (lf 96217938911367)) (node (lf 1098979476296319140) (lf 1035935129564659776) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122609976631495) (lf 9150485886046581620800) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507057823917) (lf 738678309751357460) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 101715631349909) (lf 3260753) (lf 101715631349909) (lf 101715631349909)) (node (lf 8389140525) (lf 8412417942723020161048) (lf 8389140525) (lf 8389140525)) (node (lf 139103053766813) (lf 9150666049822886068324) (lf 139103053766813) (lf 139103053766813)) (node (lf 17248952553) (lf 882795697253416986) (lf 17248952553) (lf 17248952553))) (node (node (lf 8191210140627843104910) (lf 3539321) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8486430125394151096454) (lf 8264979101420431556638) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17248821409) (lf 135804450734122) (lf 17248821409) (lf 17248821409)) (node (lf 17249018089) (lf 1153009474127347744) (lf 17249018089) (lf 17249018089))) (node (node (lf 7046766631) (lf 900827139132686376) (lf 7046766631) (lf 7046766631)) (node (lf 14027448463) (lf 9372026947921477763116) (lf 14027448463) (lf 14027448463)) (node (lf 66527500738601) (lf 8117288046444081840142) (lf 66527500738601) (lf 66527500738601)) (node (lf 70927023808609) (lf 1153035864823038032) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1597575) (lf 141304359002305) (lf 1044942872669356074) (lf 1597575)) (node (lf 1941677) (lf 1144021519279570988) (lf 1941677) (lf 1941677)) (node (lf 131956429430990) (lf 9297996781644673400884) (lf 131956429430990) (lf 131956429430990)) (node (lf 132506789388457) (lf 1044913185855193102) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 46731190542357) (lf 3440943) (lf 9445795924111591833670) (lf 46731190542357)) (node (lf 2023575) (lf 1035944475614822484) (lf 2023575) (lf 2023575)) (node (lf 15101141145) (lf 9372062987713613070400) (lf 15101141145) (lf 15101141145)) (node (lf 140203907735787) (lf 882786895388819476) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 51129505521691) (lf 3318163) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953575611) (lf 8486403077401597247512) (lf 12953575611) (lf 12953575611)) (node (lf 105785658228184424395685918) (lf 990890333842407438) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2056403) (lf 8560172040397571784730) (lf 2056403) (lf 2056403))) (node (node (lf 106113677910173) (lf 878307490654584856) (lf 106113677910173) (lf 106113677910173)) (node (lf 14027399365) (lf 9372080983420424912926) (lf 14027399365) (lf 14027399365)) (node (lf 130307766132933) (lf 1044949474772582480) (lf 130307766132933) (lf 130307766132933)) (node (lf 8389615725) (lf 8781587015776552484896) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 4764852231) (lf 9482770506746634698944) (lf 1153035862406725674) (lf 4764852231)) (node (lf 16174669997) (lf 954870335466537012) (lf 16174669997) (lf 16174669997)) (node (lf 12544308438262509879364) (lf 9298185932829023305780) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7449960547) (lf 9445624756539425865742) (lf 7449960547) (lf 7449960547))) (node (node (lf 7822122132367603810436) (lf 3309885) (lf 8560289170271767347292) (lf 7822122132367603810436)) (node (lf 12953526425) (lf 1135030259721961483) (lf 12953526425) (lf 12953526425)) (node (lf 6107586587) (lf 9298194951023394340936) (lf 6107586587) (lf 6107586587)) (node (lf 70926084202605) (lf 8117504222524730900500) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14832345237) (lf 3309929) (lf 14832345237) (lf 14832345237)) (node (lf 12953526433) (lf 8412471988117571960860) (lf 12953526433) (lf 12953526433)) (node (lf 53332689952801) (lf 891811143248035872) (lf 53332689952801) (lf 53332689952801)) (node (lf 7852433461) (lf 8707854079378573721626) (lf 7852433461) (lf 7852433461))) (node (node (lf 6644129827) (lf 900827138327379996) (lf 6644129827) (lf 6644129827)) (node (lf 99740291233317385855844362) (lf 9298113868637915480104) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 108203214782563847118569510) (lf 5903624714399380570126) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 1153060609606975708) (lf 107763145932842) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 221195) (lf 3440913) (lf 8707755023276515573828) (lf 221195)) (node (lf 417811) (lf 1035935129162006586) (lf 417811) (lf 417811)) (node (lf 9003002017000365523092) (lf 9298167921729048674362) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727060930605) (lf 8781695092272004923406) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14429708439) (lf 3227975) (lf 9445804952201567518828) (lf 14429708439)) (node (lf 4362559517) (lf 1144040762276560998) (lf 4362559517) (lf 4362559517)) (node (lf 68725987057749) (lf 9298185957018279116896) (lf 68725987057749) (lf 68725987057749)) (node (lf 16175194349) (lf 8781713109969049321492) (lf 16175194349) (lf 16175194349))) (node (node (lf 105014166282383) (lf 3359091) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681079912863791333380) (lf 8412670146501176623132) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321377) (lf 114360216117328) (lf 15101321377) (lf 15101321377)) (node (lf 2040055) (lf 999889287967916064) (lf 2040055) (lf 2040055))) (node (node (lf 3154452519) (lf 1008913529518686238) (lf 3154452519) (lf 3154452519)) (node (lf 6376005711) (lf 6862999537914772619308) (lf 6376005711) (lf 6376005711)) (node (lf 57731273498697) (lf 7674539167076483022862) (lf 57731273498697) (lf 57731273498697)) (node (lf 140203773386943) (lf 1153029267753271364) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 113261375774854) (lf 3277083) (lf 8781695121958818873412) (lf 113261375774854)) (node (lf 466967) (lf 1144021520621748288) (lf 466967) (lf 466967)) (node (lf 14430150857) (lf 8855446067257749012544) (lf 14430150857) (lf 14430150857)) (node (lf 1080994218402152620) (lf 7674566191972782178324) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 828750302635278484) (lf 3490133) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11658630516849915559964) (lf 9297915701458217795608) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 139103053717661) (lf 9372063007504822370404) (lf 139103053717661) (lf 139103053717661)) (node (lf 1007733) (lf 999889287565262874) (lf 1007733) (lf 1007733))) (node (node (lf 35736342749213) (lf 3359103) (lf 35736342749213) (lf 35736342749213)) (node (lf 44535120453701) (lf 9371783745845017919518) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504023779) (lf 1112497972765573188) (lf 15504023779) (lf 15504023779)) (node (lf 9445854497302812360888) (lf 8191237162221244547104) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 128104447402149) (lf 1026927928699289640) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040845519) (lf 9150422825756193669166) (lf 16040845519) (lf 16040845519)) (node (lf 62129453998121) (lf 8781370833098833657870) (lf 62129453998121) (lf 62129453998121)) (node (lf 70927023611969) (lf 1071977668599988316) (lf 70927023611969) (lf 70927023611969)))))) (node (node (node (node (node (lf 286725) (lf 70926889525313) (lf 1153043561404432478) (lf 286725)) (node (lf 15637881001) (lf 1144021519011135528) (lf 15637881001) (lf 15637881001)) (node (lf 7583965263) (lf 9298023799943902789678) (lf 7583965263) (lf 7583965263)) (node (lf 136904835916005) (lf 936838891976654862) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5436088335) (lf 3359011) (lf 8191291226307494019142) (lf 5436088335)) (node (lf 1515687) (lf 1026930679290298440) (lf 1515687) (lf 1515687)) (node (lf 15101255833) (lf 8855464081656258527296) (lf 15101255833) (lf 15101255833)) (node (lf 62129856929895) (lf 9445453623052120358932) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 87421711769747) (lf 3539287) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362592315) (lf 9297969744653746339864) (lf 4362592315) (lf 4362592315)) (node (lf 1135030266232471708) (lf 9372063014101892137072) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 111830139851395718072385586) (lf 882790193923702810) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4362346527) (lf 3539327) (lf 4362346527) (lf 4362346527)) (node (lf 7047028807) (lf 9150449838557864919070) (lf 7047028807) (lf 7047028807)) (node (lf 1876069) (lf 1044942877702815812) (lf 1876069) (lf 1876069)) (node (lf 17114833147) (lf 7674737335355692335136) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 172037) (lf 141304224751857) (lf 990900775847247914) (lf 172037)) (node (lf 11142328850567594819598) (lf 954870335063883822) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430150867) (lf 9371810779537410097204) (lf 14430150867) (lf 14430150867)) (node (lf 136905372803241) (lf 7674728318260832927758) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 83418980840616371656237074) (lf 3506485) (lf 9445723872015111913552) (lf 83418980840616371656237074)) (node (lf 8120639541) (lf 1008923977362178134) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867253227672) (lf 8486511190180933402696) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 140203773485287) (lf 1062930883167993876) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 51129505521685) (lf 3514795) (lf 51129505521685) (lf 51129505521685)) (node (lf 12819325087) (lf 8855446045267516456984) (lf 12819325087) (lf 12819325087)) (node (lf 9371954918371161194702) (lf 98417297801242) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9224480056518695862450) (lf 8560181047596826542106) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 123705863938201) (lf 1026927927625547800) (lf 123705863938201) (lf 123705863938201)) (node (lf 647245) (lf 8486367057400671240232) (lf 647245) (lf 647245)) (node (lf 134706081079493) (lf 1044956071842349148) (lf 134706081079493) (lf 134706081079493)) (node (lf 8389566557) (lf 8781641058972081029152) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 13355901063) (lf 3293443) (lf 1153042459476590634) (lf 13355901063)) (node (lf 16174653609) (lf 1080971125033140276) (lf 16174653609) (lf 16174653609)) (node (lf 14832804051) (lf 8265006138411358617658) (lf 14832804051) (lf 14832804051)) (node (lf 16846266603) (lf 8781587005880947834894) (lf 16846266603) (lf 16846266603))) (node (node (lf 1237015) (lf 3440961) (lf 9445777921807710224476) (lf 1237015)) (node (lf 9150449853405299277976) (lf 1144037463741677664) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14832853147) (lf 9372062992111659581512) (lf 14832853147) (lf 14832853147)) (node (lf 70926084186217) (lf 9445669795834234535956) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 34636831121435) (lf 3309933) (lf 34636831121435) (lf 34636831121435)) (node (lf 1597507) (lf 7084360458003596869660) (lf 1597507) (lf 1597507)) (node (lf 70925010214945) (lf 1112511164489383968) (lf 70925010214945) (lf 70925010214945)) (node (lf 16980549861) (lf 8781650062872800903194) (lf 16980549861) (lf 16980549861))) (node (node (lf 125905692598437) (lf 1080971123422527516) (lf 125905692598437) (lf 125905692598437)) (node (lf 1925315) (lf 8486529186987256873000) (lf 1925315) (lf 1925315)) (node (lf 128108608413863) (lf 7674512145478718750734) (lf 128108608413863) (lf 128108608413863)) (node (lf 70927023726687) (lf 127554355527722) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1409180) (lf 3277077) (lf 8560226106682844512324) (lf 1409180)) (node (lf 1482805) (lf 1144021520219095098) (lf 1482805) (lf 1482805)) (node (lf 12618104419007622332438) (lf 9298239979323086733370) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 110016824881924623630434348) (lf 7305604288900155785236) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1677910037) (lf 3244363) (lf 1677910037) (lf 1677910037)) (node (lf 3959791645) (lf 1135043458626453624) (lf 3959791645) (lf 3959791645)) (node (lf 105181121531399715726983196) (lf 9372026976508780085344) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17248952559) (lf 7305631313796454940698) (lf 17248952559) (lf 17248952559))) (node (node (lf 122606218076303) (lf 3252619) (lf 122606218076303) (lf 122606218076303)) (node (lf 1026937276495052932) (lf 6862999530218191224862) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17248821469) (lf 135805256630376) (lf 17248821469) (lf 17248821469)) (node (lf 13872528070710259515496) (lf 882793492458586144) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 11342766215) (lf 1134993975838007326) (lf 11342766215) (lf 11342766215)) (node (lf 5302181903) (lf 8265006130714777223212) (lf 5302181903) (lf 5302181903)) (node (lf 66527500755017) (lf 8781343811501069385742) (lf 66527500755017) (lf 66527500755017)) (node (lf 9408965512754617893054) (lf 1071965573972082758) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926620958785) (lf 1071986464693010540) (lf 77978150488493595035746308)) (node (lf 90068884532267570048622602) (lf 963877534184423468) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7584096337) (lf 9371954891426951331886) (lf 7584096337) (lf 7584096337)) (node (lf 132506789404873) (lf 1062939681543258126) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1812111379) (lf 3162411) (lf 9445669823322025230406) (lf 1812111379)) (node (lf 1466535) (lf 1117002671837872200) (lf 1466535) (lf 1466535)) (node (lf 15101239497) (lf 8855473088855513284672) (lf 15101239497) (lf 15101239497)) (node (lf 69826572574767) (lf 936838892379308052) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 981871590655615122) (lf 3277149) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4228341807) (lf 9371783742546483036184) (lf 4228341807) (lf 4228341807)) (node (lf 53332690001951) (lf 806229005224329230) (lf 53332690001951) (lf 53332690001951)) (node (lf 2007251) (lf 999883785980166170) (lf 2007251) (lf 2007251))) (node (node (lf 4362346525) (lf 878287699444989976) (lf 4362346525) (lf 4362346525)) (node (lf 7047094345) (lf 8855446048566051340318) (lf 7047094345) (lf 7047094345)) (node (lf 64328745918533) (lf 990900781685899334) (lf 64328745918533) (lf 64328745918533)) (node (lf 17114816747) (lf 8707755003485306273824) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1351813) (lf 141304224686273) (lf 1071965570347876394) (lf 1351813)) (node (lf 16040583343) (lf 1080971124630487086) (lf 16040583343) (lf 16040583343)) (node (lf 8043744303020015894674) (lf 9150548929844295155764) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9150666052579048063144) (lf 8707745986390446866446) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 117110136283283) (lf 3424567) (lf 9445732879214366670928) (lf 117110136283283)) (node (lf 8120639529) (lf 1117010368419266646) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 8486529204579442917448) (lf 1794139) (lf 1794139)) (node (lf 9372026984762366017710) (lf 7674728321559367811092) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10805813403) (lf 3457381) (lf 10805813403) (lf 10805813403)) (node (lf 17114325151) (lf 9298185917435860516888) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918370892693662) (lf 1112503467505221658) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 8121131093) (lf 8191291202118238208026) (lf 8121131093) (lf 8121131093))) (node (node (lf 1008894837821505688) (lf 1135014318682636312) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 647235) (lf 9371810772940340330536) (lf 647235) (lf 647235)) (node (lf 9003056068993060733092) (lf 1112518865231642718) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 139105067180253) (lf 8781650066171335786528) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 335877) (lf 3547567) (lf 1153043558988234794) (lf 335877)) (node (lf 131953073684648) (lf 878307492936286266) (lf 131953073684648) (lf 131953073684648)) (node (lf 16443482325) (lf 8855337977568157040698) (lf 16443482325) (lf 16443482325)) (node (lf 1941613) (lf 8781641049076476379150) (lf 1941613) (lf 1941613))) (node (node (lf 84023517438318590189256710) (lf 3178821) (lf 8781695136252470034526) (lf 84023517438318590189256710)) (node (lf 8254873643) (lf 1135032458745249859) (lf 8254873643) (lf 8254873643)) (node (lf 14698569883) (lf 9298185950421209350228) (lf 14698569883) (lf 14698569883)) (node (lf 111225898279995991999184976) (lf 9445723839029763080212) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 52228882915343) (lf 3244399) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630403) (lf 9297996768450533867548) (lf 1630403) (lf 1630403)) (node (lf 12987084341976450596896) (lf 1112519960582537248) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 16443547829) (lf 8781713113267584204826) (lf 16443547829) (lf 16443547829))) (node (node (lf 6641602578041397330052) (lf 878294296917508126) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6241787981) (lf 8855473075661373751336) (lf 6241787981) (lf 6241787981)) (node (lf 9076870068535266394278) (lf 8707529813608332689422) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 115457138711701987074490430) (lf 891820489365307460) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 5301854223) (lf 3408153) (lf 8560280149878373056580) (lf 5301854223)) (node (lf 101716973625493) (lf 1008911876090257472) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038151) (lf 8265042170506912530496) (lf 14967038151) (lf 14967038151)) (node (lf 130307900350637) (lf 8707556838504631844884) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 88520954929301) (lf 3178833) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362510365) (lf 7084252369413516525592) (lf 4362510365) (lf 4362510365)) (node (lf 139103322218715) (lf 8855473108646722584676) (lf 139103322218715) (lf 139103322218715)) (node (lf 17248952557) (lf 8707583863400931000346) (lf 17248952557) (lf 17248952557))) (node (node (lf 7010483411371519295630) (lf 3449251) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 98531217785703672605851654) (lf 9150395795362336374814) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345474209) (lf 140754065588352) (lf 141302345474209) (lf 141302345474209)) (node (lf 13872528070710259417144) (lf 1044923081459843104) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 15503515783) (lf 878300894658461736) (lf 15503515783) (lf 15503515783)) (node (lf 14027448519) (lf 9298167914032467279916) (lf 14027448519) (lf 14027448519)) (node (lf 62129454227529) (lf 7231844330904412749838) (lf 62129454227529) (lf 62129454227529)) (node (lf 70927023841377) (lf 1044949473765949520) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1597573) (lf 141304359002361) (lf 936856480001851434) (lf 1597573)) (node (lf 7315234859) (lf 1080971124496269356) (lf 7315234859) (lf 7315234859)) (node (lf 1080987069898670280) (lf 8264979113515059462196) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 128108608430249) (lf 891790796242894862) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14161240211) (lf 3309867) (lf 8707863110767084290118) (lf 14161240211)) (node (lf 2023615) (lf 963886881576763476) (lf 2023615) (lf 2023615)) (node (lf 14295834777) (lf 9298239982621621616704) (lf 14295834777) (lf 14295834777)) (node (lf 110620845065368920025317422) (lf 1062939681945911316) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1286173) (lf 3211615) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 8855301930079440338968) (lf 8523341871) (lf 8523341871)) (node (lf 105785658228184424664186958) (lf 98417297702926) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2023635) (lf 7674728324857902694426) (lf 2023635) (lf 2023635))) (node (node (lf 6510092321) (lf 878297595049787416) (lf 6510092321) (lf 6510092321)) (node (lf 14027399367) (lf 9298185920734395400222) (lf 14027399367) (lf 14027399367)) (node (lf 128108474425541) (lf 990906279244038224) (lf 128108474425541) (lf 128108474425541)) (node (lf 16846119099) (lf 8191291205416773091360) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1105927) (lf 9482770506747171700960) (lf 1044949469739221034) (lf 1105927)) (node (lf 1071961176664227982) (lf 878304193998700596) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995510293) (lf 9298167918430513791028) (lf 51132995510293) (lf 51132995510293)) (node (lf 1925227) (lf 8191246159524894654478) (lf 1925227) (lf 1925227))) (node (node (lf 117110136348821) (lf 3178813) (lf 8781713142954398154832) (lf 117110136348821)) (node (lf 12416622745) (lf 1035951072684589152) (lf 12416622745) (lf 12416622745)) (node (lf 6241869851) (lf 9371972920119112007752) (lf 6241869851) (lf 6241869851)) (node (lf 9372022478413690945710) (lf 8117459186528457113620) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10805813397) (lf 3424615) (lf 10805813397) (lf 10805813397)) (node (lf 11806492703664705568800) (lf 9298239960631389061144) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 70925010329693) (lf 90170691870752) (lf 70925010329693) (lf 70925010329693)) (node (lf 8389566517) (lf 9445669799132769419290) (lf 8389566517) (lf 8389566517))) (node (node (lf 1008911880453062808) (lf 878297595318222876) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 745539) (lf 9150485872852442087464) (lf 745539) (lf 745539)) (node (lf 61029942616135) (lf 1112519965682810988) (lf 61029942616135) (lf 61029942616135)) (node (lf 139104664527069) (lf 8781713116566119088160) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4899282969) (lf 3162383) (lf 7674737355146901635140) (lf 4899282969)) (node (lf 434227) (lf 1008908577555374138) (lf 434227) (lf 434227)) (node (lf 134705007206597) (lf 8486511182484352008250) (lf 134705007206597) (lf 134705007206597)) (node (lf 68726792478765) (lf 8781650056275731136526) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10671546515) (lf 3293509) (lf 8781713156148537688168) (lf 10671546515)) (node (lf 137451504287898) (lf 1080990367493259366) (lf 137451504287898) (lf 137451504287898)) (node (lf 53332555817045) (lf 9372026971011221946454) (lf 53332555817045) (lf 53332555817045)) (node (lf 132507192107241) (lf 8707908119275567382548) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 122606352326811) (lf 3441009) (lf 122606352326811) (lf 122606352326811)) (node (lf 55531042054213) (lf 8855337961075482624028) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025212065) (lf 108863664980038) (lf 123710025212065) (lf 123710025212065)) (node (lf 1040503) (lf 891802896910827552) (lf 1040503) (lf 1040503))) (node (node (lf 8412526040113556504708) (lf 878307491057238046) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7315628109) (lf 9372026945722454507560) (lf 7315628109) (lf 7315628109)) (node (lf 1908841) (lf 738675010813771790) (lf 1908841) (lf 1908841)) (node (lf 141304358756543) (lf 1044942876696182852) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 113811198828687) (lf 3162395) (lf 8560289157077627813956) (lf 113811198828687)) (node (lf 1098979476296319124) (lf 1080971125838446656) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122609976533143) (lf 9298059838636526469184) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104396091565) (lf 720657307058569236) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10805780629) (lf 3293521) (lf 10805780629) (lf 10805780629)) (node (lf 8389140509) (lf 8855139800492854706200) (lf 8389140509) (lf 8389140509)) (node (lf 139103322218709) (lf 9298240002412830916708) (lf 139103322218709) (lf 139103322218709)) (node (lf 16175145169) (lf 891802896508174362) (lf 16175145169) (lf 16175145169))) (node (node (lf 8191210140627843072142) (lf 3187075) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8486466154191170060422) (lf 8412553054010376405022) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141302345375905) (lf 135804584968234) (lf 141302345375905) (lf 141302345375905)) (node (lf 141303956185273) (lf 7305793446681575456800) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7046897705) (lf 954870334661230632) (lf 7046897705) (lf 7046897705)) (node (lf 14966972615) (lf 9372080991117006307372) (lf 14966972615) (lf 14966972615)) (node (lf 57731139051561) (lf 8191075022739054264334) (lf 57731139051561) (lf 57731139051561)) (node (lf 70927023808577) (lf 999920074561929308) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1597587) (lf 141304358969585) (lf 1062957271447273514) (lf 1597587)) (node (lf 15906218149) (lf 878300895061114926) (lf 15906218149) (lf 15906218149)) (node (lf 131956429430984) (lf 7896071253637961613364) (lf 131956429430984) (lf 131956429430984)) (node (lf 136904835899593) (lf 1062927584633110542) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 46732801155093) (lf 3522863) (lf 8191345275000580702288) (lf 46732801155093)) (node (lf 9076653869361316282518) (lf 1080980471888609364) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711950489) (lf 9372081002112122585152) (lf 16711950489) (lf 16711950489)) (node (lf 140203907735783) (lf 936830091722571796) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1946378261) (lf 3342687) (lf 1946378261) (lf 1946378261)) (node (lf 12953575599) (lf 9371846792941266337816) (lf 12953575599) (lf 12953575599)) (node (lf 140202833862871) (lf 1044933529370951694) (lf 140202833862871) (lf 140202833862871)) (node (lf 2056371) (lf 8707745992987516633114) (lf 2056371) (lf 2056371))) (node (node (lf 123705863954589) (lf 900827138058944536) (lf 123705863954589) (lf 123705863954589)) (node (lf 128107132035269) (lf 9297969753449839362088) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307766132901) (lf 1062963873282097232) (lf 130307766132901) (lf 130307766132901)) (node (lf 8389615709) (lf 9445669802431304302624) (lf 8389615709) (lf 8389615709)))) (node (node (node (lf 4764917767) (lf 9482770504547611443392) (lf 999920069864292394) (lf 4764917767)) (node (lf 12953444521) (lf 963877534721294388) (lf 12953444521) (lf 12953444521)) (node (lf 12544200348022960848916) (lf 9150666023434607001652) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8255299691) (lf 8117504219226196017166) (lf 8255299691) (lf 8255299691))) (node (node (lf 7822230220957885309074) (lf 3326269) (lf 8707863122861712195676) (lf 7822230220957885309074)) (node (lf 16711688377) (lf 1135030259721961539) (lf 16711688377) (lf 16711688377)) (node (lf 8255135771) (lf 9371981927318366765128) (lf 8255135771) (lf 8255135771)) (node (lf 62129856946257) (lf 8191291198819703324692) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 990879889489084564) (lf 3178861) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 17248559289) (lf 6641602571436743295004) (lf 17248559289) (lf 17248559289)) (node (lf 70925010329633) (lf 936836688792412192) (lf 70925010329633) (lf 70925010329633)) (node (lf 16980582645) (lf 8781641055673546145818) (lf 16980582645) (lf 16980582645))) (node (node (lf 10699552943005631823907) (lf 954870333855924252) (lf 10699552943005631823907) (lf 10699552943005631823907)) (node (lf 1695939) (lf 8855446054063609479208) (lf 1695939) (lf 1695939)) (node (lf 131407277777123) (lf 738671712278839310) (lf 131407277777123) (lf 131407277777123)) (node (lf 1153060609606910172) (lf 108862657577002) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 352267) (lf 3457297) (lf 8781541999571487998020) (lf 352267)) (node (lf 1482931) (lf 1080971125435793466) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 8855464078357723643962) (lf 1761367) (lf 1761367)) (node (lf 68726792429613) (lf 8781713106670514438158) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14429642887) (lf 3293511) (lf 14429642887) (lf 14429642887)) (node (lf 8389140539) (lf 1117024662070427760) (lf 8389140539) (lf 8389140539)) (node (lf 68725987057741) (lf 9298194964217533874272) (lf 68725987057741) (lf 68725987057741)) (node (lf 141303419363561) (lf 9445795896623801139220) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 122606352326799) (lf 3391859) (lf 122606352326799) (lf 122606352326799)) (node (lf 97926681115943859833552900) (lf 9298113862040845713436) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 141302345490641) (lf 135803646017616) (lf 141302345490641) (lf 141302345490641)) (node (lf 2089207) (lf 1044925284241702944) (lf 2089207) (lf 2089207))) (node (node (lf 6912548903) (lf 1026927928028200990) (lf 6912548903) (lf 6912548903)) (node (lf 7449747535) (lf 7084360466799689891884) (lf 7449747535) (lf 7449747535)) (node (lf 57731273498665) (lf 8117261024846317568014) (lf 57731273498665) (lf 57731273498665)) (node (lf 9445881521099734106334) (lf 936857585150722118) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 113261375897743) (lf 3293467) (lf 9445777908613570691140) (lf 113261375897743)) (node (lf 319511) (lf 954873085252239432) (lf 319511) (lf 319511)) (node (lf 16711868629) (lf 9150593972437638709312) (lf 16711868629) (lf 16711868629)) (node (lf 1135039063399415980) (lf 8191075026037589147668) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 85231410240267290920763402) (lf 3359063) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11658900736126495326236) (lf 8412490000317058220056) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 1135030266232520916) (lf 9372081021903331885156) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 958547) (lf 1044925283839049754) (lf 958547) (lf 958547))) (node (node (lf 53328528793629) (lf 3383707) (lf 53328528793629) (lf 53328528793629)) (node (lf 57729259987013) (lf 8265006123018195828766) (lf 57729259987013) (lf 57729259987013)) (node (lf 15772459235) (lf 936856486645727300) (lf 15772459235) (lf 15772459235)) (node (lf 2056315) (lf 8560172043696106668064) (lf 2056315) (lf 2056315))) (node (node (lf 15637749927) (lf 1035935127954047016) (lf 15637749927) (lf 15637749927)) (node (lf 14966972559) (lf 8412580084404233699374) (lf 14966972559) (lf 14966972559)) (node (lf 66527500509225) (lf 9445453619753585475598) (lf 66527500509225) (lf 66527500509225)) (node (lf 70926889590897) (lf 1153042461892804700) (lf 70926889590897) (lf 70926889590897)))))) (node (node (node (node (node (lf 286739) (lf 70926889394241) (lf 1062977066414997608) (lf 286739)) (node (lf 1044936279962468516) (lf 878300894926897196) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7583965261) (lf 8412616113201252728878) (lf 7583965261) (lf 7583965261)) (node (lf 128108608659657) (lf 990882087505199118) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 663585) (lf 3375401) (lf 8560226107782356140102) (lf 663585)) (node (lf 1515671) (lf 1035937878545055816) (lf 1515671) (lf 1515671)) (node (lf 16711868617) (lf 9150611986836148224064) (lf 16711868617) (lf 16711868617)) (node (lf 62129856929839) (lf 90169885933588) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 102815008792731) (lf 3178845) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362592303) (lf 8264979098121896673304) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 9372081028500401651824) (lf 1826911) (lf 1826911)) (node (lf 2023669) (lf 891797393312661530) (lf 2023669) (lf 2023669))) (node (node (lf 6509830175) (lf 3178881) (lf 6509830175) (lf 6509830175)) (node (lf 57729796874309) (lf 9298023791147809767454) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731139264581) (lf 1062957276212330564) (lf 57731139264581) (lf 57731139264581)) (node (lf 16980599019) (lf 8117459193125526880288) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 565253) (lf 141304224751841) (lf 999907975236206634) (lf 565253)) (node (lf 11745419407) (lf 963877534318641198) (lf 11745419407) (lf 11745419407)) (node (lf 14698586323) (lf 8412616116499787612212) (lf 14698586323) (lf 14698586323)) (node (lf 132506789159081) (lf 8117450176030667472910) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 83418980840616371454885892) (lf 3522869) (lf 8560289163674697580624) (lf 83418980840616371454885892)) (node (lf 4362543145) (lf 1026938375871692886) (lf 4362543145) (lf 4362543145)) (node (lf 1117010369560772760) (lf 8855446071655795523656) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 131407411994799) (lf 1071938082556952596) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 6241394717) (lf 3539297) (lf 6241394717) (lf 6241394717)) (node (lf 17114325179) (lf 9150593950447406153752) (lf 17114325179) (lf 17114325179)) (node (lf 8265145767599913156766) (lf 882803943590625306) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2007157) (lf 8707755000186771390490) (lf 2007157) (lf 2007157))) (node (node (lf 123708011454621) (lf 1035935126880305176) (lf 123708011454621) (lf 123708011454621)) (node (lf 745549) (lf 8855301938875533361192) (lf 745549) (lf 745549)) (node (lf 9003074085041039229124) (lf 1112518865097424988) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 8389501021) (lf 9445723845626832846880) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 1044957166320730154) (lf 13356032135)) (node (lf 16174817453) (lf 1116999922052169780) (lf 16174817453) (lf 16174817453)) (node (lf 14295916741) (lf 9150449853951027707962) (lf 14295916741) (lf 14295916741)) (node (lf 16040943843) (lf 9445669792535699652622) (lf 16040943843) (lf 16040943843))) (node (node (lf 2080579607) (lf 3473729) (lf 8781713149551467921500) (lf 2080579607)) (node (lf 1531963) (lf 1035953271707844708) (lf 1531963) (lf 1531963)) (node (lf 14967070931) (lf 9372081006510169096264) (lf 14967070931) (lf 14967070931)) (node (lf 62129722695761) (lf 8191345242015231868948) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 52229017165851) (lf 3342701) (lf 52229017165851) (lf 52229017165851)) (node (lf 565315) (lf 7084387479601361141788) (lf 565315) (lf 565315)) (node (lf 12987084341976450695248) (lf 1044933530578911264) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 16980549845) (lf 9445732849527552720922) (lf 16980549845) (lf 16980549845))) (node (node (lf 125906229469349) (lf 1116999920441557020) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925339) (lf 8855464068462118993960) (lf 1925339) (lf 1925339)) (node (lf 131407143526599) (lf 8117234003248553295886) (lf 131407143526599) (lf 131407143526599)) (node (lf 69827243663455) (lf 129753378816042) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 11544002692) (lf 3326229) (lf 8707800059272789360708) (lf 11544002692)) (node (lf 3825639445) (lf 900827140743299136) (lf 3825639445) (lf 3825639445)) (node (lf 12618104422856248573974) (lf 9372026955618059157562) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 110016824868412175078228012) (lf 7674539170375017906196) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 2214797333) (lf 3260747) (lf 2214797333) (lf 2214797333)) (node (lf 8389091373) (lf 1144050657881211000) (lf 8389091373) (lf 8389091373)) (node (lf 105181121531399715726917660) (lf 9298276029010826690656) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16175194321) (lf 7674566195271317061658) (lf 16175194321) (lf 16175194321))) (node (node (lf 122608365592731) (lf 3375481) (lf 122608365592731) (lf 122608365592731)) (node (lf 1630279) (lf 8412526032412612132894) (lf 1630279) (lf 1630279)) (node (lf 15101304993) (lf 129754385907820) (lf 15101304993) (lf 15101304993)) (node (lf 113643749955258445950943288) (lf 936836688792338464) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15503532199) (lf 1135014319085289502) (lf 15503532199) (lf 15503532199)) (node (lf 7449862223) (lf 9298023798844391161900) (lf 7449862223) (lf 7449862223)) (node (lf 66527500754985) (lf 9445426598155821203470) (lf 66527500754985) (lf 66527500754985)) (node (lf 2105473) (lf 1153030367264899142) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1106053) (lf 70926084087873) (lf 1153051257985826924) (lf 1106053)) (node (lf 90068884532266470469812234) (lf 1008900880973979692) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 101553901350691461298487368) (lf 9298185929530488422446) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132506789404841) (lf 1071946880798015502) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10134659219) (lf 3195179) (lf 8191345269503022563398) (lf 10134659219)) (node (lf 1466519) (lf 1135017065582231563) (lf 1466519) (lf 1466519)) (node (lf 16711950549) (lf 9150620994035402981440) (lf 16711950549) (lf 16711950549)) (node (lf 61030076833839) (lf 990882087907852308) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 981886983952629915) (lf 3293533) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228341791) (lf 7896071238244798824472) (lf 4228341791) (lf 4228341791)) (node (lf 69825498701855) (lf 720654009127665678) (lf 69825498701855) (lf 69825498701855)) (node (lf 2007219) (lf 1044919782924959770) (lf 2007219) (lf 2007219))) (node (node (lf 4362346521) (lf 878288798956634136) (lf 4362346521) (lf 4362346521)) (node (lf 114912455614661) (lf 9150593953745941037086) (lf 114912455614661) (lf 114912455614661)) (node (lf 13134604257418583777378) (lf 1112511167039520838) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 17114816731) (lf 8781541979780278698016) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1613957) (lf 141304224555201) (lf 1153030364848504874) (lf 1613957)) (node (lf 16040452239) (lf 1116999921649516590) (lf 16040452239) (lf 16040452239)) (node (lf 1744981) (lf 9371909858729212428340) (lf 1744981) (lf 1744981)) (node (lf 8855486620552901755048) (lf 8781532962685419290638) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 99516339658901) (lf 3473719) (lf 8707908152260916215888) (lf 99516339658901)) (node (lf 8120639513) (lf 1135024766928781398) (lf 8120639513) (lf 8120639513)) (node (lf 6376104027) (lf 8855464086054305038408) (lf 6376104027) (lf 6376104027)) (node (lf 8855513644349823500462) (lf 8117450179329202356244) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 121506840682651) (lf 3539301) (lf 121506840682651) (lf 121506840682651)) (node (lf 1581121) (lf 9150620972045170425880) (lf 1581121) (lf 1581121)) (node (lf 9371950412022486253726) (lf 1112519960179884058) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 8121131061) (lf 8560226083593100328986) (lf 8121131061) (lf 8121131061))) (node (node (lf 8265006124671624773784) (lf 1144021517937393688) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 745551) (lf 8412616109902717845544) (lf 745551) (lf 745551)) (node (lf 9003074083391570215076) (lf 1071984266676387944) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304224719085) (lf 9445732852826087604256) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 335897) (lf 3383707) (lf 1153049056546455594) (lf 335897)) (node (lf 131954281660588) (lf 900827140340645946) (lf 131954281660588) (lf 131954281660588)) (node (lf 14832803989) (lf 9298059835337991585850) (lf 14832803989) (lf 14832803989)) (node (lf 68727060930667) (lf 9445723835731228196878) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10268893331) (lf 3195205) (lf 9445777922907221852254) (lf 10268893331)) (node (lf 104466155454618) (lf 1135032463510175844) (lf 104466155454618) (lf 104466155454618)) (node (lf 16846119067) (lf 9372026969911710318676) (lf 16846119067) (lf 16846119067)) (node (lf 13577380161132323242088) (lf 8560289130689348747284) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 86441664369572614550765582) (lf 3260783) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1728707) (lf 8265006121918684200988) (lf 1728707) (lf 1728707)) (node (lf 15101321437) (lf 12013830186) (lf 15101321437) (lf 15101321437)) (node (lf 16443416757) (lf 9445804907121590779930) (lf 16443416757) (lf 16443416757))) (node (node (lf 8412526040113757855906) (lf 878297595452440606) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7315529805) (lf 9150620980841263448104) (lf 7315529805) (lf 7315529805)) (node (lf 9076843046387410583718) (lf 8781316789903305113614) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304358985967) (lf 936856485639094340) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 5301985295) (lf 3424537) (lf 8707854102468317904964) (lf 5301985295)) (node (lf 134702591025301) (lf 1008913531800387648) (lf 134702591025301) (lf 134702591025301)) (node (lf 14967038103) (lf 8412616123096857378880) (lf 14967038103) (lf 14967038103)) (node (lf 139104127639725) (lf 8781343814799604269076) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10268893333) (lf 3211601) (lf 10268893333) (lf 10268893333)) (node (lf 8389140533) (lf 7379400274593406222360) (lf 8389140533) (lf 8389140533)) (node (lf 123709890977949) (lf 9150621013826612281444) (lf 123709890977949) (lf 123709890977949)) (node (lf 16175177937) (lf 8781370839695903424538) (lf 16175177937) (lf 16175177937))) (node (node (lf 8191075032088930599054) (lf 3473785) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8486466157489772093634) (lf 9297969747952281223198) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 17248821457) (lf 107764152565802) (lf 17248821457) (lf 17248821457)) (node (lf 16712114409) (lf 1062937480237760544) (lf 16712114409) (lf 16712114409))) (node (node (lf 8486285992611741450374) (lf 878304193193394216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966989007) (lf 9371954890327439704108) (lf 14966989007) (lf 14966989007)) (node (lf 62129454227497) (lf 7305631307199385174030) (lf 62129454227497) (lf 62129454227497)) (node (lf 70927023841345) (lf 1062963872275464272) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1204359) (lf 141304359002353) (lf 990899676335603754) (lf 1204359)) (node (lf 1417381) (lf 1116999921515298860) (lf 1417381) (lf 1417381)) (node (lf 123159329751240) (lf 8855274923874838855732) (lf 123159329751240) (lf 123159329751240)) (node (lf 136905372803301) (lf 936826793187688462) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7748434236364146507923) (lf 3326251) (lf 8781650087062056714310) (lf 7748434236364146507923)) (node (lf 1368215) (lf 1008922877850550356) (lf 1368215) (lf 1368215)) (node (lf 16711852185) (lf 9372026958916594040896) (lf 16711852185) (lf 16711852185)) (node (lf 110621361578709332567638062) (lf 1071946881200668692) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 18143888236565) (lf 3277151) (lf 18143888236565) (lf 18143888236565)) (node (lf 8523341855) (lf 9298023787849274884120) (lf 8523341855) (lf 8523341855)) (node (lf 105784551419033653416149022) (lf 98415820488718) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2023603) (lf 8117450182627737239578) (lf 2023603) (lf 2023603))) (node (node (lf 87046201075363972919820312) (lf 878300893584719896) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 128107132035271) (lf 9298239963929923944478) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307497681093) (lf 999913478498795600) (lf 130307497681093) (lf 130307497681093)) (node (lf 9372081034554964132026) (lf 8560226086891635212320) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 122887) (lf 9482770506747171700928) (lf 1062963868517138474) (lf 122887)) (node (lf 11745468585) (lf 878307492533633076) (lf 11745468585) (lf 11745468585)) (node (lf 64327672045589) (lf 9371954894725486215220) (lf 64327672045589) (lf 64327672045589)) (node (lf 7449976939) (lf 8560181040999756775438) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136283269) (lf 3195197) (lf 9445795929609149972560) (lf 117110136283269)) (node (lf 16711622837) (lf 1080987068958376032) (lf 16711622837) (lf 16711622837)) (node (lf 8255168603) (lf 8855473093253559795784) (lf 8255168603) (lf 8255168603)) (node (lf 1974385) (lf 8560181044298291658772) (lf 1974385) (lf 1974385))) (node (node (lf 121506840682645) (lf 3457383) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953575585) (lf 9372026936926361485336) (lf 12953575585) (lf 12953575585)) (node (lf 53332690051105) (lf 135800693194784) (lf 53332690051105) (lf 53332690051105)) (node (lf 7852564565) (lf 8191345245313766752282) (lf 7852564565) (lf 7852564565))) (node (node (lf 1335331) (lf 878300893853155356) (lf 1335331) (lf 1335331)) (node (lf 876611) (lf 9298059825442386935848) (lf 876611) (lf 876611)) (node (lf 61029808136231) (lf 1153057310131617900) (lf 61029808136231) (lf 61029808136231)) (node (lf 9445872513900345131228) (lf 9445795903220870905888) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9740205152083657146372) (lf 3211535) (lf 8117459212916736180292) (lf 9740205152083657146372)) (node (lf 483379) (lf 1008913531397734458) (lf 483379) (lf 483379)) (node (lf 121510330671253) (lf 8855446063959214129210) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727060930661) (lf 9445732842930482954254) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14429642899) (lf 3162439) (lf 9445795942803289505896) (lf 14429642899)) (node (lf 4362559541) (lf 1117019164512288870) (lf 4362559541) (lf 4362559541)) (node (lf 68725987057755) (lf 8855464099248444571744) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303419363565) (lf 8781695095570539806740) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 88521357582479) (lf 3457393) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926681115943860034904130) (lf 9298059818845317169180) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101321425) (lf 114360215797811) (lf 15101321425) (lf 15101321425)) (node (lf 974951) (lf 936838893184614432) (lf 974951) (lf 974951))) (node (node (lf 8412526040113757855876) (lf 900827138461597726) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1695823) (lf 9298275998224501112872) (lf 1695823) (lf 1695823)) (node (lf 62129454243941) (lf 693632410759413774) (lf 62129454243941) (lf 62129454243941)) (node (lf 140204578824415) (lf 1062957275205697604) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 95668115988614) (lf 3195163) (lf 8781650085962545086532) (lf 95668115988614)) (node (lf 9002839869819446395028) (lf 1116999922857476160) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 9371846814931498893376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104127590573) (lf 7231844334202947633172) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12416393365) (lf 3391829) (lf 12416393365) (lf 12416393365)) (node (lf 3557138461) (lf 8412426949922274918424) (lf 3557138461) (lf 3557138461)) (node (lf 123709890928797) (lf 9372026978707803340900) (lf 123709890928797) (lf 123709890928797)) (node (lf 17248952529) (lf 936838892781961242) (lf 17248952529) (lf 17248952529))) (node (node (lf 1318945) (lf 3219847) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 8855274911780210950174) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9445746397716005126304) (lf 135805524607018) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17249018041) (lf 7674728328156437577760) (lf 17249018041) (lf 17249018041))) (node (node (lf 1333122668064743462) (lf 963877533915988008) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 16040714439) (lf 9150395804158429397038) (lf 16040714439) (lf 16040714439)) (node (lf 66528037642313) (lf 8560009904213916385294) (lf 66528037642313) (lf 66528037642313)) (node (lf 70927023743073) (lf 1044956070835716188) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 1597603) (lf 141304358969537) (lf 1071964470836232234) (lf 1597603)) (node (lf 1433647) (lf 878304193596047406) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 8265006135112823734324) (lf 5839167571) (lf 5839167571)) (node (lf 136904835899561) (lf 1071934784022069262) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46732801187861) (lf 3391797) (lf 8560280156475442823248) (lf 46732801187861)) (node (lf 4362543157) (lf 1117009268907638868) (lf 4362543157) (lf 4362543157)) (node (lf 16711753881) (lf 9371900862525073948744) (lf 16711753881) (lf 16711753881)) (node (lf 132507192058031) (lf 990873288056324116) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 51129237069845) (lf 3408225) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953575583) (lf 8486457120597125791768) (lf 12953575583) (lf 12953575583)) (node (lf 123710025162911) (lf 1062947927880466446) (lf 123710025162911) (lf 123710025162911)) (node (lf 1859795) (lf 8781532969282489057306) (lf 1859795) (lf 1859795))) (node (node (lf 106113677910169) (lf 954870333587488792) (lf 106113677910169) (lf 106113677910169)) (node (lf 15638012101) (lf 9297996775047603634216) (lf 15638012101) (lf 15638012101)) (node (lf 134705812644037) (lf 1071971067906097203) (lf 134705812644037) (lf 134705812644037)) (node (lf 70926889492573) (lf 8191345248612301635616) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 10134610055) (lf 9482761497348356702400) (lf 1044956066809085994) (lf 10134610055)) (node (lf 16174669993) (lf 1008913530995081268) (lf 16174669993) (lf 16174669993)) (node (lf 12544308438262509879316) (lf 9298239976024551850036) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7449960491) (lf 8191291195521168441358) (lf 7449960491) (lf 7449960491))) (node (node (lf 7822230218758660702340) (lf 3309887) (lf 8781650099156684619868) (lf 7822230218758660702340)) (node (lf 12416524441) (lf 1135030264486920288) (lf 12416524441) (lf 12416524441)) (node (lf 14967087323) (lf 9150666034429723279432) (lf 14967087323) (lf 14967087323)) (node (lf 70926084202601) (lf 8560226080294565445652) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1302559) (lf 3195245) (lf 1302559) (lf 1302559)) (node (lf 141300197695649) (lf 6862963500321660567580) (lf 141300197695649) (lf 141300197695649)) (node (lf 70925010313297) (lf 936847139521822752) (lf 70925010313297) (lf 70925010313297)) (node (lf 16712114405) (lf 9445723842328297963546) (lf 16712114405) (lf 16712114405))) (node (node (lf 1017911383462019235) (lf 963877533110681628) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1794255) (lf 9150593959243499175976) (lf 1794255) (lf 1794255)) (node (lf 128108608643271) (lf 666610812995141646) (lf 128108608643271) (lf 128108608643271)) (node (lf 1139548161054703836) (lf 114360215797802) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11544002692) (lf 3178773) (lf 9445624786226239815748) (lf 11544002692)) (node (lf 1532083) (lf 1116999922454822970) (lf 1532083) (lf 1532083)) (node (lf 52232641372183) (lf 9298185936127558189114) (lf 52232641372183) (lf 52232641372183)) (node (lf 110016824881924623630630988) (lf 9445795893325266255886) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7895918115861830975622) (lf 3342663) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959857197) (lf 1135039060579942512) (lf 3959857197) (lf 3959857197)) (node (lf 68725718556701) (lf 9371981940512506298464) (lf 68725718556701) (lf 68725718556701)) (node (lf 132507192074449) (lf 738678310154010650) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 122608365609119) (lf 3473779) (lf 122608365609119) (lf 122608365609119)) (node (lf 1026937276696404162) (lf 9372026939125384740892) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 123710025113761) (lf 120958292885596) (lf 123710025113761) (lf 123710025113761)) (node (lf 2023655) (lf 1062939682751217696) (lf 2023655) (lf 2023655))) (node (node (lf 6912598055) (lf 1035935127282958366) (lf 6912598055) (lf 6912598055)) (node (lf 5436465167) (lf 9297969755648862617644) (lf 5436465167) (lf 5436465167)) (node (lf 66528037642343) (lf 8191048001141289992206) (lf 66528037642343) (lf 66528037642343)) (node (lf 9445881521099734106302) (lf 990900780679266374) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 927837191354310790) (lf 3326235) (lf 8781713136357328388164) (lf 927837191354310790)) (node (lf 93696104730989123072213014) (lf 963880284506996808) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430150809) (lf 9298167925027583557696) (lf 14430150809) (lf 14430150809)) (node (lf 1135037413930598572) (lf 8560009907512451268628) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 85232590831888008332066826) (lf 3408215) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11658900732827557789724) (lf 8412526029114077249560) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 1008927827197329564) (lf 9150666050922397696102) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 958515) (lf 1062939682348564506) (lf 958515) (lf 958515))) (node (node (lf 2214846489) (lf 3441023) (lf 2214846489) (lf 2214846489)) (node (lf 4899528773) (lf 8412580075608140677150) (lf 4899528773) (lf 4899528773)) (node (lf 15772475619) (lf 936856482619195460) (lf 15772475619) (lf 15772475619)) (node (lf 8523849851) (lf 8707745996286051516448) (lf 8523849851) (lf 8523849851))) (node (node (lf 12416524453) (lf 1080971124227833896) (lf 12416524453) (lf 12416524453)) (node (lf 16040714383) (lf 8486367060699206123566) (lf 16040714383) (lf 16040714383)) (node (lf 108807751488355205487820872) (lf 90169483280398) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 70926889590881) (lf 1044957170347343966) (lf 70926889590881) (lf 70926889590881)))))))
set_option maxRecDepth 524288 in
private def p34164 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x134292ac1610539494e2608724a417482c1f083e3215549460ae91eea49f4744333524d912a21f2459c27f119622ca900c83b240220f243bc97710ed492e9258121024e3b9a925cf9302323caa924c6330c6215ec2e9436186960d82911c4cb02ca488a923c34f079149169228121025236e2922cdc7023a3772878c25f21e1490e5378a7b0fe629da1d6c029075e0eb41d2843509d20d64486c90d12a2234a920c4bf09fd488e911810ca47f1e3c3f0523d8f4e199291dc3a1083948e65eb8bc10fe62f6291bced5086a41e2169c25f064a0b4a8f5c3b1075e0e943d391ea8d6b1c6432485cf0d6948d62a184e6a467097c169523185963dba917c7a10f4e393a168c25f05a121d643a80a312ea217a916c11500c124d64b68934a457109439251f38a9e47ca914c19509cd47ae8f58664a4231564908495d92ba1c12913c02b0262024406052258226488e00b8078a4432e1c0bf8b16a43f04640918e66a43b006c1e4521b89c6486648488ee927f24fc4bb88ee90c325dc430445581c206ca224c34b09fa1154224920e90c72594431521792d6248290ac87512ea2332480c96d1201484e23d8526a4231b743b98834a38312fc8e0520f8792483632486470e4947a68f482cb112621ec080520ba412422c1f39084a4130f741ed9096a40f15ac20b410f8996043a8eac56123a948163ed852aa4071c2c38c87bea4031cf43df51ff8f160b428fec3510e4947ee0968060916f25dc45b51f981f206ca8fbc53509cd47a61d983b123d11b8e2ba86e2a3eb15d420d48b992a222e28f9c44f09fd47c636e87cf0d6124264bb8908a3df478c8f6c00f00f147ae4a1911b09cd47a6165820ca3cf1d1c3dc45a3869600bc2d18362a3cb0244265810ca3c704e403051e18ec21d7429751df8ec21d7429251dd8b1640328edc28d0e4217328ecc22f00f521ee4a8887aa3af1b9435851d58fa214aa8e9c66523a314b448751cf84c6098401051cd8022019a8e5c15702b60a724a2c1dd21b914b648d89448a5314b41df8528a3930f041e385268d431a8434d83c8a2d71d74193916a8fc31d743f051c78efe1d543f5868d0f91471612e80af056a09d2167c25f059d1b8e371841aa387159c28051c18aaa1402475c8eb0775464646788ee859f0c94167485392ca214a4bdd19112f546fe4bb893ea37b18948da51bb850e0a0c0b651b9918646de4be897aa36b1d6c160877aa36712e40a680fe919f25dc46748a192da22828bcc61b22f146c630791af83ce173a8d6c343052603ea8d5c0cb083e11928b1c75b0582458a8d4c75d0a3a1f841498476a34f1d6c30f877aa34b111439251a381ea02e28d0c1e30469467e3ad82c10e7a18943bd519d8c4a256a8cdc71b0f75466619586aea2fb1d148be5197816613fa882c7530e5a43dc3b588fda32223f2453c27f220a221a426c84d114d46563ae87850fb923de4bc88f6a3270974158874904e922a613f876b115246464be896691132564444518f8cea1ef28c6c8c512d725b44b5518b8e8a1eea8c4c06b1135461e425897084f3097413c51858f0a1ee28c1c88912b225ba8c0c25d056209d28bfc6750f7145f633887b8a2f7227c4b44173865a05b20b7c16f052605ca772ceeb1dc60df477251798e8a19c42d387190f6d45de77482cb1ed545d63a487ba91932134464486f92da21ba8b9c09901d524de4ac8936a2e31d6c39f916d050a1dea4adc75b0e860adc3bd484f909e256c382516f913e21b28b6c57b0b9d227e4bc889ea2d71e443f05169909e22a413f493192fa24c28b3c27f220a21aa8b2c1eb0d3e17428b1c73d0ef5255e4ac8956a2c31e14392515f8eba0cac3f087e30e3a08a414e515d8f0a1eea8adc3a1083121c61d086f50831212e4258870a2b3097c3ae87910e4909ce12e827284ef097413b515792fa23f28aac7850fbd454e469886592a221923e0c4c5021909c612e82708f7b1f0438487bca2a3097c3c582d4a29f1d143df914d8e3216a28a5c25f059d45263a387bea28f0c1c19a827f220a230a2d8c75f03d216042e645ab8b561c2c2d85145990233944058ce8a2870a0c1488206a283324c68187ef1a0944fe09c913d805e018289dc74b0b4d44e641183210fc144de09a9132a26b02c4899c02b00c144c619e8339053924ee2368370908f211c49d512f843a00b4031512d928223464b288d088cf1d64233512b805604ec03048ad805e0d8a44dc22504fe226c4b688ac86e70d341b95129805e018a893c21700c544960f385d0a24707ac2bd85cc84170174105488d92ea2232890c34707a6162c013835aa23f0f4c2c58662a23b0ac41a1511b92a2243288cc7450e4922564238894a22f1bbc20d5115886a13a2889c3f107e608d2888c3290539223e4bb888ea1f743ec447510f87e61062886c4cb0791442e1f886df0831442638288ff220f25e44ae48d792ea235a882c97d1151440e36c910187e2106287ac32d0f0a43d242ac97510a943fe4ba8874a1fb21dc87dc97710ad43e61f9807a9247249449150f7883e118a87ac75d0a4220643f050f387f61aca878c3270f220b4a877c30903120cd2876c75d0d5243ae0f585d2a1d3439c67f85ef179d439e2eb85dd17a143962eb85db197d438e0f385cca1c308140fe829ca1bf01141bb50dd8af216e23b2c7530ec92c0e14f82a91605) (ReplayFast.packedGroup 6 0x4c5615a8274a627219c488531186460b42987c16902d60a72930c32924c14a8e29b92a2a61b0244088530b82224c263c982d0a60f12fc27e530588e610b22cac36106c616542235303853a1de43195301850605c297fc14725fb12e407f52fb8aca13f292ac03f00820a728f8c3e323e123fe0b1925491f3246c47c4463883e118c21f88f711fd4be6193879105a14bde2298360a5eb00640e952f381ee03bc14e5253869a494a978c04705394bbe234842ca5db18dc3458662a5d71904886497d87ee25f2974c53509c1211644a8844a5cf08740168066a4a7190492952e5843601921bac5c506e947661ff91d8a5c71914970c6430e494b7e05c80bb0e9e09ca96ec74d04f14b6e37687b30cf9130e26187250c8a0f2296cc63f115d4b5e2c2835aa5ab22bc48a40c38ace4b5205ec0c3002202f296ac04307f225e403d822723960cec969c0f903694b462668724a59f4394117823102b6055c8e590e106760942923c93311d2163a3d6c7b50f5a130c9238724a59b0c8c49452c787a24b1a965c3f900f54b2621a80a2a58f10d41ac52c5843644a2961c7730ae620fa960c83f107a4afe3c287e4a57b0c9c3c887e4a57715ec2e652b9902a1eea95bc3c10cf54ace37592b3040a07f495ad1cb00f201f401f822b05394ace129824d066e066c19d8227256301e401f829ca55f114c1b252ad8c821b6c33d52ab8dd616b2954c87b07754a9e2c2867aa54b190436a867a88a312e4475887f01fd111e22384510e494a8e25784e2a5430dac1ac929f91ae2332932c1b724c94a763a387baa51b4a3494a529b8ab614aa214c429012d4a661c888aca52f1f442925295811a047c07f529381aa036401051c382a6044449491c2a1f701c487d820aa52304e403252718b721634938528f8056017a32ac74b08b5194621a802907aa21e487f88d1120e488c32884e88ca710d401483d50caa194c274890d24454a3690a9222a44f10bc913528b8b820dba944c8cd096a21a2886c3fb22194a1e3a585a8a50b11b41b75283805a0182940c37f06b149f693e820aa4ff241c271527d912e23aa93dc6f3042e25d293cc11500c949de1cc8372a4eb0f1c35552738fca20da938c913126549be25788eaa4db12d4080526b86821b94128526980660d92933c5c30d5d49661dc84e692c7132c4b15223886a0d72909c7d11075482e4a98694a40b43fc25a920501fd482687f84b5020648160048868a3ff12d48fcc08d020547c62da836ca3b70db48eac6952367254c46e51ab8122043287bc03308ae0d92873d0e104a103ce0da80ed81da03cc14e50e5845e0ffc03e50dd87f2010c03f49898b8607ba4bec5c106e525e61fc804300f125de19d91f892eb0804129496d87fa484a35ac7110d691b8e1f886e292cb19248f8496387f647524b0c3fb2409257e3ac91aa92bb016c8d949458eae251249dc3f51275082602e8208841f017410749598eae43722ddc7570b7516e63ab85b886b30d1c1ac421180ba0842106c05d04190d761a3835c86af0d1c1ab435b868e0d6a230c75908c1118e3ac846292931d6487b47698ea61da23b6c7530ed91d9e3a987668ed71d4c3b544658eb211923e5c7550f951f363aa87cc8f931d543e440fd80b603f2081c05b0205040602d810086db0d241b6492d8bb2439a495c5d921c903fe02d80fe84d70954135407180b201c21b5c34906d524a612f91fe9197232c905492587fa488a465c3d924112276465889c9117232c4454873919621ca460c96d125521264608848917b230445e48979182225a43fc8c110fd219e4608866915f25dc457400d92ee0032481c925120523ee49288fa92372564496485d92b22172489c97912b923a64bc8928837b25f40de489992fa226218cc91b0631239e48d89889177246c45d40cd92ca0332421c9651085236e4b288da90d325d443448e592ea2522471c97512251c164b1870491c3258438248bf92be1c121ddc8e7077522c647283ba915f238c1dd488591d20eea434c8e107750c6645f831884ff22c413f4841915e09fa0dec8850379033643480cc801b2104006484990920032422c8450019210e421800ca38f0d1c1c5858b004e46c61e99258a35f0c548e351a78ebe46ba8cfc75f236145563ae9154a2e30b048d351658ebe45928b6c60522e144e63af916ca24b1d7489c51238ebe448a890c75f224943ae1c5912086ef0d341bb436f869a0dba86fc34d21bd1f763ae87dc96070aac58142d584be0b523f2c75d0fc91f7e3ae87de885b0d3c216477b8eb61dea3f1c75d0fc5025e131809684eb097413a45cf8ebe173a871c75f21d5174e3af85d28b971d7c2e549518ebe438a2e6c75f0b9917463af85d086eb0d341ba4371869a0dc21afc34b06bd0d961a5836486c70d2c1b141bf84c206fa23bc76108ed08c61ff82308e2f1c5c8ed494f904a467a456c34b1159245e4a78951122d494e1fb83c88987130c92952658b0a0742931c3bf09fd4986113829c92a7246c4a9459f8b2a167c39246978f8a1a5a92fc3ff045e1aba0d6c13f0359497619b822d04a1496e31b86968bff16d42ff525986b647a68968662a20f1d143dc48ab8ad2106a1d2c3af074a0ece3d384e6840709fc38291071155075e1d983af23d1073e101829c8027075c00981ce84630104118807aa4af1d143df4427884e)) (q (ReplayFast.packedGroup 6 0x14160d6937d1fed06b603788d32236219446690ff117a3a4c01291c3035a3fb41e685051faa10d49e4900725ca04b477e808d096a4f2e8ff80a705c613a29e4c8bd1d2606b47f685051faa10d40418e0b079a01bc469911b2386030c0968efd096a481e3d384e8835b01bc469911b117a3a4c8e19207200e0f540d6812d1dfa12d43d384e9085e10d47ea939187364a560178360835b481c80383d500de234c88d8865119a43fc45e8e93004a470c89e80611faa004421a81ad1dfa1e9c27484ad095e04340aa8ffe835b023425a80a309c64a5407085310359481e90392e4a45312d494a520780de233487f88bd1d26470c09693cb1df901be9038fed00de48a47fb83d507a2401c9628fd4a453481c7f6806f027244fc0328fd507a6086c8035207a386020c70592071fee04e49e95207917a3a4c2828fd507124b1a282d1c3227a44a4962812d0426401c77e805b2452100c20291ea80df22f474980250a0a481c7fb93c9025a3bf49c88fd5225200bc1b18571082e10741f986731c1601bc8035391917a3a4c9c892c6a79322f474980250a0a481c7fb913d00c23f549e7939186fe3f842b883ed082d481e09c856b240e44fc1df83ed1faa13fc7f0842f2501141645e8e93004a0de49ef8ff7027215ac89f80651faa084c1a38359085e0e549dc85051fc20efc26284bf276e3bf47ff86b70cea016c1f0900727924e429efc379117a3a4c96393dd87363f529edc90d09d101be1098059238648a47e2806d80de01b40eb5229896a0f5445e8e932386084c7e282cb0c7247fc43e887b112a0eec00593cc917b44ac7fb802b2386018c8999137042604c47ae8efd096a086c8038fc507aa1e9c16588bb020206140c382fd09ce22f448848bb90fa43fc45d890724520bf29e9c0c327a54f6643f8910a7af0b2c475889704194f561ac890d09c5470e8e181152265470e74991c302463d729e9d2e5200d470e7498115025204747fb8efd098a48b400891c302194f461e58358a79f00ac0178e93258e3f529e6c639041d4ea601c836a9acb005c262813302221f049c585009ac70fcc21a92c706fe3f841a6804312f20dcc49d837100f60ca47ff8419082e1a7c2b8856f090a11e48048f5d20164ea407387c51645030e030802b1d2644f47ea8389279e0f3c200822f1f8a402431c86bd01860e8c5aa823b00c9030e9e7822f20120f747e2805d227a3f541c48d651ac625e49e68ff7010e030c7ae53cd827e0d1c96388cd10d2481425793cca79f44f47ea840107124f4403d807d00860e8c9e753d1a27a3f541c4840107f201841d1800f00ee4f3e0438f5d02b605447e28efd22960b2c5a448bf911222fa9e6cefd02ca3ffa9e5d1ff05963f129e4c6391f894f1e0e681d10c2e256a9e2c72b0ec944960f585cca2231e1428e91248f131c7438881eb22211e1e3c3878907914f0e18a87c8a78317644ac53bf801e00640ea423384664ef60ad807ca77712bc1e68884a77304e427f53b78ad6106a9dac72f0ed54ece18d9232a763069c1a153afa14a020c72752cb80864b2a9d6c81706561a8c8aa53ab8e5a03ac8c38768a7531a743f146a18d421f7a9d3c09d01d50b4e08382d297634e9c5da8bb10bb22eba9d3d3a70be6179c65653a79972177465853a58c8219f29d1c7850fc110563748414a3ef12bc8fb53a1897e0fec1e4536b86924daa9cfc533081d43ce3e890f2a73b0cb43f2539b8a7e1b0c20753998c6a1e6433e535584364d52959d2e50cf60f04959539784364e560998064a72700b48f1539189fe1414256879910d24e3e49e8664a24f00b4893538d878247268e48525065a1f7a451c88911454e2e1928928a71305740d952cf8dc24b3a9c3c12f270b131427f5383807e44c29c0c553252d4dfe015813b00cd46ae265813123554df609c92e481f303e4078829ca52f0fec94b537b8776446c270412b825605548d553798eb618b2970c6810cf61e1c97052a58b364a929bbc3fd02ba01e22d2c3fd0b494dd610f807ca6e705540d85371868206d29b7c34104a54db643488eca6d747c431b9348a6d31f44294536791b623c29b2d1d900824d7a9b1c4b5115d11460468450a6c30574872535fa1ca08bc8e5833b03fe092a907c34d241d4d7608a9282a6174c2c1e451e582ca47929a1c74d26854d6e047829ca417482c4425359a552040a957c02b255d4d5e3c5923288a7114c1cf8360a6ab00ac03152d987c64b629a9d26102d305a403c53518af61c929a7c877111e4cf407f534d8a5a22129a5c63910d14d2646d88b0a68f11c41b85345805604c403051f3897e04ec8f95343839609ca9a0c639115d4cfe098913ca41f0fdc907420b8c72082a99ec00704154cee0998060a6730f4421a92c7121a4a8a99bc79f0a8613aa99ac2a50ecd46c62c591b0a66312fc236933107924cce2bf8376a66311b499485cd06ed4cbe28084ff0e8e1e1c392532d873225f2995c4bf08da153c1bb86a50a494ca61a6839912754bfe04692fea64f1e4419387de91c3248c47052c780524b1a992c21b00c5165e26784cd0b2d4c261a585a582ca132c03c807d0792005c11593090225165e2cb85a50e494c8e88d83baa643112c1c88360a63f04cc89e531d805e449a98dc54f09f949fe25a92ff0a6e43fc93f53198e8a16a298bc3e710d1498603c926100f5) (ReplayFast.packedGroup 6 0x4d6602d82cb0c7e4d621d9c53323ae241c1d9410b8122042a98ac50d27fd02ce3a780b3262952360ef868b12b1522e39585f329130ab43b35487855e2f72a42c2ad0bf21db2a41c3290469520634187c8a8ff113c13a545b8622516aa3ed1b90f9551ee2b8841aa8f3032407554678e5e519aa3bc7290bf21d9aa3ac2b128e71d2413954719bd60b2c6e953fd8e5e4ff2a37c68d0ff21e0c9e1546d86561f8aa35c77f0f9551a619186b0a8cf46349fe4209911a43fc10682090772001c081546585522614a31c8c9066925d63798974a8c30a5c11a545f8f061f2aa2ec2b30e9a071c13b545b8f06143c3e55459863e0d0aa2bc2b704e94f3e15b874304e546063a780b523011a6634c89170a2943f60a6895d21fa4f3aa2ac46d0a49514e0218020a8a31c94906835127414dd625a82cb285a001c9ba5007869a401aa27c3f9008625e41b8813f08ba145aa26c55f082d49461fe9250a89720b40da5449856a09c2a14c04311ea50a44a983b90d254a161fa9284a88f11b49fa4e93879a3a4a904c03b23e122de02d82cb0c7e482217dc08d10c221dc45b80a101fa060417d5445a432139aa21d05b20fe510611792caa6db4db4207543f8e864712a1ec1a500c150ee0418e2ca87338b40408f7ea86f449c7eb51d587c64754a0d54358af6172aa19c571082d50161f69404a86343e41dbc00f00c50ed602190f880130ed400483b7285a0b2c43e942f912a083aa16c2cb0242040aa15c2b304e14fde31f93f6a8530fe447a88ed12a6238c28c8515027e117403f8377043e16cc34c5427833a25e2a12c3dd07b641daa11c3dd07964b1c8c8939a861f095c18788b2a8431ba420c488580b618e410a82cb0776221443d88950206001c9e6517b8aae45eaa0fc1270a6e0ece25783d507654dd687f888d0202082409f9374a7a3009c1c493d0a83b0fb42b19404a83700e41b654198aa2105aa0bc359121a1382a0ac0f90365504e46a852d0cbd50462b7841ca81f1c2c22d540d8c06448aa05c15112f150261c78360a80f02542165405872a105aa01c15d12f150061a6839112751bf646883568887084c031443d88861bf421e53a785464e9a9ffc0cb12914ff6152876886eb011c1ba52f1808a4bc29fdc32d02254e160999384a7f30fb41f78476a7ef1f1434953f5897e0fd429253f3805e0d921b5c3e306d54fc60fb93efa3061daa9f6c5f10ed510fe20f843e914707dc451826aa7d70c7c0b8828706854fa62bc8202a7cb010c1fc8370a5170fdc94552f585760d0a8d6c00f25e945ee1f784169c170aec8d64be3a2f609aa5f0c56703692f7e1f2851097bb1cb43b44bdb8a422d0619687e2967f3804705858b1c192cf617882f705ca304a334c66905c22cf416b8b4085c319a416d82e117b919a659f8bdb05da2f82330c66117ce2f7c16b8be28cc319845f082e317b9198616e82ef17b5034e0659104819f034c0678020875319841d48668975f0e345d753e18dae4e929efc7610eb61292426c0d700411c164268704a7bb142c4a4514783b6451a9e7c03b07ca01c25d7c38b070a41522fdc5fb175d4cd63979334a6b725ac4aa4c5d878e0efc61cc75f0eba1aaa5dac04506e52ece2c58d50817b33d462e82e3187100c601880bd017609749ad45fb97662ed42fd85ed17912ed65d98bd10bea33ca5d9c5f70bfa17c45e34baf975e2ecc65785f3197d2ece2f785f919612ebe5d98bb50bd62eba9a0c011001e037a8ebc63707ba21a28e1c7d123ad401e021893a9fff233c9634e93895e0f6c457496d80ba4d02487c03b06d906b63c582d280df01bc7ae81ad27bd22f688d84ea835b25b47fb81ad06f201bc7ae88bd1d26470c01280e70102382c1f9890f00c204f42d28fff26724f722d2c1650b4a006c03c490f92da3fdc0378f5d117a3a4c8e1800f005e4f3c03c8fd511a610d499c88651ffe028c0b2808d1df906b60378f5d121e06b49f58418921f01bc7ae93eb121d358e48384e6921f25b47fb806f1eba22f4749841708321adc37786f7200e402c1ea879f27c2243c485852d11a2199410991291faa358c9f453e192da3fdc8e191f70aae3ffa4b6d3e112da4e2e262813300c21404008900982224e2c086496da7ca3fb49f0806f1eba22f474991c31dfa25b47ff92ff0972051c43b89152012106c9f5c3f327d3020470553e787e6105a804c6f70dce402c804853d07ce4f4e3e2851892db4f947f693e100de3d741f784bf0836105c0408e0b27a604fc03e852b12da4eb427e53d3a7ca3fb40378f5d27c20fbc20b841b0dde401c0408e0b27a60f4c9ee53d38dee402c3779007117a3a4c77e808d00de3d748e1833127a6018c00790f9045609047e2914b059608545f053d38dde401c0d6821327a63f1449e82cb21fe03f29f2c06f010e3d729f1c87d112a08329f0c06f1eba158c9efc0871fd94f2600880609fc30afc103412f825e1f02288c03b06d514162b8841c835b1bbc37390070c6e4022061c4cb02aa149a037d1c3035a3fdc09c8505200e01bc7f680830186382a037c1ad1fee04e4282913f1faa401c1e9834700ca084c030800f00de233446b885511aa14b4468856b1f8a017431c93c91c1600dc9e9841d276e0de41eb83ef07da0fc44588fff1fc240241b582230a2201c29e9c6b70dee19943d0900aa7930fcc87c823b276d))) (q (q (ReplayFast.packedGroup 6 0x44a2bac575083956d63b992c0907724a497c883aab6711b41fa8526ab6356ac3a28632ab5f1dcc319497d87ee17044be8631176a011c3ba829d2b5b08b43e986acab5718cc318857b0b5d00c60768030ab530234aa655a7822a06c2ad2c3bd0835469622691a4a46b1e7c91a46f18de250423eac7d510794c1e2a89306aa771af4a9d54a78a6e529aad1c6370d72447aab3c7730ae620f2903c435095e481a047c08f2acd562e3bc82c4a9f703d4227958aa6d30f84a7d50dd91fe437231ec55926d112de31e84b710d14d060f585d088df11bc9a0559d8e8a16ba36ec3dd2b39033636e877301995686158829ca3631b1c8d8559f8ef212a2946c4b5251952b6a5691fa80bf084c02f46a98d461aa431653d9ab264f64914559d8c6e1a528e8d1d10751566e3de86c90a7e338aaccd2c7121a564aacbc13f12f152b6007801102a204b4a565595885e14c48c893d0ab2712d421a811f09c5564649f840eab1f1d843ae8528ab1b22bc4a5534b80ba4d2aac5c137017549de1fc9276a73f0f6c9cf558990364552ac3c4b5110956163ad84a8ab070f4c1ad912d0ccd560631b948eaaff048c051557d8c0e0ddaabdc63707c621a2abcc63707c622ba8a9d2c722a64b22abbc399289d55d619087e2a8a31eac3d89450a6eb04849ba55738d8e08548e35571842a075a45ed2c7086a049445e88d2aadf1e4c16a556d89fa11f441a45c98b920ddaab5c119059653d2ab4c11d23f1559e0488170aacb0b2c080532b869a4caa98bc05d262d558e2349296aac31ec427e555180b655420fdc79903f5557e2d9955d808611b41bb555b8c6e1992aacc13b0a054cae99593a0a61b04c498652478af2491c2dc4933922624cc4a255578f7e20daaaac4b91109554e0b28978aaa312d48eb5211a422103a228c05b08a1553e2c58f5caa9b12e49ac53e3a7c603f2aa5c49b092a13f2aa4c19503222c4aaa3c7a7159d55160e1942aaa87218c05040cd8fa2156441e408b811600f4071845f0199550690686b0aa7f034414e553d91ae47c2a9dc63723d154e625a8121110954de25a9526aa6b063c63d52b387f24aca964c11b004e039c04692c8a44b0ff40b29224aa670dfc844552b9fe23fac77b8f572a563a32a98d4a32a5f241ca0f5211a3ae23b20fdc7d12421073e0fd81ceaa5b024c089552b8c6e54a243ac0e725fe045c0468874aa53016c25c92a925fd474ea0f87a723a5549e08c8884a547049495155258f8a325aa91c091026202ea951c435254553ee02d94faaa430e241c5837f210d042e098810aaa3f0efc281848d0a015476115807d063e093aa8dd0e3072e17320b4c03f02d154667f493391fd5545e1e3867ca56b4ad414b951580824982a89c22b00f95446021897902ae4982959c75f0ec2010c1bb459d84321bac2ce820126f2004c12e92b2aa1f08ac0ad8076aa1b4b1c90a9228aa170f741ed90beaa130cec1028252aa0f148429184a4aa0b3ee429c8facaa0714cc29f8faeaa031d7c1bb54ff87ba1b0420754fd87c64ea2a7dc4b910d14efe00993bf047e01ea98bc4af0c7e4c5aa7cc0392991424e1ee83d9212553de25a84af1e5953d625c814702014306131825f022114ee29d8545218153ce03c816124c153c649481109133221c44c8224a9df1bac33c54eda2962d2aa75c3fd02ca01e2a74c5630a014b4626792d0a9cf0fb41ca8418a9cb11ac39254e387fa057403e54e1802a007c0e654df863624a2a6ec74d04e5536e38487190b594ac68e592b0a9b31d8406d829ca6f31d7c9bc54d78c42094aa6ac24d049e0ae4103469787ce1a5a680c5b50d7e1f146804d63a946358aa69c0d124c14fde2c287990d0122de09088b6a28f0a9c8a34595873e1652946c0292519481602d9204967b0f9c9fb42e1967a0b828ebc3cf23ad4eae15793aaa7770f6c9dd52d980ba4b629cdc3dd273549fe08d927ea6570fd4995530987fa4c22328c3b90ca1194e1dc86528a230f94288542d896a50b2a3bc7fd28ed00260058008a7db1cac9f648ab8dee22aa9d8c2b1276106f612c81bca44700a4911419f863e067aa46c5d72919243e1f2890ea8bf0c44a2f44538066114a9dac2a5276908ce1ff8232a5df131c977496382aa258a8ffc11f23fd25162ee8944a3d30f4c8f4835aa9a31d248e251718e7e45c2a67c3c10cf9533612b8259299718fc10754c986fa47c2a63c39707da5082a62c5630839530e1f79116a9830fbc2af91168a2f12bc28b54bf8a6a4f4aa5ec7e10d6152ee3a685a692770d3449d5199a3321aaa0a9c153066e06c2a5cc57b0c122542a5bc02f00cd52d61ec8383283552ce2b193e6a63712fc98d5191a322103a99cc125267152c62a8841aa95f0fd41e454ad821a0efc03c54ab87425082a54d0e104a54a2e23683992515529e25784e6a94b010c99451fd869e47f21dac06307e60e541da823b08314c2e00880150f82058c98552ff822e4bfa8f2c13123c944063739100a9470d2425783e110d1528635786ad065a1924a4fc5210fc152761cd88aca6d70e149b5435f8b0a0d7a095c4cb0255526e36c839b2201166e1ce859b06c552661c7949787da1062a4ac6ef083114461bf8510a92700bc2258360a9230fbc20d548f895e4c5a8d8c34723610e061c091f0a89b0e148f846b387de51320cfc19f25e91ab635983c10d59) (ReplayFast.packedGroup 6 0xf548f84319a24e0d4c18c830186024f1218cd1270116086c031800f06310eae58f8b230d122c8218ccfe92a32454ca758ef68117449c0458fcf032f112c1cf92948117048c2ea91270d06039c9cd8b07278a0e9c1d5821b0dd601940318133001e00547df8d5d1ab23bdc045935305960ff425f8285050608148fc8079079253c48a5825321fe04fc0cf86450fbe3fcc1978883161a2c243fb81968117039c01c802902460d247df8d5b1aae3bdc7f5808d05964bfc0a3887510fa21e421c843110a6218c045884300ae02840dc81bb03e20a840fb824d04a6221c10f832f109e45a43e38318960f449c9cd93c5043601948938d5d0d06449c9cd93c504361bac09180e7289a0ff4a8e8063002a12fc1e48645001e01ec11394f10fbe04cc8a581691f7e356477b8ff321c20b2c1298e0b0a9e2c3458487f7160d53c61fe951d02d212fc2a991df1ab243848988252a89b04cc1f183491f7e3bdcad48feaa78b449c7f7539b86a60c0294fd2c7253e3fda222c1652736489217dc09508890516165808d00ba218443b82fb001a55fc07e873b04ce06e40dd8141828a0504101539ba5f214ba8e4c3c10a9e11a48e4535387fa4d4a9b5c6ed26d50ec61d8824c927f0f3c9cd893f15dd4dae3d986809fef00e4a264fd5828e4bfc25c963e9f8b0b041034efd92a62cf2180c3e306920c047ea83d326d60fcc45c912b226604c44388f5d1f8a3fdca9b8efca6d70f4c1f183491eae44ac7df8fe90f4e049cb278feb23ca4c2ea9b8ef6a5db1bdc20d51f18f4e593a5aac18d10252bd601c83e326d52bbe1ea95e086033f541808f5707e622e44388f5c86030c041f98871117f01bc45cd0eb253e53e23cdc79f2ba10c0631b8e8d06fe039c0138fbf060254647f483fd024a10d48a992c71dee235446984cb244a059444a8865058e01f4051821f0b6f001c108430186fe3efc0138e8d01ce355c6ad83d30c6e0f8c1a4868309a6048c10a95ef1fda2bbc18086bb1fe61dcc2b284211dee0b2ca939529097a12ec2db835b11aa233429688d704124bb4a0d45b78b1a162432b8913123e25a42a393c519ce454462c4421a6761314099930a8603009c1bf82152bde048c02e80e70072355c6ad83d30c6e0f8c1a491e90b1a162457a8ff306624e2449e89411286235cabd88531172506ca7e842100ae0c043cd85b704ce22fa57acfed0246134c6ab8d5b0fce1dcc2b286f315ea3bdca939529097a12ec489891f12d2151c9e28ce095eb04cc9c28b55092a2bd2577c3bf07fa54ac99d813300221f040888163125253c4280850309222bba7eacf531f9e0fcc43883f30c6e3eec7ea80390b6a1ae41c291f123aa236410f890910ee223c87c807d001e04fc0308063022a084cafc8ef3267616947e8941f1fa559561fe85a4aca70ab40fb56518f4e13aab27d317120e529ab26c4af1fa5592e25a83d52a4d59262be864b0e1216a248ec87f12394b6e1e092daac8f4c5c466494d9296253446788db06b600048f85645842a57e2b21c13d0aa205c20b4c3fd02d1590638985acac7f21dc48a8518aa3f04849ac54f1898a53c4a8f563d8cfa1a0432185aca5bf034496f4975868225d2b1dc6cb2bcd466e386919a8cff13cc33f56398eea0b1413c87090e9249cab1bc3410ada06d26a5cd491a960a7203ac3bf00ea044ab1ac9530d2514ee2a0853aac67150c84e56318f7258be385864aac2f585c1ad4445888a10b2b16c4bf2b6558ae0ff81f9053958a62ab94c2ac4f438c3184235850a08d2b12c2cb041d0ec6871862c846b0a0c11a43af8f0a1cf43dd420f875e0ec4081c103000e083a20ac3a107de155c20a562390e603aab10c7a323ed587e0a38ddaac3b0c6c128561b828e378ab0cc7a309d549062a89240a7a70fac25c814d27a52ef65de8bc30ff22e823cdc79b059a0bf2b0bd53d1199585619086b0ac1708a4b0556138c7218dc7b856118ebe1d6c318560f84ba09840e6560d8dee5042b05c22d053958261f986e72c05534ea698078ac0f0fc435854c58dea0e84a625605a1c20932b01c5630835525e37a83f322b54c0e87093028de30e843784397872e525ab00c3a10aae1072885c3a1221557fe2b7841aabfb14c420e55a184ba568245fc8bf03ed57ee2ac9296a5af234496b55af8de656baafcc2cb279a001c07e43018f420cc418055f781a203eaafac38906fe4232aabc7070e221d74aab55f3893e4b02af8cdb11b66472aaf7c6370b161ae48f455ed89a20f22af5c3410dee093a814c38b06fe40a2af4c6e728f5576e3f395db0d8a42c29c4c7a12ab50576a71822b0ab60574ac7937700820ff49c453f1855a4fc29c4c0f925620cec9c455e78a72103a805c58b201557960aa95b2abc70fa443455e18f3e556aaefc95b03a5577629695b8abb71ae435d90b2abb30eec88d84e8abaf1c6c3db55d58e260a72944d289258d11d6978847506ed574e3cc95ceaba318dc35d865eab9f15ac28055cd8c6e1ae432f55cb8eba1ab2ae4c58b00dd571636295c4ab8f104c37c55c58d724042ae1c3bf0831570600894f0ab7f1bd4282c3a10a09556e35d955aab7b1d6c3ae883cab774bc449d541582b250522bac6f70ae956b631b86b9238d447e31c911e92fb1bcc1fb85c112fa2ed4ad690e0ab7318dc35e8664ab6f18dc35e866292fb1bcc4be52d1a5a2)) (q (ReplayFast.packedGroup 6 0x1652a5bc135250552be1cc897ca927476401f822f0dc25474b02528f826a4a3a9c1d1d904624e0aa29c12d2279514638f85a8a89b087433d54338d56466491f542d805e166aa0cc3c10cf14b5e1f8841a806700cc96b540d8736524a9f0c69f28194c663389318a78b11e41b7539b805257ba8d9d20923661a5635c85b50c6e0f8c34a53538d460cac3ef5351a5ee4504684d2f71a114c2e9a8914125ee4c2a9a8c7f10ff21fac64c4d09900a342297bc80b0fea4bda985c7f10fd2325297bc8011a0d4b863f487f318fd30866108c8905d630ea610c2f305f2308296bc39b25ed4a8e1e892a2a5530e6ca19529f808e10e2353c6a703d610e2252c477094949ae2c293f2a4b34fcca5b86770a054896117926aa42715ec22351f189960d34a5751d787de5062234c553097e4a5c3e8846928a255b28eac1650a55473e8a7914906c9468e2b092128daf131c26483c707f61f4436b93e10cf61aac3d79350968f1b6420d4b4583d216042e74b43a4b2199a499c5f9266919a6151809d04d510a63ab857912650b8633482e108522d0c16c8b4488530bac16f8b4681ab03542148c7d0ff233a2214c7f7101e326a06ac80b10121fc464040ab81aa04140558428a1f70d2c9d050c180f60ca403c442b8f664f8206bc3f92a21025e21580d7012d3fb609984c50ace478c28081532b813d762b18eeb87e6106a081c87f112e040a773c32106361e5a1b9c04307f20dca6adc00f23b1355e5868d5b1a92361c773912f1aae0e247ae8d21225e353c8978eeb1a493d76586812d25c93bae897808d1abe4b1c90a942c9dcf4df45864d87960e359a6a4c02b026a35226add2c52252085c6b34d579b0e44bc6a84d4984ba098c8d14b4f87321704318426184c2098c1a69452964719049d04b21811a50b22d1c39f0b452c7e16b8a5c95db00ec87d417d82fa060c0bc8b4e82fb2c440be8aec961b2c340438d49225e34ca586c64d160e021c6994b078e421c3c130825d042e00b498e88870b4e0752422c8452799247e1a5802f239d221e10b802d0402583a441c20103a522061c483831af1214e004964a8b3304cc2cc4843899648922ccc4c52181130e12f825d0986166462d82d71869166612f825d05ba0bbc60a44c384be097460f8c4505c631fa060c0bb056a0302229d2e10f6a1a020ffc599098507e602183f9256607e40ff84528f8f43fc1ea82152c4a22da2e6c1272ca1114e9878078888b0b2c80a44398afe17321d8d0a50a6e42b217dc46b05f50c0689892c0801b00340159325225605041f1834906024c7489e9129267e04541098f5f08720f3c22992af0b0a56dc49e88d71fee0ec47d044399ece3e4c77383d52b0d0ec67b695871dd50c06006802b264a05041808325a24e3d7a180c301070600348958141079e449c7ac83250f4e56e410a8f50864b44ac7ac83cf0d7a0d2449e852d2aa223d49cf8f5b23ca3b7a180c00d00564c94895814107c60d247bb83011ece3e4c7cc928307a2045409895871dcd0c060a08f5684d304c49414001abde568c000953d12790506006912b00564c940a0931d267e021c7f783e306923fa41ea8fbf1fde4c2c7f44141810e00340159325225605041f18349202a41848338fcf07aa54dc94181311e290886b1a88dc829f235c7fb4141810e00340159325224e0d4c180408b89724aa4a7a400d8282022c893800d07060f8c1a48f511ce63d7c31f80250436018c0329129001e005408a8f530796053c76f808d2a9a08847ad8f5d07fa16d4360807b043e4752110c6eb1a6e34cc1f1834906ce1a0c16593592a9a12b47ad83fd02d24d4ca8e83c900f24384321813f04a603f415e887925ae0ec20a7c13329d63d647ad9647258d050600691270116053c1e786bd0c6e39cc7ae81411fee3d4c46c9129237e084cadb86650b0a1e9c9f9844b1eb1053e1e7863706923d44739805d02823d4c89e91290426053c7ac813d0f4e4c24adc8f5b0a5a4eea0a7ce730282065c7a941419ea201741c183cf069201a4110814f1eb24b1c46a88cd0a5a235c8eb9551262e53f42568edf1eb611741fe8140829f019410a814e84430e0c1e7821304423d6496387a72bba2352110c2131a6e3d446998383079e1af41f1834900d2053c0308011001e088476f808d023a0b2caa68f5b07fa4d4c03d8283047653b2110c4c502221f0419289290a065654280414f89a600941c1953b0b1a16246988d35079e1af41f18349022a04cc76f808d110a553425d84bd1226220448f814f127a23b49c4854b081d053e16590ff111a235c10495f929fa0884065814e84cf0f3474988ef273d051619e883e828311147b587a7042a56e2045c087001b449c746800d0632022c89383490f8e10e47e78fe9253e3fb2006c3190116449c006913d225204cc10980e7004a00e409183491f7e356c6ab8fed1dee3fdc16588d910ee47e425d84bd0289003618c808b224e3f3c9cd93c50436019409980e7004a00e409183491f7e356c6ab8fed1dee01747fb808d059623644308877001a028405191f901fa06e40dd826904ce10c425e81408633449c7ab408ba24e3a34893808b06321f1e893834906fe3f3c21cd13d2252045410d813d261210e47f7431986f20dfca498fce8117449c04583191f9e44f48948115043604f49848fef069210e67df8fe91fd6) (q (ReplayFast.packedGroup 6 0x17bc03742ff80564c948959203114208243de86f70aba018c1099345224e44dc5bb8239046e0bfc8a78bc7118e2fec8928c8f174a320c41385ef08360fcc5fc4bfb8dee0fc4117822908362fec2e78827191d231e3de86f7229e2f1c5d188c7045e2fec5ba8e3707c23942463c7bd0fce454420092bf17f20fcc20d88271936311c34488c697f3453c3de8bfb17f12e8e2f185d717452f1e90187bd192632145d38827083610741f883f307da546c5fc85dd19192dde4508209225600ac99282ff00564c9489592030f7a1bdc2ae9345224e44dc8a78bc716ee2fec60092d70b95300637b882f103209448d391210afe581a5bbd12700564c9489587bd0dee453c89b93450aba2f1c5fd8b7707e21ab440c841a97f70fb4a4c841b167e20bc4138c86978f1bdc1f9807d21f2106c06c882f10ba05c25bbd127225600ac992914f0f7a1bdc2ae806304264d1489b816f17f22ddc0198b3e96ef2dcc40a8829104e322c5fe8b7f190a31e434681871bf52dce6798c8719de090c5b8c5e317912286104912b00564c943de86f70aba018c1099345224e44dc450914f16e22dcc3df91cf0e1a1c2c268864b179a172c5bb8bc717ee2cfc5fc8b67048632142ef8c8297f338dc5ba83e31cb52fde1f9921d21f12f1e3b186f704724afc5fd4b77a29e2ddc034816f229e2f1c0374bcd869a305a5bbc23716ed2f1e5b382431706177c2f58c8297072e0c0358c0096e72dc4893912b00564c94450914f0f7a1bdc031871916e620bc121841b07da172c5bbcb6700dd2bb61118aec96eb37dc7248e1b1bc2214c72c4b6796ce2dd45e385d917992dd62f985e719d92dce3c2912b00564c943b18c1896e344ac01593250f7a2db637b8b6b87e257fa5b4d5990ecd2d9e2fc85df0bd62f125b2d62704a1231e18887831301082610488a1a25600ac99282ff8de21ef2104c2090ec60cbc895802b264a1ef437b82ff0f7e1e145fd42ff84121d8c197912b00564c943de86f7224e1c2417f9491083620f41f887e5257e21761488283040e094217fc02b264a44ac2b787bc84d72ddc7af4209a25600ac99287bd0dee1f9c9a2915100c204540318213224e44dc04c8b6b16da1efc38c877d0f0a30b441393cf2922106c20e83f107e60fb4b2e826b10ba061410488a1186e144c2438c2a841337d47b58ee922ee01ac10488b505fd22863b98033090e2284287850d185d22867c48fab1f5a3dec45c8fa890bb026489b802b268a454489593250f7a1f9c3df87190efa1e1441386f72922107420d83f107e60fb4893965d04d605bc9e7840116e22d945b383110ee6172c5b485d72cb109ae0b7826b05ae0a7c5ba8b7316f61ce40ca8bf684d70a7c2008309030a0cd416b88c51186231c45091b710ba02240358bf918c21ce41354bf98f921f2c344850f17f2546c62a4c2d8f0a0cbc895802b264a30663de86f717f715bc41e4b7987e605ba5b6d1510f7a1c3439387090e7a1d245b68c1916f206542b78c5896f30a7c3de86f70fce2de46348bf786160cd446288a104d52de640c9491083631641f883f30fca4afc9ce829317f62de49fc806b18ae314a5b6c7490e7a1c2438687bd0dee0b5c61e88192922106c61983f107e606543f292bf273a0a4c5fb8b6d27f201ac6168c578a1a37d261ec32f0dee15bc9004c319dda05347d54c1787da0f225bbc58b1ea52dae3de86f722a22dac39e874918c60b5c61e4b6b8f7a15bc3df87850efa0cbc3de86f722a2449ca48841b107a0fcc9e7816f16ee305c6208c3116d60654287917696ef1bdc3f3829f05ae2ddc6338c57061243bc287947cacbb1efc38c914f073a16bab2dc613234d59663448980acaf2604b28c68321c5591e34689818f921b444ab89809e973d2c165904eac3b452c191961cac7f07a42c081beac6b17d403748a383ba228a2aec55d292158960818946ac1f040c48856058d621aac0f585ce96af1e9c5ab43b580560ed2a97c4af238654baaf2c4cb2b6557862ad84cb2bc95776914891d0a2d576e1cd917aa1f7483487d55c18ae25012adcc6e90a0956de226931aab531d2c22d871f227524d649a8954ab334d6c3685473856651ca805d0d7201641f2a3fc2b728fd3bc67b982cb1de14afe19592beab2b181c95d559383864f3a40ec81d26a5304e17c82e7182555fe41187e2a5ef0b6417982eb18354506985914125ee325a9ecc3d127b10cfe2b9833ea6171f0c98552e18fea4b825a3c3f1168d1e6e1ea879a80030df4000414182ee0502abdc6c92bb54da61a49368aadb0f44ac9553d879e56daa9bc3cf2b71540e1e89598a73f0f349cf4875804a21d22a0c5412a05546e0f5951a81af4acc06b52d986924b62946c3d125194a5e2aa9296aa5744bc58346698e7619a217dc4cd05f552c61f794b0a4ef010c93b5529801e4ceaa3bc2ad28ed488e1e892229a7f2c3469f4d9d9aae36721d9c3cd076522ee09388baa6630fd4998527d80ba49f234cc3e70d3150a61f39428a65f0f1c99743b7876e47629a4c63f26923fda77ecff70b6a3bf446e55198f1a0f22a88c3f12bd143f611190fca9fb12142975297897e4ee293ac5b308ba1f4494b83fb24e953e62af9490a5a70ffc118823325610cfe19f92d28dbb1af436e54f591c6513a8e1c3492af5164e1fd91c283ff164c0ff54f186b6243427354ed8c92) (ReplayFast.packedGroup 6 0x5872104c17f00e60bfc0159325224e44dc104803304d709ac7be420982fe161403982ff041200ac031934522564c94893858327e62b3463288c7173e090c624818f032a2c2c62d849b18ca298462784190bda0f5c83c901b20da592c78d4acd848e09146248b9f032a316c2099635189d160e89a8b0b031e3124123824318ca231c5cf417f85fe08240159345264a449c0bf8acd0b062be257dc70922992be662f914b059e0c6c57c4acd82fe01cc17f802b00c20454031934522564c940198acd1e2e0b2c80b4acda24e084c77984b5059640741ea8afb1286446ca0f84e7246a40642988acd20412bee80d83a92b9a1adc362901f16d64082566c6f72921279661a82d718fd21be38f871909a1216e48491bf168505fe17f802b264a449c0bf8583806616aa1dac6f70ab905fe104802b00c204549a2912b264a44dc566817f18be55bc8a582d5059e0c8c3ca8b95181e2fdc1da806b1be60f542c1417f80e608240158061268a018c89b817f27e644d405a8b2d1876013c16b8bcb048632220bfcee305963d92044d2311dd901ce89b912700564c9417f8073011e0d4c2d583470412018408a934500c602245ca83b507a6160c62f817f181e01aca3883f300f905fe11d823919ea32240bf8099016a02bc9e78ccd165a33e4063880b2755160e567956f22960b541918795181e0f245fb806b07ae0fbc6fa8dd32aaa37aa1daceed1ede0b2c62f956f22960b541918795181e2fdc0358df8811f0d4caa7826b1f6102260159345059e0bfc992912706a616ac104806300c244dc62f80890b06091c1228bcb011e3224057817f85ae30ea044c2ff00564c9489383530b5608249a282cf18be01cc89b84010132155c0b78069076a022442d886f02fe32cc77282cb205105fe24c8481093633e46698b2d01b30abca3c407385fe00ac992912706a616ac104934500c644dc57d8073196605fc5ca80d91796091412185831912126c0c78b2c82ff061c0bf8cdb09362cb206cc0d919b606542c182471911160e20d949116f1036624d808f809e2cb2039cafb06a60bfc104802b00c24d14031912b264a449c89b95c916c6020459f83f3076a01cc12382390836106403e90f90ade123424d831f002e4ec405f407387e6036416780730aae106c37b86e7047643e402085d1011e2eac6488c7f0bba402c2a190c281b30fcc03e85830476106c24d841880e70b3c03986f70dce08ec87c80d9008205c42e8832d16de104c0478bab180a32744f28c90811f06541988bc118b6023c66e4b6f976e31d46278cbb0662023e2ee8f4a80e70fcc20d841904a2126c194822700e6023c0df802114f2063c4d64b6386a6091411b914301022cfc1f9807d21f2106c06c855702e12bee17f802b264a449c1a985ab04124d14895913716c60d5457d8b6581022cfa57dc37905fe08240158063224e0fcc20c824500a22d94b1a8afa96cb44d4b1a8bba96c70de4031932516c60fcc20c824500a62f2a5b1d17b042605bc5ca8185030e05fc6448cdb165a091c11c8243093a106460785fb07ae01ac5ba4af9991206145ca49e58d22177486a42ff8dea580417f492da49a49b245dc0811c59214e0408e1885ff0bfc104802b00c204549a2806322564c94893913710a5228e38487190b5d160e4519220837f007c0df871f0e32160caf648538dea0e5c10986f1006621c41d083d707e20fcc0b7892d15f2214c4f28b630f8a22ec35d8b971a0e06143f18321192922ee19888bb0292586a5b1c33116ca1aec7298f430446050c5b14b65992a3304121805317a527964f29027209240f478683490c6e2bbc1ea84b500b64d324f2c7c513ca0cc445d49e58292051c6eb48bb973655d45c348538426214c0408e1e90a7214c8638f4d21a241fc165956b095e0f4445d485393ca42fc4298f4493cb3c040a384b913ca549cb2583d320e12be657c8fad1f6a3dc47c78eef1f4a12e41a483d511092be60b78af91dc237ac7b58f6f029a1aec5cb4af982de2be46f68df51be6374c6fc834707a2555257cc22316c6304435d8c30925b05bc7b1892d15f201745b28e5f1c62395c71d8e4f07a254ba5b2c22316c605240a18f4695f340847109051209a40bc82283d100b254ba496cf4f20a6436c42990ca914706140c78af885ff1bd410493450056018c8939137046e587417f88a3279e1dcc438960107420fc41f9946d02de2d945b7892d05ae014c6274b6f98362dbc0c28ef096cb2d9461f87f918852d965b287f905ae31aa5b2c2d718c924b616b8b9e914700ac03182370472228a17fc02b00c608dc11c82ff11470e8437a8397220218cc5b2857b0c610bfe104802b00c608e411b8bab0132449c9e78c2305fe22860298c7485ff0a842ea861d0c223224648873911450826015934500c644ac9929127226e1ef437b855d0412228417f86f100d205bc90187bd0dee453c5bb892d16e6106c1f883ed0b962e04121882900de43a46774b81970201ac5ff4b73905e209c5c2492d8b661ef4901914f16ee1bdc5c18243105201bc4968b729707453c034816f0f7a1bdc5c18ba30bae01ba5c2cc0300d62e125d1cbfd00d62dfa5bbc6f722a208e411b8ba516ee01bc5d18c850bba2e9a5d2c7e708021a0c1f8841b104e20646498c9b188e2ea46438783062217bc4c04b77a24a32345d28c83118f))))) (q (q (q (ReplayFast.packedGroup 6 0x22e41ca8d54969b22043778d86910354ac440864d10712206a9584c31102356438787210b523674109871d0e462c348949291176635446a4845b0f7e34846af87a7086a3332440c6f30dc254ac261821318662c3489492911aa235241c48d691ad63484a118d5e898754ac26188810dde359a440c4c31073355c6ac44c398c220e44408b4d09860e0c13044c389861bd441c8d58969b220441c8c4309861bd43798b4d1ab1098601782611aa92d366b5893f1abe44fc58648819072130c37a86f318c2310c35b8c071aaa00345a68d7d1b12220449f94ad1b0249446174b4d801a0dfc6ac864d0e3a1c3c12f8d6b127e52b46a48d5f1a9e1ee46928d2102721e84165811d1699301e63084c30de64b2c120823b0c9a1c74387825f04ba1ee4330488787f2010c9f2860d06ed20e644384c38c9a130c20087210e1e449c62a85a92939130e6198c070c9a130c37c8c6118d208ec123871d05162c34a7187e50e421c743878217005e44fc2d4836306ca1efc24985731071301e32684c30df23184634823b25961c5c62187210e3a1c3c14585a718a622041d18b0d29c6085c3f28bb3196a32b43488c0698d31934261871d0e1e097c12e8c690df244a46298b0d25220d043df866098a7314c6be4c69880244a462a4c658bba01ba630c7210e1e0a341478c61123e0124a958c630dea0e3c45686ef0b51318ea958c4f1ab131866278c550dea221c6ac4c5598aa315e8938d5098ab315c6c38c5518b3449c0374c578dde44bc6ac4c5598861adc31b91c698a7310c37b86ed1b3656b46ce4c4faa5630c2623c28d051e012448f4c438986449c6b44b858f8a14f45c94b8397062e1261fc39506e5079622d81e4987b23144b5876c976757245d98d84987714cc9b644c38dca130a61bc0092b0d30d61f892a88987130c3738c33aa563562261d52b098630c60418d148987355c326870f0e3a2c343dc952b26c24764872800f00c60184123819d0986358429c8d6a985f0f3c6bc8d891ade349c4408d8306920f6402e86390a7212e49b64c2d8a460cb406d87e10e3611da615c313018e45a260dc6af0fbd306637a923a982f1bbca679116982358f42d54c0fab5616aa602d2ab0b5d2ebe1a5867d0b5d2e561b085ac92372ebc5ca470392d21daa21dc96f12d2246c47b85910e0610ea601c14d27b10a6614c9514980340148018ff51fa63a44a118fea97ff1d9490b854a938327040104bfd937600825fdc68d27852fe61568bdc8bdb17e4a4445e18bda17825fbcbf7024e04847764bf79f46046479d4bcf8252048473345818b0216c41cc85d297930ddc31683a2978b0c7c0b845c9808e0fdc2e44bb7978a2eda5e3c4db08c52f160578bbba24e512227fc3c309fd2ede941913328912ec60ed93f09753076cb2982ad0e5a4fba5d3c51327fd2e96870863297471d6c3ae8834972f1e8c3d0906e972b548482c838320c92e4633885a697071fcc3ff8cfc925701ac20681871be117b649585ed197217ac65b4b718b0a2e0c5b84b878fd22f0a2fecbb10bfa176c2fa85f1179d17f62fe85e50bd22f222fecbc50bfa33ba2f0cb870bc233b42fb8cee8bc317942f08cf2970f32c465685df195d17b62f685f119fd2e1667d8cf90fda33625c1c5f30bd627fa5b8ca0115ba17bc5654b6796ce43a46798b7119dd01deb2991830ec90106020822700ed2e063c593b296bb1a2c92341e58f4e04a421a8b5c83c307940f04b79879e48425bbd551127a54f25bac4af0a660f4421a92c7119a234c46894a3223623c4270864f273d2dce1ea933696df470c49e466f8cde1ef22a9c79f23ed115e25f834b027643dc22b925909fe55642a98787220d0dd6236893b2b66057c1ba4b6b87e64eda329c21324f2194a5b2c68528352d8e10983a89687158c5a34af987e6445a1bac37525e203e4acf40cd86820332576c1c328e507860f08020918f1cac2f5876690ef1e343ee48538c7250ba36fc34707a24c5a12dc6df2c01096612c825b109105ce2a784bf08da24ecad993f5008a05ca2c1c4f90f7915762b7940480e721dc44795f8806700ac8958061022a01cc46387a10f4e2bb457c8033224e3f047fe8fdf1c0e1bdc2ae94991fea3f4425c83e9068e0f4c442403395da016c03988c70f4e1e8489b802b264a44ac03081150b06449c1a48b431ffa1574429863905963fd41f0808b07a600cc7e8485395f244dc015912b264a01cc2c188c70f4e214a57cc073118e1e9c3d0912b224e0fcc57c8b438dee3ff257cc41b0ade3ff2576c073118e1e9c8959345224e3be2530c5570835231e015932522564d14030811500e644dc0318583224e29844634acd872a4402463cff90f46231c8074a6184260fcc53080811c3929861f683f307de0fc453080071dfe40347068fe321fa4002530c3f307de2b345768a610286394a576cf430292378a566c3ed07e60fc41eb8acd1e4e3d346f1863f15d92b361f7900114c30b2c1f983f12ad621f444a94cb010239722c1d1270b063d7a463c6f72bfd160e89387a71eb108261f995fe82ff088c8d9407382fe08240399345224e00cc208cef305963eea17fc2ff18fe06145c842ff832a061c5c3417f82fe161403982ff00564d149929127226e55bc8a582d506461e545fb841116ca09aa208c2d50f2a452cab79127069622b41e491430822) (ReplayFast.packedGroup 6 0x25c442582b3016e070c5f582ab05e635bc6638b890e92031c8b98274816f361461482b304e61d3c25540b398ee32ac40682ab15262f7464f80b3163a064c3b4876d0e56175465a86ff1772517415981c7015a02dc0f082068dff0aac3b4872b196a1ca4663876d0baa1bfc3a7825d0ea652142f38cc3197a1d7c9f0857b18124c648a381cb01922fac651842505b235c439240b398ee0aac655880d17ba02cc64f4d85998a31dc655880d05560bb417782d716b2331c62892cd035a30245c481891b074ff44b988c91ad5360627d91489adf0bcc6b78cc696f30f745bc4d798192260a6b8c78b18a135be16c82f118a206b45ac4d6b860e0cd26b4cbb9009e2c726b3c2ab066a46344634d61999a31449668c08926b1a2ca4689350da1357e25f85009aab4bc41bb4d518eb209fc48184668d4354643504d4fa4aa01fa615c75703be30aa6a5c0c7061d35269da918701d5330635581eb0d6131366388cc105ba31325a2cb450b9e0d440104d478c821b543554d3b87364f9a699d50d1db534a63b095849887078c6214ce399c2338c4008c7a83db17448b281ed21f133ae3e283e7044316d41108ff699d31d843af836e86eb159c25f8374990333a467588011901349e36d93a49a4b0a1c14181749a470afc16084a89a43086c33d4443802a110a68fc37f14cd347610d8d188f531ea43d791fc9a3712645334d179a2e346600a80629a2f085c6f44d1591a6446c46a852d02521e9c27483b90cbd3436257879f25d1342e3a4827499ff023425a8435258e233446990ff10ca446c9e54cfb8f0e479a679c3d10cfa19ec3cc858529e133be0ed965299db077c348895899b302bca244cd3863e05d2666c1db03ed05ce2a781731aca4ca21c3c387236132e621a834709c6241c485886911a218d49539222996f2424457939909cd314e2578c52996304cc262933b00224024a744cad885e4a5a5b5c3f323c62dac9488c91801e323e11d807a991b0f543cf91d10aa5322eb15825086bf10bc1af4c89a3fe48549114095812a4b42643d0c102e132161e6921b081d320e1f994aa98f318e410a923c89e313dc27884fb089131d61ff949298d704f489e4c69a24e3b7a630c39d06c5315e363919121d5315603d803f049a5474b154c5380b2578a627d18727f923f63968ba711fa1da2623c2bd0ef5244e396841f1225310e194953e8883107c04e8440930719a48b793a68a27132429243178a260c5c5d3946b1206260a619c74328ad213608382ce84ef1d0c15b827681bb03744264c31a5b622aa5e6c877232a19f25d9c42f24d50e5e37a8396910343fc4ae48398682468a024c1e50092315a390c37f2835098e02e863f07c623aa0f2d52b03ca20e426182630ae214140f2804909861c8438791270b5a106c6c385fb84364ada131c1e50092130c390870f051a0a2c140828f1102098c2fd8d4b224e086c2d692b68bf7098c1f988810bf6020468e45fb84c60fcc44081e500921c84387828d0502449c2d682070bf6020468f42638986098c583c5572921098e3908881051a2c1c1ca85cf0092130c38782811766351c893841b0b5a081c1314bb38e420a341ca85cf06f20124261870f050200cc893841b2c0616b4103849916ce36a46d293391a452d2e35f8efc960f130c20c488189860e8488781e5051a0a2c140828f160e220414584c3051a0a04889821b049e1bc41a14b0787420794a4a828d05160a0414788819a3e02046a545fb89861c84146821b29ce4adc2e79117292a098e24c8b6683cb0794024912704c62ecc583828d0502081c390870f0c9a16bc26194e70b9e17ec4408b670932106c1f88d6911723552440d12704c601ba2fdc4c322022204a088caf0bf636c435d8dae960f130c1bc838b06fe570c20c8d9107822f32131c1e509860e5c1318379221e0dfc68c8505010234ea131c1e50986449c019828b051e097c1318b070a0a0e848bd841d2b8605d42b181131a6602046858d1b22a63432583d49703c90eb631b83eb11d5004e100801283cb07943268b071ab107965a581e52a56353a0f2cb0d00923524a95805d0c7235a4690838903ca34941d68d5f23c6003c8ec8c30875b04741e983470f4e0eb494441e59a42193438e870f0e46166409687bf03ca357a5a5cb0d07a618dc1ee86bd189e54aca568d491a9e017458683470986097c6928d2107124a24165811d1abe04e45a5488189861c3c1408880985f16cc36e491f8ab25152130c39b221d012613080488b531f147ea404989860a2c147825f04c600bc48f8c2f18664b14019912700c216a402484f70ae20e6c8bd813d0832570c1f9817502250126261828d051e106c1f980488b531c84387836506c20e742d44c378ae20e6c20e4c2f898654aca4c8d5884c31c843878b0d1aae19346179129005e44fca958061042604540968261186e4a642c285a907264a542178c430106346a621cd57079e310c0418d1698871e9c31c86671286446c27484b51a4930de6ab83cf1ae234646c68d2907be30da130d52b04c130be017952b185e2c34a5691e300c204546af83d90692355c1e78d4f2b0e3492617c367188d301e1f9947a969b4c2c9a88c9c910350443bd47178742440a261c8810dea0a0438786f70ef61b9c38b86ef0986084c390828d224e081c89485a9169a01bc6b48d510bfa)) (q (ReplayFast.packedGroup 6 0x4be452f52119de22a42901d20315d21fec55f5203900e1fbc56251f7900e203457251d1a3a22b944068abea3d33e3c8f387fb05ae29928f3c2d714ad476e57387ef15c945561969154a36347548d88a02a3ab27fc15c8a74a3a320044038ab8a39f26ac400899aa367246c53351b18ffa28028d1c69d0b9546461a8834d14e6469c4f8518d86960d341d1518788260e8a8c1c351069a2b1c8d389faa2ff0e8c548517795ae17ac563516f878a0d441de834d1ac1432e02789a89db33b648658adca2cb175c2ee89fea29b1d743c291fca28f29dc2ec8a70a2670274744512197722882889d0c31405441e1a8834b003e00549e390fd8e7e16b287bc3a3150d43a61d189f2a1b745c40e650d595ae1fc456d4e5b9cb62b7456a90cb8bce27fa715d07b2036088c715428185021c3c3bd505fa0be2b62861c9f11002280282fcad7100229ca82cc36920b1414e1d1891b20a3299c5468801152141361e18497093a13f2773c3c507860af47738342a05f2b7c52282e305de297453a831b0a313bbe7778adf15ba200453a502980360ef411c807aa017402455c8abf0ffa2ada804d00915be2024572500990061ffc56e4fb195062a444018a8a9f1f28fc3fd8a4a9dfb3bf43fc880b15cd3d3e3f88a329e973d2c3fc880515d13d2e57187ef15bd3c6e02a89a89dfb29ec3f88a769de301544d64eef9dda29e43fe8a769ddb202c4028ae49dd3202c55c4ee587860ef4a7e852a9cb717541a8834b1dca27f42f785f9158e396c56b4ee586a20d2c2ef85e30bae280472d89fa9db3177c2f18a009cb71cfc6624dd783ce174a6e9c74903a5323e00d83bd191d00060008dd71cb5000600a80630436449c00083bd10e135b63a782788003374c00a8063042601bc6b6801b069a3d8c7f3800123b202047084e5985c62932727cac913f617e45654dd79ada449c0438f629b63403c10a8fca9413282416c82dd1431282650482e714f1281e16c82d7140d060e4e98a57030626626b6c34b1b62375c1a58015069a3b6472c8d6d23c6449c99287bd1ffa0e8c7274001a01e00048084e4f95221e9c8074d6d9db2396489b801500c204b48f18d6d0106393a6b6c01500360ef403d8d6d1dbf08ec0314d6d80360ef403c815700923b7c7728d6d00360ef403d822706a20d348ec85d32182498487087790c593b9600d83bd00f6089c1a8834d23b2174c00f801504024de40e9862d056e498276fcd1d00920d441a58edf1dc7449c2d74ee181f2562a76fc01b077a01ec113807902ae4304383874d0e7e4984870833b01f20b1276ccdd71cb7449c7f94e599bae0d2c1a695f50706417a6ebc3bd0ae2106c35b841707420de46e9834b002a009c72c911723f6478c0319127042616ac6eb4e59877a57a2727cdd11c9e36bc6f34e3785ae298a3b2c72d0ec9375e6eb8e371e9e36bc8654e37a01e388631b8e1fab9247a26ebc015226e478c76c8ecd1dba1ef42c595469b5f04746d74dd3869636c68938fda9b5f0f440148cfe85d326e452682e914f136a60aa810e9b4b14fcb0c421984321bbc33e4d9d87a212bc29a94169b230f6caf34d8d87b658ea6c4c3d1282d22f61e888bc9b0f330489c86aa9b0b0f449ed92229ae320a46234d6fa34a4bba6b4c3f307f20e8a6b0c2910b9e4662666d3cf017d33162d682190b4d32f61ea9295115a10bc2c291d109d132d6012843507a20e2c9ea4ca3a376516264fc675104a1ef263bc3e323b5310e15f8c4298a31e1439e88150f7130a618a9646981313ec94e4beb854a231a5e3c78b0f7d2ee65188801145d2e2640087f517b12d7626583fd23a91bf637e88b096b3181ca1a4b1d863e0c7403e48318e5a1daa37fc7290ffe1da233bc1df16b9146615e834285a714345e34273906246f20e4c18700d637c20c5d2d50a3102de06493a6816713e413940af816631dc66280af198e02dc5ac82db05da3144614878b0e92072427a8c9f0e5a062c661882b22fd062e16d8c51259a30241768c2915da2ee418382ab101617b44b789731112232465e833503162c720e4c0af198e0b6c62892cd18120bb461483070f160aac0e482730382330c65a88c71ace25bc0c58889197a2c7205bccc518ee02cc0578cc709f2072405b94d118520b5c62892cd0f1606b46048b89060e070465a8273198606146b342739056463a0e0c67724ad02de6628c77016602bc6638b1d016e314416b8c2915da013c5dc40b7815e331c27c81c9259a06b46048b89038230a457680b7177107263f3880b0f7a19d466141c1a7fa060418382ab019f518c4b940af8556200417a82ef05ba2d646148c51015e2c7405b8bb9056655140e180b504e6327c384948705a625c45c4884b038102de15580cf196a1d340e58279016a327ca43897112e6212c46480b718121bfc5c481c1818e06048b940cf8556522c4b988c9016e302437f8b890612060419a40b7860e0cd40c0884d171102be54981a5056a02bc66c81c90382033c07d40b3998a31dc1558d85185202cc4b78889016e0ad46518beb268632d465e8cc705ea0b745ac8c51015e4714aa28709177217cc6669311181132f615a9343196a0aaca688aed16b22ee416d85f31ac1328e05b8d85185231dc17982f1198e53445ac40b7816e35a237fd2cd109a331c17a8b58816f32ac63b8b1d032633146c28c290166) (ReplayFast.packedGroup 6 0x29c409b924d199a416453c84fb14d21cdc27c8a6f087a134c9558a3725a229dc2f988f8a5a310f409b905914f2333468e873d0f721e2c526834b002a4cec20852ab826e34740008749279e1ee453b87850fe629ea829c43d199a493409b8d1d00020d2c53a905314f2195c7eb505389f24aac537443d826e3474000834b087a414c53c51f78af2164221ed1f7199a134c92681371a3a000427c84fb14de29a421e8a7525571fdc4048a7b18a229da21ec13714e2007c00a843d255629dc8b195dea5571cdc09b8d1d00021fcc53d878522ca1ee453987490bb24a9e51b88f988764ed221ec13714e21cdc68e80010baa10f453b87f314f610ec3c293b50f721d2451b443d8baa29c439b801f002a253c30581d314e630cc2bc80990b2223e421e51f7999a493409b8d1d00020d441a591f709f21d143dc8a6f0b4e1e1453d87f70fe629d430b8a76a3ef04dc53c90599a3a00041a590538f4250da666cccd026e414c6e98a78999b3334829c34b000234745cb4ccd9ba6333482c924c9c57000457287f515d204dc77791f7157e4a6411f8bb91c563bbc1a5834d04021b9c8294e2b800204dc7778351069a467c82f8d1d0696006c1de8bdb00fe080471595c70bca414294cc00115ca1fd4574813706a2007c00a834f03a207343a6915924db2824531526b97b6279a82cc01500c6000409b8eef048a000457287f515d247dc55f81371dde41644d681a5226608ec5dc860513ce0cb4068852102e944ce00d83bd00f201ec3518bdaa0b3013c501502f9dde33641229279140533369268dd31a3211049e7844100020d2c00a801d069a292481788fb236a46f4309862915be2b64548880f157e12742478483135a33345508aaf1d5702741b48eaa91f734744528acf0e8223ec1a8834b069a1dbc24f848b234e2a445578ad90bb64162817ca490696280c7e8902f00020f0c1a583bd093a2afc24585350a863f4c7a981990a4d40be47d8493242123ee4d6834b002a00745508ccd226522961a8834b205d110668e800106a20d2c22091710e7e280c2d386170c3a2b7c4078abf093a4842220c01f002a2b3c9358a4903a61ce49368abf091e2a8424e89ad0cd2229447d848308822aba936c001101e091456f526b8002256c0e1943f140641e455f880f15be188c908507989324842817c73f0b5d374e68e87bc8f6f1cf43c287b69a93127400e8015091e22ee05d8c328c0b061445d41839332013c4f741378306488409b444595ba2b8c3f48ade826f374c09b844524763474000834b0f7a2e5c56f8abf0fee2ba209bc3bd2476060c926841b0346066c0bb90790baa3474000900b0f7a04dc27d9193205e181455c8a3f1346276c6a48a96a363031c4c446058696202452389ab0c0a2a7a817c9e113522b7454e8a451a93031c1528989813a3522222c3bd2476060c926841b0336347400083c30696314422292592aea2b7c2938b9708fa13f2222c1830092347462882bd06420ef491d924d0836068c0cd907900020f0c1a58015003a11149e780df08fa13f405f8b9715be292455f89ad15421816206809d1d59037e3ae83c3003e006c1de801d0a4e037c8af829d21c22622222cd1d18a2060c926819b247641e400083c507860d2c00f8015077a007410092f9022611145cb94fb186646c40e982390c0911161de841b15be2afc1a5880314c610342224f1d809e27fa302c6050d5d374e0c1801523c5060e00a8063030648ec6e991271e3a4f3c8174f1da476060c6e98adf048627fc0008add0fd22b8c19092f52195374e68e87bd030648ec11c8a2d2052090c0008015077a0184895933b0b0658746518ab70836382c4f0926b0a8a22ee0358d16830748ec83c83bd22b6060a28cc01f002a1d146e94183a4763474000834b24b24a7428c923b000234741a59259253a0ef41e288bb0f7a4bd468c82390d624e8c3c287b90e8e541c2a7834b002a4cec494926b0d923dfc78e901d0596060a935c34b1eee11140c148bb91760ac491d80011a3a0d2c93548bba0f20ef443888baa3630804a7048bb800222ec91d8d1d0696496494e926d20f20cbc1a192f5040a1e848d89279809e26b245dcd1d06963dfc93c9029117549e668e9079253249e294ec3c5077a0c74b0a52998696007c00a8205039a3f5a93ccd1d0696000492c923b1efe0ef41e2927924aa1ac293cc34b045e22ea936d23b1a3a00041a582bd24d749ac92c8d19078a0ef41a182392c2949ae91d9079077a456a92cd2590d921aec8345259a0ce1b0c83f525586420d0a509c6571425493600a8060a477091c68c51a38a4245aa83cc01520f2091c031516586a20d348d15079800234741a59165249a005492a90790d7641eca88923b24af08e40315255800234741a59165249a006c36286bf20fe4764a889438a2cb346411c8a2d2052090c1a8834b069a495491d85cb1c56459456a52559a3a00041a5801523c61ef45cb8adea2cb459476c8ac90e7e311a91dc3c506a20ef41a6916f0d5e48ec1a1524da49a1b143649064a49b41e43659066a48f280c5489635159d48f6564865d15bd393e5b88e4ea4770a142e7469f86a20d3434f90e2a46b127402a899a888b111478a5231809e266a910c015034e018290eca67242e1874777521ba42e3bbc30e8a8aa42f186430b9050a42b000440082dd23b6))) (q (q (ReplayFast.packedGroup 6 0x4fa24e0c9bb0002201409b89b3986626ca4ddc001100a0d441a7873f0c2e27047a5413ba42a00044028137027626ec24790db20a63d2c24c86171c6d414e0008805026e0f141de834d0906468c5ed904d0efa127424c905322da185c35750538d06414c54589f314fa2a1453f8a4f0d3a1ccc20f825708522a1a829d18506aa414c4fd518593ea441e02a899ea1b704dc8b884991c6e413438491bd236a33345454e3795262b4c1aa8aa29377000440389ba827748540008807027626ee9018591137624be4fc8e3721b62acc30bc92f0c2d38de00085910c462a0c71b849700aa268a86dc58513f2007c00a895b22ca074c6328ab493770004403919d05de28fa09dc9bb05e604ea829c0551349185e8b88617220d26ee90a8001100a0d441a78f4b091e2a744dd8ac90e7e27068ac82dd14b926ee0008805026e0d544d9c499151504ee09d9215026e007c00a801b003a126482989b3137624bc4e08355091e26f2829d2150932414c86d492f8ce624ba86dd15b093a436a8b1c9dd06aa27628adc01b077a01fc511860513ad436e00d83bd00fe456c30290daa2b701444ca50db80a2263a829d215093206948299059935e014454950538932069497c82dd149e01444cc504d865a527a71bc1370002164454b86171c570d545594ccd826e45c43128c3395920d5454e4bb98e9e116a474d20314f629e43f68a6e8e7323e453d87f714e91c764d68a910cbb015450145918b222b7c4078abe8b2320144038ab6887b1d248a6443ba0b2490a088c3c3003a04448d1810c8387476c40087f515d104ee08a924c826f04dc000924d199a10f438e813b03861ce42c884f920b21d743c2843b1572458c26191fd0402146221dc001026e4934666843d0e3a04ec0e187390b2213e482c878509f6175426982ab101a202c55b8a970e5a45f4829843b0ed5164600f80151dde474427b85912226074c02992168b233bbc2ea8351069a186c8cf905f0b2223a44b48bb90cba291a5dcc801276a29222c8cbb910022a8456785790e5a16425dccacb15ca1cc48fb473982763474000835106961ce42d38745286e38dc68e834b000204ec09b873906a2169c3a28eef087a1c24393871d10021fd47158ae9038a45949a9911320be2ee42f38bb08e73070c09d871d087a333492681370002007c00a81d303aa1ce461982451ddd30ce405880d09f2091455b473983861c7400f801503aa074c09d843d199a4934000873909f22ae412291628e73070c09d8a47087a19761778ae483970d441a594ba8387072c68e834b000204ec9268ccd087a430ca1b871d038e070c71588011596197450b41cb9a3a0d2c000813b249a333421e90c3286e1c7439c81cb0f424a6239cc01f002a110610b81d082771c74666924d1a3a007c00a8739088204ec497c35106961cfc497413b83a604ec619492f8c2e169a220c43d199a493468e8001088213e462888f9925e203c3fc8ac488831ce438e843d199a493409b8d1d00020d441a5801f002a456c47c81d308821cfc40285a7209a436a8adcccd0786473a39ccccd078607c48ad8739230a473e3a18c3328fe55628c2c00122b610f40f887390e3a493447c92d10881456e38e919d048a23e286dd21b135240be02a89fe91f3007c00a90db03a91c7638e93cf0e3a10f4666924d026e3474000801511f22004861902f00c5430e861800091f31c7421e8ccd249a347400088f9218713e43a4918520b123e60008d1d026e2b9421e871d249a33648e788f9009e430a47cc34b1dde50dc57281f1254e19748f4471d9a3a00041a5871d22b650dc47c8e378f422b9247cc71d11f216148ad924d199a000421e91d109ee1d441a8834f10021fd45248e3715d1456e38e843d199a493400084f922b63ba68b18ee9156d458e407880d15b9456e000843d0e3a493466684f909f623e48ad880d22c6291a8f4c245142d458e82c834b06620b5c7a98a5f270e43c28adc4c3000241643ae878523fa1c9c9d68a3f157228a48ad89f90be62ec28adc2eb048a284282cd059158a1fd455c5059901a1fec57347399a3a31449268ccd09f210f400083c506960ef439c892f22c6184c8ad86ab24b124be57187fb156d1ce64ff880f13f11c7639c873d249a333427c843d1a3a0004497871d0f7124be39e875b23fa31443c591e891f71fec532473991f2161421e813700024164524829f0e724b5454888fb1406491c2fa92db0c162b640ee85790b2224bc974c88b03ed4b6e1a6858506a23d2c31792d7a1da094247dc43d00020d441a78eab1e9623ec71bd1591c6d4b5666683c30926126427e52d1900a4aae1778a449d57091468c48f9887a333492681371a3a00041a8834b002a00741a68eed11f24a9c4528acf148227ec402880715922acc8cf84f70932120c563849d15322a1455389a5017e3aaa953c34b1dde444c9538acf10022b2a953c61b0b553bb61a8834b09f23bb4ace9053956620345654eed914a2acc3fd8c5115a523e621e800111f22b3c400880715962acc24c8053150923e621e81371a3a00041a585ab114a3bb4029921a887b04dc68e800106a20d2c21e88f90b5e16ac4528745243a3bbc30d805313e123e621e8ccd09a6493409b8351069a29c4829905914f213e427d8a6f14d21cdc47c89f1233e253c5398a77228e4aac95348f9826e) (ReplayFast.packedGroup 6 0x64e53b9051090229ac3a98eef04ba1d741a8834f23fa45643be8a4d04ae064c2ea921d0c4e1834538911320be15e415689130e05064e77784132319015609d811114d229dc0008eef04e629ec09b8351002a0de41aa805514e245943a68b9520be071c2f291130eae4fc2088c34b069e02d427b8bb880ab04ec09b835514e21d3402a91c5133501560008eef0c36015488940df827604dc00080df022229d44018a6f091e127424c8a691336299c1aa8a7122e21c72088c95b026e185c3118275032629c206fc13b12b600046a48a6f100629d43118a6702761d0c8ce871d133502ee09d800102ee044406f80bb14de200c53a874313361d044ad919d0c461cc20c9c19314d11d0e30b8a71026e125c5348355093e299a3a0ca370002200c53a861714e204dc4cd874114d20d5453384871af229aa3a0c741092646f4398ca670e3b01544f840bb8276037c08880bb034a266c24c86a380a2299a05dc0df027604442478a69026e0f0c4dc850309be12744dc8a69002a00741a6899b0176026c75a84991a3d037e9108111057a09cc09b800107860d2c00a83bd069a0cdc0f2923b0e0a493409c93250346066cad286a31f620e8c24380de8e0b2b8c4018ac48d471e8c3d0837f2121037e29380df2ae904460008111244217c691d900a822304ec2f880010ffe29bc088899b0d462934777804f13e2091450446a384e604ec3828a7a822300042f887ff027629bc1398a7b034a044487886a28e0b156c8b546a382760ba232ec9af009e2812312cf1d135117c609d8a77000249340d381a3201626ac1248479809e2802222c04f135509ce09d80010f8609cc23c84450be21fa491d8a768a3f147c0b845f1800209cc3e18479088a04ec91d8a788b231234248921088f31fc43f58ae484e700041398479091e16442f881370932127454889ad06aa2b3c8b8865c8be300043f5827308f2123c09b8499093a2a2c4d48c3322e240ba2c8caa10fd62a7223cc4790fd61fb455b447995be1fdc55f42738f8600041e18015077a00741398479093e12643118493135a121c55f895b154213f45578525149202fc28580c9013a0a8c4a48ec7120a150cb1144798c2e09cc567813715220d544e08aa10c4a125c38e42738c2e130c23c87c300021fb41398ab3091e1a8c24e861714821264542848f002a00744d280bf0b22189402a89fa8b23123c54c89a5013a2a1409b834d09062a9c02a918306d20e2c75b42738efe00043f687c30eaa04dc1e1834b002a0ef400e873104e6127c24c86230926268c243895b152e13f45528525147e02fc20f809d0b223b3c76487c50f3e48dc36d8ed684e700043f684790be219cc3828a97092e1d044d1827300aa27e2382c479093a123c883824913e919ce541848f14f917c600087ed098611e43e18137085e0d5454185f10baa182c3128a8713e61a8c51c82a103ba04dc1aa92e90ce51a8e3ad83c50786005400e849d0e8647f43cb831b276222ea339c93919da090451145f1826e0d544ad8a39026e0d5417c82471415164612a85870e0a19a223cc7c3027604dc0008a7911d21fac2478a7514d2070e30b849914e2064e1aa8a66827704dc000832f02761f0c3f788e903863d2c24c848f0c2e2a445508355159d04ee197800102762ba40c98eef15ca164456784790baa17648b2905e88f304ec574800103260cbc57282ab0b222b3c39584790b7624c44b3876a88f304ec5748001032647441978ae505561644567847920a21204557872b0ea62f6c99389e714c60c2412b80cb115200047778351069a07643ab85d3222619cc82f447995ca04dc00085f106aa2a849f6896712e624c48ab85bb17b6279c9938a630d4611e455746a38ea6032c187800106a20d340ec85d320be077c1b4912108ce141ca3645bb9dde1a0c351869d2242417c0ef89588b230004197819302762ba48e88ae5055616442dd911300a6414240ec60322c91d5e77781dd03b6417c34f91208b7700047778351069a467c82f85bb0ce7077c11f91208b772b9400090511dde0d441a6919f20be1d5c2dd8673154116ee2f2872d0ed6259c4989157090a2abc1b485bb12be1a0c935475795ca00048288eef06a20d348cf905f0bca1d4c4d68673154220c44b984a7069a1474616916b13ce352c53146738c360d441a5834f0e9644ec8ac867324d916460c9800123a20cbc777834b069a18648c34193827600040c991710c2e280c2c8849d20f1064e09d813700022b3c0c987570b21064e09d8acf026e064c55f875789322a441aa848f1541064e09d8acf026e064c312862314062a441aa892f1541064e09d8ae913762b643ab895b1492095414f89c11522124c5508a9b237a121c24f8709155e26b440e80c9032628c49d3830703be459a54dcacf003e005450181d318c927064ad8acf026e007c00a837906aa2a843a091bd03a6491a4ddc60b22c924be24b8ef084eb1d0413a413b8002201c90a813b1376480c2c893530e1246f44974275856e02d413a49bb8276485409b848f1376270424c869f1c6e120c19586a326a62f6c3f187090efa1e44283849d237a414c8b1830921b627d454d899f152a354452850db86aa27ec56389a5154e29646a8c2a703ba03241b482571aa1414e4f98a7d150a267453f8a4f150e0a9c0ee873301921d6420f8257060a)) (q (ReplayFast.packedGroup 6 0x25ec3b345f593fe56944fc8d19224e0154206833906820cf43f38015047227ac03085f513da0b8c4f782d125f21df46148a048beb1034a6e8cd913f6264432b81911f3117be97c88368bd301543f38015224e01840318cd9047227b44f5933512f646ba05dc07700aa02ec2f486f70b2117a605d807700aa179e13f859186960d3448d90e88a3b0e8c13fc56f2b4902ee893807700aa0d441a5834d00de02ec13f86e50dda1bdc2e585ab158e17a41d18a8484ff01dc02a80bb078a0d2c13f851d0b560b9472d867c8a3b2b242f18ac685cb0d441a590fc84ff01dc02a83c506a20d2c00a83bd069a173c2e581eb0d62094440f8e4f039b4c942d540bb878a0d441de834d0bba17d42f780bb16e22b542e785cb03d61ac440f825081770d441a5834d0dca1bdc2e590f680ef01dc5728a0304fe127c93c407794061a7c05d87e7039a28c40ed807715be094412685f9067a4d0c52489bb126507be04180871bf501de3f3835106960d3437286ed0de650d42d38ad90e4e179c03b41cd81761a7c1a5801f002a07bc376823b0de6072c0e685aa83df02ec3b181ef047220fc501804f00a626b424d8a9083df280c56f85f901761f9c34f83c506a20d2c33e81ef175e16ac39382e483df02ec1298a03078a19f450c8adf0bf21f9c34f876329c21d340e581ef106a1644550872d05cb52244b7805311122a44b29860703ba2b620f7cadf0bf21f9c1568351069e0d34876915915b2298c0ee965305ca222c4e4897323022f7455040bb8d3e280c156876306a20d3c1a68001027609cc53c8ae9064202ec120823921da402c56f8a1915b217e40ee9653111625cc0f794e10e9a4ec48ac89c905ca298a0f7c3c506a22ebc393876a817704ec53c827315d20c843ae869f14060ab43a983510696007c00d8a310176076c99387df14c61c2412b830d0a3a3014123881d29c207bc56c95a10bce031445396528a3b28c41398ae901764c9c531830d04ae04ec53c83210fbe1c243f18a0303b6000434f82ad0ea61d8c1a8834b20162b7c1268bdb0a3a33144f38aaf00d6032c44d868b00a62b643038a908d3f1a7c5188a03159e17cc3958bb08d3f280c56785f30ec60d441a689b90fce522c4b78957138207640ee8ad90ba61a7c876868315be20dc36782390cb228624e0cacf14061d8c2f989b90fce522c4ddc96f1112594a4dcc351003e00541a6813b04e629e45748241047243b431681d100dd1cc626087308e3b048438e4475878e4e32147c28f08e91c0e09487028e7314c439c4821904244ca4afc72d087d25661ea8d0c926f0f5463c492f8bf233ba41cc6e51071098e1a4826292270fcc976455387aa154a2ddc2f3182516063fc85ba83d307a42c049038a9e58b2474c02b2a45160e417858291770c84abf48a98e7a35c2420c3212b1101563cc805490630a0cb1c47eb80ba4d223e3c3bf28f5022e02d808a8f2f0f449444791833a590a3bfc3e72a990ece25783b28eaf43fc9ba4741a6564cc2398c71b23911c7644687c68e0b0f449ea4475850e11d2381c3d5240d17c61ea91d28b9b584492445bb8d6e342227bc3d50b99137e3ad9556896f0f9c25b41d3869255e20d4c1a925e902ee02a8a03017604ec53c827315d20c8492681a725ea49e205dc055027629e405d8adf00020f1455f900903a608f411c867d2b4a103426f873f04fe1874623427f84fe280a26fca19003e005456781d10cb23fba0e9c0550176000402a8abf20120f141de86af08f20d348b6867915be56940e9447986a20d34b2d41d380aa10341a6916d159e280c2f781d30c2209fe0298a9083a704dc00f801512b642bc0e995c881770d2c1a686e10dce246c8bf40558002015413f80bb0be1118e23c89aa81bf27e402789a28177037c000827304fe118c02a80bb06420d0c26f800104e609fc23187fd00aa0ac452282e325f2297226fc27f09be015468c824309ee28022bcc01b077a0aeca6944f7809e126c4d544df84fe137c02a801509ee2804290c24300c513de26f827f00a62a3226fc0df00aa02ec000827304fe118c190813b0ffa2a2c1a182bb1e364752231cae70ffa2b8a189c04f00a6267213fc27f091e015415e875b017609cc09b8ee706860a2c19091fd0e7e0ba624c8e3684ff015415e80bb04e6000406f92550e09037e91d80558276037c000827f14de200c53a8743133601540c8874084ff037c09d8d1b0276123c534813706aa29c48b8923513e1070e2478a69038604da06fc13b00aa28dc1398a7b01be45ac72c427580a2266a0c9c14d18d1037e09d800114ee1ffc5378055146e0a9412a827314f6141c28e852114d6275472c80cb027629dc3a980011dde09cc53d8351069e1e448ac932726a61a0c34e912120be0c4c0ef884104fe24dc48193c1129229c43a58a6880ab09cc09d8a7b00020d441a780df14ee1ca43ff8a6f00aa064c8ac82e8832704ec05d80df14ee1ca400087ff14de01544dc8eef04e629ec09b83c30e121d3c3a6904d14d2140c53889d509be0d548288413090215dc53585070936032c231809b1335015609d8a7700023bbc1398a7b022229a402a9051090229ac0c987090e9a413453889d5019613dc8b2905f0936451c4cd82af04ea20c227bc13b14ee0004777827314f617543139113055a1dac13ad10512ce141c49885bb0fb9) (q (ReplayFast.packedGroup 6 0x4dc30b84990bb627ea2f2c7e7026e1fcc3fb8a0113fe185c45489fb0c46176e1aa89f289bb137428789cc8af30154000882f0af214844fc8829140217543b2896f12ae20b44ff840d103628142ed89fd0d121b422edc001105e27e44148a010eca25bc4ab882d13fe103440d8a0506a20d3436886830d1a438c4f54521802a14822bcc055000220b441795a51052206c00a8521069a0d4417285cb13fe28144fc831713fa1a2420690b089bb141c28580bb13ed135e26e84d7115d14760298a6689b70d2c1a683a3236511e6534818d137910264cf818f14d10cf655c8bb114510c6e5178a770c0a278a18bced913fa2b542fc8ad6861f0c6c168430d86a20d2c2d6912f0b4d0b961e2801500360ef400e834d19822d14355427fa34e09fa139c27315ba09fe1398ad50bb22b22139d1770bae177c56541e783ce2adc2048a8a83cf102c2068a82839b0d441a68dd68397079c30a85ce838b29bc514860513b504ee1528be327f902ee1a7834d01b611da03bc077031e06445374077933606544d1405580aa3aac03b405580ee0d441a680bb0baa469c09d81cb038a17540fe81cd0bbe2a3402a8ae483fb0ef41a68272838b072c09d834d06a201dc05d85d5234e0ef40e281fd04e70de420c952083fb17540e685d7150a015456741cd95b22a1c02ac18300a9072e1a6835100ee02ec2ea91a715be2b5402a81fd15ba071456485db039907161e2835106960b9439f81c5039507f656f8055069a0d4403b80bb0baa469c56a85e5039b060c545413b826e0d341a88077017617548d383c506960ef40c1841912362a2c54385df0bae2a34542813b0e7e08dc0e5c67d0b4d04ee5438a8b077a10641e2834b003601ec3578a230d1604ec834418386960d3428e413b810638ba05dc3bd003601dc05d81cd030608dc03d824318b207f410081cb078a0ef456f8acf14f228c409d830d0fce1abc56c89350d16020c70741cb817607340c18c5900ee090c02a81cb0cae29d416e87730bde29720e5c05514e21dcc41b92f90395073603b8c5903fa0f1405d86790696005400d83bd00c6090c11b807b04fe073413986af1c5a1854041841920cd09fe1e28679077a2b7c5678a79146204ec3f3830d0d5e09fc56c430d82761f9c1a8834d08f2174c30a8ae50d062a4439582ab05a7102c5b44273878a02ec33c801500c601dc11b824300c231641de8055039a1abc35884790c2a4be441f841904e60bbc16e8a35149e2964088835514a109ce1a68a7514ce102ca9941cd80ee00540318243046e0f1405d8679039a01543f383bd003601ec62c81fd06a20d342e9827314ea29cc538827f8d1624d40418e5c84e70d341a8807718b207f42e9801500c6090c11b83c5017619e40e680550fce0ef400d807b060e0b743b9883725f2297452c8a5f14b61a2c49a8d67010a39720e6c05514420bbc16e8a1d143e564c2f741cb85ba29620c1c1831432284c50a4183a47a196c32c8ace817701dc1e2835106960ef41a680bb0fce04ec02a827314f22ba4121823d064219f40c191a70b4e1abc38487de83070f141a583bd040218244518c1a817702ec56f83c50306073433e8a1503960be4522418381762b7c03b8015040a018c1219343255629d205dc00100ee0d441a5801500360ef405d827f061e080430f86090c420b4c0c1807b264a018c2d78727061a102c7cc80811c850c3e00a8063039b01dc1a58015038a0732186ca8d150e090c11b8a6714460aac345876726b61b3a05dc0010176060e00a8077046e018a05dc64d00ee0d441a58015030608042d7874d00c6090c05d8a3114420bbc50e42d386824b0a0c1c34b224e16aa05dc3bd003601ec3268077078a0d441a581c5048616ac2d788a3114a20dc961883f0c121884438874d0aca156435792bd273a02ec53c860513cd02ee318840b0f4e0c3c0358e3c80ef00541de807700aa02ec37985e903060cf41a083390ee621c418b883505a6449c031902904724be426d804f135226ac4cc89950ea60ab4a3b8257061a076c4b3916905c603144cb816d268a09c226dc23920520d04379804f1352268c4ca892b131d0b4e05d83bd10e201240c1807700aa1dcc37985e9062e20d43ae857906720d0419e85d50fce0f0c00a8053224e4c94030806325f2336411c8733103a02c49a280ef0c6205b4898848903b20c3c1698ab715ba2aac54e84db0a1a061c3948bfe903b03ec09e80d12a591cce3b986f307860d2c97d954b089a303cad742d3802a018407d809901624d140b6863109120c3c40e873305a5207654b892b144918c652782e314710b4e18782d3154a24ac513430f93a60b8c4e842d381960c3c1698ab8861f032c3ac82ad28ee44144b9850d061e295a18bc04900aa0d0437987e71046156440e849b090a1244b0885790c62014c5498a7f14fa0c5c4eb481d80aa208c3b986f3009e207240fc3c5002a0ef492b86b0903b00544d489ab135e51dc4b391b7235e495c4ca469f847228a2318c0d119a517d63458ada830717d405d807700aa1bcc1a6835104a220dc8768631107e17a424d92f9009e266c16e81828beb01dc02a8773017517a603b805501761bcc68e85e913e217d441b92f905ba27ba2fac77300a917a602a86f313fe17543f380150bea20cc4118a01140a1ca403185e9047226444f582af235e) (ReplayFast.packedGroup 6 0x68e4b5846327fa52144f640c7802a018c29880c700aa00c40d181c90fce20b441495a5153a2a7c20681dd03b2090c4bf89f512d652120eec7c30a620f0c1de81dc83cf14c4063803100aa0f0c1de9193035228ec0d187c303921f9c41688292b4a2a7454f840d27fa259c8db81d903bb276429581870a1e3e520ecc1ad14a2517c283850b01762a520e4c031000248ec0e441a380aa00c4551881b000248ec68e81d91012314454f40c780aa00c400a81a70346066c031913723c604b40d48a97133e077455180c71036463a0eec9d9152e0f0c1a583bd0f8614ac28781dd105a47d40288a9d081a418c84e8f2d1b5e3af20eec001231e07263fb8a9c83531d1c09d40c780620154063825d23021d248a68aa2818f01540cd81a302ee00c40d487e7103620a452580c7189e2b9a0d4c055006206a451d81c9149506a602a80310352076654e8ae303931e1460441a98002069c0cd81a302ee015401883c3077a103440481a910e6031c3c2832127463024293899f153e121c0288a7c818f2a8c4f489af0e8e04ec06382a322e506a609b819b034605dc0188055120a249c0d48aa315ce27a44d7847d0926031c5588a930a1a0dfc23341a98f0a0c849d18c090a0e2a7c2a4873d09a61eea09dc34b069e13ec22d40c5809e27d2018c03100aa449ca3a4031802a018401882af00aa00540e481a90fce20b440d8829027629145718add04aa0a8404e875517f226a44b982bb0346018c11c8a2d03b60c5445980c501f506a691d8031055e432c15d81a3033e0d0c19081a883930154018842f002a007404c80bf0576068c09d819f06860c8491d81a99dca06a209dc7e7105a20a45228add0e7604ea0d4c321063a0a441de801b00f206a40188351069a28b44f0929d15c62adcad281870ba615e4a8281c88353034c9264031855e079c018849d09320c4a069c0551a3a160a018c2af0062013c4d582af00aa079c41783170baa00c40698a470d6e0a840d48351069a0a44181831d253a0c7c1908a2f0ba6278c0ed85e500d622640fb40d380620abc5db84448063015415781e7105e04dc0f283170baa000435b842f055a1cb43f8827d01a61d248c99475056245345d493f10bd207640ee831d21aa4ec488e875f0061034e4178a4b06424e8c87a91110a0e034a13ec05503ce20bc00087f1055e0c5c2ea86b7067a1d1422185d5105e07c4214832110824e8c88886a90a0e1cb49da8ba927e2259c513827d22ae2522214c00114362ea411c85e8867b20bc00087f10e5a04dc0f286b7229a2ea419e85e90472286a19ed14d0fe20d441a793f103ba0b7c86a8a650ebe1e2c39240d393a2034c51e431780aa0abc0f886b703ce20bc09b81e51152316412bc351069e0c5c727875f05ca1d148b041e7855e1adc02a804904ae10a42fc872d067a172c00085ed12de22240f382e52ca6014c0ee818383062a1a0f3c2af085201540248257067a172c0f385f90e5a0ab42068b690d0617b44b7888912ce455c35b81f106a20d34b29804f03b209f40ee85d30b9a2b6c4d393dd09122aa20f3c2af08521cb402a804904ae0cf42e585ed12de255c4448967236e0ab42fc81f1158a184430e861f03ce2ad40ee81f683cf1adc1a8834f069a1d7c5ac90e30e4a079c514877d1851187e35b83c5077a1a0c35586d10c0e079a30ec6b706a20d3c1a693790c5a1c943be878b17f6295c51483112902438a308c2af08521cb402a86b70092095c19e85cb0bda25bc44481f106a20d343a2862d125e28a440f90e28b971fc44048ac4867b1cb42fc81f1103621048a680010e8a1464404806f0d520cf2214c257055e1adcad2804903e210bc02a801b15721034214881b064221049d1914d0e8a1464727806f0d5247645178e0500d6278c0cf95068853095c55c840d055e1adcad2804903e201541a8834f15ce1fdc00084290ebe0b942ea86110bea446431942e586a20d3417285ca8c230abc1a586b72b4a012412b8ab915ce1fdc000805503e21034214875f0f5210bc1a88015069e00742ea8607159617d439287b10e9214647f78fe91f9e0d0419c8659086a3d5c50b8e8d030e40a405f934513c603bc0b645f586a20d343be878b1852297c51783112cad10a6573834b00921adc02a83c506a20ef4355831715ae1a246d190b10f5218b43a28ee284af0abc024805510521cf4000914d04ae1fdc2148a93093e013c4d7442980a60aba12bc6b700921cf48a68829115217d43ad8351069e1c943c5877d158a2ad452b868904ae10a430e8053150510a655a88a903e218bc55984870e6e10a420f8aa48beb04dc000842f069a45b43088e370fee38ac54142af8a420aba2f4cf4f145917962bc85f515c515e6346869115a90abe2bc805506a20d3c2f28a050eba1e1442082af0c3e130c34e85e90e4a27f449887450e7a1d244b389fb140227b42ec93b48c3f27e402a89ff1012280439e85ef809245322f4c6830f0a1d741a8834f09864eb434e872513d627f43a2873d03be27ec9e08a00855f01542f28a05064215e43f393a30aae01542f28a0521ea273488889f701960c842bc87e72746141c2f485910baa126c24c899114020abc88245e980aa179450283210af21f9c9d18785026e27cc1aa854f231627ea2f2c57900aa17944fc923b13fe1fc4500849d1322126402889f28bb7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaac18b897112e6248c464854b01be2ac4185833481bf0654285850d13d206b423e40c587860ef48ef875d0eb60a543b0801d15ce2ab413d850b035a4d5c0978d4480ef01dc05dc0bb27bd01de05d803100ee015401e87ab0f620f0c1a8834f0e4a4ee40e440bb807a015400a80b589f60182058c055007a1eac3d88351069e097439282891a1602c422793de81630f0ca689196807b015400a806100c600f412e874929a22bb48a6865d007a015400a806300c2534457680df00aa00540318061007a1d2405881c11a3a09748a68bc702765344018807715da02d405d81dd018902ee4cc8991054e0cd446191b728b6517c4c785070a1602ec4d041dd80aa0054030803d01620704a68803100ee0aa41578bdd009e02c40008055007a00540318aed1402327c3b985e68383015401e801500c25344018806315da09f2058c03d04ba005403180550fce463c063403d802a4c941458507006202c402a801500c601840ee8a7b03ee29dc3c281c10eba28dc53787bd1b021efc3f3881714d21c3c9fe95a514ea259c4b78971081a24c48ab8957124615342a38077030e136426a89d50a4629ac20f894908c200f42508a7514e229dc2f586d313aa262c1a5801b077a0de436883e303a623641b685b3291a28846218bc8851700c4058801500c6015403081dd14f61e140e08a7103ee29dc14587bd102e29d42f58a6f081a360453487e7146e0c7c4b3896f22ae255c19e86830da10a2e01880b1146e015400a806303ba29ec0fb8a77054a1e140e08a7114de193433a8a75081a0a8c00085eb118e0c844b7828b12ae1f9434186cc83ef1e1439e92b883bb00c4058801500c601543e181dd0cea07dc00083271079077601880b103ba293451b8a6f00aa1ef43f381d912fe25ac182832780aa00540318c9f2b4a00c43b984da863f01543de87e700621efc39e8305a7fa29da0ecc78306221f0ca2d87cb03b227520eec03114de015400a806100360ef43c581ad259a01e44ea8a21030e01ac68b812d05a902c602a801500c601840588a3f053e07741828c9f15721cbc3b4897311920b5c52b81ad259a276c51481851ad50c168f381dd0002347402a80310f160c1490041dd80aa00543f393250f7902c602a801500c602c43f387fb101a203c8c78ae3075e2b72058c19500aa005403080011a3a02c43c288170f7e077414f830505ae015400a806300c2000468e87850f7e1c9c0e08d81102e20540ca8a5f14ba294452c840d17ba17ac6b3897116d20c1c4918683143e153428392be860b015440b8031064e20ea0eec055063e0c2418289d1035a28d2058c05501621114384877d0f1604ec2318b0304f613744b391b703ba0b5c52587cb28b6141c28589d1017628f20eeca650f96141c287850b03ba274a231c46300aa02c4222878b02761df40ca801500c6327c290829f00aa00540318c9f027606541a8834d066a0b5c4618a5d14ca46dc24487c88a43265ca32844288c7015405884450f1604ec3be8195002a018c2908c9f08c6265c50e8443055246e46b54463853e0b5c23191b914ba29945fd8a1e8887110c522452180aa11143c5870901620654581827b08c623144b584dd8ed24ff43b6872b0baa0c3452044639ad6287416b8a1e888b02c40008d1d00aa005403180310f7e4804393873d1606065422292cd02760cd4462896b0ed209ea222cb0309ba2314222824508c5137619a8d6b061628ca222cb0312d61da4222446393d627b46c18a0084f7291c067c2d714bd02c668e846300aa005403080b1000206540188351069a1df43c5813b019e20f413d829f05ae29745328335118646dc5fd87c9143e1226341868921c6296a13dc195148a28ec525842912fe261448088c9066a09ec9ee848b1479033e02a801500c6018464f8489019e0b5c52340cf8f1604ec0ca82ab019e0c5a244c055002a018c64f878b032a297c51a8a6505560abc9fe446380aa0054030803100360ef43df873d08c6291c16b8a5f035a4b3403c831b025a4542231c727032a0aac3b489731192118c23ec13b0669118e155819500aa0054030876912e623246b581ad259a43bc4e741a9806229bc261805506a20d3c8a68ac5061606a4392878b23cd06a6537835106961d7c3ad81a3156a2ae400082ab0dda1bcc19a85a7118a2acc4b581a88887292c214c351069a2fec3e48a1d0d061a248718a42867b0d3c1a687e5273a0a4c4ea8477262a29aa063c03100aa07dc06382a2864300c402a95bd0f510c7e02a87450e7a1d245208a471ace291218bc0b127fa1da418ac72d147504ee185830514c902d605a813a855f0c2c06742a39dd229bc53b880914e90a863a1827da46227c20fbc73911f229ba0f3c6830d12438c53941dd8176294a0ecc5070176034a0e4c4c32b4a34fa0d4c72b0bb21d9a0d1c75b0eba10ea069ca6b0a1629ea018c01500620182063c73d229900c606981a3018e01540188a9709f6374a0d1c0c700aa00c43f3882d103620bc4148339156e2b1454b8ab9230228fc9fe8967236e068c4948a5683471e0c16f8bfb0d3e2842058c0b10351031e02a801500c6079c8959345018e460489a8747247607245c08521034619720e4c81b22b9068e31280550fee000441487f7034625fc4aa8463039227bc26e945e839310343fb85f90da21a3402782391329) (ReplayFast.packedGroup 6 0x6b44f440d180ee0c2c06382ab0162015401e882b0fce0344097811112fe26144b588c9266a0cd42ef818383062972088c0770616031c155803d00aa20ac3f3811114ba060ca338334830706340c289c5035a2782088c0c700ee0c2c15580b10fce005434485df0f924cd4380896712e624c446485b9066a077c0c7818500c201dc06387e70162177c01e80550306044424d8998830706b496689ce825f01dc06382ab016200f402a881910561f9c5228a350bbe04bc22186fb0ece25cc4648335031a06144db81ad13a104be155897f130a25ac4648767066a1cb40c78a3b0922265a068c0770616031c058803d00aa20ac3f3878305ae291421482ab12fe26144b588c905ae0cd4522818f0bbe265c3b384910629031e03b803d00aa209c0638a47019e01dc01e8055104e031c523829f10322b9c18580b110562b7434485b30fce0d441a7825f0f164b3451781df01a21c943a28273159624d4a4689391192227419a80850449031e01e80551032209c57380b110562b7434480770fce0d441a7825d0e92031c52f878b0e4a034614a82d0818f0c2c3c187c9130a232409782a714022bb416c8a16816301dc01e80551032209c41587e706a20d340588add15ce2b5c18582e50baa03443be878b0bea297c20582d7151a291c30a8a01054e031c097c33505b6063c4e394d11355034601e8055104e02c456b875f06a20d3c0688a4704ba1d2439240d1807a015441380b100ee0b5c52f92cd016200f402a882710562b5c40c8031078a0ef435881cd04a1031e46191b728de1f24b288a2e816300f402a882b01622b540638055007a20ac522881900ee0f141de82d714ba4b3435881cd0305031e02a803d1056206417285d500ee2b8c185875f05561f9c1a8834f04ba1d24392878b14ba1db44b988c9016b0cd416d818f138a53444d440b180ee00f402a881910561f9c05880c7016a03440978187149627b418581a31482522c6b38967031a06148db89b713a2110c0d687831469068e4f6860700a628e20c3c12f00ee1f9c99a897311921cbc155803d00aa20641a8834d0306438c966868302762da40438334830700f402a882b00620942097c0d1007a015440c882b078a0ef40e686150c121a0c358807705561f9c02a92cd0222290451c872b05a50446155872f05ae2da42058a4e81a300f402a881900ee1d7c3a48351069e0974392878b02760aac3f380c512ce25cc8db88c9066a1d7c3a48351069e0974392878b02761df41a6818d031e061406894d1135e2fec3e49651132903463be89cb131a26c45fd82b501a21e244da40df822212444c640d38062015423c94d10811031603b80bb855602ea05ac0b100ee0aac01e805510321f9c56d830b016a290c0628c3d0669031e0588077055600f402a881910561f9c1728adb061602d452180bb12e6232419a80c5831a063c4e194d1134d02ee3f3876c816b0aac99a897305da0b5c46489c314b60cd40d6818513bd02c601e8055103220ac2ea85f705ca060a03bc03d00aa209c415803114ea29dc03b85d50bbe17e48c8407780621f9c02a803d105629d440c8a7b00ee209c53b80b506a20d3c05d87250f162934058897f12d6005499a8a370eca29a40888060817700c401e8055103229ec4138a77105629d43f387450e9229c451b8beb12ce24c48db80b1149a02ec539948d259a288205dc7e7006200f402a882714ee20ac53a8749146e1d145388beb12d2227c3a38a6900ee206453d80b50f520d2c17280bb0a3256c4334849b133502ee02a803d1056206401887e714ea29ec4138a770e9228dc3a28a7117d6259c8db80b1149a0f141de81cd259a1ac205ac25d04be28dc52682a50e5e02c44bf896b0bda1d9c2ea85df232102c63c1831106a20d345fd87c903ce288203bc031007a015440c8a7b105629d41e283bd0ebe30e453986890ae615bc6a680871b4500f6018805500ee02d4000803d104a02c453b403d80aa00f405a80010f561ec4018807714de0d441a5834f2b4a29d4ade840d0e4a07946be40b1806201dc05a8001016228dc39782a500aa00f43d587b114de134c1e18351069e0ef41a684c3102e1c9453d87610ebe477c53580d314e6363c05d876906d2259c4b88a67236e248c24a81d90a9613fc5268187035a275205ac03100ee01543f380c70986031421d8a770f0a45349d6917d0e8e28845388a69016a27c42f98ba8816b01dc01887e7026e015406384c3018a10ec8a6874714d20d4401e878522fa29c41aa8a670e9228dc53b93ad144202d453784d3069a467c3138a73228e077c9da896712e224c449193c10d0645548ca86f913aa141c20081870a91031606387e70189031e3f3813703ca031a062c03100ee01544a782a0816b00f40188055078a0d441de87b3000204dc0d181e50f5901de00a806106a20f1401e803100ee068c1de8055066201243d680c70fce04dc00a806323c6449c11d8c8f1dda02d404780c50dc210ec8aa831b101a0712062c351078a00f4018807703460ef402a833100921eb4063834f0e7a31443928f8f0f160b5c47d81a8816b4f3c8614077807a01541a88015069e00043d887ab00921c9405a803d09fe000405880550ec21d6c3ae8077147e2a5c5628aa515720a7c47e89db035a479a03bc0010eba1d8403b80b1007a134c02a8195018a)) (q (ReplayFast.packedGroup 6 0x4dc01e808b082602c400080550fea007424e80b4803710bc0588077026e000401e809b013a1274063801b1c6e1fd400eca8d06aa2b2a00dc09b00aa00f404e80b10116130c00f80150036007487a93ad229a1d24068915b147206941768bfc81a300f4045882100aa4eb487a842f00ee04dc04d809d093a031c058801506aa458c51580cfa87a1812063c08b098601543a2914d018e02ee05d8a92818f022c02a8745061a186c0588077000202de3fa8a8d00a6280204ec09b016201dc000803d016e120c065809d018e027e4d587f5135d027621780b100ee04dc000809d013e38dc1aa87f51519032e03b803d00aa0d3c1a687852351031e058808b098601dc00080550e8a453402880c5951a1fd454940bb811601543a2830d0c36130c8a680531409027e05882a9085e022c2618077026e000401e805506960d345658a85031e1fd448d8e370baa43d48a689dd2362027a05bc09b085e022c03b803d00aa129c05ac94f0626176a04ec99d06aa269204dc0b1007a1264240849b01360aa415589aa813702c40458077000200f402a809b013a1d1404f8acb134a2a9c12a818f0fea032405b8ad3131221ac87a93ad0baa2774515916518562b1a04ec0b1011601dc000805506a20d2c04e87f5159619c430c85a6813b022c2618055229a027430c8ad2813f1d143a48a40813b022c2618055229a0c34569409b86960d3404d85d50745026e058808b007a015405a809b013e02744c680b305d6264a04dc0b501321614045803d00aa007c00a80bb148e26ac3a4809b138e02cc68582790566074205dc0b100ee00043fa80c500ee000405887f50175031604584c300aa265c21e89ae8177022c1a5834d0746189c027808b098601544f6843d140902d639b80b10116130c02a80b501761dac4b8884b018e45343a48a3d018a265a063c077000202c43fa8ab1135e03160c780d8817702c404584c300ee00f402a8a47155a26ac3a4818f019245340758ae710d621b48ab88f712922e9c21f850713c6134c2bb819d138e463c1788a16816b02c405a8aad1356063c6bc40b58e6e02c40458077000200f402a876b12d225c447b884b05d60cc417680b5137e02cc50640b5811601dc02a895f016e134c8c789928163022c03b8137007a00c402a81c314ee02c405a87270e8e1d143a48a6914e228dc1aa82a514ce104c240849b0ed629ac4cd89690192027447b91051312257c283817709a615da05ac031011601dc01e81c314ee02ec05a861914e21cac31389f1055a183453984c300aa453453d80b100021234240849b0ed629a4535899b12ce032449891050f8a251205ac0bb0062022c03b803d026e299c06289f10c3602d453840c58062147205dc0bb0062022c01e841309b502ee018830d14e201dc09b803d14ce02d61aa8a69092209d2058c08b006201dc01e81c300aa0d441a585d501621d145c840b18baa29dc8a38a710be64642045c031016a29d402a808b016202d456e80bb00ee04dc00087f515c607948a640bb8baa0d441a6870f0e8a09fc12b40b58162022c2ea8077026e0004018805506a20d3477e81e5229a095c3a291a704e502c604585d500ee04dc01e8055077a1cf424c8281236a10648a681fd0b220b9454585e3150d022e03b8137007a00c405d80c514e2022c2478a6906aa346a045c0310116031451b8255017629c40588077026e000401e8055078a0ef477e8a770f0a43d43a982a5016a2754534835514ce120453580cb220a141c9da91950fc2259c181832b22de46648b48a210c2a076c4f840c5817602c40458077026e000401e805510160794062878521ea453405a873d153e291c56589e306aa095414f8309151a120455687590196031c0688ad701a628bc96680ce81a7077c345918881a30d441a681ca818f02c403b80550176031409b81e5229a1cf40188351069a146403792d70c59031603b80010ff204dc01e80311dfa123c17440bb816201dc09b8001007a00c402a874503ca453477e849d22e209f43fc865c816301dc000803100aa29d40588add0fea2b8c05d87450bdd02ee0188a7500aa00f403b800101622b743fa8ae321ea27843c2808b148a0a7c09b80b5153a30cc54584811556032c882850722d62c7a05ac077007a01543a384f50f7502c603b8137007a123c4d9803d093a26a403b91711e39022e03b8001007a00c402a825d0e9245340458a7515c61fd456e848f093a256c24c89a91516333478e408b80aa1d2412e914d00ee000401e80311dfa127424c808b0ff24162045c03d093a00c4351899a80ef015401e882b104e02c406887490222097403b80c705560ef41e288190b661aac3f38351068a00541a780c5061602ec19a818d031e037c069872d0ece259c4b791b712ae02d434487c90f9a2da4367877d0f061e0420284070e4a022c32687bf267634ba05ac335016a060a088c5b306a20d2c2ea8ed904e6071c2d640bb918a25ac03b80bb018d03160688077018e0aac01e805510321f9c08880c512e6232419a818d031e272ca6889ae818b031c058803d00aa20644158ae30bbe0312088c05500ee00f440c8015061204ec4f481ad00c1034606380b100ee00f402a881910561f9c0688ae31496177c16b8a6502220c244f481ad05da272a088d33512e6232416b8a6505560cd417681851396) (ReplayFast.packedGroup 6 0x4b40338fcf1eae3a341c5933885cb44a417241838306102420fd37d063d102e23d8376881319346ab8183035b494c1fb81ad0c821b6c10d8d27187210ac3d685c72865101e09283348307034c0c181dd0106380a202c79505a1060e0c1864d1aae0c820c1d25307ee19346ab864103061b542e084051872351c10d92ad1a4e25f440d94d683074b14037838d24a612b40ee821b25ca4ab469381150b0a0ba43cc8067025a060c0418e0683070f340438f53030639ca202c3f70c821b542e09432864319041fd818d04ea1b6c10d8c3906410f2697c946905a10f16021837309020dda1e1c15f0fb614a2190c32107850db61b68ba0878719ec8c5951680cf00ac0988066877b04a411443afa0da04a475840eb879a03aa1b6cbc10fde2f0a1abc13f08a90d5622e8514869b4cb4022834c86a304a4b10434f896a0484169434da5e243843bc8b4e8697321c03c433587a20cd21a2d63f06ed0cf66929458866b488c486817c862b10d46c240d383ba44bc0698335062a381219ac367063d034e89780d2864f08b419b824e858314d42578229886a00a438240d3a26e034c1b392c50746012436d821b26fa4ab469394db061a1d143dd85ad06824dbc38f824f0caa08a41038fe1050e0b041908477094d0c8632083fb0dae0632186c7072c810a46a6d82910fc2361a169c3cd0f46511429f86cb081d034e89780d306ce0c7c0ee82d31c09034e02482d30daa190418680d325ca44dc9be812d06420e0c6ea8dbd1c0236bc70343219c4a37146ed831b86fe0c6a18fc08700e50c6e6d78fe8862f10bc38242d3a25e020c169831581023d5a189c0811ecd0b4e89b80d325ca4df40968fcf1d1a0b4c7f4430d87fe30e4967430b84f21d3c3da8502832705240c9430982be2582169c2d31ded0c160408e7a860740547848daf1d390bc638d870908b50ba6a6d82e590de134438685ac85ab024401042d386fe36ba0c1c43503050a46148913923310abe32291a4855b4be441e42ab8fae1ad2154cfff11b10a06322828082b315cc9b840f181e2056423742a786721f52152c3410ae656d2151c6e1045e037c96742a1869221a446b8b64853f04b4941429b823a1dfa14acde702ba3d1a145d2c71cc509d61fd8274850313240c641118242044213fc58504ca004a13ec6e521e509ee26595fa84eb1324324818c84e72ecc27b425f8ab24c9a12ec29b052a05b48f04257aa52476212ac4bf07fa0632112c29b052a05b4ac741ff8f6a56da0fec2b104e107de31c82150f4e00bc94a8363085e161492784f683cf1ef43648bf083c308bc06f41df87f631748ef41dd84360eda0ecd63f0041073602d9362830f00ec0c341cb823a31a20e4c1a909a1000600086a0838f000467d41c580024a4a06ec00101b9070e00081e08383000497541ad80022c8a0d5c00103fd06a60008786834b00049d041a380021d020c7c0012219063600083c88043000401041898a823e9a0c3c2230c7e31da0c1d3db06ad06062578c8482fb10d4271417b8f4e32f20bac2cb011a4f8a09dc79505a903ae257853309cd0026004953880e701cc075412fa63a37a2075c083016f449c6f44073800202cc07580b7026e439409f91d9001e005c1ff83cf00720f641c18349161a04bc895933b224e018c0308e7318d234dc6988d351ea2084c08a8025011a016c1658885097a12ec0398639108a03f425688d9037206ec43e8879079252d49d4852d11a2192422e813b1ea613c49f9842d0b0a167c33186c700dd04ee1e7838724e20d6a097c0eb079e02cc1ec834902764c7489e8f511eb2045402e86390f4e54e46349309025e3d6a09dc0b301d602dc09b91d9007e43941178231079e0f641c18349161a04ec02e863902ea084c10b8d371eb23d4c01387a7070e01bc370953918d205940b188ff1eb64384257853316ea09449bd8e730562489a0bac0b7076e04da09dc3cf161a3d4469c8f651ed2085c0678c750dca3db47b9853f18ad04de8938f60825f12bc2998d62822318fc25a82cb0206098a075c08301d637a48978df881d702dc07583b7042e086c7af40eb9ec244bc7da40df8ebe572a06cc50d2751034e10d92a481a34c3c6a740cf842e08bc1ff8c54819712fc9c040c788964fca062d50d18d102ee3d383cf0cca47acac840a9895602a425440b7880202d600680b3a24e3d52058c17d031206040bd8af081531d2c91540a587aa216a04fc11f19fd000e05480030149027669292df02e9026e30991b48117000491f95190fc101de655957518d9015602192cb07f2087c6178376807b0e549f24031845e259200fce6d02423b2a00ec38906fe421200dc3d12c9d00561bf838921110006058808b098601dc000803d0062015400d80150932123424d8a9f0fea2a8c87a93ad104245344ec8a250e9218142ad81ab22d602cc5038a50802b006c01e8531002a123c24e867300a2267a00ac01b0162022c03b8001007a015400a801d153e1fd455190f5275a208406589d9144a033c253401d8116130c01e80550e8e12448a6801d00a202c403b80c5000100760588077013e000200dc0b1011601dc000803d00aa0d2c00d84130ae2158c00e861722f202dc04584c300aa1d148a680ba803b00f40458413085e02c403b813700aa007471b90f5275a20848ad835522c61814515401d80ee))) (q (q (ReplayFast.packedGroup 6 0x7bc3e283e7034e0034893932500ca003c09981471d663f5479041a781a6086c5e6937f034e13140999283239a0c2c3e08d2528b22d445f482f71849069e069921f087e05bc0d38bcd16c22ce427c867d173655bc1738b7a834f10fc0b781a72aea2df20d3c43f02de2e4a03bc1a7030a021406487e70aee01dc8938fe880ef086c3f380d3179a0d1c198853d07a212bc0939621120e0bd43e283e705ca2b0443486350d0a1a1c33d8cdf181a07aca5c95951786014c03b42f581a607be8938ff0834f02148938fce830b0324042912f1ead05e6006912708aa01940218133028d039643b87dd0f1e0632042c08501921f9c072821b224e4c94032800f02660c7c0a3c3f9259625e41a5822727d60a1c06d90df04a64f9430a820681cb061417a808501921f9c069821b26fe2f340f787c501ca0cc41818c97028e05247058b3702f22d7c09980e71b71039629c87c519ca2b8410d937f07960d1c03983670106343c6888dbb00520e246c88cc311de23b424c83990936123424088cf096e34146fb8b37199e33541ad872b0b0e0394218910908c9061606980c9010a069c3e282f50fce061410d8bcd17e6019409984f90cfa341cab782e718cd0c6e0418dec86072e6419e8c9685eb032406986c3010e04da042c0c90fce034c2bb82f5010a061404383db0a721f9c03983030f8a148467241858a72021c3f3831b1f01021629c87e7010a07bc3e28ce505ca1f8caba9195065a10f45c684dd030a01cc1cc8389194d021629c87e7010a0c6e3e2841119c90bd606480d305ea1b0c1ed8539010e0c0e7d2821b264a01947b8802b022a01742228e8285eb1b0c0d3c0871f01021671780851f010686448804b2a8503269be81a7295a03240d082f3a25e3faa0d0c0d3019206843f380d3226e44bc17941a1a84a41dc27a906b1e320f343d184b50242406427388b7120d03269be81a105ea032428c87c5034e1f9c069835509ee0c6c8189023295a44dc181431b8b3a52b41a385230a7614a41e8913721063cac18d8eba8a7753dc25c8f2a8a5318fc02e83e70776446cb108fe88a47045497244f78746246c66192bd2aea46546264355a0aa0d5480a8b4b20c9068617a80490a32069c02187c50fce034c06b940b2a1e0cec3f18c972296068463380d505ae0adc62042f5a6fa13dc0648519034e0bd41f386bf0a4616747f483d1295a44dc5e79621120e1b7c811830386fe0c0a17ac4f70a321afc02480c907ce069c17a8523a13e52b489b821b0a6a3cbc5e78ebf00b6111227bc0c9034e034c27b83558b3a3f3a17ac0d70436542216dc3f900861b0c29c83e70f8a23d4476942912a6238c2d9869706ee0ee41aa41a1a84e4b2c4bc8b5f0342325c17a82db1a0e4b346334521a8da4b2a208d57528da086c12740c9a25e4df40d385190d8614e43e281770fce034c20883cb004e0e246c888ef119e4f441ad858501921f8c8ca946d02b6506403e40c999ca330c24d849909022cdc66a804f01922f544c18c4128e61a0412181ac88231f9c7e894ad04361e8c2088bcd1a0e4544633451981a614648978ff08a334df40698521224e44dc97281150a3114868978fd885cb3394aba8c7a834f44bc9be92e5226e04b40d382e48a3b02343bf42e59fd63f3c7f4853505c9069e3f380d304362f34972913726fa44bc0d344d5879642fc7698f450712027a222c4af09a9069e3f3850f034e0bce1c48c00834f045429c85190d861f146728bf3034e325c22282f31a0d14667fd8e9707120b02287c0831c0111165f98253192e0baca398c4085cb3fac7028fe91dee300c74640d581aa0b94222880d0ff63412222c2e501aa325c3f98c9288570e64215844486df11ac1b74503994e31b43fc8caa89ff31c465f87f5198513de83286bf20d113d629f853920d513c621594e506ed1016202818c89bb1f8c3ee82830e121dea26dc5592ac5136695990dc82fb0f440be42ab87f60aaa004c3d500110f8e1ea953884430f8c11044d18e46134204fc029013d12ee1e584ba82e70e640b9449d87c61272244c05b09110a661fa891e851b0a3414c428f87ea0a3a263c4c726090f161fc83c489ab0f4465c44d18e2a35ba1bac39906e912f61ea8d1489770e2c62b4173a00e05ca253c6bd16f112761a487ea89130d1c3cb4483879a36921d6c059075911f62988b8285330a5c14c44798bae19da135c08f04d511be2ad941488c71c2c38c87ba88c345ac19186ac88ab01cc7c2444f97de2f943f78bec81bb037423b41838306113c22a96331f2910fe0c9961f1be10ec6401843e8307060c1d88f9c88ab14f429a8f92889f15142a085391f3d111697893470539034e89780d288873c3481e8ea11b5e406221fc809101e326221ecce3087a339c4058c7e887b201440187fd18f910ee91c8b87177d10b664092e119ce1fbc63e442b8ec25402214c42913ca316a214c42905de0b8c6224429982a0b7460f440b8086102c1b94329865a0ca435844098336094a190c7d10ac220f2172c0d5228a33843fa8c7a8313062433085bb18460b7c62441ada6162d348a085810ffa326a0c4c32f25ee19820c1c53b0311034e0c180d31fba0b9402481ac85cb0fdc17285c10daa19048cc8c3900920d32172c049030601bc7f483f70436349c0d486410db630e4956925306424b947f582e50b2e) (ReplayFast.packedGroup 6 0xe44055414f8f261512097c4390cf5044616887930809032604b80830192021c09740c9805e514c89492c50426085c03081151c1a1af46ea84b5072205ea023c39128024a1402392ba8177450c8d04097863e03240178061022a44a4109931d0092025c088814f02ba3f0c1c186bd0c6e14cc05d414f82220e0c1a4945301920a8402480970d7a18dc1ee805d04ce057449b852f127a053c7a0411181924c74024809707ba0442150c4010092032404b82a1069200341c191290426514c98e86bd0c6e0e7c0ae88ad05a616141338b771df50b4e32684d315121bcc3de87a7151d0a8618f80c90092025c35e9453005e018408a912904260e7c0ae8181886205ea04bc4010302025c006931d258a05741c183cd00de152429990008303025c200800d073e0574017931d258a018494a8115085e40041c183dd079a14cc257818109c61b0c483900f054215cc54040c981920c7c1ee80832252514c98e8213037f0ecc6ea4111a252514c10984111de9032618f83cd012e020c962912928a6084c6f181111c39025e962931d1fc5008616c82f70042025c043931d1ec102ae1b98043005e4c7494a80612c7e15044bc409785b20bdc11780c90043134c02482d30772145c9658227281625e4a0183f9008600bc98e9137227a06fc010809701564f941bb959527e5145e28b94530a960f642bc852f02ba412a2bcc15d1e89152e0ae90968a2f0f6c894931d28a644f410981150a2e0d2423084af07b60f34789934b0f4e152a28bc5791e510ee698e92c520190e361ed85330a2d0b4e98e840100920b4c15190e526c20ffc06984d30b0244a489e8213022a06740cd83a5071a160c3d383b90a7e40122c1c5330f4e0ee22c0c0490af70a8c037438d84621b949128fc5107d0b4e98e82a300de43949b083ff0802034c2699129226e44f442683a5200243940cd819d022a0e3420080d307b614cc25782d30852403caa29224874b06a46c0914f27e50bde17b82d884bf0fd412f42f780920bdc9629129042e0e940418e0c874b44a410b821328a64b1404183a48af3002481644618a5e3f22208c0091f790e966ea8e0f09a60e9470183d9076700246ff43a5874a0fdc1c888ad252a33a4179874b250e10441c89295115a4a1413a9212874b0fdc01783930dc21704674834d29da46621a7cde501a6378a187cdf901a637ea17bd31d05ed08b6945822c85ef021c0418de885b30c3c341804905ee0e94a5684611e0a04841d9901d226e086c97293251d36003ca8793772296406429982d9069e1adc36186c120420a9480d434f8a6612d402d83dd079a0d3c80983830a924e7c80d88ef0dd632da1a7c53312f204fc91495dd10f61174479834f27c90b661a4901312f2509c0cd8a0f14da0b6452a43b38766057480c43b38f4e18dc090805b07ba0f341d980eb0692241c8099597240911861d294ad07ba0f3423091270af212d41658fd7226e4b949928e89001e0574046950f1fa6452c299951f06922954a138fcc8af352b47794461874a52b41ee91270a5e3bca1d2c3a5010638b48978e00874b15e41ee808307490bde18783dd09a60bdc0438c691eca0c6c2978f7e88070fe4021847108da0d2a18dc21b264a0194015813c85ef0bdc0438f7f225e3d4a17bc31b0d7a021c7a980731eca4a0c02187a7126e0454a75894305ee3dea116c3f7045a0e6467443c7825a0fec087c1550996043c97c929a874b15ec6ec422d8dc217041fb932d069a52bc00b822d08c2466435683c727f50c3e024830f06360c3c2008581061e15e404184d31c02376470994b7096a18e42bd924505960854201960f074916062c080d3287516067ec912f20fd15ee2978e128637021c18d4579853e143a2a5c90701d514be10a8008861f0c3c043852e83f3510496581f92aba16c489181d08a5f3e04a208072861f0f3420094ad061e0d241ec8383224e354c7ec8fbb1de6034c967936100ba12d47eb806f1fa618e43638c3a861f0c3c7ec94411f990c3e18794ad225e085ca21936520ba407c78f9403042a5094004425fa65211b426595e5002e14bc12f81128a933fdc9b394fe835f15cc3b980f5035d0ee61c686c70771151e236827a8a8b1e540c641818a6606022a0c0ab004114ee963912d126d14a66e68db907c636fa290c82b28951466383871508b64f7a1dcc3cf017647ac1dc9445081d13de1e99413244513d6ae485ab19e9136e2c58314896f18dc244448f9bca027c6e744659bc2027c6e54445921e49d45ef443f89b64832218c4b5095e3c8a1bdc533095e0dec11444258a6612bc1de441190de483a19fc979067e472a1aad34b11990c3e9598d7a855b0c3c156434f86f24e7a19ec91b074632ba06ec4ab01ba12a2185c703121a4b1a181c1290629037621280dc835f20f4960832d035d0bde88d80ea85eb4e7c90c80ea85e71c34a2842e5886a12f496341ef8af64a1a0f5c0a7262613a20d3c94111a243aa0c2c75f0eb618aa0bec21b0d0105e6247849925290326965831e810b4b1403bc07705e6021c042821b00ee03243f380d31f5a05e40418df4810b01dc10d8085010e0bca0a3c11b02fa4c4c964408581921f9c2bb818300ee034c7d68f951f3e3dec1ee86c300e60e24a118ca71cfa0e640338fa9069e31a203bc077030a14f404280c90fce034c198821b26fe)) (q (ReplayFast.packedGroup 6 0x10ca0192cb12f253ac10f813f019207e414a8fb526aa06fa14ac38918d254341e5834707ba022418d8e80811331a4015932517ee02247b7892d06e907e6064804329d6500c18d8fa28193500c02194eb18d225e409f92cb043e07e414a8f71019255c42974295a806010ca758c69096a016c965821f07fa0f2c1a383dd0c6e1af4aaf920a83f3500c1fe8f59005a085ca5281f881fb0fe402192b30056033407e94f283d30e64a7a41e7850a0e643bc8ee10c661d34ad541c5a95a4a0c89794b7022a42f486390411e76147476541bf98d2543474141a18dd652a2087c04312f2100c1a5837106ee07a40e240fd87f2010c01581310122030416a963f0815033602183f912f20d2c06d83450389027e01083890802012407e868301a6021c04180cd1c960c3c14a8dcd013e1094729409fa58e234c88d84350802034c34183cb0252027c241834f12c6397a066c083010e02dc06681e701061004069838907960d1c087829903420f2c1c4802706a610040698b3f06b623341a38e0907b614cc25781be8533009c1c483cb06a60d1ca5b8b3f1c120d6c1ed8533095e23340dfc4bb2696386a087c0cd03ce020c20080d30532449c1fd81bf025a043a0dfc3cb0712009c1a9840101a62cfc1ad88d50a5a16ac283855b037e20e423282e70f321b1c5b141bf8f4e1ef40df853f19b50b9e37283410642137c9b78327049e1ddc0f1846f2c150a660418353251e52dc09a8b3f0b56156c07a8159036a1e9c3de824709ea103466d40cd83ce020c0438389068e033414c8df51a2601cc6f5805d0c72099c36494af1bf90a6606681e701060e2489b82e7053e0a62173c083004e0e247048533095e1e9c6c484351b790a6620080d307960d1c17c83db061614a2066c1e7010e0a641e3808705ce141c37080830802034c1c4855b019a06fc3d3959a85cf44dc14cd28b00e5079e04180870802034c0138df31c0e085c70c8639042a0e1c72486e104024dbc9d7922f03cd0a56a5b8e0c837f0a546d78dd083430a7c94182f9022a0f6c29984af045214a2095c4b5269503f6010838901fa021c041812b1bf60f2c0d0848f053e383a095c083010e0e240958299037e36ec6fa92c7119a1b7c6f541bf810e020c095829907120f2c0df82e7053e4a0c17c81150a6612bc1148dcd06e636e2173c38905ce394c6e692c7119a1b7c70e42e78d7a0e246de92c711a223c49cf8e0885330e240159325226e37e46fa86bd0f4e0bd49ae8de88257020c043812b053244bc6f481bf843601948978083071204b46ea83dd037e18fc6d78dbe8533021c041812b07ba0e241738df91b7601cc31b86bd28464b1c2448dfd11aa31a44a984cb05321f0c34985b3250a0e646fb83578b160b92173c38905ce1af41ab829f06e636e4a118435258e12f46f3858b068249ec6f043738c6e0f741c48347091214a2173cdcd2846397c6d783410ac20b9c6f1435786ae0436096815509964f24086435787120f7431b8dd5037f12246de412b87ba0f2c1a3802b264a04ac6fc8de9250604540988c69096a22146f5412b87ba4a3ca5b812b042606fc70642f99b92027c6ef42e7825a4dca0d0d4b71c1d03f601083730766020c72681a11c920f340138389079643ac2c595ef0976381c46a88cd11a614c4a5b829f250614b487f88651b8e377408a95cd011a0be4173922f014203f41a083568343020c0d083cd9c9644bc70341a18106009c1c483471c0e00b410b94b704020a7c9418dc71bba045402d808d1c320854165953b0b0a004c0e88265036e4f340d0884487670f7c1ee8e4c86eb18fc25a8121059616dc9ac42d3850a0a1c2b9877705a50bee4a088d1258d05ce1ba817284bb0bec12e438396022c5416b8b08853702340a680ff123a4f4a010c02108020a6c069840507660e0c8378087010601cc7168d5b23c50e0e1e68383010e449c03991e3001e476428744c5a24e3f321e7c1a504ea153c32391a527090e0e1e7905707063abc1a483d9010e405c7bc94ad26c23c5c8358411823a55521e6d12b010e3de4a5b8fd08767100406983b30822138a1d9c3cd010610441d9931d1fbe0d241ec84c5010e514c03944c5a63a44f408a8c6b26c23be41e78fc12aaa3fd2239c74515f61ee21e6d137063d0ee60408f5e8537008402483b9080a131414d9127079a11cc18f429b8a2e0c7c893912b079e4944a568fd91f9a3bcc7dd8e891fa60d24046829a8a2f0f3c200907120ae424c80b8349001a52b478b8fd12506045444284b902ba41aa262c4c508224b14271d31d1ff11316208831f079e44f408a931d0092514c89b815d1ff63f7c77c8fc11d1e3fd41a4851c88e74df47eb440587720124010817b079a449c0438f532596089c02183f921824acc06b8139067603e45f043cda24e3f421dcc021079a10141dc8411a27e0c7a1e6c021079a101604191271c010bee09984c505f60fd4236854f23e235948ef9333265d09761fa846d097e097448182f702e606348dd832d1aaa05b414b8438879b00bc99083b981060ece89482171c0d0e460128e888707020c7134373810e020c6f941ab87f2010c0d584732afa4f92180c56d06821bcc021940301ae543c3ba92c085ef153ca2342d98de6559a169c6ed06010a863a292688193049c0908c68812f4c5c483402185b2008404b80c902f7) (q (ReplayFast.packedGroup 6 0x3b429984af01d6034c87282a307460b3c1de8e6d003e0b2c5a4819d189503ae29980f31e9a3ca40758e6e81e70e24a8182f51db503b6a56840109aa034c8728ed1027e0be2060d4ad004e0e24200812f01a643948ec82311aee3c44824813f002e003c8e584b50a664f6475281350182048418b40d9810e01cca56802707120f2c1a383dd01b2017431f913701da1b7c13393bb1d26233436186c1112a23641ac835b258e10cc0798217225e3b744ba8ed481e739841ee83751d1611e4a5a40ed8c7e03b48978f4309123b4206cd4ad0712079c299913701e6540c16d80d881e73c447838e6301d74b9408a837a81b30e240f391370a66540c7434009810e01cca56802707120f2c1a3800901b2017431c80f301fa0f6c29984af04ce12ec9a588cd120e0d6c963865701d60454941806f05463a5a07ec0f30c7252b40048027071210040ab8231054608541c3806f1b5603f20abc8cb1e8a122476940f38c7252b4004802707120f2c1a3928f296e084c1c380f307b612bc9a588cd06b6572415183e31e0103ce2bd900281b3021c03994ad00120e2406c83db0a6612ec079829921ca0a8c09f8ea32a1a3c3a079d4b70af63f2206cd4ad00120e24786904b204e35d48728231054608cc1ec92d3027e411c19d950d09763a84298813501e500261c4834707ba18dc35e80d900ba099c004852f126e0bec73440ed9d22122477d4009a96e085400440d9804e1af431b868307120a2c94794b7026a084c49f8e211f960d0437981ae81af021c044807301920f2c1a3840101ae036407680d30462369c7fc80fd842e4d7a076c1c51ff5036604380c9011201cc06b94ad07960d1c34181c501b244dc77c863f00ba3fd41ee84b9077621ec7fa84b91ff24b9408a82cb23f23a3a06cc3470d0606fa06bc0d701b203b48938639295a009c1c483cb1ff60a8c7ef95c906b60854466838726d23ce2076c0d701b20f6c1a98401208635cc8ec8231054608cc969800f00320e8c81f84bb0a6214e482280f90eee037206cd0bf207a0a8c31c95732175035ea5680d701da0364893805d0d7a18dc1ee868307120f2c1a38e8f1fbe3be49b488b909720234476806f094e4b641318d910a62236443f8ffd27520d0437982a50a1a056cad392fc81b318dc1ee838907960d1c8128f0b1f82016c25c9283094e074c08a88d901b207e2076c0d7004e0e241a3903d1e6e3b1c847805d011a00e445c90bb1fea00b410b8201042a0b2ca9d92651089035e31b83cb251e52dc09a82131fea3f7c77c9369127a03d49c481591ff9022604380c90712510406b80ed02ae02247da8fad04364c9429984af00ca00ac08a82291d0502261c480c901da055c0e8805d07960d1c1ee863f011203f429984af0dbe099c74988cd0d82245496395771cfd03f67d5912f1eb502264bc813f2596087c07e8269011107467b78f6b04364c9429984af00ca00ac08a82291ce9055e7d1912f1eb103b6a2080c9004e0e241e5834701da055c7b88fad00ba18e41ed84af04ce3d849a59283119a241c08a835b0cae03aa0abc3f928820e241a386370d7a055c02e82671eb600b4941810f026214ec73e415787ba1af41c48f6b0a6612bc9cf84bb11da07a47b640eda596087c1fc8043218225e495994410192542c7d28f691eb200b410b810f02c258ac0e840d792f204fca20808701920e24a5680ed052a035c89b81570a6612bc16992e5022a08a417ad12f1d2d0b4e6998f4c82af3d14a868ed2825f44dc14c40d7852a035c19d897902ae04fc965822707f2010c86092b32882009c1c483cb068e0f74169805d0c7e0bd429984af0dbe099c74988cd0d6e1b0448a835b258e0e34a27858508ba0ddc89b830f04360684097430f87323b5217ac979295a04fc89b82f5225e3b4417cd50d1e850bd677d950d1d210b4ea568979027e0e240f38533095e0b4c89b8e8705b744bc75242d3aa1a08a42918f1083cf52b489b81e6852b51041e58347038a3fec14a8347079651040e283891fea18fca20950b2596087c0e280d7067625e40ab94ad027e0fe402190c125663fe410d92e50342045416982f51e7e3ce416d8d8c85eb017425c83bb10f6559214ac347079651040dfc1c51f8103b64bc8157295a0fe402190c12566510404380c907120d1c07681bf052a0a6402e863905ea4a0c10b962b08121adc13384d485eb3a5c16acdaf1e010a667538daf1e250a56a5b8f0120060f6c230428b868e079c9cf826711de016c467828a83cf3a846d78f0c837f4acc96583f900864304a5680d701da06fc89386bd0c6e0f741c4834703ce017410a82670013002477d41e787120d4c221830b1d0d06fe01386bd0c9a0cec1c48353251e52dc109823b046e079c71040eda95a25e409f944107960d1ca8580ed217e410c79e805d0c7212e47fd83bb11d64a0c43d8897022a5912076d2b307f2010c86092cb044e52b406b833b01da18dca20950b12f2055c09f821f07960d1c0df802d2506085cb15811503f2074610a86bd0c6e009c1c483cb068e57bca9d858503a206dc105927d112a223c47a894b081e1b7492d85b30a1249dc85d41f9a07a3c2c2288e9e837f0f2c1a38fc11fea3be42088e8e81db0e241a380ed296e04d47e081b500ba14c47fa8ef90972129a064c0c928824d8403940c98192057403940c98712) (ReplayFast.packedGroup 6 0x7060e4818c813b034c1f885b10c82086414886788123190406983f1031a133c0e085b1012204c41e4810b06520272139d5c91fa5029648487a704e602922c3c2150f42560a22bc3fb08ad050e0a185868b973d247fb8f268b8f02042634599a5ba09e43a793f280bf017c10644f5864214bc1f1410f87f2043a0e3c3ef038d13461a984f4879f16641e74147896a051a0abc37d02ad03ae2b280ea84bf4a2c12f40858a0e02121c8c71b09a10a360138390850b0a14146428f85260a3a266c4cd280d16e65a380d28b6f440c06945b18db2034a054cd29015116be02e88448b5b0d1c37e434d8dc20d32068c3fd01a1169e1ea95308b3f0f541d6438f907a4afc41f41ef87da0e3ca04841706c607bc9e2459d9ff21aec7fe44eb9fbe3fd40378d011ff913961df9116874f13ac1d384e48b2f064c23745838d761f142c1459187e2034a2c3c149070d160e0728b368b0315446af41c78aa249040e38d5e82b7056c29341b18ad6573c8aa88410361002600494f686270024189430580120c122bdc009243d15e60048bce8ae700244c0456d8012492a2b0c0091b41155600490b48a9b0024858454b8012366a2a4c0091a5915160048d968a8300247cd453f8012367a29dc0091a7914e60048d408a67002475f45298012368a291c0091b3114760048d428a2f00242a6450f801242ba284c0091fdd1406004908889f7002481b44e3801242a226ac009216d131e0048f98897b002476044bb80124282253c0091b29123e004909e8913002485244838012427223cc009215911be0048f9488cb00246bf44618012419a229c00920a91116004906088870024831443f80123dda219c0091c4910960048eac883f002474e441180123af2207c0091d8510360048eba881700247624409801239ea203c00920d1101600490aa880700248514401801242e21f1c0091e5d0f7e0048f9c87bb00247c943db80123c521ecc0091ccd0f360048f08879700246ed43bd80123cc21d9c0091e650e360048ef687130024695438780123cb21c0c0091e550dee0048f3486ef002479043758012429a1b9c0091f2d0dc600490b2869f002481843458012408a19fc00920290c9e00490328643002481a431f801240ea18cc0091ecd0c5e0048e16861f002481c43018012422a17dc00921090be60048eb285eb00247ee42db8012421a169c00921050b3e0048d8a855f002484642a580123f3a151c0091fd50a660048ff2852b00247ab428b80123efa140c0091fd109a60048e8c84cf00247f842638012356212ac0091ab908e60048dc484670024722420f801237c20ffc0091c7d07e60048e4083d3002470241e7801238f20e9c0091c6507460048e42838b002472341bf8b160d1c31b83d321d62354466852d10d2573425695d2835f0fd425f818c8357094c05d824e83471bdc8fa417180120c620add1550a49055e2c583d3129904be376936e81fb12bc20340f38dca1112076c215223d03ae226956081b30a4ca3040d78c0649da064c6e121cd021e36f89072545020e466922280ab4fdc274402187fa0a040b28843262201f2004c021009200240418055083e021a05bc4bf04aa0ff405b409f8dda1ecc9b585650cfa545c5d184fd0afa0aba043c04900420024041805501920c7c043912723c604e400791d92a1e1f8c06b8567013e01ec931842f27a22344478900d07120f2c80786c31b22400204fc56723c6003ca879291044e08ec11c809f0eb603546db40d7810e478c00791d92522084c09c912707120f2c06b83bf0ace498c280842f0f324f4446a88d10a5a23c4a9b90110d92364480140d7a3c6003ca87808723b21f8c948912706a647bc03d8227047608dc11c8567013e1d7c14487070e261d6c2d780d50c5a2d9caf840c980920084004808300aa0c7c02480210012020c0438055224e478c09c92910ada0d04007963704264764a8780c9077e498c280842f0f324f4446a852d092e4b0435b86f301ae40349e888cd11ae3f8c03780390701035eae483a88193543c1a0807b047656f496082c32569021e02a9251063d0156a20804307f24b2c4bc90c10842089c02a821b26fa0194043817101b6437c9f2959526d64fac06486a70cfe0632064c6eb0c2a094a043d3250022086c03292cb07f2095406492b303561bac229868109f6131a02ac0872596089c1fc8421008643044bc92b32882449c01383890802015406b809f02e24fac1438f5f0856081cae486f904a63d84109953a813f04e494880f90ace08e40da4055a596089c1fc84212882449c013838907960d4c06c809f01d609ac2018f5f00aa0d6a075d2b302720cfa04fd2cb044e0fe402190c112f20c0404f817080ab23544a980551ec10366965822701af010c0d140c98d4e5572060c22b277902de2a781ff0e62477c971409f850e10aa044c2cb042a083a041c00901060224043912726fa37a2044c08301120024010808707960d1c04f82171bd244dc7f68dbd1c120f6c7068dd5082237fa04fd127252237a2044c083009200840048089010e02da044d37d02724a5c0329283238210bc109879927a22354296808300e6383ca9b8e0c80e704e48e092970e8e155425f83fb034a477c21f81c6803f017425c93d6801300841c483530802012404f80870192022403994ad01ae002406c80c1226e))))) (q (q (q (ReplayFast.packedGroup 6 0x34c03980690122030c38b81c0818744ac039408980e600cc04480c300e6118489593450bb21112044c27b07f6022406985b114c1022613d80730066171c07c8073006647cc173808118d20f741b990eb11aa233444a90ff0ada0c64044852e85cf00cc8f9928b010231a41ee845507ca0b96297831885a30e34297828a84f701cc034827b01220b4489581c1a25e190406983f1031a16c4174867903822db48cd42d18e2e034a13dc08100e603e46348347006611bc26383d3063212e41f48885225615b210ec34707a249ba048c02b00ce087404840f9a68a01ca04ecc530be901ce039827b01f201cc06985b10b6e2db4a7383a101390a4606983f10b621904880821b224e0e841ca8b6d05224ab207cc0f900e509ee0b680d284eb0de4298950282db155c2dc40f99686034a039c073286e01cc07c80c30ab60864039812a81870204061843e8257449c15240f981f201cc0959511088504ae07c951101f201cc079844500e60fa42f4833e81f301cc89380811ea503ce09c9283054901ce03980c301e501ce079807301f20204a888e8081f303e407980732a2204aa0aac38b06fe4262095c3f10dce440489383792c06106c5b685ab091a126409580811f5504ae01380811f46023c7db84351992332c3fe8d9c81f3442c079c0730107449c28440738106030c039860681970f4c231835880e7020c0618072818b1e7c36283c90ca60ea2061c557043101ce062808307f601cc061846d0b92032c2ad95e1078603cc07c84d304ea36bc2ad83fb06f61b943e883410a26480207cd2c711a6446c21a83d307c612d408f950d09d204fc3cf863d06e103ceaf0855b08da134c1bc838b19d224ec2a583e301f24bc425a811f094612a469195a90eee0adc1b891ad0f3e572418a40cb88da185c0408373019631a425a811f2a1a136c09f879f0c7a0f7a061c083018a01cc48d812b0ab6030c0798daf06ed03ce1fd84cb02aa04b4184852b1b521f5c16840c3a58e233446b83fb0a221174061816d258e233446b82751b5e03cc1bd42758b161b14172416d9b5e0f8a095d2c7119a235c04083d3068e11541b983e50a22117409580cb87a64b1c46a852d0b1609ec1ef83c90c720c62039c027019605b403984a7091e162c1c58281042e0b9c2c3416d864201a41fd854f097e477c23681a5079e05b2065c0cb01fe01ce0f28072819709d419080cb0c190c8604083dc8197235c288845d0746246c1fd84bf0a9e032c292808106e60f7c89381a50b161b142d5869b195d09d6466808121d60dca12dc58d0b120c820efc79f055d0316041825b018a020c0b883c72516449c17a837f1b5e0e320b8c08102e10316041825b018a03fe8938280818b0794041807301060694323827503ca1b842a781df271611a48d2931b0f721d243a28081004e0d1c01b831918d2085404682cb0b5e0a540db802d1105020e07f8083224e3a42041c0ff010617e4062834d2a2212bc1f483d3004e0d1c89391012b920de41ad88cd2696020473a434da24e3a3a190c3a709d2145c25984b111c103fe2fc808301fe031419095110dce10d489391010b5657240408fa907e2106c5b68faf091a1b146644321a24e3fd207fc3e9010617e40138059018a03fc21a84af07e20f4c37391272202106c2d595c906f214c42d68d890c9e123466440ff87e21b9c893841b010215c47ac40c5a216020e04184110bf21034040840907d203141ec852f083d031614f8268810717e40628083090603fc1ba838b064103fe24180ff003a0c861908daf070d0c8614f82a281ff1b842a28523069a497410082a2810703142fc808301fe0e2c185828f09dd03fe1f483d3068e123c257832107c6023408f814d08a2194407f432187a60d1c14f95c924460d541904083818a17e40f283e907a60d1c041836f09de12bc96388cd26960f340a6950c89df0e041e984ef069d0dbe185828f853e0a02041c6e107a60d1c1bc837f051e0fdc2e08ce9069a0dbc8cc8635241a1dbc31585850b420a046298082851f0fa41e9834705a60a3c2f68376851f0a7c17a40c58c3217e4147861703ca18440a180c506f20dfc30683f70b822ed41b78ce90dc20d34a578283233215dc07d86490c8e48343b780a90c55031604080c507b918460f2828f06fe1842147c3e907a60d1c04083dd095e4b1c14788cc8c3302042374617871602041b94611845a183604084548bf317bc2fc8607a24e09a22fcc5f90c0b449c15145f987a602042fc8fed224e072a301c8cd011a047444045f986320f4c2fb813309de31a22fbd283052917d649e83c88be7150c45e45ef8dce0fc4b0145ed823e05342288651245117a629782a5053e0f6a2f3c639269624f432f45978a6e22f2095c319025631a22c3c34f091218e42c344ff86ea123c99c837283970a8c14584ef0719050e0a185968247048c0e54463921a2dca057c0af09fe1fe43f88c72813b034c1f885b10c82027423196051ac24e8a09dd56f02760632036c06d0a5d17963d087a70911178e3cf8d9c8bb7572415245d988860cfc1ed83e90a5d174e37394f88b9b1c34aeb44ef859612e410a83e9011a04744ae888510fa002c42943c98f3e1b1432f4329a63a0a52147d34b063105b625f83fb23be4fd429387db0d4a0a3c0b642198dce52420e4c64101a60fc40c684ef0b71) (ReplayFast.packedGroup 6 0x1ac022c63706dd004e1a082d88007004c0019137008a011e023931d225e1182023c509258a0a92022c3d1068e000c0098047008a44bc14f84bd029615e41de84e3011a1dfc27d404587a20d1c0018013008e142413480f925ca04a4151812d071a02343bf828a8027000c00080a1008a011c1f5805900aa09a40228013008e18dc1ea800300b24a3c09a80f504260564151948f127a2bbc14c40a1808a000c05094530549028602283e3008d0116001931d053e011400085d8808b011c1f580030c6e52dc14f87a70af2004c1ea8059008a12d42978869083e241c88a404580060a7ca5b804707d601641ec800500020e1a009c003008e0fac1a380130002011414f85d8808b011c1f5800300260d1c1524013a8a64c74168400389a602840018081002631ac21f4013808e0114040814b0c6e0f54071800318d2023408f84b507d601641a38029086a0eb44348867119a0a540539223042e09942c2858b00260dca003c559000d011605083050102011c18982230006050c1f58c69245221ec42c804481c70284182405f82fe4e6c22940038102000a02ac0050545000e0018329087d000e05084090252011c1f5805907a200a421a800308de12bc00284c70436038c1a883df0dda017c02a40e3920e017e36f8318800b12bc1e883470c6e017a001c0a1081214ec29c831902961e9c28384350252011c10a8003000a0de496340a1a6aa011c1f58081098e02841728c68814304c42fb408382ae1a52039c58b2b99017e9918702808f011c036805f07660a7c041405f80da011c02f912f0aa9017e03680a1081e023408f805f080a257443f83e9008e01641b8821d263a01ca050c06d010652dc023405f80da0004041404780da099a003c7730de60a9a001c08107d6088c0018857008e00040038408808f46ac09f8045806e01c2003c0031296088c0a5800100da001c21f88ad008a168c14a4045808e0dcc34a8454800f000429c853b0296141c21a8295250604543d38215000e001631b83d511aa234c296911b15de096c33340038446052c31b8001237e223c46781b3000a000c14a8409087e001e96392230b0a162c1b9802d0a3a34fc1bf84551276097c00c804502ce073c2204005899600ac9868131058e017a001c14b042a052c0018269237e06cc2128aef2b46102c29987730c6e0f543d389370cce1adc2c282010c65000e0a591bf0446223c0d988610c6e0fac1ea87a7042a199c105820d299a16140028007001606dc0dc81bb059a0b244b684b1000600b40508265042e0752050c125014e028421a843701c603a423282028007049411182a5086a000a0d9c63707aa22b42c282150f4e199a001c02501ce000a0a5c0f90002171a07cd12f0102000414a40a381020a52001c88f10c2000c05180f9000e0b7c108408381021502000c00101060434070d1270719020e89b80830002181a041c4b503d60fac04181e50002016408f8daf06f2038419d83370682052c1fa8ce92b75052e21a83d1068e5484afa87a309d20c54483858510d218d431b80150dd63482070c0830002156c21a80291b5e047c0468099096a07ac1f583d1068e05dc283805904fe06cc07080a310be2194431886721fe21a4469890b0b3e47fc9148635244655b4274814b0b0a1e6416e82e30f46145c490890106ae0054a77952086af141c1b3846d08ce2eec60e427f810610d40148daf023e023425a81eb07d60f441a381770a0e016409f93d924524a3443c887b21fe21fc43183bb120e167c053863b09d21cd43d18517124223041c5858e83d7020c000806d03d60c0489b840f06fe04346d783b283d70004036808303d644dc20741ebabc20ecc0f5854d071636ba0f5d5e10766047c0468435096a009c1e89329001e4c942aa87a704ce0c540f5821704fd0006041855b00da1accae083a1021a1acc1bc800106ae449c16a4357a26e449c74b4001821a1acc1bc8001298644dc0af92c7119a235c6d785ca82bf449c74a400187d60f441a380590c6e000425a88b111a243ac62c4001821a44dc0008e65117239aa000c63707d60434359837929f21adc1f783d1068e016496388cd11ae21a4256835717be11740d185270a4a057c000435786ae3c92041c3dd2bb60f74041806d224e514c13383e387d60b42041d2c501050f76095855b00da1accae083a1021a530ca1b83cf096a0f748938fd887bb0f5402c84c515ea31621e7d1271de50f26a6c877917490f1e25794be878714f42d443a7886a488c48683a687533d547af8f631eb60d2431b809c872715f422343718c720c3a1b7c6bb0d2d01ce039840686c34a1449d929f035d0d761bf92c686ab3ff47ef8ff519d601ba184c6370d7233aa14dc53505350156466890700aa0d72154d4c906fa0aa2174c2cb02762baa173c555001a140205ac0b50a810506237840502820bea13dc4e3064e14bc1c340c3824a030a07cc861111e4cf405140ab872602aa036c07301f230d4069806d0105067e225929680db067c07c8073227e44a498e913d04260454140838d00da0a2a0e0d31d0501067e039945301f1046e31c934b271d03be8a480ee820f04a474040f982e201cc1cd910081ef04f403040ef805e0d841b2839f229d030e08d83d88123041c0cf8428811303bc07b92f32c16499a039c073226e0224069816d0112)) (q (ReplayFast.packedGroup 6 0x401b91271ff500de00080ff224e007c0008ff5224e0fbc2ab95db10e2501403780011fbe03e40008142803f007c01980370002007c89b8320806f44ac00fc12f003e32c4079401f81e604bc01b85690dee10741bc88ab077e449c00f80f90c9a503460c808101ea31a41358f5307a600a4301835a81eb04e4b1b8495277100de09780f30a0e03e43268069006e03d41a99127196205bc0c981230ac63064ae485ab171606540c88b7f1c162bda091c03701f201b4b0980370326007c07a80f907a60d1c1f4812281eb00dc09780f30a0e01b403491270ac650349c58c191fb63d4c7ec816f01e904d603680811f0103d60a4806d01e900de0978135006e44fc9c9806d1fb100de09a803701e604bc8f1802302724e4c89f856b07d203e4036864d07a64044ae08fe506fe052c20d85050f8e498c03785ab2b9206c421786c519ae33dc28592a0829703cc0979393026a01b4ae08fe506fe4a4410991e3004656fc35b80f900da387c31c8fc8826b03cc02c812f027203e41f48135037e4e4cadf806e826b03ccae0812f272644fc07c95bf00de3eec7e6838502fd04be04080f301f201b40009127025e1574b06839b026a3fec7ef814391723f4209ad127000204d2097c0f3224e02042838001025e04d603795bf1eb104be89380f900da193400085d51ff616747ac86372b820d52091cc6902461142079c171026a04bc89f80f2825f03e41e98135027204bc00f85072506072a09bc3d308a104d600081350382111209ac01f025e000427780f8825f00047f6828e820f245c28d40f58a7a141c5c29575232a13745be82ff10022e3a00fd127020e007ca0680f900da03d474b401f820e03e40978425068e0f4c00f8304825f44fc182401f81f201b4207863707d24a447f6841f0426007c1ec40f58ac63064a0e80f4820f00041a640f581ea01ba05dc5fb0176533a07cd12701f2041c00096291ff201b41dc8113897e155c1f786b329f204e494b858108f61254290815a820f1424051800126fa0a0207cc00101f21424140937d014503e607c9001077200047fc941d1fc650347eb80331d2a01b480695bf25223fb4037837f04263f1c77f92090c7e088c0a684b9023a4d3c46c40f980da0004034808101f201c47ac40f98002020407c86ef25ca086c03680690ac630c49be8133182e2f347b18f6118d205bc8a881931ea21f141658b7a81f33d6c9be8ff481eb3a2445c8e8a81c718dc1398ecf219e41d435d879f09ed036699280110dde086cb1491270356537c18d80d9049a535415c9143052e038a06cd62901b208d418e80e399a60d0c089856f09c9006e1a3801a8177462c3c581131a4a5164127825303c6520a04ec6370d72088200fc223003d023e017836307264a5202ac47500061492000c08100010136a1582710562094a001c4c90f1a0632000c00300aa000489b95c1013a023c05d80e3009a03d484a8eb920b60e2c96388cd0dbe40aa07ac037226e057c1549436809b175400195c10ae2000403684d3005e0e6c1b18c37227a4a548fd8585286a1adc08a804d01ea0e142da8cbb0dee1ef207ac003226e425475c8f2708620a6c07a404d87d600dc00180590f461e743d280f506920e147fb85b511b2237446f8187194a135c423863b0bfe18043a9804d03e607d402782590dfe2c6c4b3847f109e06f46508423109103d62ba909a81c702ec00195c100020f5431b86b901c600bc1cd8363225244f48fd858504260454331893d11ae3fdc0c040e387aa038c074c7a700e5038e89380591f9a0f54b268af48177023c001912701765704000806d01d2412c84b90d107ca038a074d127017601b41f4900d224e3f24071c52f1fb2514c78040bb871601b4001912723ba0d4c2ea85ab226e3a5c059d1270ae204a421a82d5025a01945a98b5b092a06d45798243009e2cea050c06b2b19027602a80032b7e3162047c00300da134c0348071ab7244bc2b892c504361bbc88b92b7182e1d14a6d87bb025e02ecaf5405581d201540018033224e01c41cd83951ce63d4c7aa803b055201ba038c003224e01c4326805501d201b4b06917b1eb602841f680e5011e027401781ee813b18dc1ea864d1f0609ac2d58f7d0f8a2b4404e408f8006449c019863707aa19341a38353011e03d2050c003224e00cc7ad8135224e3d6c31b83d500b202cc7c58f7d1f66528c05040b3a24e3d4c893864d07aa00bc1b18585075101c6192800300e20fb41ca949480e302cc02a80e9000600cc89392c525ca58a41468e73022a3d4c01b83eb00b20f44154837f086a3ea496392a1095e2334114885511ae528c28687210d1e01c202ac0f9224e000c1d080e900660e5c378917b1eb6015409a80e281eb314c49e88cd0f3603d2071c0030066038c7c68fb706fe041c160413587a20d1c31b8c531eaa39cc466835c80ab12bc001803300b201542c288ad1efe3e0c73b8f7507aa470c483835080ab3d7c3d38f6307d60f54ae8893d11c6239402a40f9a24e000c1d0942d082a1ba4a1094c7083a0f04298803325ca086c99285fb022a19f401185850f3203e47bd83a71cf903e6257800325ca045410d80331ea60cd4679837f1cf103d67c192231d0903a6036813681c700cc7404073834e01ca053c98710210286483893d0f360d7c4ac406b9586465455e4055878e) (ReplayFast.packedGroup 6 0x6da008c0a304361a0c008929100e100460518033224e0714051821b002230c437794b1272e449c08b81e301e201b40874011a24e4b140e79127022e449c07c812901ce028c37792c50066449c10d8683086a051400894e70356036460b94cf0d0230442b788bb08322d643a58e0b07550046051803325ca04f499280110dde086c34188710de20efc05d4145ac52028a094c0a30066449c0e24127975a1fb45d5410d83ce322463440ff814600b6893810d005a08441ea81cf006607143d3807300de0e5c07f837f0b2e0e848bd80f0821b00b41088637224e049c3d391290426576c07884af0be2051435c806e805b05fc016802f23f60872016c21d02fe08448fd810d005a07ec0e783d50c6e0d1c21a80f103961e9c09483e7095e0174aec41fb82fe47ec01681fa82ff0844110817f043a1e9c25a864d224e07ec0e783032b7e081210ed127022d05fe108822109a605fc0198c6a82ff08443d383d50c6e44a4109817f0cca1adc61b417f842204843d3802f096a016c1ea893d12861c748e1911b09d210bca04817e828b44a4109802f073a318410e92950b0a1adc21795fd0289088689381e2843b0e7465e42118422449c0e780f9283a531445f80fe8423449ca0680f883f7045c89b81c4828f1c7ca07414587aa493c27041358eee0512099c7770ee6081a070c177027a4b9c14040cba5660b3a040c0a3003a04ac3038081095e14dc1f3808725464ce4483837906fe238ca2783448103001c00e9127001a0bd403fd5530545007630380070256007403f80810147449c0994081845e0ffc03e8165224e0a8c99c837f05e901fe0cf830106fe4ce4b2a8404803b001c079944101a602e409584350052049400e813507164ce4065816f0a8e028a00ecc630459001e269812b000e0384108807f0366007c0cf801d10ea454c0b7837907164a2c110407f8c0e0844269800707a210d4046927f003a4b248a983f90086217c87f9229027e01fc11783790101007621a83d1011a49fc25a92c922a6051c431837f2a4200742a1890b060257d40fd84e88423134c00381e507b20ecc1c48549005210d406983bd04220ddc1bf933901960e1c01d837a842351040f240e181c204ac108821d0c0e21d4964915310be0de4111834503a6401c1934223a1fe2c82110c135200e0dd210ec12b086a181a108c37f22a600340d9420f8dca08bc1ff91d900fa4e0c01f81631915082e31c8937096a5892000c00128e108160008b3e8407000444d42018002392a0ffc0011c7107e60008e2c83eb00046fc41f3800210ca0f7c0011ba107ae0008dcc83d300046e441e7800236ea0f2c0010795078e0008dd483ab000470941d380020c5a0e8c0011b85073e0008e00839700046ff41c5800236f20e0c0011bf906fe0008dec837b00046f141bb800237020dcc0011b9506de0008dce8367000411c41b1800239520d7c0011bf5069e0008e4c833f00041194197800237ca0c9c001041d061e0008e3083030004717417f800238520b9c0011b7d05c60008e3482df00040ff4167800239420acc0011c51055e0008e52829b000472b414b8002388a0a4c0011bdd050e0008e3a826b00040fc4133800207a2097c0011c1d048e0008e0c822f00046f4410f8002384207fc0011c0503e60008e0681eb000472f40f180023822075c00103cd030e00081d2817300040e840a380020712040d007080901b63e283e70a7a3f52034d28302620d2a02fc32300f9016600b800f017100ee11883fd045e1b9413e9441270601f42c9857f04a24c3c10285ce806f4d2c1e6401f800208e421a8432802700b4087400781860e0408b840c80072cd43f48b328003000c000803b0026112c07c801f00be449ca0e803707d601640038fd3027206fc037403b8006007c00094c50c09004e0018001003e004c2b385630c31004e00983bf0076017e001801f0c0900ee0018001006e007c07c940d0066449ca0e841708360de435b828d000e4a447e982131c41004e00093b902e25034a0e80078102000c01b801f01f23dec7d488b91f11000e00080f900da19342a784bf01fe449c0038013000200dc07c8299054a1e841e980031282556c10992910145000e07c83d300060dfc00091f304d200a4468808106b232b414a40138002065c00080f90c9a00bc225836508e64c6a003d127000e000c01d800123e600dc07c801300de09a402f82a5033e028a02fc3d300520df4b0b4013800203e42c280c70bb5001e000854f00d2001c3ae8013044a04cc9418254800f01240b887730de6001c0008197097e03ac2a780f90c9a478c01680f101ea4384ad540038006000402f94c50227449c17a405f8006000425f854f01f201b4326805f0c1a03fe1f783b523ae063402a847b01fe4c1a02ac0550319017e001800123e600dc07c806d022644fc94882f9068a0b6c48d821300bd000e00084bf0a9e01b403483f508da0bdc0d791df000611d4024825d02e603d41b040ff835258c201bc001006e531403680f3a24e099a01bc01f00da00dc8939002806f000401b806d010215048f1802d04cd00de000806d281a044c09a802701f2449ca068cb100da044c8f991d706f204d4ae483d3097e0fbc0c686350a9e524435b83b500d2387c1ad88d50a5a197c3cc9307089a11ec13c85270276328c2dd400180da))) (q (q (ReplayFast.packedGroup 6 0xfcc03c800f2649052600083f30456058c03e4145990600020a1cfd12b923fe209cd00f2b923f6a097c00107fa00542ab80a3025d020e0378ff91fbe020c7fd412f9dd604f407cc0f90001048e0008eeb047e0914a1840ffa86e54340af40f980c23244032409f813e0002062c28901f6146204fc22f013d02fe20c82750835028e01c8000808f25e4965813f043e05d2014d2f5017d000600080330145000601480a3160e0002014c0ff0dce028a000c1230052056402384af01fe028c00081f916da0f540c385350f3e031427381152506073a062c123008e00a40ac80f902960d241f0800103f20f54257890726960752014c0f9008e03fc01481e902e204bc0b3837d258e2354296800102ae162c05183d116da03140a6412fa216028a014c4af005207441f0800103d6028c1e88b6d03de1e7c097910b037104be00081eb068e162c36285e702e500a60518001086a00a40ff812f06f24b1c99c88d30292446c3718959028504be88080a2805300a4051800106fe04e45b6812e82735444051412f886a4ce40e085e303e903e607f8acd0145011e023912701f1048e051839b220203fa003c531000e105a023c0a30bde000426980a30246011a096c08b0359048e108812281ff011c07f80010247449c09141298e1258ba08bc14f2465044632280eb87e6063202fc11102c6017a016c06509f2062200ac1292b7e04a4a60855f07de00b408b86b304320de400a402d825200b41f781a2805b045c09680eb0002080401685d3034d04b608b80010272071c094c1170145049e1f784bf0926121c0ad84fc823f2e7c5ce82d71755045e024815c821f452415087be815b09b405681d8821b0ff425f844b21f611243a2836481eb077c28040f1a24e4012070c127100e1fec5ec40d9808625e49f290c101b6147a061d535164902e6421932716b902ce9729325033a47b2033c16b2a2500e61f985a4803f15bc4894015a24e4aa410285ab002a07e40168180802b449c0919137005a02cc0db4007802a0fcc0008531000e036400a83f307e2007c01c8047a24e04ba01cc039005a03d201cc5750dee0de4023913701fe07ac0de8daf0071011e1a086f70aea04b40da81532be500e661b81f8803f00541f980d9003e0fc4070401f802a0fcc000801507e614dc1f881af005a07d200ac0d9002a007c0b785370325007e06c801507fe0fe402d401580da036400a816f0172074c1ea863900ba03fc0cf83f70186528c46680ff033e0fdc06183d507ae44dc0d98025007207cc00f9280807344f4096852f03c9005603680d907ae0fe401c801500ce52b413d4015a26e52b425e83bd008e00546d7406780ce00161ff83d7226e52b402e852f07b20ecc00283da80cf0fe41eb8067295a14bc1bb40678c720f54257805d07fe0f5c1a494a3077621ec0789137295a019c20740f187aa18e424e8907127a0f541eb94ad227a44a408a82130f4e13d41cf80f080730fe41ff806d01b20f5c19384fb061e0d1489b94ad095e0f5431b83490072107c1e681cd023e4da446c8451127a241c286836b06f20dfc19f912904261e9c078c4e906be199a05dc2fb0a6e115202dc1410a6e02d2003c0d90a6a1f9c26980f10306016c221816f07f20bec1bf80bb080a0f5c89b94ad000e10441c384b709c5016e078853502de0fe417d80bb080a134c3f38183295a44a496283870012084c271805b15de0f545b740f18a6a02ec1f980e18362000407f815681b30ff41f780a281770ffc1f8816e816f113c5f387fb17e9027e373825080ef3b747388ecd1d5201c6165820a80db4d54003d12f000e0a54134802101a64b1400082a504c6099c145838d068e0474046937d05020f443bf815d0545019e59083b2800f034c010821b02ee098c962800701c2000404f80b704d20e340698267053201b41514021a72e0004a5680d3258a086c89393250092019c0108065001e00741fc92b3259625e48608285109a0584084818d0c8a036405d80f100e215dc0c180770482062413b842c81e31bb4898804d031102ee32186450092034c335807700e244c43d78253034225442784099895e0004897821b00664b943779117292a0a14a6a811529ce51ec298856f06f2546c04c8229017503669ce87e5065601f2040cc690102026405d950d1f4a3e847d38d011f0d02ee7be8f831eea34047c040999d0a39fc7418d011cf102067cf8f7b2a0639f2001c081009e000c59b408197aa2f443f48bd2803b007405a800d01020b4a038c3df0102122200ec403003a1502008c00107e6086c37791170cf619f42b7918a8003000406c8011293602ea000c0d90c8200040c782908003036432085b100e2026400880bb00020694a7c813d25c90006000817725ca03640388099039204f2000c0d90b2219042d8801101760004a26947b022d000606c800103924b9c07881168003161406c85910c8206342d88011017604343c78001005e166ca4c8d86800303640388099000104362c280d90b2219040c680710132109c087800181e2065c000810d037d043e008939101750366008912f025d01c603880110176036401981e881b30364008816d0175036600880bb006606da038c0d900e24b140dd40f18b621644008947b017503660088033017501c600880710177034c0cf40718a0e00cc1a980110522) (ReplayFast.packedGroup 6 0x443de81490072022c43894ad224e001c05c803d083605140a88499035a3fec8398db12b5900f6000801b000e0fcc210912710e200440a185ab0f7a017c0a48039011652b401980b90092009c14286b70dce03e4209815b1ff603140848637053a03ac0948279007a052c6108429238e11f4839403d988e0b0c6108429238e55247bc401b8002001c1f98421224e21c400881430b561ef402f803301720a1488084190d6e03e40ad810901d618d421c812904f201bc00d85fd188e30848e38fd0803709141248188800f000405c83f3004e00440a484d3014600cc89394ad10e2012c04587a70f7a001c07d82bf1c160b0c04f807b093612442428419252a00f407c81ed0b56014c08a85fd01c6055c00d40e381c6433203dc001009634ec77593e706f2014a025c01f0001001e00083f300be21c489384d3014602e4013801102920a1404587a70f7a0564a4e800706f20e54029841b02a212642e8807b00963f4a03dd5c909a233c462f8cf919fa1a2418887830bbe1fc42b9404b8002001c1f981490022009c0ac949d06f2014c20d849909a61ef4051808b224e012c0d68fda8097000403d814907e621c426980a30022009c0ac949d000e0de4029841b02a202e43d3808b295a00cc0a28243075e012c00d407b80020fcc013828500920524a56887109a6028c003839500220564a4e837900a6106c0a885d1224e1264096829d0f7a02e43d3808b00be00cca6a804d0312051411e814d027209ccae4804b809641ea029c00109a600443de83f300be21c4a5691270066028c05c86b70dce03e40ad8115021203ac31a812904f2014c109807a80a70a343d383d50cca387c4a18f532236529c7e940078002052400883f3004e0564a4e84d30f7a02e43d3805f10e2449c01980a307aa440420c80070d6e03e408a815b021203ac31a812904f205741098247048a19944a1911b09ce12bc08f8273009e014c58c415d80020fcc20c807b80c6003c03d82410311056e00083f300f201f40078ede82b300041f98871224e00cc02482850b564b7469d839b2252053c0bc9295048e091494382c52ba9055e0ab805317ae1fd45c48053198d055e4508baa829b0aec3de8b2d009e2f2a088c38b0b1632ca083c7070e221efc5d140b9800202e41f9912710e201ba05cc00100220524088810701721b9c77540b9996200040a480110222041c05c8913219102e60008011029204440838d3b20de0e2c86390410fce053405c87e31f4642f429e87c5169632ac1ca9090820f00042ea85310aae158c2b790bd208243240a890c70d7e2d2c3e283e7212230fc01e89790b66117409f81071679054e14e91310eee4b020a8c00107e60a143739441045e01f4a5085cf0e32191ca5e414d80020124008814907e60a1400a8151281615c48728977256236dc6c98dad1aee2d2c6da41118022044419294ad00010446008814902221bdc373814d01721f8c893900109a61ef480787a3066232743e2900c817300042ab80b8829b00040a5c247048250c2088c0010412134c0bb811101460516000814f0baa0124008814907e60a14019912708323bac04594e703fa1ef41a185ab0902123424c828905721d445b384cd0ba208bcaa041118002134c088820900020fcc0a281650aae01f411780b8828b0004008814907e6434c20c8eeb01160512088c4d30a0e04440a5814c829f0984000414d800200440a483f308323bac04587bd073612640d6908082970004088850709a600440a483f307164ce401984191dd6022c76e81458f7a12640d641118412000204cd1310191012e00083f30f8a160c35d804f17a9009e000803f02c201e2008c0010222052c0a881612c5205240a283f3292a0de457c85310dde0774142804929ce158c1cd856f093612642e880e5225e04b414e804b05720044321814d0066053c2c2918b00de009c0788153217e3eb476987a31179009e0008033004e0d1c1f981dd15f215bc07282850dde539c2e894950932126c1cd856306f2055c04c83d126720d6c74b88cd02a64c5c754415789d63fea001c7fd0005053e5b3806e829b00041f981dd01ca0a142e886ef00de2d9c8c58fdb02a63f62008c00115f2158c00881118002133c088404ba25e0514037800102960544377962903ba012c89794e7029a3d6c7a88f5516963d820a6c00115f2158c1f99495093615bc24c86ef2c520774072804b035a45d48c5912f29ce017c0a2814d000207741f982850ba21bbc019821b029e039c748414d80021bbc57c83f3292a1264b1481dd0ade03940258563035a462c8ba912f028a539c24d805f006600040ee83f3050a1744377821b0662053c0738e970d7e5492025c00115f2158c2b7815722ea462c008800107e644bc1428af90ac615bc3cc962901e205140ee86ef29ce1744a4a849909360e6c02f814b02a219bc17081150036053c0258033029a039c74c401b9f66431486c904f003641f20abc00115f215bc0a583f3050a01240a486ef028a58a40a88563292a0e6c24c81dd29ce1744897812d09021234266805f02ae4b8c0ac874d02f905663a8866d0311055e0008af90ac60042096c2890e0e1c441868343040e1eec5b3812d1b65054e35f8002829f0e0c0a785d70bd62cba0a7cafd15fe0bac589414d9f4e3e0c7428fb31f720aa47c8414b8002)) (q (ReplayFast.packedGroup 6 0x640248025055e0034200802787fe08bc01c4025800e00c400e8019030615dc0248085004a035421e91950b9a4e8c3c2803d05261d1c2524025800200640038085006201243b7804522d600943ee87e1007a058c38f8094804b000400c87b722d61de400380310aee133c013915f004a02d400f804116821e7c17f402580021e3402483ff24be1f642e18024808b00640038577003a060c02280510a0618a40278bbc80a300640038577030600740288045964a2c443fc8b2a803b000400c80070aee012400e822f0456089ca36804500624bcc029805b0802100c2a0830f081e0354042805d024a122c24f85550aa64f941ea8639120e528c180405b800200640038577003a08bca36804500a608ac024822700624bcc006805f016a007c157834505f203540438497093e016a02fc0010032001c2bb801d045e51b4022805304560124113803125e60e649f2847f0916035424483df063e102c043805ba52a04aa029c0010032001c23c814101aa0e6424593e4808b0004003801d045e0064a3682270456087c0c185770dd608ec02d804508f2014c0a040458002001c00686eb0032060c2bb83e700be007c157804101ea0d1425787c507aa18dc022805d0141017e00086b70032001c02483f9008649dc1cc93e501ae10ac2d9845d056a4efc14084af0d321f1414c405b800200743758007045e0064a3681830aee1004201840500b2014e93b860b0f7a10b200ec001000e007437086eb00e6014c20192cb00b3001c2aa85410602001c02bc30f00ba18e42d340538002001c00e86e10dd601cc02986b70032060c2bb800d0196016402f83e70f8a12bc02d888700ae010407a862707aa01ac12583450426046a039c0012596050202dc001000e003402f83e70f8a016a02fc00125960b4a02dc00108ba001c00c8183095e145448a89191212239c9658001000e00640c180b5008203d45aa855280af0004003800d0dd61b8400c81830aee221c2508141003e010421787c50f3e0f544ac806b012e0d12029c001000e007437086eb0d6e00640c185770eb61d8c305862309161dbc02c92770282007c020879f07aa1ef402b8abd15761f14ac080a6803b0064003803100b2016c24b8053093e007202dc1830aee10f406a919501a61ef202cc001000e0064024805908020ffc01cc03921ca058c06440598002001c00c800d25960aba00ed2950039015e00093e5030615dc20185410aaa14fc2b0840508021e7c6058c7f19a232a41808333060e0da422f820319ba076c04d8bc080a7000424b848b099a0b0c003803100920ffc01c80fb0ede483401e86b10fb2022200cc0190aca4e2a01ec0010e4a48342de925e80730004143829302c2353a013c00102c254b2012c00111fe353a00fc0010806003416940198002006437986e5003e4c2401a401fa24e006437986e5000e04ac35b80210a120f4c03790eb11aa14b4076830f01d20d3a00cc001295a001c01080190ab2009c012803500a6017c8939345000204ac298855900720f4c01880492262007c2d585db053a1ddc01e83c52596449438c87e5106e1e641348057071601cc2a088bd0805015e1b9848f01fa0dd201ec12b0746246c2e885e109fe14ca01ac001295a001c010817b22524c740a080b50082084c03a806e804b000400394ad0062009c00c85590a62008402491d9288208c411790e5041e4e0c01a94d511fe094410982bf03e20acc02b80250746246c01e40578262016201ec5ab025600e42ed8c2718de0a0417782ed074e09a201cc4c709c612f425d850f095e049465a4025800208c447f877707fe52b4010913d267e0e9408a8109106e06343e7808f06f2142414a8281014a09a4428802501ce015a018c001019600340f08528804f001c0108031073e44a401396110486137a018c0010092014c02f8031045e439406f8163013100c600094ad000e00c4065800d0a5100c6000805f00a61dcc00c8559000e0084024913124f6007411590e1053a00c431995b1114649ca018c559093612344748830803b0004a568007259600f200cc001295a001c0108049020e00643b9802700a6017c898883d107e1e1401c8031071e4af49ce92cb02160072018c001045e1f4c0644027800252b4003802100920e7c055802f2612165401383ff0061009e00080b50082009c00682d3068a02ec1ea81f6804f000405a8403061e0f5402d81f6803300040038021020e52b4024801902f644a498e93090426009c9c18141016a01bc020807584ce000435c8637001a17c4169404185ce0002013c00100324c7400f9309227a00bc0038021020e20ec013825100ea04cc0208105038501d641e883f25821f3c077402780020124117822702a6024c03a8026803f0004115833910b9006600080070042041c024801f00a6017c00c91310456094412782172285017e00094ad000e08c414283f90079014e00094ad000e00fc0b091d912f200f69a2801c803300040249131053a1ddc09a883d0f0a00e40a991d9288208bc107800f003209447f080dc807300041568842803f00040038049074635a4021955328820a1401390c102a5001e000801f000d006e82b906d20d60c248384011830a4c0a003c00107e6009c0088149000e34ec1cd949d252a12440ac400780020fcc438912700de000400d83f30842) (q (ReplayFast.packedGroup 6 0x3aa006c033001a0046a58812e801b00040018033221e3bac893864d001a0d4c0088009001604f4007806521f2476411b800107e621c424c806f0b564d045b3401180021934006835300060fcc09d8eeb221e449c019828500860e5ca20897925960d2c03785ab2b92001c06d90df04e2546c21c80eb10de13b445595c501790036000910f1dd6126c0068001224e00cc1f98003227a3bcc7a98fbb1d12046407382e8801b000401980031eba04f2005c033000603da004cf5d000100160368005224e002c284800900021424001912b052a0a2c1c686070af618e410a800d008e007a006c00100060e3414582cb0dca439414c813f0f420cc400b400ba24e01b4284806d224e002c00280098d6e000c145838d05020484004400b802a002c8f14009842a01c2002d12700060e34036800d0022478c28480150006001489e9129022a084c140800905161e9c1ea86390596040c4a389110cce2ecc274400580da003400891e30a12004c15282810516000400a82a3042a00143ab89070e0609a2009c06d226e0032008c00d002a002e284828b0002003c8ec8011119600ac017821504d2004c00582a28027000c1c6400b859612e4ab4863900ba21f443d8895279a002c1dd83d3054900460008979027e003c8ec802b005e000c008830f064e0f3420f833f0c6e0f9c08e8347026d004600092cb043e25e409f802b000618e410a8011071a18e416584b9041a224c43d8101023a09a2008c387082204740ba400d800201240018011003200341fc8043288225e4142834b2182001ca6c90df27ca0de400980cd004600bc0158399000204ac28483d3068e0a1400184390bb606341ad84ad119a43fc14a826704d20f9c97f803680270004a20800300250036893850900020074006401f80020036133800d05e900760008019002200c4024800307fe08bc87291d90462001c007803f053a2f14a8e832d04a21ab48a186130c12018430a88ad02560bd41f0837f015e0a6441b883d09f20b4414040198002004401880490032050406782a280330004001944100260a8a008d127000200440018509052a0a2c133838d0c720854006811905ea25e4965813f043e05d40eb82690a5e44ac1404011800200c402480cf0a1200040188049019e0a2c00083fd006201240338169045e033c001803b21ca04fc8ec8011076e084c14c87a1001e48b4064832f002e0b2c1c6401785fa22d487f888d2c8a0e32008c00100620124067803b053200040188049019e00eca2080110b560e8c48d801722560a043de85090f4e176c659401780025104008891b074600c402480cf0076000c00b82810ada04f43de8b570a11005e000944100220e8c0188049045e0ff414282ab23b2005c01d90e500ce05a414e81a50c8e173c35694a1185a0e4490691a50ee21282008c00107fa0a14018804900ce05a414e822f019e47640078017007651048728003002231ac06382f30a9e0432008c00105560ff422b810f255e44e417986af2942483439f826f08b200a40084007850e4c02001c001000e000c00c8021295a009410b801d263e4cfc89e93090b321ef42bb81830a12179414a826901ce00d4594809121c900760008025042e52b40038021000600642d580390bb600743de85e5004e47942bb818319b500760008007004a085c00194ad0072176c01085ab0032108412b83f90df2007c00e833c8073009410b800700421422012c001295a001c010800300324e54894812b004a04c401c84c70a1e135425d84bd07161e8c2f94039800e00640018021272a44a43de80250262449c013c001025617942d5806f04d204441c583a300fe0c2c14040258002001ca569129004200649ca87bd00064a0c49285ab0a1215dc0c185e50bb6336a00ed57b0aaa1afc2874003800252b400e8003000e03ca001c001000e000c0068112803f000400c8007004a1002001c00100060fe42108000803b000412b8002802310f41d88011100e1ffc6494011876232544068d0280070004b2a8001002200640038049004200741ff822f0dc2037ca2090e5076e08c458e88ff04861ef415d82bd011600041ff81830aee1ac431a800309120f7c07882af09aa0c7c02e85a6800710ec0278b2700062ca200ec001000e008400880190aee0124aba801d0062007c1fc804324ee0e649f2847102f625e41428b1d24c216fc1e482bb057a02a445184ab00d20bc200fc001000e008400c81830aee050405a801f0082009c01c8057060100e60008019000e003435d82ae804f000400381410032339402c87c5004b0034157401d8002001c010832f0032060c35b8241048e01cc9659129003e010402c812b07aa00341a382af068a03d498b87c5130e204a008c001000e00640c18577003a004437086eb004a007c0a080b50002001c02088cb003212bc02c83d5001a18dc157834501ea1f1402e806b0316593c08a80b0804b000402483f900864acc93b839927ca11c4235817b24c2183c30584ab058a1d3c22d802b0159004600e80070032060c2bb8031002211bc003801908f200842718025080a1aec06140258002012401340118002001c018801d003215dc024802524ee0e649f284710b7e171401c90e1053a00443bc80a90e120004003802102f6449c607403980020124141822b09b1009600080070062) (ReplayFast.packedGroup 5 0x80050006476400795112c12002a001c0050006449c0198007001a40040978001000a000c1f988ab001203e400b855123ae12fc983847b00a9000e000912700660fcc00186ef15f24b94992821b0022004a003c001000a0fcc00185070066449c00386ef15f24b94992821b002702cc007813d0276013403c88ab27d600b2003c001000a449c00683f30026001c77586f501f2056c08a813f002a40340028033001a449c0af808d25fa21e446d806f1fee3f8a00ac0031dfd001e0008013000a449c019800d07e6000c29880070dea03e40ad8115033a04fc2b18c6b001650dc007815521f2087c04184af045203fc730400780020014019800d07e6000c00a800700f2003c00083f31eba51ec005401580020fcc7a68edb1eba053c86380bf20fd001e000813f000a443c1bc85310026449c0198507001a0fcc142800307ce3d74a3d804b10e212640a7800701ca17442d5820701022d9c76a8f490786435a009c0050026539c000897907e6000c07c8413033a0362009d40500090036000800507e600349548001000a003400e864d2a22012400a83f3050a000c00c86b70dee1bd43f1801b048208ec11f8033224e2dac07c815b022e004c3de8115033a066420b837927be4ac400f864d0b561e840c480b700460adc10a847d2b923eea00fd1270c9a36c4010401b8002001400c90f9001e007c00d824500c5007e000800507e601f4006819b01f1006e000801f000a43e401f83f300fa4b2c0068015003a544400c86f70fc61bd435b80030496084c019912716d603e4146918f0f22045420b83790042006cae48e211c3e3fec31c8c8d2095006e3268b971fa6008c29a801a80472ca4027836c8043449c019828d0c9a000c03b8021079e408403890728043388416a8ffa803f000400283f300fa003400c819901f1007600083f3018100660008005180e0036000800507e6000c019800d01f2006409e94b3000100660009127001a1bd4037815b07e603e437386f7098600cc32680030826048c00e8247047604ec09e90f92596005c01f81ed003210a400f80e5000e57dc01084c108ee008c07087a1009e2c1458582d7162d008e7b18fe7202240140ca8191013a142c587402180021b9c37b83f301ca104c37a806f0c9a000c07584fd2c9210bc24980211ec63c0c74c88752009008607087a108fa17740278b30803f00041f9828500ce12fc8ef80d1024e552c162401d8002056c1f980f90dce1bdc89380330006018c00790f92182090408b813d002e062400cc2711ada4c1c003401780020fcc0d484f30f7204a4075401380020bc40a384270c96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34164 : (runProg 6 (evenMask 217) (s34164,get4 s34164 0) p34164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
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
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4487 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [4] 0 0 (by decide))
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
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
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
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h18 h30 h68 h70 h85 h88 h94 h102 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s34164 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3277,(R Z7558 u18 18),(R u1 Z3 1)⟩,⟨(R u88 Z1028 88),Z4304,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2011,Z5538,Z2011,Z2011⟩,⟨Z2670,(R Z7085 u18 18),Z2670,Z2670⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z3462,Z7767,(R u8 (R u4 Z358 4) 8)⟩,⟨(R u91 Z1378 91),Z4561,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2254 108),Z5737,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R Z2805 u102 102),Z7199,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z642,Z3719,Z642,Z642⟩,⟨(R u30 Z1526 30),Z4987,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R Z2379 u102 102),Z5865,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u57 Z2923 57),(R Z7318 u18 18),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z783,Z3884,Z783,Z783⟩,⟨Z1824,Z5263,Z1824,Z1824⟩,⟨(R u121 Z2529 121),Z6546,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u57 Z3116 57),Z7451,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3298,(R Z7596 u85 85),(R (R u65 Z34 65) u69 69)⟩,⟨Z1163,Z4380,Z1163,Z1163⟩,⟨(R u57 Z2076 57),Z5602,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2689,(R Z7106 u85 85),Z2689,Z2689⟩⟩,⟨⟨Z480,Z3566,Z7805,Z480⟩,⟨(R u27 Z1396 27),Z4616,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2270 108),Z5763,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2840,(R Z7222 u85 85),Z2840,Z2840⟩⟩,⟨⟨(R u30 Z681 30),Z3760,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1586 91),Z5025,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2418,(R Z6178 u18 18),Z2418,Z2418⟩,⟨(R u121 Z2943 121),Z7362,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z813,Z4092,Z813,Z813⟩,⟨(R u108 Z1861 108),Z5366,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2582,Z6623,Z2582,Z2582⟩,⟨(R u30 Z3173 30),Z7475,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3319,(R Z7620 u85 85),(R u65 Z126 65)⟩,⟨(R u88 Z1236 88),Z4448,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R Z2141 u44 44),Z5649,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u101 Z2729 101),Z7148,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z510,Z3613,Z7836,Z510⟩,⟨(R u91 Z1429 91),Z4669,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2307 101),Z5784,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2865,Z7269,Z2865,Z2865⟩⟩,⟨⟨Z725,Z3813,Z725,Z725⟩,⟨(R u88 Z1652 88),Z5091,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2450,Z6319,Z2450,Z2450⟩,⟨(R u121 Z2975 121),Z7388,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z914,Z4168,Z914,Z914⟩,⟨(R u101 Z1896 101),Z5401,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2626,Z7043,Z2626,Z2626⟩,⟨(R Z3210 u94 94),(R (R Z7495 u18 18) u85 85),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),Z3413,Z7742,(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4507,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2191 u44 44),Z5697,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨Z2775,(R Z7174 u18 18),Z2775,Z2775⟩⟩,⟨⟨Z565,Z3661,Z565,Z565⟩,⟨(R u30 Z1506 30),Z4717,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2350,Z5847,Z2350,Z2350⟩,⟨(R u88 Z2892 88),(R Z7294 u85 85),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z761,Z3840,Z761,Z761⟩,⟨(R Z1760 u102 102),Z5221,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2471,(R Z6382 u18 18),Z2471,Z2471⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7409 u18 18),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z964 91),Z4240,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1969 37),Z5443,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2653,Z7064,Z2653,Z2653⟩,⟨Z3260,(R Z7535 u18 18),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3281,(R Z7562 u18 18),(R u1 Z16 1)⟩,⟨Z1063,Z4328,Z1063,Z1063⟩,⟨(R u8 Z2029 8),Z5550,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2677,(R Z7090 u18 18),Z2677,Z2677⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u24 24),Z3512,Z7773,(R (R u8 (R Z377 u6 6) 8) u24 24)⟩,⟨(R u91 Z1382 91),Z4573,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2258 108),Z5741,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z2811,(R Z7205 u18 18),Z2811,Z2811⟩⟩,⟨⟨Z648,Z3743,Z648,Z648⟩,⟨(R u27 Z1559 27),Z4998,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2385,Z5872,Z2385,Z2385⟩,⟨(R u121 Z2931 121),(R Z7324 u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z787,Z3891,Z787,Z787⟩,⟨(R u4 Z1831 4),Z5276,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2547,Z6566,Z2547,Z2547⟩,⟨(R u121 Z3137 121),Z7456,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3303,(R Z7601 u85 85),(R u1 Z44 1)⟩,⟨(R u88 Z1181 88),Z4396,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u121 Z2100 121),Z5616,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2693,Z7132,Z2693,Z2693⟩⟩,⟨⟨Z485,Z3572,Z7809,Z485⟩,⟨(R u27 Z1400 27),Z4632,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2274 108),Z5772,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2850,(R Z7226 u85 85),Z2850,Z2850⟩⟩,⟨⟨(R u30 Z690 30),Z3776,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1596 91),Z5040,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2431,Z6258,Z2431,Z2431⟩,⟨(R u57 Z2947 57),Z7368,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z822,Z4108,Z822,Z822⟩,⟨(R u37 Z1876 37),Z5370,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2589,Z6674,Z2589,Z2589⟩,⟨Z3186,Z7479,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3327,(R Z7624 u85 85),(R Z139 u68 68)⟩,⟨(R u88 Z1245 88),Z4464,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2148,Z5661,Z2148,Z2148⟩,⟨(R u101 Z2740 101),Z7159,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3619,Z7841,(R u27 Z522 27)⟩,⟨(R u30 Z1449 30),Z4680,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u101 Z2316 101),Z5803,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2873,Z7279,Z2873,Z2873⟩⟩,⟨⟨Z733,Z3818,Z733,Z733⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5128,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2457 u44 44),Z6338,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨(R u121 Z2979 121),Z7392,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z926,Z4184,Z926,Z926⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z5405,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2639,Z7048,Z2639,Z2639⟩,⟨Z3233,(R (R Z7499 u18 18) u85 85),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z300,Z3425,Z7746,Z300⟩,⟨(R u30 Z1326 30),Z4520,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u108 Z2197 108),Z5706,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2779,Z7183,Z2779,Z2779⟩⟩,⟨⟨Z577,Z3668,Z577,Z577⟩,⟨(R u30 Z1510 30),Z4732,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2354,Z5851,Z2354,Z2354⟩,⟨Z2897,Z7302,Z2897,Z2897⟩⟩,⟨⟨Z768,Z3859,Z768,Z768⟩,⟨Z1773,Z5242,Z1773,Z1773⟩,⟨Z2475,(R Z6394 u18 18),Z2475,Z2475⟩,⟨(R Z3075 u44 44),(R Z7417 u85 85),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u91 Z977 91),Z4252,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1973 37),Z5463,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2657,(R Z7068 u18 18),Z2657,Z2657⟩,⟨Z3265,(R Z7540 u18 18),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3285,(R Z7566 u18 18),(R u65 Z21 65)⟩,⟨Z1068,Z4344,Z1068,Z1068⟩,⟨Z2043,Z5582,Z2043,Z2043⟩,⟨Z2681,(R Z7094 u18 18),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z437 65),Z3521,Z7784,(R u65 Z437 65)⟩,⟨(R u91 Z1387 91),Z4584,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2262 108),Z5745,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z2824,(R Z7210 u18 18),Z2824,Z2824⟩⟩,⟨⟨(R Z669 u69 69),Z3749,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1566 27),Z5005,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2395,Z6111,Z2395,Z2395⟩,⟨(R u121 Z2935 121),(R Z7329 u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u8 Z795 8),Z4060,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u108 Z1846 108),Z5296,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2565 u18 18),Z6586,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨(R u121 Z3144 121),Z7460,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3308,(R Z7606 u85 85),(R u65 Z69 65)⟩,⟨Z1193,Z4416,Z1193,Z1193⟩,⟨Z2126,Z5634,Z2126,Z2126⟩,⟨Z2698,Z7136,Z2698,Z2698⟩⟩,⟨⟨Z498,Z3578,Z7813,Z498⟩,⟨(R u91 Z1421 91),Z4648,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2281 37),Z5776,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2856,Z7253,Z2856,Z2856⟩⟩,⟨⟨(R u70 Z702 70),Z3784,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u30 Z1622 30),Z5049,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2435,(R Z6293 u18 18),Z2435,Z2435⟩,⟨(R u57 Z2951 57),Z7374,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z827 u72 72),Z4124,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 Z1880 37),Z5377,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2593,Z6698,Z2593,Z2593⟩,⟨Z3196,Z7483,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3352,(R Z7631 u85 85),(R u8 (R u4 Z159 4) 8)⟩,⟨(R u88 (R Z1252 u72 72) 88),Z4480,(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨(R u108 Z2157 108),Z5671,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2758,Z7163,Z2758,Z2758⟩⟩,⟨⟨(R u91 Z544 91),Z3635,Z7846,(R u91 Z544 91)⟩,⟨(R (R Z1495 u85 85) u94 94),Z4691,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2325,Z5821,Z2325,Z2325⟩,⟨(R Z2884 u24 24),Z7284,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z752,Z3823,Z752,Z752⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5147,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2463,(R Z6362 u18 18),Z2463,Z2463⟩,⟨Z2998,(R (R Z7398 u18 18) u85 85),Z2998,Z2998⟩⟩,⟨⟨Z932,Z4204,Z932,Z932⟩,⟨(R u37 Z1910 37),Z5412,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2645,Z7052,Z2645,Z2645⟩,⟨Z3245,(R Z7525 u18 18),Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z326,Z3437,Z7757,Z326⟩,⟨(R Z1354 u94 94),Z4532,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u108 Z2205 108),Z5713,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z2790,Z7187,Z2790,Z2790⟩⟩,⟨⟨(R u108 Z598 108),Z3691,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u30 Z1514 30),Z4914,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2362,Z5855,Z2362,Z2362⟩,⟨Z2902,Z7306,Z2902,Z2902⟩⟩,⟨⟨Z773,Z3863,Z773,Z773⟩,⟨Z1813,Z5246,Z1813,Z1813⟩,⟨(R u108 Z2479 108),(R Z6414 u85 85),(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨(R u108 Z3094 108),(R Z7421 u85 85),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z989,Z4272,Z989,Z989⟩,⟨(R u101 Z1987 101),Z5504,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2661,Z7074,Z2661,Z2661⟩,⟨Z3269,(R Z7544 u18 18),Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3293,(R Z7592 u85 85),(R u65 Z26 65)⟩,⟨(R u88 Z1134 88),Z4364,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R (R Z2060 u72 72) u102 102),Z5595,(R (R Z2060 u72 72) u102 102),(R (R Z2060 u72 72) u102 102)⟩,⟨Z2685,(R Z7101 u85 85),Z2685,Z2685⟩⟩,⟨⟨Z459,Z3536,Z7791,Z459⟩,⟨(R u91 Z1391 91),Z4600,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2266 108),Z5750,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z2831,(R Z7214 u18 18),Z2831,Z2831⟩⟩,⟨⟨(R u30 Z674 30),Z3755,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨Z1577,Z5015,Z1577,Z1577⟩,⟨Z2406,Z6134,Z2406,Z2406⟩,⟨(R u121 Z2939 121),Z7357,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z804,Z4076,Z804,Z804⟩,⟨(R u108 Z1852 108),Z5309,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2578,Z6612,Z2578,Z2578⟩,⟨Z3158,Z7465,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3313,(R Z7610 u85 85),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u88 Z1229 88),Z4432,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2137,Z5639,Z2137,Z2137⟩,⟨(R u37 Z2710 37),Z7142,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z506,Z3602,Z7817,Z506⟩,⟨(R u91 Z1425 91),Z4664,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2291 37),Z5780,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2860,Z7262,Z2860,Z2860⟩⟩,⟨⟨(R u70 Z712 70),Z3792,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u88 Z1641 88),Z5072,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2443,(R Z6300 u85 85),Z2443,Z2443⟩,⟨(R u57 Z2955 57),Z7384,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z842 1),Z4148,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u37 Z1885 37),Z5381,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2616,Z7037,Z2616,Z2616⟩,⟨(R Z3206 u94 94),Z7488,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3386,Z7737,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4492,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2163,Z5690,Z2163,Z2163⟩,⟨Z2766,Z7167,Z2766,Z2766⟩⟩,⟨⟨(R u91 Z555 91),Z3644,Z7851,(R u91 Z555 91)⟩,⟨(R u30 Z1502 30),Z4704,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2340,Z5840,Z2340,Z2340⟩,⟨Z2888,Z7289,Z2888,Z2888⟩⟩,⟨⟨Z757,Z3830,Z757,Z757⟩,⟨Z1734,Z5156,Z1734,Z1734⟩,⟨(R u108 Z2467 108),(R Z6370 u18 18),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7405 u18 18),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z936,Z4220,Z936,Z936⟩,⟨(R u37 Z1959 37),Z5417,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2649,Z7058,Z2649,Z2649⟩,⟨Z3252,(R Z7529 u18 18),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3445,Z7763,(R (R Z348 u69 69) u72 72)⟩,⟨(R Z1358 u94 94),Z4548,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 Z2250 108),Z5732,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R Z2800 u102 102),Z7193,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u108 Z610 108),Z3712,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u30 Z1518 30),Z4935,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2371,Z5860,Z2371,Z2371⟩,⟨Z2906,(R Z7314 u18 18),Z2906,Z2906⟩⟩,⟨⟨Z778,Z3875,Z778,Z778⟩,⟨Z1818,Z5255,Z1818,Z1818⟩,⟨(R u57 Z2490 57),Z6534,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u108 Z3098 108),Z7447,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨(R u88 Z1016 88),Z4288,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u101 Z1997 101),Z5525,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2665,Z7079,Z2665,Z2665⟩,⟨Z3273,(R Z7554 u18 18),Z3273,Z3273⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3278,(R Z7559 u18 18),(R u1 Z5 1)⟩,⟨Z1030,Z4308,Z1030,Z1030⟩,⟨(R u8 Z2020 8),Z5539,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2674,(R Z7086 u18 18),Z2674,Z2674⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z3469,Z7770,(R u8 (R u4 Z360 4) 8)⟩,⟨(R u91 Z1379 91),Z4564,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2255 108),Z5738,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z2806,Z7200,Z2806,Z2806⟩⟩,⟨⟨Z643,Z3722,Z643,Z643⟩,⟨Z1553,Z4988,Z1553,Z1553⟩,⟨(R Z2380 u102 102),Z5869,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u57 Z2926 57),(R Z7319 u18 18),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z784,Z3885,Z784,Z784⟩,⟨(R u4 Z1825 4),Z5264,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 Z2532 121),Z6550,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u57 Z3118 57),Z7452,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨Z35,Z3300,(R Z7597 u85 85),Z35⟩,⟨Z1164,Z4384,Z1164,Z1164⟩,⟨(R u57 Z2080 57),Z5606,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2690,Z7128,Z2690,Z2690⟩⟩,⟨⟨Z481,Z3568,Z7806,Z481⟩,⟨(R u27 Z1397 27),Z4620,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2271 108),Z5767,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2841,(R Z7223 u85 85),Z2841,Z2841⟩⟩,⟨⟨(R u30 Z683 30),Z3762,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1590 91),Z5028,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2427,Z6218,Z2427,Z2427⟩,⟨(R u121 Z2944 121),Z7365,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z815,Z4096,Z815,Z815⟩,⟨(R Z1867 u68 68),Z5367,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2583,Z6624,Z2583,Z2583⟩,⟨(R u30 Z3174 30),Z7476,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3321,(R Z7621 u85 85),(R u65 Z127 65)⟩,⟨(R u88 Z1238 88),Z4452,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R Z2143 u44 44),Z5652,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u101 Z2732 101),Z7149,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z511,Z3614,Z7837,Z511⟩,⟨(R u91 Z1430 91),Z4671,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2310 101),Z5785,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2867,Z7270,Z2867,Z2867⟩⟩,⟨⟨Z726,Z3814,Z726,Z726⟩,⟨(R Z1655 u94 94),Z5115,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2451,Z6320,Z2451,Z2451⟩,⟨(R u121 Z2976 121),Z7389,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z920,Z4172,Z920,Z920⟩,⟨(R u101 Z1898 101),Z5402,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2627,Z7044,Z2627,Z2627⟩,⟨Z3211,(R (R Z7496 u18 18) u85 85),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),Z3415,Z7743,(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4508,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2193 u44 44),Z5702,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2776,(R Z7175 u85 85),Z2776,Z2776⟩⟩,⟨⟨Z566,Z3663,Z566,Z566⟩,⟨(R u30 Z1507 30),Z4720,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2351,Z5848,Z2351,Z2351⟩,⟨Z2893,Z7297,Z2893,Z2893⟩⟩,⟨⟨Z764,Z3841,Z764,Z764⟩,⟨(R Z1761 u102 102),Z5233,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u108 Z2472 108),(R Z6386 u18 18),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3052,(R Z7410 u18 18),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z967 91),Z4244,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1970 37),Z5452,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2654,Z7065,Z2654,Z2654⟩,⟨Z3262,(R Z7536 u18 18),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3282,(R Z7563 u18 18),(R u1 Z17 1)⟩,⟨Z1065,Z4332,Z1065,Z1065⟩,⟨(R u8 Z2030 8),Z5570,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2678,(R Z7091 u18 18),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z408 1),Z3515,Z7774,(R u1 Z408 1)⟩,⟨(R u91 Z1383 91),Z4576,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2259 108),Z5742,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z2813,(R Z7206 u18 18),Z2813,Z2813⟩⟩,⟨⟨(R Z665 u69 69),Z3745,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1560 27),Z5000,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2388,Z6102,Z2388,Z2388⟩,⟨(R u121 Z2932 121),(R Z7326 u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z789,Z3930,Z789,Z789⟩,⟨(R u4 Z1834 4),Z5292,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2553,Z6572,Z2553,Z2553⟩,⟨(R u121 Z3138 121),Z7457,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3304,(R Z7602 u85 85),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u88 Z1182 88),Z4400,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u121 Z2106 121),Z5625,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2694,Z7133,Z2694,Z2694⟩⟩,⟨⟨Z492,Z3574,Z7810,Z492⟩,⟨(R u27 Z1401 27),Z4636,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2275 108),Z5773,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z2853,Z7248,Z2853,Z2853⟩⟩,⟨⟨Z698,Z3778,Z698,Z698⟩,⟨(R u91 Z1597 91),Z5041,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2432,Z6262,Z2432,Z2432⟩,⟨(R u57 Z2948 57),Z7371,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z824 u72 72),Z4112,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u37 Z1877 37),Z5371,(R u37 Z1877 37),(R u37 Z1877 37)⟩,⟨Z2590,Z6676,Z2590,Z2590⟩,⟨Z3187,Z7480,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z3337,(R Z7625 u85 85),(R u8 (R u4 Z146 4) 8)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z4468,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u108 Z2154 108),Z5665,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R Z2748 u85 85),Z7160,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u27 Z531 27),Z3620,Z7842,(R u27 Z531 27)⟩,⟨(R u30 Z1455 30),Z4684,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u101 Z2317 101),Z5804,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2876,Z7280,Z2876,Z2876⟩⟩,⟨⟨Z735,Z3820,Z735,Z735⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5134,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2458 u44 44),Z6340,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨(R u121 Z2980 121),Z7394,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z927,Z4188,Z927,Z927⟩,⟨(R u37 Z1906 37),Z5406,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2641,Z7049,Z2641,Z2641⟩,⟨Z3234,(R (R Z7500 u18 18) u85 85),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3432,Z7754,(R u8 Z308 8)⟩,⟨(R Z1331 u18 18),Z4524,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u108 Z2198 108),Z5707,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2781,Z7184,Z2781,Z2781⟩⟩,⟨⟨(R Z588 u44 44),Z3670,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u30 Z1511 30),Z4909,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2355,Z5852,Z2355,Z2355⟩,⟨(R u88 Z2898 88),Z7303,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z770,Z3860,Z770,Z770⟩,⟨Z1787,Z5243,Z1787,Z1787⟩,⟨Z2476,(R Z6398 u18 18),Z2476,Z2476⟩,⟨(R Z3076 u44 44),(R Z7418 u85 85),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u91 Z980 91),Z4260,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1974 37),Z5472,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2658,(R Z7069 u85 85),Z2658,Z2658⟩,⟨Z3266,(R Z7541 u18 18),Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3288,(R Z7588 u85 85),(R u65 Z22 65)⟩,⟨Z1095,Z4348,Z1095,Z1095⟩,⟨Z2054,Z5587,Z2054,Z2054⟩,⟨Z2682,(R Z7097 u85 85),Z2682,Z2682⟩⟩,⟨⟨(R u65 Z443 65),Z3522,Z7785,(R u65 Z443 65)⟩,⟨(R u91 Z1388 91),Z4588,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2263 108),Z5747,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z2827,(R Z7211 u18 18),Z2827,Z2827⟩⟩,⟨⟨(R Z670 u69 69),Z3750,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1570 27),Z5006,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2401,Z6112,Z2401,Z2401⟩,⟨(R u121 Z2936 121),(R Z7330 u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z796,Z4064,Z796,Z796⟩,⟨Z1847,Z5297,Z1847,Z1847⟩,⟨Z2568,Z6592,Z2568,Z2568⟩,⟨(R u121 Z3149 121),Z7462,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3309,(R Z7607 u85 85),(R u65 Z70 65)⟩,⟨Z1194,Z4420,Z1194,Z1194⟩,⟨Z2134,Z5635,Z2134,Z2134⟩,⟨Z2699,Z7137,Z2699,Z2699⟩⟩,⟨⟨Z501,Z3579,Z7814,Z501⟩,⟨(R u91 Z1422 91),Z4652,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2284 37),Z5777,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2857,Z7257,Z2857,Z2857⟩⟩,⟨⟨(R u70 Z706 70),Z3786,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1625,Z5051,Z1625,Z1625⟩,⟨Z2437,(R Z6294 u18 18),Z2437,Z2437⟩,⟨(R u57 Z2952 57),Z7375,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z828 u72 72),Z4132,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 Z1881 37),Z5378,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2594,Z6700,Z2594,Z2594⟩,⟨Z3198,Z7485,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3353,(R Z7632 u85 85),(R u8 (R u4 Z160 4) 8)⟩,⟨(R u88 (R Z1253 u72 72) 88),Z4484,(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨(R u108 Z2158 108),Z5684,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2760,Z7164,Z2760,Z2760⟩⟩,⟨⟨(R u91 Z546 91),Z3637,Z7847,(R u91 Z546 91)⟩,⟨(R Z1496 u94 94),Z4692,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2329,Z5826,Z2329,Z2329⟩,⟨(R Z2885 u24 24),Z7285,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z753,Z3824,Z753,Z753⟩,⟨Z1712,Z5151,Z1712,Z1712⟩,⟨Z2464,(R Z6364 u18 18),Z2464,Z2464⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7401 u18 18),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z933,Z4208,Z933,Z933⟩,⟨(R u37 Z1911 37),Z5413,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2646,Z7053,Z2646,Z2646⟩,⟨Z3246,(R Z7526 u18 18),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z343,Z3439,Z7758,Z343⟩,⟨(R Z1355 u94 94),Z4536,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2207,Z5714,Z2207,Z2207⟩,⟨Z2792,(R Z7188 u18 18),Z2792,Z2792⟩⟩,⟨⟨Z603,Z3692,Z603,Z603⟩,⟨(R u30 Z1515 30),Z4915,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2365,Z5857,Z2365,Z2365⟩,⟨(R u88 Z2903 88),(R Z7310 u18 18),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z774,Z3864,Z774,Z774⟩,⟨Z1814,Z5251,Z1814,Z1814⟩,⟨(R u108 Z2480 108),(R Z6428 u85 85),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨(R u108 Z3095 108),(R Z7422 u85 85),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R u4 Z999 4),Z4276,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R u101 Z1988 101),Z5505,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2662,Z7076,Z2662,Z2662⟩,⟨Z3270,(R Z7545 u18 18),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3294,(R Z7593 u85 85),(R u65 Z27 65)⟩,⟨(R u88 (R u70 Z1137 70) 88),Z4368,(R u88 (R u70 Z1137 70) 88),(R u88 (R u70 Z1137 70) 88)⟩,⟨(R (R Z2061 u72 72) u102 102),Z5596,(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,⟨Z2686,(R Z7103 u85 85),Z2686,Z2686⟩⟩,⟨⟨Z472,Z3539,Z7795,Z472⟩,⟨(R u91 Z1392 91),Z4604,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2267 108),Z5751,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z2834,(R Z7217 u85 85),Z2834,Z2834⟩⟩,⟨⟨Z675,Z3756,Z675,Z675⟩,⟨(R u91 Z1580 91),Z5016,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2407,Z6146,Z2407,Z2407⟩,⟨(R u121 Z2940 121),Z7358,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z806,Z4080,Z806,Z806⟩,⟨(R u108 Z1855 108),Z5312,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2579,Z6614,Z2579,Z2579⟩,⟨(R u30 Z3167 30),Z7466,(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3314,(R Z7611 u85 85),(R u1 Z101 1)⟩,⟨(R u88 Z1231 88),Z4436,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R Z2138 u44 44),Z5641,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u37 Z2712 37),Z7144,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z507,Z3603,Z7833,Z507⟩,⟨(R u91 Z1426 91),Z4665,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2294 37),Z5781,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z2861,Z7266,Z2861,Z2861⟩⟩,⟨⟨(R u70 Z715 70),Z3799,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u88 Z1649 88),Z5082,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2444,Z6314,Z2444,Z2444⟩,⟨(R u57 Z2956 57),Z7385,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z849 1),Z4152,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u37 Z1888 37),Z5388,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2619,Z7038,Z2619,Z2619⟩,⟨(R Z3207 u94 94),(R (R Z7491 u18 18) u85 85),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3394,Z7738,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4496,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2168,Z5691,Z2168,Z2168⟩,⟨Z2768,Z7168,Z2768,Z2768⟩⟩,⟨⟨(R u91 Z557 91),Z3645,Z7852,(R u91 Z557 91)⟩,⟨(R u30 Z1503 30),Z4708,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2341,Z5841,Z2341,Z2341⟩,⟨(R u88 Z2889 88),Z7290,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z758,Z3833,Z758,Z758⟩,⟨Z1735,Z5159,Z1735,Z1735⟩,⟨(R u108 Z2468 108),(R Z6371 u18 18),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7406 u18 18),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u27 Z941 27),Z4228,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1960 37),Z5431,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2650,Z7060,Z2650,Z2650⟩,⟨Z3257,(R Z7530 u18 18),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3446,Z7764,(R (R Z349 u69 69) u72 72)⟩,⟨(R u27 Z1365 27),Z4552,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2251 108),Z5734,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R Z2802 u102 102),Z7194,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R Z612 u68 68),Z3713,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u30 Z1521 30),Z4950,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2374,Z5861,Z2374,Z2374⟩,⟨(R u57 Z2915 57),(R Z7315 u18 18),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z780,Z3880,Z780,Z780⟩,⟨Z1819,Z5257,Z1819,Z1819⟩,⟨(R u121 Z2516 121),Z6536,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3100,Z7448,Z3100,Z3100⟩⟩,⟨⟨Z1019,Z4292,Z1019,Z1019⟩,⟨(R u101 Z1998 101),Z5529,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2666,Z7080,Z2666,Z2666⟩,⟨Z3274,(R Z7555 u18 18),Z3274,Z3274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3279,(R Z7560 u18 18),(R u1 Z6 1)⟩,⟨(R u88 Z1033 88),Z4312,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u8 Z2021 8),Z5540,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2675,(R Z7087 u18 18),Z2675,Z2675⟩⟩,⟨⟨(R u8 Z362 8),Z3477,Z7771,(R u8 Z362 8)⟩,⟨(R u91 Z1380 91),Z4568,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2256 108),Z5739,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z2807,Z7201,Z2807,Z2807⟩⟩,⟨⟨Z645,Z3724,Z645,Z645⟩,⟨(R u27 Z1554 27),Z4989,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2381 u102 102),Z5870,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u57 Z2929 57),(R Z7322 u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u8 Z785 8),Z3886,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u4 Z1828 4),Z5265,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2541,Z6554,Z2541,Z2541⟩,⟨(R u121 Z3132 121),Z7453,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3301,(R Z7599 u85 85),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1173 u24 24),Z4388,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u121 Z2093 121),Z5607,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2691,Z7129,Z2691,Z2691⟩⟩,⟨⟨Z482,Z3569,Z7807,Z482⟩,⟨(R u27 Z1398 27),Z4624,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2272 108),Z5769,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z2843,(R Z7224 u85 85),Z2843,Z2843⟩⟩,⟨⟨Z684,Z3763,Z684,Z684⟩,⟨(R u91 Z1591 91),Z5038,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2429,(R Z6238 u18 18),Z2429,Z2429⟩,⟨(R u121 Z2945 121),Z7366,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z816,Z4100,Z816,Z816⟩,⟨(R u37 Z1873 37),Z5368,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2584,Z6658,Z2584,Z2584⟩,⟨(R u30 Z3177 30),Z7477,(R u30 Z3177 30),(R u30 Z3177 30)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3325,(R Z7622 u85 85),(R u65 Z129 65)⟩,⟨(R u88 Z1240 88),Z4456,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u108 Z2144 108),Z5656,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u101 Z2734 101),Z7150,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z512,Z3616,Z7839,Z512⟩,⟨Z1446,Z4672,Z1446,Z1446⟩,⟨(R u101 Z2311 101),Z5787,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2870,Z7271,Z2870,Z2870⟩⟩,⟨⟨Z727,Z3816,Z727,Z727⟩,⟨Z1659,Z5116,Z1659,Z1659⟩,⟨Z2455,Z6332,Z2455,Z2455⟩,⟨(R u121 Z2977 121),Z7390,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z922,Z4176,Z922,Z922⟩,⟨(R u101 Z1899 101),Z5403,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2630,Z7045,Z2630,Z2630⟩,⟨Z3219,(R (R Z7497 u18 18) u85 85),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),Z3417,Z7744,(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102)⟩,⟨Z1307,Z4512,Z1307,Z1307⟩,⟨(R Z2194 u44 44),Z5703,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2777,Z7179,Z2777,Z2777⟩⟩,⟨⟨(R u4 Z567 4),Z3665,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨(R u30 Z1508 30),Z4724,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2352,Z5849,Z2352,Z2352⟩,⟨(R u88 Z2894 88),Z7298,(R u88 Z2894 88),(R u88 Z2894 88)⟩⟩,⟨⟨Z765,Z3854,Z765,Z765⟩,⟨(R Z1763 u102 102),Z5235,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u108 Z2473 108),(R Z6388 u18 18),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨(R Z3073 u44 44),(R Z7413 u85 85),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u91 Z970 91),Z4247,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1971 37),Z5457,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2655,Z7066,Z2655,Z2655⟩,⟨Z3263,(R Z7537 u18 18),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3283,(R Z7564 u18 18),(R u1 Z18 1)⟩,⟨Z1066,Z4340,Z1066,Z1066⟩,⟨(R u8 Z2031 8),Z5571,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2679,(R Z7092 u18 18),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z411 1),Z3517,Z7775,(R u1 Z411 1)⟩,⟨(R u91 Z1384 91),Z4580,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2260 108),Z5743,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z2815,(R Z7207 u18 18),Z2815,Z2815⟩⟩,⟨⟨(R Z666 u69 69),Z3746,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1564 27),Z5001,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2389,Z6106,Z2389,Z2389⟩,⟨(R u121 Z2933 121),(R Z7327 u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4052,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u4 Z1837 4),Z5294,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2558,Z6578,Z2558,Z2558⟩,⟨(R u121 Z3142 121),Z7458,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3305,(R Z7603 u85 85),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u88 Z1183 88),Z4408,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2112,Z5629,Z2112,Z2112⟩,⟨Z2695,Z7134,Z2695,Z2695⟩⟩,⟨⟨Z495,Z3575,Z7811,Z495⟩,⟨(R u27 Z1403 27),Z4640,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2276,Z5774,Z2276,Z2276⟩,⟨Z2854,Z7249,Z2854,Z2854⟩⟩,⟨⟨(R u70 Z699 70),Z3780,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R u91 Z1598 91),Z5045,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2433,Z6264,Z2433,Z2433⟩,⟨(R u57 Z2949 57),Z7372,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z825 u72 72),Z4116,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u37 Z1878 37),Z5372,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2591,Z6680,Z2591,Z2591⟩,⟨Z3192,Z7481,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z153 4) 8),Z3339,(R Z7626 u85 85),(R u8 (R u4 Z153 4) 8)⟩,⟨(R u88 (R Z1250 u72 72) 88),Z4472,(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨(R u108 Z2155 108),Z5668,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2753,Z7161,Z2753,Z2753⟩⟩,⟨⟨Z534,Z3632,Z7844,Z534⟩,⟨(R u30 Z1456 30),Z4687,(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨(R u101 Z2320 101),Z5805,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2880,Z7282,Z2880,Z2880⟩⟩,⟨⟨Z739,Z3821,Z739,Z739⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5136,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2460 u44 44),Z6344,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨(R u121 Z2981 121),Z7395,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z930,Z4192,Z930,Z930⟩,⟨(R u37 Z1907 37),Z5408,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2642,Z7050,Z2642,Z2642⟩,⟨Z3236,(R Z7522 u18 18),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3433,Z7755,(R u8 Z309 8)⟩,⟨Z1347,Z4527,Z1347,Z1347⟩,⟨(R u108 Z2201 108),Z5710,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2786,Z7185,Z2786,Z2786⟩⟩,⟨⟨Z592,Z3689,Z592,Z592⟩,⟨(R u30 Z1512 30),Z4910,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2358,Z5853,Z2358,Z2358⟩,⟨(R u88 Z2900 88),Z7304,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z771,Z3861,Z771,Z771⟩,⟨Z1788,Z5244,Z1788,Z1788⟩,⟨Z2477,(R Z6400 u18 18),Z2477,Z2477⟩,⟨(R Z3077 u44 44),(R Z7419 u85 85),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R u91 Z982 91),Z4264,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1985 101),Z5492,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2659,Z7072,Z2659,Z2659⟩,⟨Z3267,(R Z7542 u18 18),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3291,(R Z7589 u85 85),(R u65 Z23 65)⟩,⟨(R u30 Z1104 30),Z4356,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R Z2058 u102 102),Z5591,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2683,(R Z7098 u85 85),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z450 65),Z3524,Z7788,(R u65 Z450 65)⟩,⟨(R u91 Z1389 91),Z4592,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2264 108),Z5748,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z2829,(R Z7212 u18 18),Z2829,Z2829⟩⟩,⟨⟨Z671,Z3752,Z671,Z671⟩,⟨(R u27 Z1571 27),Z5008,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2403,(R Z6114 u18 18),Z2403,Z2403⟩,⟨(R u121 Z2937 121),Z7354,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u8 Z797 8),Z4068,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u108 Z1849 108),Z5301,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2570,Z6606,Z2570,Z2570⟩,⟨(R u121 Z3150 121),Z7463,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨Z88,Z3311,(R Z7608 u85 85),Z88⟩,⟨(R Z1200 u85 85),Z4424,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2135,Z5636,Z2135,Z2135⟩,⟨Z2700,Z7140,Z2700,Z2700⟩⟩,⟨⟨Z504,Z3598,Z7815,Z504⟩,⟨(R u91 Z1423 91),Z4656,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2285 37),Z5778,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2858,Z7259,Z2858,Z2858⟩⟩,⟨⟨(R u70 Z708 70),Z3787,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R Z1631 u24 24),Z5052,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2438,(R Z6295 u18 18),Z2438,Z2438⟩,⟨(R u57 Z2953 57),Z7376,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z829 u72 72),Z4136,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u37 Z1882 37),Z5379,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2600,Z6704,Z2600,Z2600⟩,⟨Z3201,Z7486,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3382,Z7733,(R u4 Z161 4)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4487,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2160,Z5688,Z2160,Z2160⟩,⟨Z2762,Z7165,Z2762,Z2762⟩⟩,⟨⟨(R u91 Z550 91),Z3639,Z7849,(R u91 Z550 91)⟩,⟨(R (R Z1498 u85 85) u94 94),Z4696,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2330,Z5834,Z2330,Z2330⟩,⟨Z2886,Z7287,Z2886,Z2886⟩⟩,⟨⟨Z754,Z3828,Z754,Z754⟩,⟨Z1726,Z5153,Z1726,Z1726⟩,⟨Z2465,(R Z6366 u18 18),Z2465,Z2465⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7402 u18 18),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z934,Z4212,Z934,Z934⟩,⟨(R u37 Z1913 37),Z5414,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2647,(R Z7054 u18 18),Z2647,Z2647⟩,⟨Z3247,(R Z7527 u18 18),Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z346,Z3441,Z7759,Z346⟩,⟨(R Z1356 u94 94),Z4540,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2214,Z5715,Z2214,Z2214⟩,⟨Z2794,(R Z7189 u85 85),Z2794,Z2794⟩⟩,⟨⟨(R u108 Z604 108),Z3694,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u30 Z1516 30),Z4917,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2367,Z5858,Z2367,Z2367⟩,⟨(R u88 Z2904 88),(R Z7311 u18 18),(R u88 Z2904 88),(R u88 Z2904 88)⟩⟩,⟨⟨Z775,Z3866,Z775,Z775⟩,⟨Z1815,Z5252,Z1815,Z1815⟩,⟨Z2481,(R Z6432 u85 85),Z2481,Z2481⟩,⟨Z3096,Z7444,Z3096,Z3096⟩⟩,⟨⟨(R u4 Z1009 4),Z4280,(R u4 Z1009 4),(R u4 Z1009 4)⟩,⟨(R u101 Z1995 101),Z5508,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2663,Z7077,Z2663,Z2663⟩,⟨Z3271,(R Z7552 u18 18),Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3295,(R Z7594 u85 85),(R u65 Z32 65)⟩,⟨(R u70 Z1140 70),Z4372,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R (R Z2063 u72 72) u102 102),Z5600,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨Z2687,(R Z7104 u85 85),Z2687,Z2687⟩⟩,⟨⟨Z475,Z3543,Z7803,Z475⟩,⟨(R u91 Z1393 91),Z4608,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2268 108),Z5752,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z2837,(R Z7219 u85 85),Z2837,Z2837⟩⟩,⟨⟨(R u30 Z677 30),Z3757,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1584 91),Z5020,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2414,Z6154,Z2414,Z2414⟩,⟨(R u121 Z2941 121),Z7359,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z807,Z4084,Z807,Z807⟩,⟨Z1856,Z5350,Z1856,Z1856⟩,⟨Z2580,Z6618,Z2580,Z2580⟩,⟨(R u30 Z3168 30),Z7467,(R u30 Z3168 30),(R u30 Z3168 30)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3315,(R Z7618 u85 85),(R u1 Z103 1)⟩,⟨(R u88 Z1232 88),Z4440,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z2139 u44 44),Z5647,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u37 Z2714 37),Z7146,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z508,Z3604,Z7834,Z508⟩,⟨(R u91 Z1427 91),Z4667,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2296 37),Z5782,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2862,Z7267,Z2862,Z2862⟩⟩,⟨⟨(R Z720 u94 94),Z3810,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u88 Z1650 88),Z5089,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2445,Z6317,Z2445,Z2445⟩,⟨(R u121 Z2973 121),Z7386,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z852 u18 18),Z4156,(R Z852 u18 18),(R Z852 u18 18)⟩,⟨(R u101 Z1894 101),Z5399,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2621,(R Z7039 u18 18),Z2621,Z2621⟩,⟨(R Z3208 u94 94),(R (R Z7492 u18 18) u85 85),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3395,Z7739,(R u37 (R u1 Z213 1) 37)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4500,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2170,Z5694,Z2170,Z2170⟩,⟨Z2771,Z7170,Z2771,Z2771⟩⟩,⟨⟨(R u91 Z558 91),Z3649,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u30 Z1504 30),Z4712,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2343,Z5845,Z2343,Z2343⟩,⟨Z2890,Z7291,Z2890,Z2890⟩⟩,⟨⟨Z759,Z3835,Z759,Z759⟩,⟨Z1737,Z5163,Z1737,Z1737⟩,⟨Z2469,(R Z6372 u18 18),Z2469,Z2469⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7407 u18 18),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u27 Z945 27),Z4232,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1961 37),Z5432,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2651,Z7062,Z2651,Z2651⟩,⟨Z3258,(R Z7531 u18 18),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3447,Z7765,(R (R Z350 u69 69) u72 72)⟩,⟨(R u27 Z1374 27),Z4556,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2252 108),Z5735,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z2803 u102 102),Z7197,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z639,Z3716,Z639,Z639⟩,⟨(R u30 Z1524 30),Z4960,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R Z2376 u102 102),Z5862,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 Z2917 57),(R Z7316 u18 18),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z781,Z3881,Z781,Z781⟩,⟨Z1821,Z5261,Z1821,Z1821⟩,⟨(R u121 Z2519 121),Z6538,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3105,Z7449,Z3105,Z3105⟩⟩,⟨⟨(R u88 Z1022 88),Z4296,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u101 Z1999 101),Z5536,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2667,Z7081,Z2667,Z2667⟩,⟨Z3275,(R Z7556 u18 18),Z3275,Z3275⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3280,(R Z7561 u18 18),(R u1 Z15 1)⟩,⟨(R Z1039 u68 68),Z4320,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u8 Z2027 8),Z5545,(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨Z2676,(R Z7089 u18 18),Z2676,Z2676⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3508,Z7772,(R u8 (R u4 Z371 4) 8)⟩,⟨(R u91 Z1381 91),Z4572,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2257 108),Z5740,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z2810,(R (R Z7202 u18 18) u85 85),Z2810,Z2810⟩⟩,⟨⟨Z647,Z3742,Z647,Z647⟩,⟨(R u27 Z1558 27),Z4995,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2382,Z5871,Z2382,Z2382⟩,⟨(R u121 Z2930 121),(R Z7323 u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u8 Z786 8),Z3887,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1830,Z5266,Z1830,Z1830⟩,⟨Z2544,Z6558,Z2544,Z2544⟩,⟨(R u121 Z3136 121),Z7455,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3302,(R Z7600 u85 85),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u88 Z1180 88),Z4392,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u121 Z2096 121),Z5611,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2692,Z7131,Z2692,Z2692⟩⟩,⟨⟨Z484,Z3570,Z7808,Z484⟩,⟨(R u27 Z1399 27),Z4628,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2273 108),Z5770,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2845,(R Z7225 u85 85),Z2845,Z2845⟩⟩,⟨⟨(R u30 Z687 30),Z3764,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1592 91),Z5039,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2430,Z6254,Z2430,Z2430⟩,⟨Z2946,Z7367,Z2946,Z2946⟩⟩,⟨⟨Z819,Z4104,Z819,Z819⟩,⟨(R u37 Z1875 37),Z5369,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2588,Z6664,Z2588,Z2588⟩,⟨(R u30 Z3178 30),Z7478,(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3326,(R Z7623 u85 85),(R u65 Z130 65)⟩,⟨(R u88 Z1242 88),Z4460,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u108 Z2145 108),Z5660,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u101 Z2738 101),Z7151,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3617,Z7840,(R u27 Z518 27)⟩,⟨Z1447,Z4676,Z1447,Z1447⟩,⟨(R u101 Z2313 101),Z5788,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2871,Z7278,Z2871,Z2871⟩⟩,⟨⟨Z728,Z3817,Z728,Z728⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5127,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2456 u44 44),Z6334,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨(R u121 Z2978 121),Z7391,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z924,Z4180,Z924,Z924⟩,⟨(R u101 Z1901 101),Z5404,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2632,Z7047,Z2632,Z2632⟩,⟨Z3225,(R (R Z7498 u18 18) u85 85),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),Z3420,Z7745,(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨(R u30 Z1319 30),Z4516,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R Z2195 u44 44),Z5704,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z2778,Z7180,Z2778,Z2778⟩⟩,⟨⟨(R u4 Z576 4),Z3666,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨(R u30 Z1509 30),Z4728,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2353,Z5850,Z2353,Z2353⟩,⟨(R u88 Z2895 88),Z7299,(R u88 Z2895 88),(R u88 Z2895 88)⟩⟩,⟨⟨Z766,Z3858,Z766,Z766⟩,⟨Z1765,Z5241,Z1765,Z1765⟩,⟨(R u108 Z2474 108),(R Z6390 u18 18),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3074,(R Z7415 u85 85),Z3074,Z3074⟩⟩,⟨⟨(R u91 Z971 91),Z4248,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1972 37),Z5462,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2656,Z7067,Z2656,Z2656⟩,⟨Z3264,(R Z7538 u18 18),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3284,(R Z7565 u18 18),(R u65 Z19 65)⟩,⟨Z1067,Z4343,Z1067,Z1067⟩,⟨Z2032,Z5575,Z2032,Z2032⟩,⟨Z2680,(R Z7093 u18 18),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z434 65),Z3519,Z7782,(R u65 Z434 65)⟩,⟨(R u91 Z1385 91),Z4581,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2261 108),Z5744,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z2819,(R Z7209 u18 18),Z2819,Z2819⟩⟩,⟨⟨(R Z668 u69 69),Z3747,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1565 27),Z5004,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2392,Z6109,Z2392,Z2392⟩,⟨(R u121 Z2934 121),(R Z7328 u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u8 Z794 8),Z4056,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1845,Z5295,Z1845,Z1845⟩,⟨(R Z2563 u18 18),Z6584,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨(R u121 Z3143 121),Z7459,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3306,(R Z7604 u85 85),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u88 Z1184 88),Z4412,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2117,Z5631,Z2117,Z2117⟩,⟨Z2696,Z7135,Z2696,Z2696⟩⟩,⟨⟨Z497,Z3577,Z7812,Z497⟩,⟨(R u27 Z1404 27),Z4644,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2278 37),Z5775,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2855,Z7251,Z2855,Z2855⟩⟩,⟨⟨Z701,Z3783,Z701,Z701⟩,⟨Z1606,Z5048,Z1606,Z1606⟩,⟨Z2434,Z6288,Z2434,Z2434⟩,⟨(R u57 Z2950 57),Z7373,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z826,Z4120,Z826,Z826⟩,⟨(R u37 Z1879 37),Z5376,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2592,Z6694,Z2592,Z2592⟩,⟨Z3195,Z7482,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3341,(R Z7629 u85 85),(R u8 (R u4 Z158 4) 8)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z4476,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u108 Z2156 108),Z5670,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2755,Z7162,Z2755,Z2755⟩⟩,⟨⟨(R u91 Z541 91),Z3633,Z7845,(R u91 Z541 91)⟩,⟨(R (R Z1494 u85 85) u94 94),Z4688,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u101 Z2322 101),Z5813,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z2881 u24 24),Z7283,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z749,Z3822,Z749,Z749⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5141,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u108 Z2462 108),(R (R Z6350 u18 18) u85 85),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨(R u121 Z2982 121),Z7397,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z931,Z4200,Z931,Z931⟩,⟨(R u37 Z1908 37),Z5409,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2644,Z7051,Z2644,Z2644⟩,⟨Z3239,(R Z7523 u18 18),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3434,Z7756,(R u8 Z310 8)⟩,⟨Z1349,Z4528,Z1349,Z1349⟩,⟨(R u108 Z2203 108),Z5711,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z2788,Z7186,Z2788,Z2788⟩⟩,⟨⟨(R u108 Z595 108),Z3690,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u30 Z1513 30),Z4911,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2359,Z5854,Z2359,Z2359⟩,⟨(R u88 Z2901 88),Z7305,(R u88 Z2901 88),(R u88 Z2901 88)⟩⟩,⟨⟨Z772,Z3862,Z772,Z772⟩,⟨Z1812,Z5245,Z1812,Z1812⟩,⟨(R u108 Z2478 108),(R Z6410 u85 85),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨(R u108 Z3092 108),(R Z7420 u85 85),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z985,Z4268,Z985,Z985⟩,⟨(R u101 Z1986 101),Z5493,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2660,Z7073,Z2660,Z2660⟩,⟨Z3268,(R Z7543 u18 18),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3292,(R Z7591 u85 85),(R u65 Z25 65)⟩,⟨(R u88 (R u70 Z1133 70) 88),Z4360,(R u88 (R u70 Z1133 70) 88),(R u88 (R u70 Z1133 70) 88)⟩,⟨(R (R Z2059 u72 72) u102 102),Z5594,(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨Z2684,(R Z7099 u85 85),Z2684,Z2684⟩⟩,⟨⟨Z455,Z3525,Z7789,Z455⟩,⟨(R u91 Z1390 91),Z4596,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2265 108),Z5749,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z2830,(R Z7213 u18 18),Z2830,Z2830⟩⟩,⟨⟨Z672,Z3754,Z672,Z672⟩,⟨(R u27 Z1572 27),Z5010,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2404,(R Z6118 u85 85),Z2404,Z2404⟩,⟨(R u121 Z2938 121),Z7356,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z800,Z4072,Z800,Z800⟩,⟨Z1850,Z5308,Z1850,Z1850⟩,⟨Z2573,Z6610,Z2573,Z2573⟩,⟨Z3155,Z7464,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3312,(R Z7609 u85 85),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u88 Z1228 88),Z4428,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2136,Z5637,Z2136,Z2136⟩,⟨(R u37 Z2703 37),Z7141,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z505,Z3599,Z7816,Z505⟩,⟨(R u91 Z1424 91),Z4660,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2290 37),Z5779,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2859,Z7261,Z2859,Z2859⟩⟩,⟨⟨Z710,Z3789,Z710,Z710⟩,⟨(R u88 Z1640 88),Z5053,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2439,(R Z6296 u18 18),Z2439,Z2439⟩,⟨(R u57 Z2954 57),Z7383,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z830,Z4140,Z830,Z830⟩,⟨(R u37 Z1883 37),Z5380,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2613,Z6708,Z2613,Z2613⟩,⟨Z3205,Z7487,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3384,Z7735,(R u4 Z165 4)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4488,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2161,Z5689,Z2161,Z2161⟩,⟨Z2764,Z7166,Z2764,Z2764⟩⟩,⟨⟨(R u91 Z554 91),Z3642,Z7850,(R u91 Z554 91)⟩,⟨(R u30 Z1501 30),Z4700,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2332,Z5839,Z2332,Z2332⟩,⟨Z2887,Z7288,Z2887,Z2887⟩⟩,⟨⟨Z755,Z3829,Z755,Z755⟩,⟨Z1733,Z5155,Z1733,Z1733⟩,⟨(R u108 Z2466 108),(R Z6369 u18 18),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7403 u18 18),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z935,Z4216,Z935,Z935⟩,⟨Z1958,Z5415,Z1958,Z1958⟩,⟨Z2648,(R Z7055 u85 85),Z2648,Z2648⟩,⟨Z3251,(R Z7528 u18 18),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3443,Z7761,(R (R Z347 u69 69) u72 72)⟩,⟨Z1357,Z4544,Z1357,Z1357⟩,⟨Z2222,Z5716,Z2222,Z2222⟩,⟨Z2797,Z7192,Z2797,Z2797⟩⟩,⟨⟨(R u108 Z607 108),Z3708,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u30 Z1517 30),Z4931,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2368,Z5859,Z2368,Z2368⟩,⟨(R u88 Z2905 88),(R Z7312 u18 18),(R u88 Z2905 88),(R u88 Z2905 88)⟩⟩,⟨⟨Z777,Z3868,Z777,Z777⟩,⟨Z1817,Z5254,Z1817,Z1817⟩,⟨Z2485,(R Z6440 u85 85),Z2485,Z2485⟩,⟨(R u108 Z3097 108),Z7445,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R (R Z1011 u18 18) u24 24),Z4284,(R (R Z1011 u18 18) u24 24),(R (R Z1011 u18 18) u24 24)⟩,⟨(R u101 Z1996 101),Z5518,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2664,Z7078,Z2664,Z2664⟩,⟨Z3272,(R Z7553 u18 18),Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3297,(R Z7595 u85 85),(R u65 Z33 65)⟩,⟨Z1148,Z4376,Z1148,Z1148⟩,⟨(R u57 Z2067 57),Z5601,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2688,(R Z7105 u85 85),Z2688,Z2688⟩⟩,⟨⟨Z478,Z3564,Z7804,Z478⟩,⟨(R u27 Z1395 27),Z4612,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2269 108),Z5760,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2839,(R Z7221 u85 85),Z2839,Z2839⟩⟩,⟨⟨Z678,Z3759,Z678,Z678⟩,⟨(R u91 Z1585 91),Z5024,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2415,Z6158,Z2415,Z2415⟩,⟨(R u121 Z2942 121),Z7360,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z809,Z4088,Z809,Z809⟩,⟨(R u108 Z1858 108),Z5361,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2581,Z6621,Z2581,Z2581⟩,⟨Z3172,Z7474,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3316,(R Z7619 u85 85),(R u65 Z125 65)⟩,⟨(R u88 Z1234 88),Z4444,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R Z2140 u44 44),Z5648,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u37 Z2716 37),Z7147,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z509,Z3611,Z7835,Z509⟩,⟨(R u91 Z1428 91),Z4668,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2304 101),Z5783,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2864,Z7268,Z2864,Z2864⟩⟩,⟨⟨Z724,Z3811,Z724,Z724⟩,⟨Z1651,Z5090,Z1651,Z1651⟩,⟨Z2449,Z6318,Z2449,Z2449⟩,⟨(R u121 Z2974 121),Z7387,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4160,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1895 101),Z5400,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2623,(R Z7040 u85 85),Z2623,Z2623⟩,⟨(R Z3209 u94 94),(R (R Z7493 u18 18) u85 85),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),Z3412,Z7740,(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4504,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2188,Z5696,Z2188,Z2188⟩,⟨Z2774,Z7171,Z2774,Z2774⟩⟩,⟨⟨Z560,Z3651,Z560,Z560⟩,⟨(R u30 Z1505 30),Z4716,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2348,Z5846,Z2348,Z2348⟩,⟨Z2891,(R Z7293 u18 18),Z2891,Z2891⟩⟩,⟨⟨Z760,Z3839,Z760,Z760⟩,⟨(R Z1759 u102 102),Z5189,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2470,(R Z6378 u18 18),Z2470,Z2470⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7408 u18 18),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u27 Z954 27),Z4236,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1962 37),Z5441,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2652,Z7063,Z2652,Z2652⟩,⟨Z3259,(R Z7533 u18 18),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3449,Z7766,(R Z352 u69 69)⟩,⟨(R u27 Z1377 27),Z4560,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2253 108),Z5736,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R Z2804 u102 102),Z7198,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z640,Z3718,Z640,Z640⟩,⟨(R u30 Z1525 30),Z4985,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R Z2377 u102 102),Z5863,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 Z2918 57),(R Z7317 u18 18),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u8 Z782 8),Z3883,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u4 Z1822 4),Z5262,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 Z2525 121),Z6539,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u57 Z3106 57),Z7450,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u88 Z1026 88),Z4300,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u101 Z2000 101),Z5537,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2668,(R (R Z7082 u18 18) u85 85),Z2668,Z2668⟩,⟨Z3276,(R Z7557 u18 18),Z3276,Z3276⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34164 ok34164)
