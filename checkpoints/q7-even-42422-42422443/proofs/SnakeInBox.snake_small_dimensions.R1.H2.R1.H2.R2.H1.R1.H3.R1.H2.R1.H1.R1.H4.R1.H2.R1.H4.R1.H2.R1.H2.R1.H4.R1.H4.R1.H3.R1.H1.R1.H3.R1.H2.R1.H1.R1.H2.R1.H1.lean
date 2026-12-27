import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s32845 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 114852675792889672658288700) (lf 8781343814799604269076) (lf 155653)) (node (lf 1008911880453079196) (lf 1080949681804935196) (lf 999920069864292440) (lf 1008911880453079196)) (node (lf 139100906021037) (lf 9297942731852075089960) (lf 139100906021037) (lf 139100906021037)) (node (lf 9298154428528259072156) (lf 1112492472791433248) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 2080497671) (lf 141304358772929) (lf 7674737332057157451802) (lf 2080497671)) (node (lf 6789194545579406164104) (lf 1116998270033264704) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9445602264933595545760) (lf 9297969756748374245422) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15504023779) (lf 999920075568562268) (lf 15504023779) (lf 15504023779))) (node (node (lf 14429642887) (lf 3359023) (lf 792723700276658212) (lf 14429642887)) (node (lf 7583703087) (lf 8486258964412544385052) (lf 7583703087) (lf 7583703087)) (node (lf 1712333) (lf 9371909865326282195008) (lf 1712333) (lf 1712333)) (node (lf 9298240007368015970476) (lf 846751502642413576) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 121506572230805) (lf 3260781) (lf 7674737344151785357360) (lf 121506572230805)) (node (lf 2023575) (lf 9371909845535072895004) (lf 2023575) (lf 2023575)) (node (lf 122609976533143) (lf 9298276032309361573990) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859795) (lf 846766893925957646) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1335431) (lf 9445872513899808129212) (lf 103364025614356) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 1134993976845107230) (lf 130856648556636) (lf 88255274414894044026257412)) (node (lf 9298010295745849426076) (lf 8265105207707556298792) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140202833862815) (lf 1112503468176310308) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 663585) (lf 9482761497348356702400) (lf 122056126218266) (lf 663585)) (node (lf 33538393350187) (lf 1135030260728823904) (lf 33538393350187) (lf 33538393350187)) (node (lf 56630687899719) (lf 8265105211006091182126) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099008066820260004) (lf 990866690986328072) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 101715094446217) (lf 3408193) (lf 9445669804630327558180) (lf 101715094446217)) (node (lf 132504104607917) (lf 9297933718055750565916) (lf 132504104607917) (lf 132504104607917)) (node (lf 14027448519) (lf 8265105225299742343240) (lf 14027448519) (lf 14027448519)) (node (lf 140203907735727) (lf 1071931485487562760) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 52229017165839) (lf 3473785) (lf 8707854091473201627184) (lf 52229017165839)) (node (lf 12953526425) (lf 9372026939125384740892) (lf 12953526425) (lf 12953526425)) (node (lf 66526963769429) (lf 1153057303420731400) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712114389) (lf 130849266024462) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1105927) (lf 9445881521099733975230) (lf 129752305074196) (lf 1105927)) (node (lf 8412490009117514285188) (lf 954857688331354156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325103) (lf 8264979109117012951084) (lf 12819325103) (lf 12819325103)) (node (lf 70925010329681) (lf 990888681219186736) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 83417800140907063963435012) (lf 3162383) (lf 7674638256163890004000) (lf 83417800140907063963435012)) (node (lf 103915728511141) (lf 7896107267041817853976) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933166964745) (lf 8265006138411358617658) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040960235) (lf 8117261021547782684680) (lf 16040960235) (lf 16040960235))) (node (node (lf 10404369013426366930962) (lf 3293515) (lf 990888681219162154) (lf 10404369013426366930962)) (node (lf 93091568025198314593337364) (lf 8264952078723155656732) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353741) (lf 9150548947436481200212) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577380161132323012656) (lf 990873288056143886) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 999903581619609750) (lf 3506559) (lf 130854501072956) (lf 999903581619609750)) (node (lf 9224227824150620029082) (lf 9371720695450234617886) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967087323) (lf 5905997838) (lf 14967087323) (lf 14967087323)) (node (lf 2039929) (lf 936857579513495566) (lf 2039929) (lf 2039929)))) (node (node (node (lf 110511187370119) (lf 70926889590849) (lf 846761396367867930) (lf 110511187370119)) (node (lf 8486285992611741450374) (lf 1144009972192886830) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691421857) (lf 9298122878036193493036) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025212113) (lf 13289021510) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 7822230220957885309074) (lf 3326235) (lf 999887084515426336) (lf 7822230220957885309074)) (node (lf 91277957943850287122169894) (lf 6420178592157042720796) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1794253) (lf 9150593969139103825978) (lf 1794253) (lf 1794253)) (node (lf 110016824881924623227781164) (lf 8707601867903835865096) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 4093878299) (lf 3342685) (lf 122052099637290) (lf 4093878299)) (node (lf 516135) (lf 8265042150715703230492) (lf 516135) (lf 516135)) (node (lf 1744981) (lf 9298167937122211463254) (lf 1744981) (lf 1744981)) (node (lf 1153054011597390000) (lf 10334978062) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 4362346521) (lf 1116976279800709144) (lf 9445804931310846591046) (lf 4362346521)) (node (lf 68723839311925) (lf 9298194927933650157598) (lf 68723839311925) (lf 68723839311925)) (node (lf 105181121531399715726983244) (lf 806229005626982420) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16980599003) (lf 999920069864292366) (lf 16980599003) (lf 16980599003))))) (node (node (node (node (lf 286727) (lf 139105067180221) (lf 8191075026037589147668) (lf 286727)) (node (lf 2885984291) (lf 756691608145297438) (lf 1153042459476590680) (lf 2885984291)) (node (lf 139101174472885) (lf 8855274917277769089064) (lf 139101174472885) (lf 139101174472885)) (node (lf 69825498701911) (lf 990890335050367008) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 122889) (lf 141304224686305) (lf 8117504225823265783834) (lf 122889)) (node (lf 828759099802173576) (lf 1117002668079775816) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 581699) (lf 9297996778346138517550) (lf 581699) (lf 581699)) (node (lf 15504007331) (lf 14899634270) (lf 15504007331) (lf 15504007331))) (node (node (lf 48930482233365) (lf 3424565) (lf 8781442902787499622436) (lf 48930482233365)) (node (lf 7583703085) (lf 9371702679952213475356) (lf 7583703085) (lf 7583703085)) (node (lf 1941709) (lf 9371954901322555981888) (lf 1941709) (lf 1941709)) (node (lf 62129856929895) (lf 8191246156226359771144) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 121508719763613) (lf 3285391) (lf 936845485422542896) (lf 121508719763613)) (node (lf 3825639449) (lf 9150593952646429409308) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568553853078) (lf 9372081028500401651824) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007157) (lf 990882084149297166) (lf 2007157) (lf 2007157)))) (node (node (node (lf 729663413244969092) (lf 70927023726687) (lf 936830092259754004) (lf 729663413244969092)) (node (lf 99517413499043) (lf 837761898996252712) (lf 130856782774366) (lf 99517413499043)) (node (lf 4362592303) (lf 9298239969427482083368) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918371161194654) (lf 98418102239274) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 1812111379) (lf 3293443) (lf 738678302637850656) (lf 1812111379)) (node (lf 3020251173) (lf 1135039056821846128) (lf 3020251173) (lf 3020251173)) (node (lf 98531217821735768159698950) (lf 9298194936729743179822) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526599) (lf 5682263782215928414216) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 828750302635278484) (lf 3522881) (lf 1071946878650351652) (lf 828750302635278484)) (node (lf 1080969475564880044) (lf 7822203199355556839452) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16040714439) (lf 9371909869724328706120) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762365821102) (lf 9445732839631948070920) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 86441664369572614550798350) (lf 3219847) (lf 129754184122416) (lf 86441664369572614550798350)) (node (lf 16711622809) (lf 6420223629252828135454) (lf 16711622809) (lf 16711622809)) (node (lf 66526426865689) (lf 135800423710734) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980549813) (lf 936845484885409806) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 10134560903) (lf 70927023841401) (lf 6051252716781923729434) (lf 10134560903)) (node (lf 1368103) (lf 1080958477897957420) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 8855301941074556616748) (lf 17114325167) (lf 17114325167)) (node (lf 70925010313305) (lf 1112511165563125808) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 83418980840616371656237060) (lf 3178773) (lf 96767761055776) (lf 83418980840616371656237060)) (node (lf 103365905588388) (lf 9371846792941266337816) (lf 103365905588388) (lf 103365905588388)) (node (lf 14027399305) (lf 9371846811632964010042) (lf 14027399305) (lf 14027399305)) (node (lf 16846282987) (lf 9445426594857286320136) (lf 16846282987) (lf 16846282987))) (node (node (lf 6862900449933387776138) (lf 3244369) (lf 1071953475719790634) (lf 6862900449933387776138)) (node (lf 101716973625493) (lf 7084387479601361141788) (lf 101716973625493) (lf 101716973625493)) (node (lf 1080978823360118984) (lf 9298185950421209350228) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192107185) (lf 1071938082556772366) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 35736342749213) (lf 123154631229507) (lf 8191291226307494019142) (lf 35736342749213)) (node (lf 35738222026805) (lf 9150422816960100646942) (lf 35738222026805) (lf 35738222026805)) (node (lf 14967070931) (lf 120958292295694) (lf 14967070931) (lf 14967070931)) (node (lf 13872496543863466033208) (lf 1062958370958917646) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 110512261243017) (lf 70926621089889) (lf 6936768489915630878746) (lf 110512261243017)) (node (lf 10920724719606218145828) (lf 864793392365174842) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 141300197744801) (lf 9298167914032467279916) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025113761) (lf 1112510068198965328) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1237015) (lf 3178789) (lf 120957017227296) (lf 1237015)) (node (lf 1071961176731410598) (lf 8264852999531353325596) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1925327) (lf 9150666026733141884986) (lf 1925327) (lf 1925327)) (node (lf 139104127639781) (lf 74772696612872) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 51129505521685) (lf 3277151) (lf 140746079010858) (lf 51129505521685)) (node (lf 1564857) (lf 9298059818845317169180) (lf 1564857) (lf 1564857)) (node (lf 121510330785941) (lf 9372026971011221946454) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023669) (lf 792721498568917006) (lf 2023669) (lf 2023669))) (node (node (lf 88521357631641) (lf 756690508633669660) (lf 1062963868517204048) (lf 88521357631641)) (node (lf 33538661785629) (lf 9372062969021915398174) (lf 33538661785629) (lf 33538661785629)) (node (lf 105181121517887267174711324) (lf 1153019920830693396) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 17114816699) (lf 1153043558988234766) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 548899) (lf 141304224653501) (lf 9932455956) (lf 548899)) (node (lf 15235080355) (lf 837756401438113822) (lf 1153043558988234840) (lf 15235080355)) (node (lf 103915996946589) (lf 9371846801737359360040) (lf 103915996946589) (lf 103915996946589)) (node (lf 105785658228184424664186958) (lf 1062947929088426016) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 3288457225) (lf 141303956250817) (lf 990876586591584282) (lf 3288457225)) (node (lf 58827831877675) (lf 1117009265149542484) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295834757) (lf 7896107279136445759534) (lf 14295834757) (lf 14295834757)) (node (lf 64328745918501) (lf 16577839214) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 84628054252200188107210772) (lf 3424567) (lf 7674737337554715590692) (lf 84628054252200188107210772)) (node (lf 97318524526761) (lf 7084324429206577840156) (lf 97318524526761) (lf 97318524526761)) (node (lf 6376005711) (lf 9298276011418640646208) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574767) (lf 936823495189987336) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 990895282853224602) (lf 3457393) (lf 8781587024572645507120) (lf 990895282853224602)) (node (lf 8120705081) (lf 9150611967044938924060) (lf 8120705081) (lf 8120705081)) (node (lf 48934106603545) (lf 98415417835528) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121131061) (lf 96760244813838) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 303109) (lf 141304358985951) (lf 999880487445659668) (lf 303109)) (node (lf 125905692598437) (lf 1080956278874701864) (lf 130857722298476) (lf 125905692598437)) (node (lf 4228341791) (lf 8855220876281263800364) (lf 4228341791) (lf 4228341791)) (node (lf 1843297) (lf 135803645329450) (lf 1843297) (lf 1843297))) (node (node (lf 10403111059) (lf 3547567) (lf 8707601881097975398432) (lf 10403111059)) (node (lf 7315234859) (lf 1144052853146370172) (lf 7315234859) (lf 7315234859)) (node (lf 1035945575865450695) (lf 7084387492795500675124) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1108016365720846502) (lf 7674512142180183867400) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1269787) (lf 3227975) (lf 122056797306916) (lf 1269787)) (node (lf 483379) (lf 8486285986010308657180) (lf 483379) (lf 483379)) (node (lf 6510223437) (lf 9371972920119112007752) (lf 6510223437) (lf 6510223437)) (node (lf 70926084202605) (lf 693635708220506126) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 122606352326811) (lf 3441021) (lf 108864268189756) (lf 122606352326811)) (node (lf 94905178124558541550665770) (lf 9150341752166807830558) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426767385) (lf 16576233486) (lf 66526426767385) (lf 66526426767385)) (node (lf 991351) (lf 11811553294) (lf 991351) (lf 991351)))) (node (node (node (lf 13356032135) (lf 70927023808625) (lf 720660608680460314) (lf 13356032135)) (node (lf 11745435815) (lf 810743599766863918) (lf 11745435815) (lf 11745435815)) (node (lf 70922862567457) (lf 9371846803936382615596) (lf 70922862567457) (lf 70922862567457)) (node (lf 70925010280529) (lf 1112518862144634928) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 99516339658901) (lf 3326229) (lf 8707709967489032486944) (lf 99516339658901)) (node (lf 1062952877965025444) (lf 9150539907251877609496) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 876621) (lf 9298113878533520130106) (lf 876621) (lf 876621)) (node (lf 62129722662957) (lf 8191075019440519381000) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 8043618172539877081226) (lf 3359063) (lf 936857579513495594) (lf 8043618172539877081226)) (node (lf 134702322458773) (lf 8412553052910864777244) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 9150666041026793046100) (lf 1728595) (lf 1728595)) (node (lf 141303419347153) (lf 84665214124046) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 4362346527) (lf 774702708119928856) (lf 999907975236354118) (lf 4362346527)) (node (lf 33539064504365) (lf 9150539910550412492830) (lf 33539064504365) (lf 33539064504365)) (node (lf 16846119067) (lf 417806) (lf 16846119067) (lf 16846119067)) (node (lf 1153058410315284664) (lf 990906273405468686) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 7379454317793297612932) (lf 141304359002353) (lf 8191147086930162090010) (lf 7379454317793297612932)) (node (lf 10920724719606218129416) (lf 1135009370007896122) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 141300197728433) (lf 9298239971626505338924) (lf 141300197728433) (lf 141300197728433)) (node (lf 141302345474209) (lf 1062963873282097232) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 10268893331) (lf 3375401) (lf 140748226822176) (lf 10268893331)) (node (lf 1450033) (lf 9297870667660967264284) (lf 1450033) (lf 1450033)) (node (lf 1925259) (lf 9372080998813587701818) (lf 1925259) (lf 1925259)) (node (lf 132507057823949) (lf 7305703361494888349704) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 4093878293) (lf 3440993) (lf 15838576682) (lf 4093878293)) (node (lf 1564851) (lf 8855392004271011168284) (lf 1564851) (lf 1564851)) (node (lf 134705007206549) (lf 9298194964217533874272) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007219) (lf 990879885126008846) (lf 2007219) (lf 2007219))) (node (node (lf 123705863954585) (lf 810733704162213916) (lf 120960238452816) (lf 123705863954585)) (node (lf 106115557187765) (lf 9150359772062875484200) (lf 106115557187765) (lf 106115557187765)) (node (lf 123709890928797) (lf 135800021516314) (lf 123709890928797) (lf 123709890928797)) (node (lf 2072701) (lf 1071986461069115406) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1204357) (lf 139104127525053) (lf 8117360107336654782484) (lf 1204357)) (node (lf 55528894341157) (lf 963857191004717086) (lf 1153051255569743960) (lf 55528894341157)) (node (lf 7084401006900703232156) (lf 8855392010868080934952) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140202833862875) (lf 1153057305031344160) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 270345) (lf 9482770506747171700928) (lf 1153006175592841242) (lf 270345)) (node (lf 10994736881380318609451) (lf 1035945571368353878) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 125358017413252) (lf 8265096203806836424750) (lf 125358017413252) (lf 125358017413252)) (node (lf 16443613413) (lf 74769609375752) (lf 16443613413) (lf 16443613413))) (node (node (lf 84122774184073) (lf 3440955) (lf 8117504231320823922724) (lf 84122774184073)) (node (lf 132503030849705) (lf 8412490002516081475612) (lf 132503030849705) (lf 132503030849705)) (node (lf 5302181903) (lf 8265096218100487585864) (lf 5302181903) (lf 5302181903)) (node (lf 140203907735787) (lf 990866690986934280) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 18144022454295) (lf 3375481) (lf 1062946276331159600) (lf 18144022454295)) (node (lf 12416622761) (lf 9298194926834138529820) (lf 12416622761) (lf 12416622761)) (node (lf 66526426882121) (lf 1112511162878771208) (lf 66526426882121) (lf 66526426882121)) (node (lf 7852564565) (lf 5905924110) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1122437) (lf 140204578824415) (lf 120956211920916) (lf 1122437)) (node (lf 125906229502117) (lf 810742500255236140) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575611) (lf 7084360466799689891884) (lf 12953575611) (lf 12953575611)) (node (lf 53332690051105) (lf 2023466) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 1220629) (lf 3244301) (lf 10737762336) (lf 1220629)) (node (lf 4094009381) (lf 9150287705672744402968) (lf 4094009381) (lf 4094009381)) (node (lf 1035945575865442438) (lf 9298023803242437673012) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1925227) (lf 6936669400828223897608) (lf 1925227) (lf 1925227))) (node (node (lf 50031738740763) (lf 3162443) (lf 9445804912619148918820) (lf 50031738740763)) (node (lf 1466515) (lf 9371729701549977747484) (lf 1466515) (lf 1466515)) (node (lf 101553901350691461298487368) (lf 9372062992111659581512) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 70926084202545) (lf 792714901499052046) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 855771900802187414) (lf 3383707) (lf 12617187388) (lf 855771900802187414)) (node (lf 138001394393243) (lf 7895981169550786134046) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241869851) (lf 108863664209934) (lf 6241869851) (lf 6241869851)) (node (lf 2040055) (lf 103359999082510) (lf 2040055) (lf 2040055)))) (node (node (node (lf 2751668233) (lf 70927023743041) (lf 8781370839695903424538) (lf 2751668233)) (node (lf 15503515811) (lf 1008901983371526190) (lf 15503515811) (lf 15503515811)) (node (lf 96718788228421268288176160) (lf 9150539918246993887276) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 106390194929471084095537184) (lf 16577429564) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 117110136316053) (lf 3195163) (lf 936836689329520672) (lf 117110136316053)) (node (lf 25841409253391) (lf 9150593950447406153752) (lf 25841409253391) (lf 25841409253391)) (node (lf 876611) (lf 9298122885732774887482) (lf 876611) (lf 876611)) (node (lf 110016824881924623630630956) (lf 6936714436824497684488) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 33537319477275) (lf 3195229) (lf 114355115524138) (lf 33537319477275)) (node (lf 9002839869819446395028) (lf 9371783744745506291740) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 9372062998708729348180) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011731837136) (lf 936833390257324046) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 35736342732825) (lf 900803497686532120) (lf 122059079008326) (lf 35736342732825)) (node (lf 68723570860077) (lf 9298122870339612098590) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057749) (lf 129754385448974) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615675) (lf 720910) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 368645) (lf 141304358969569) (lf 8117414153830718210074) (lf 368645)) (node (lf 101716705222821) (lf 963875882702389312) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197695649) (lf 9372080991117006307372) (lf 141300197695649) (lf 141300197695649)) (node (lf 1153045214564941984) (lf 1466456) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 10671546515) (lf 3195179) (lf 90165859401764) (lf 10671546515)) (node (lf 35737416622121) (lf 6862945485923151052828) (lf 35737416622121) (lf 35737416622121)) (node (lf 663629) (lf 9150485886046581620800) (lf 663629) (lf 663629)) (node (lf 139104127590573) (lf 8191147077034557440008) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 88521223397525) (lf 3424615) (lf 8117414165925346115632) (lf 88521223397525)) (node (lf 1564823) (lf 8265105201110486532124) (lf 1564823) (lf 1564823)) (node (lf 52232775721031) (lf 9298276029010826690656) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 1071944679626637326) (lf 2023603) (lf 2023603))) (node (node (lf 123708011454621) (lf 954848892238331932) (lf 129756331606096) (lf 123708011454621)) (node (lf 103916399665325) (lf 7822203205952626606120) (lf 103916399665325) (lf 103916399665325)) (node (lf 9298167940976811344076) (lf 16577151002) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70926889361469) (lf 6936669407425293664276) (lf 70926889361469) (lf 70926889361469)))))) (node (node (node (node (node (lf 286725) (lf 114852675792889672121417788) (lf 9445426601454356086804) (lf 286725)) (node (lf 1008911880453079192) (lf 1116978478823964700) (lf 14764703832) (lf 1008911880453079192)) (node (lf 139100906021021) (lf 9371729708147047514152) (lf 139100906021021) (lf 139100906021021)) (node (lf 9298167940976408625308) (lf 891811143248035872) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 3154370575) (lf 141304224751857) (lf 108861986488346) (lf 3154370575)) (node (lf 828759099802173604) (lf 1135012668542779456) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 9445602264933595480224) (lf 7084387489496965791790) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15772459235) (lf 14765416540) (lf 15772459235) (lf 15772459235))) (node (node (lf 7895918115861830975622) (lf 3440943) (lf 8117360116132747804708) (lf 7895918115861830975622)) (node (lf 3288703017) (lf 8855193845887406506012) (lf 3288703017) (lf 3288703017)) (node (lf 14832771277) (lf 8855446067257749012544) (lf 14832771277) (lf 14832771277)) (node (lf 9298226494919463764140) (lf 8117414143935113560072) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 121508719730843) (lf 3309933) (lf 891809489148756016) (lf 121508719730843)) (node (lf 9076653869361316282518) (lf 8412724189696705167388) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1108007568553951430) (lf 9372081023002843512934) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1859763) (lf 891802890870751246) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1204363) (lf 9335178535360133824700) (lf 7674737328758622568468) (lf 1204363)) (node (lf 88255274414894044227608580) (lf 1144001176099864606) (lf 140752253354076) (lf 88255274414894044227608580)) (node (lf 9298023808193998979228) (lf 9150548923247225389096) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140202699579551) (lf 12013830180) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 663601) (lf 3162371) (lf 130852219371546) (lf 663601)) (node (lf 3288703019) (lf 1135030259721961539) (lf 3288703019) (lf 3288703019)) (node (lf 98531217821735768226848834) (lf 9298167915131978907694) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892455) (lf 999873890375286792) (lf 1892455) (lf 1892455))) (node (node (lf 101715631349897) (lf 3440961) (lf 999889283538681892) (lf 101715631349897)) (node (lf 132504104607913) (lf 9371720694350722990108) (lf 132504104607913) (lf 132504104607913)) (node (lf 14966989007) (lf 8486466154184659615816) (lf 14966989007) (lf 14966989007)) (node (lf 9372026984762366017742) (lf 1152996279988191240) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 17044242358287) (lf 3506553) (lf 8781641067768174051376) (lf 17044242358287)) (node (lf 16711688377) (lf 9298275991627431346204) (lf 16711688377) (lf 16711688377)) (node (lf 53332287332377) (lf 135799618306062) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712114357) (lf 140746078633998) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1006706695) (lf 9445881518900173848766) (lf 130851816718356) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 963864887586111532) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819325087) (lf 8855274919476792344620) (lf 12819325087) (lf 12819325087)) (node (lf 53332689952801) (lf 990890336124108848) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 83418980732527781374738436) (lf 3211535) (lf 792721501253402656) (lf 83418980732527781374738436)) (node (lf 130304007577765) (lf 8265042148516679974936) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027399367) (lf 9298023806540972556346) (lf 14027399367) (lf 14027399367)) (node (lf 15906726115) (lf 8191047997842755108872) (lf 15906726115) (lf 15906726115))) (node (node (lf 87421711769747) (lf 3342667) (lf 999895880608120874) (lf 87421711769747)) (node (lf 93091568007182266614972436) (lf 8855247889082935050268) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 132506252353737) (lf 8412724220483030745172) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577380161132188794928) (lf 999880487445102606) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 999903581552459926) (lf 3539327) (lf 140750105870396) (lf 999903581552459926)) (node (lf 1126003273486450842) (lf 9297942726354516951070) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14832853203) (lf 12013207566) (lf 14832853203) (lf 14832853203)) (node (lf 13872528070710259515480) (lf 108857557303310) (lf 13872528070710259515480) (lf 13872528070710259515480)))) (node (node (node (lf 110512261111943) (lf 70926889525345) (lf 84668301262874) (lf 110512261111943)) (node (lf 1384489) (lf 1008905281906409524) (lf 1384489) (lf 1384489)) (node (lf 141300197744829) (lf 9371909854331165917228) (lf 141300197744829) (lf 141300197744829)) (node (lf 141302345490653) (lf 16577511494) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 7822230218758660702340) (lf 3490077) (lf 10738139168) (lf 7822230218758660702340)) (node (lf 131403519221927) (lf 6862900449926877265948) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925325) (lf 9298167921729048674362) (lf 1925325) (lf 1925325)) (node (lf 132507057873125) (lf 792708304429465608) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 6241361947) (lf 3162463) (lf 720938) (lf 6241361947)) (node (lf 516119) (lf 8412616103305648078876) (lf 516119) (lf 516119)) (node (lf 51133264076821) (lf 9371954913417183887446) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007733) (lf 1071941381091704846) (lf 1007733) (lf 1007733))) (node (node (lf 6509830169) (lf 1134990678310223896) (lf 990906273405534288) (lf 6509830169)) (node (lf 35738221912093) (lf 9150666011339979096094) (lf 35738221912093) (lf 35738221912093)) (node (lf 105180088500219139439820828) (lf 1112485874916261908) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16980598971) (lf 14764703758) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 548871) (lf 139105067049149) (lf 87970862596116) (lf 548871)) (node (lf 2886000675) (lf 774706006654812190) (lf 14898937944) (lf 2886000675)) (node (lf 106115557073053) (lf 9150422822457658785832) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332690001951) (lf 1112510064977739808) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 270351) (lf 141304224686273) (lf 8191291202118238208026) (lf 270351)) (node (lf 828759099802157192) (lf 1135017066589290568) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 15369609417) (lf 8855301942174068244526) (lf 15369609417) (lf 15369609417)) (node (lf 1053968771944571042) (lf 16577708126) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 48929945329673) (lf 3473717) (lf 103365099356196) (lf 48929945329673)) (node (lf 4362477609) (lf 6420241642551826022428) (lf 4362477609) (lf 4362477609)) (node (lf 15906611405) (lf 9150666030031676768320) (lf 15906611405) (lf 15906611405)) (node (lf 69826572574827) (lf 108860778528776) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 121508719730837) (lf 3309935) (lf 8117504237917893689392) (lf 121508719730837)) (node (lf 8120639541) (lf 9298167905236374257692) (lf 8120639541) (lf 8120639541)) (node (lf 9076798001593970114710) (lf 9372081032898448162936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389599349) (lf 11006148622) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 73733) (lf 115457138711704186634747966) (lf 8191291198819703324692) (lf 73733)) (node (lf 125905692565667) (lf 900812293779554344) (lf 140752387571806) (lf 125905692565667)) (node (lf 4362592287) (lf 9372080988917983051816) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918371161129118) (lf 135801497583658) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 10134659219) (lf 3318163) (lf 738678305724858400) (lf 10134659219)) (node (lf 59926403964965) (lf 1144046256076603504) (lf 59926403964965) (lf 59926403964965)) (node (lf 127008023060679) (lf 9298239972726016966702) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143526567) (lf 5903624711100845686792) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 828746454143238280) (lf 3547567) (lf 1153011673150980132) (lf 828746454143238280)) (node (lf 1080969475564880040) (lf 7895990175650529263644) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16040845519) (lf 9150593976835685220424) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762097385646) (lf 129751499767816) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 86441664369572614550765582) (lf 3375485) (lf 130853695766576) (lf 86441664369572614550765582)) (node (lf 9150449853405299277976) (lf 6862945487022662680606) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 66526963769417) (lf 98417296834574) (lf 66526963769417) (lf 66526963769417)) (node (lf 16443547861) (lf 96762929217550) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11208302727) (lf 70927023841393) (lf 720660605593452570) (lf 11208302727)) (node (lf 3154452519) (lf 1116987274916986924) (lf 3154452519) (lf 3154452519)) (node (lf 17114325151) (lf 9150449846254446313516) (lf 17114325151) (lf 17114325151)) (node (lf 70925010313297) (lf 12013928496) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 99516071190675) (lf 3227925) (lf 846764696781946912) (lf 99516071190675)) (node (lf 129754184655012) (lf 7896161310237346398232) (lf 129754184655012) (lf 129754184655012)) (node (lf 114362699792520) (lf 8265096210403906191418) (lf 114362699792520) (lf 114362699792520)) (node (lf 1126030764565946594) (lf 6493974564656153624584) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 8043492070650799079562) (lf 3260753) (lf 12616957994) (lf 8043492070650799079562)) (node (lf 134702591025301) (lf 7379535384781250838556) (lf 134702591025301) (lf 134702591025301)) (node (lf 1080987069898670284) (lf 8855473099850629562452) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 141303419363537) (lf 1153002877057400846) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 2214846489) (lf 702645114081869848) (lf 114362497499206) (lf 2214846489)) (node (lf 35738222026797) (lf 9371846796239801221150) (lf 35738222026797) (lf 35738222026797)) (node (lf 16846151899) (lf 135804450734094) (lf 16846151899) (lf 16846151899)) (node (lf 13872528070710259286072) (lf 1071965570347876366) (lf 13872528070710259286072) (lf 13872528070710259286072)))) (node (node (node (lf 756688309476966532) (lf 70926621089857) (lf 7674638252865355120666) (lf 756688309476966532)) (node (lf 10920688686960707141640) (lf 1008908580441292858) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 106115557171377) (lf 9371954890327439704108) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345490593) (lf 1112511167710609488) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 2080579607) (lf 3195173) (lf 122056528871456) (lf 2080579607)) (node (lf 130853696299174) (lf 8412426952121298173980) (lf 130853696299174) (lf 130853696299174)) (node (lf 1695883) (lf 9298239979323086733370) (lf 1695883) (lf 1695883)) (node (lf 130307900350637) (lf 9127149576) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 4093911069) (lf 3318163) (lf 14764703786) (lf 4093911069)) (node (lf 1515687) (lf 9371846795140289593372) (lf 1515687) (lf 1515687)) (node (lf 14295916693) (lf 9372062999808240975958) (lf 14295916693) (lf 14295916693)) (node (lf 2056437) (lf 846764694902669326) (lf 2056437) (lf 2056437))) (node (node (lf 106113677910173) (lf 774704907143184412) (lf 1071971067906162768) (lf 106113677910173)) (node (lf 68723570810925) (lf 9372080983420424912926) (lf 68723570810925) (lf 68723570810925)) (node (lf 105181121531399715324264476) (lf 806232304564568090) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 16846250171) (lf 15838576654) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224522429) (lf 1071938082556952596) (lf 9518817198302440767492)) (node (lf 1017911383462019235) (lf 864777999202385950) (lf 15972810840) (lf 1017911383462019235)) (node (lf 139100905971885) (lf 7896161319033439420456) (lf 139100905971885) (lf 139100905971885)) (node (lf 105784551419033653416149022) (lf 1112518861070893088) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 5435940873) (lf 141303956119745) (lf 999883785980543002) (lf 5435940873)) (node (lf 32438747488291) (lf 1135023663659057236) (lf 32438747488291) (lf 32438747488291)) (node (lf 15369674957) (lf 8265042160611307880494) (lf 15369674957) (lf 15369674957)) (node (lf 15906676963) (lf 17181892736) (lf 15906676963) (lf 15906676963))) (node (node (lf 84628054252200188107210760) (lf 3522871) (lf 108862657576996) (lf 84628054252200188107210760)) (node (lf 106114751783085) (lf 7379472334386467536924) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449747535) (lf 9372062987713613070400) (lf 7449747535) (lf 7449747535)) (node (lf 69826438324327) (lf 8191291192222633558024) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 990895282651873428) (lf 3482023) (lf 990888681219489840) (lf 990895282651873428)) (node (lf 8120639529) (lf 9298185919634883772444) (lf 8120639529) (lf 8120639529)) (node (lf 53332287348809) (lf 806241099449761800) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389566565) (lf 103358119886862) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 2483200005) (lf 141304358887647) (lf 9932832788) (lf 2483200005)) (node (lf 99517145063557) (lf 1116985075893731368) (lf 140753327095916) (lf 99517145063557)) (node (lf 8523341883) (lf 9150368781461153497132) (lf 8523341883) (lf 8523341883)) (node (lf 53332690051161) (lf 16576610346) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 14161207443) (lf 3383707) (lf 846764694902751264) (lf 14161207443)) (node (lf 3288703013) (lf 6346382606463792283672) (lf 3288703013) (lf 3288703013)) (node (lf 963883583378350214) (lf 8264979113515059462196) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1108012517094375590) (lf 666607517547266056) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 32437673631771) (lf 3260743) (lf 129753378816036) (lf 32437673631771)) (node (lf 1482931) (lf 8855220867485170778140) (lf 1482931) (lf 1482931)) (node (lf 6510223433) (lf 9150666034429723279432) (lf 6510223433) (lf 6510223433)) (node (lf 62129856946257) (lf 720657306387382286) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 122606352326807) (lf 3473789) (lf 114361826410556) (lf 122606352326807)) (node (lf 94905178124558541550665754) (lf 9297915704756752678942) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103971162662587912732344344) (lf 98418102239246) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1040503) (lf 1062946276330831886) (lf 1040503) (lf 1040503)))) (node (node (node (lf 891803995751907463) (lf 70927023808609) (lf 8117288053041151606810) (lf 891803995751907463)) (node (lf 11342766215) (lf 837765197531136046) (lf 11342766215) (lf 11342766215)) (node (lf 96716463925156082222497824) (lf 8265096202707324796972) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 53332287299617) (lf 135802303217724) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 117108525703317) (lf 3424537) (lf 8781496943784004911136) (lf 117108525703317)) (node (lf 1433647) (lf 8265105198911463276568) (lf 1433647) (lf 1433647)) (node (lf 745551) (lf 9371900854828492554298) (lf 745551) (lf 745551)) (node (lf 68727060930605) (lf 87970057289736) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1286173) (lf 3424599) (lf 13288128554) (lf 1286173)) (node (lf 6936804533563976614036) (lf 8855274910680699322396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 9298239993616737894484) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347121) (lf 792718200033984526) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 6509830175) (lf 783709907374686232) (lf 1062958370959065158) (lf 6509830175)) (node (lf 33539064504349) (lf 9298113863140357341214) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224371956933029675162) (lf 1466382) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905708437688) (lf 13959299086) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 900812294652502150) (lf 141304359002337) (lf 96767358402586) (lf 900812294652502150)) (node (lf 97318121824421) (lf 1144016569262653498) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197728417) (lf 9372026947921477763116) (lf 141300197728417) (lf 141300197728417)) (node (lf 141302345375905) (lf 1153057308252569680) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 10671562903) (lf 3424553) (lf 792723697592254500) (lf 10671562903)) (node (lf 26941189365801) (lf 9371657643955939688476) (lf 26941189365801) (lf 26941189365801)) (node (lf 1053962173398220938) (lf 7896107289032050409536) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 132507057823917) (lf 7674638242969750470664) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 6241361941) (lf 3490145) (lf 17180917802) (lf 6241361941)) (node (lf 1466535) (lf 9150539909450900865052) (lf 1466535) (lf 1466535)) (node (lf 16443416725) (lf 9150666047623862812768) (lf 16443416725) (lf 16443416725)) (node (lf 2056439) (lf 999887084514967566) (lf 2056439) (lf 2056439))) (node (node (lf 123708011454623) (lf 837755301926486044) (lf 9445723872015111913552) (lf 123708011454623)) (node (lf 106115557187757) (lf 9297933724652820332584) (lf 106115557187757) (lf 106115557187757)) (node (lf 139103322218701) (lf 990890334647713818) (lf 139103322218701) (lf 139103322218701)) (node (lf 70926889558109) (lf 1153052355081388046) (lf 70926889558109) (lf 70926889558109))))) (node (node (node (node (lf 1335429) (lf 9445872513900345131228) (lf 96766955749396) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 1008893187278503966) (lf 122060555403356) (lf 88253503491431971867082756)) (node (lf 9298023808194401697964) (lf 9150539916047970631720) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140202833862871) (lf 98417296883748) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 401417) (lf 9482770506747171569856) (lf 8191345245313766752282) (lf 401417)) (node (lf 10994736881380184383522) (lf 1144031962425442390) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 125358554284164) (lf 8855392014166615818286) (lf 125358554284164) (lf 125358554284164)) (node (lf 134706081079461) (lf 792708304429236232) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 88520954929289) (lf 3522875) (lf 8191291207615796346916) (lf 88520954929289)) (node (lf 132504104607919) (lf 8486276978811053899804) (lf 132504104607919) (lf 132504104607919)) (node (lf 7449862223) (lf 8855392028460266979400) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735783) (lf 999873890375893000) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 18144022454287) (lf 3408249) (lf 1071953475720118320) (lf 18144022454287)) (node (lf 12416622745) (lf 9371981903129110954012) (lf 12416622745) (lf 12416622745)) (node (lf 48934106505241) (lf 12013600776) (lf 48934106505241) (lf 48934106505241)) (node (lf 7852564533) (lf 122052099260430) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 11074183301) (lf 140203773386943) (lf 8781641052375011262484) (lf 11074183301)) (node (lf 125906229436549) (lf 837764098019508268) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575599) (lf 9297969755648862617644) (lf 12953575599) (lf 12953575599)) (node (lf 53332690018385) (lf 129754385449002) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 29139004497941) (lf 3260685) (lf 1062937480237760544) (lf 29139004497941)) (node (lf 59927477723173) (lf 7822194189957278826520) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646665) (lf 8855337974269622157364) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 7305604282303086018568) (lf 7449976939) (lf 7449976939))) (node (node (lf 10404224882845128286226) (lf 3195211) (lf 846773490995822634) (lf 10404224882845128286226)) (node (lf 1482805) (lf 6862999529118679597084) (lf 1482805) (lf 1482805)) (node (lf 132505178595529) (lf 9372081006510169096264) (lf 132505178595529) (lf 132505178595529)) (node (lf 70926084186193) (lf 846758097832804366) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 999887088878043286) (lf 3408255) (lf 120958896275516) (lf 999887088878043286)) (node (lf 138001528610971) (lf 8264916051025648255006) (lf 138001528610971) (lf 138001528610971)) (node (lf 6376087635) (lf 135802974158862) (lf 6376087635) (lf 6376087635)) (node (lf 2089207) (lf 990895278289027086) (lf 2089207) (lf 2089207)))) (node (node (node (lf 4899151881) (lf 70927023611969) (lf 7674584209669826576410) (lf 4899151881)) (node (lf 11745419399) (lf 1080959577409585198) (lf 11745419399) (lf 11745419399)) (node (lf 96718788228421268019740704) (lf 9298113870836938735660) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 106390194929471084095471648) (lf 1112503470458011718) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 117110136348821) (lf 3244315) (lf 8117504229121800667168) (lf 117110136348821)) (node (lf 61027123585067) (lf 9150666008041444212760) (lf 61027123585067) (lf 61027123585067)) (node (lf 876635) (lf 8412724206189379584058) (lf 876635) (lf 876635)) (node (lf 110016382146554406048989228) (lf 7674584199774221926408) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1946378261) (lf 3244381) (lf 999913472794427434) (lf 1946378261)) (node (lf 9002857884217955877012) (lf 7896071240443822080028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698602707) (lf 9372081013107238862932) (lf 14698602707) (lf 14698602707)) (node (lf 1153054011731837104) (lf 84668301131790) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 4362346525) (lf 954846693215076376) (lf 8781650087062056714310) (lf 4362346525)) (node (lf 68723570860061) (lf 9371909846634584522782) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555767837) (lf 130853897093134) (lf 53332555767837) (lf 53332555767837)) (node (lf 8523833403) (lf 129749620555790) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 368669) (lf 141304358969537) (lf 103364428267546) (lf 368669)) (node (lf 97318121808009) (lf 1008911878976176192) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197630113) (lf 6862999539014284247086) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214564843680) (lf 2023512) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 14429642899) (lf 3244331) (lf 990882084149346340) (lf 14429642899)) (node (lf 3288719401) (lf 7822176177757792567324) (lf 3288719401) (lf 3288719401)) (node (lf 7315628109) (lf 9371846814931498893376) (lf 7315628109) (lf 7315628109)) (node (lf 9298240007368016167116) (lf 96766150443016) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 103914654638235) (lf 3178861) (lf 103365904662576) (lf 103914654638235)) (node (lf 2023615) (lf 8855401011470265925660) (lf 2023615) (lf 2023615)) (node (lf 103367511432038939215151126) (lf 9372063005305799114848) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056419) (lf 1153009474127265806) (lf 2056419) (lf 2056419))) (node (node (lf 123708011454617) (lf 963856091493089308) (lf 130855843250256) (lf 123708011454617)) (node (lf 103916399665309) (lf 8264925063722461151272) (lf 103916399665309) (lf 103916399665309)) (node (lf 8265136760400524181660) (lf 98417028448288) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 68726792364093) (lf 693635712381304852) (lf 68726792364093) (lf 68726792364093)))))) (node (node (node (node (node (lf 548869) (lf 114852675792886373586534460) (lf 6493974571253223391252) (lf 548869)) (node (lf 1008911880453062808) (lf 1134992877333479452) (lf 1062970465587003480) (lf 1008911880453062808)) (node (lf 106115557138605) (lf 7822257249148155150376) (lf 106115557138605) (lf 106115557138605)) (node (lf 1826911) (lf 936847139521822752) (lf 1826911) (lf 1826911))) (node (node (lf 5301854223) (lf 141304224751841) (lf 9445624763136495632410) (lf 5301854223)) (node (lf 792726454291169416) (lf 1144019867797536832) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 9445602264933327044768) (lf 8264979110216524578862) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15369789603) (lf 16577691740) (lf 15369789603) (lf 15369789603))) (node (node (lf 1253401) (lf 3506479) (lf 96768029491236) (lf 1253401)) (node (lf 62125695672361) (lf 9150341751067296202780) (lf 62125695672361) (lf 62125695672361)) (node (lf 15906513101) (lf 9150593972437638709312) (lf 15906513101) (lf 15906513101)) (node (lf 9298240007367613317292) (lf 103363220307976) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 103914654638229) (lf 3342701) (lf 108863462883376) (lf 103914654638229)) (node (lf 1515577) (lf 8486511165991677591580) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951382) (lf 9298276037806919712880) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1728691) (lf 936838887815544846) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1335435) (lf 9445872510601273245884) (lf 108861583835156) (lf 1335435)) (node (lf 99517145063587) (lf 774711504212951080) (lf 9445804943405474496604) (lf 99517145063587)) (node (lf 1564735) (lf 9150593959243499175976) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161194702) (lf 16577232932) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 5436219425) (lf 3195139) (lf 140747824168986) (lf 5436219425)) (node (lf 59926672416811) (lf 1144037459983581280) (lf 59926672416811) (lf 59926672416811)) (node (lf 98530627489893313900199942) (lf 9371954891426951331886) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400242012121219110) (lf 9126920200) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 6789122479188201341064) (lf 3473729) (lf 11006574628) (lf 6789122479188201341064)) (node (lf 864788446912544936) (lf 6862972507520915324956) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16040730831) (lf 8855401035659521736776) (lf 16040730831) (lf 16040730831)) (node (lf 9372026984762366017710) (lf 120955406614536) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 52228882915351) (lf 3539321) (lf 122057602613296) (lf 52228882915351)) (node (lf 12416524441) (lf 9372062967922403770396) (lf 12416524441) (lf 12416524441)) (node (lf 66526426865737) (lf 98416625664014) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980549861) (lf 846773490995822606) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 4764803079) (lf 9408965512754617893054) (lf 140747421515796) (lf 4764803079)) (node (lf 8412526040113556504708) (lf 1008900883859898412) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325179) (lf 9150422824656682041388) (lf 17114325179) (lf 17114325179)) (node (lf 70925010329633) (lf 990888683031461936) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 83418980840616371656237074) (lf 3244303) (lf 8117360113933724549152) (lf 83418980840616371656237074)) (node (lf 130304812916909) (lf 8855337958876459368472) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490512009) (lf 8855337977568157040698) (lf 13490512009) (lf 13490512009)) (node (lf 16846266603) (lf 84671522357256) (lf 16846266603) (lf 16846266603))) (node (node (lf 102815008792731) (lf 3178833) (lf 11811553322) (lf 102815008792731)) (node (lf 103916265447589) (lf 9150395794262824747036) (lf 103916265447589) (lf 103916265447589)) (node (lf 8855446076609906966728) (lf 9150593983432754987092) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 141303419363565) (lf 9932275726) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1318945) (lf 85771235647516) (lf 936857580050448454) (lf 1318945)) (node (lf 1126004372998078618) (lf 7822257243650597011486) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16846135515) (lf 7986675726) (lf 16846135515) (lf 16846135515)) (node (lf 13872528070710259515448) (lf 999907975236206606) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 92919001325701) (lf 70926889525313) (lf 10335109146) (lf 92919001325701)) (node (lf 26940786647049) (lf 1080962875944468532) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691323553) (lf 8855446056262632734764) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025212065) (lf 1153057307581481030) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 7822230220957683957892) (lf 3359007) (lf 1153009474127724576) (lf 7822230220957683957892)) (node (lf 131404458762415) (lf 7822131141761518780444) (lf 131404458762415) (lf 131404458762415)) (node (lf 1679499) (lf 9371954898024021098554) (lf 1679499) (lf 1679499)) (node (lf 139104396091627) (lf 846751500763217928) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 51131384569883) (lf 3211615) (lf 129749620555818) (lf 51131384569883)) (node (lf 93696104730989123072213014) (lf 8855337961075482624028) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 102762974726248130400632852) (lf 8855473100950141190230) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958563) (lf 1153006175592333326) (lf 958563) (lf 958563))) (node (node (lf 53330676293657) (lf 1143997877564981272) (lf 999913472794493008) (lf 53330676293657)) (node (lf 68723839311917) (lf 9298239963929923944478) (lf 68723839311917) (lf 68723839311917)) (node (lf 105181121531399715726983196) (lf 1112503467102568468) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17114816747) (lf 1153042459476590606) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 286739) (lf 141304224719037) (lf 90169885884436) (lf 286739)) (node (lf 11208532131) (lf 783713205909569566) (lf 1062971565098647640) (lf 11208532131)) (node (lf 139101174472877) (lf 9297996775047603634216) (lf 139101174472877) (lf 139101174472877)) (node (lf 69825498701855) (lf 999897534305124384) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 401423) (lf 141304224555201) (lf 114359544709146) (lf 401423)) (node (lf 32438747504683) (lf 1144024265844047944) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758963845) (lf 9150449847353957941294) (lf 13758963845) (lf 13758963845)) (node (lf 1876069) (lf 16577822828) (lf 1876069) (lf 1876069))) (node (node (lf 84626873552489231146975240) (lf 3506485) (lf 8707709969688055742500) (lf 84626873552489231146975240)) (node (lf 7583703081) (lf 6641602571436743295004) (lf 7583703081) (lf 7583703081)) (node (lf 1695823) (lf 9298239982621621616704) (lf 1695823) (lf 1695823)) (node (lf 69826572574823) (lf 8707754990291166740488) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 846764701413228692) (lf 3342703) (lf 8191291214212866113584) (lf 846764701413228692)) (node (lf 4362543145) (lf 9371954881531346681884) (lf 4362543145) (lf 4362543145)) (node (lf 53332287348821) (lf 98415417606152) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121131109) (lf 1071946878649925646) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1409359877) (lf 115457138711704186634616894) (lf 114359142055956) (lf 1409359877)) (node (lf 125906229436579) (lf 954855489308098600) (lf 9445795937305731367006) (lf 125906229436579)) (node (lf 8523358271) (lf 7084333445201925619756) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918370892693662) (lf 103366105989162) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 10403094675) (lf 3326211) (lf 8117306070738196004896) (lf 10403094675)) (node (lf 4094009387) (lf 1135043454868357240) (lf 4094009387) (lf 4094009387)) (node (lf 127007083520135) (lf 9298276001523035996206) (lf 127007083520135) (lf 127007083520135)) (node (lf 131407143297191) (lf 6493920521460625080328) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 828750302635278472) (lf 3162439) (lf 120957285662756) (lf 828750302635278472)) (node (lf 1080969475564863656) (lf 8264925057125391384604) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1071978771065200838) (lf 9298167929425630068808) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 9372022478413690945710) (lf 130851011411976) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 88521357615255) (lf 3391869) (lf 140749300564016) (lf 88521357615255)) (node (lf 1531963) (lf 7822176178857304195102) (lf 1531963) (lf 1531963)) (node (lf 53332287234073) (lf 135800692178958) (lf 53332287234073) (lf 53332287234073)) (node (lf 16443547829) (lf 990888681219162126) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13355786375) (lf 70927023841377) (lf 6493974574551758274586) (lf 13355786375)) (node (lf 6912548903) (lf 1135001673426501676) (lf 6912548903) (lf 6912548903)) (node (lf 1581121) (lf 9298023798844391161900) (lf 1581121) (lf 1581121)) (node (lf 53332555735073) (lf 16577331248) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 117108257235091) (lf 3277077) (lf 8117414157129253093408) (lf 117108257235091)) (node (lf 129754989985965) (lf 8265096191712208519192) (lf 129754989985965) (lf 129754989985965)) (node (lf 647245) (lf 8855392020763685584954) (lf 647245) (lf 647245)) (node (lf 1941613) (lf 7305631303900850290696) (lf 1941613) (lf 1941613))) (node (node (lf 8043618172539944263818) (lf 3342673) (lf 1062952873400696874) (lf 8043618172539944263818)) (node (lf 103915996881045) (lf 7822257242551085383708) (lf 103915996881045) (lf 103915996881045)) (node (lf 1080987069898670280) (lf 9150621005030519259220) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419363505) (lf 720660604922314766) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 35736342749209) (lf 711652313336627224) (lf 9445669823322025230406) (lf 35736342749209)) (node (lf 35738222026781) (lf 8265096195010743402526) (lf 35738222026781) (lf 35738222026781)) (node (lf 14967070875) (lf 122057803939854) (lf 14967070875) (lf 14967070875)) (node (lf 140754200477940) (lf 1153030364848504846) (lf 140754200477940) (lf 140754200477940)))) (node (node (node (lf 900803497552822404) (lf 70926620958785) (lf 792718202718519322) (lf 900803497552822404)) (node (lf 10920724715757726105608) (lf 1080966174479351866) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 106115557171361) (lf 9298194935630231552044) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345474257) (lf 13960110160) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 5838675991) (lf 3227941) (lf 129753110380576) (lf 5838675991)) (node (lf 130854635831471) (lf 8855148809891132719132) (lf 130854635831471) (lf 130854635831471)) (node (lf 1925339) (lf 9298276008120105762874) (lf 1925339) (lf 1925339)) (node (lf 139104127639725) (lf 1062924286098227208) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 6241394717) (lf 3342687) (lf 14898937898) (lf 6241394717)) (node (lf 1515671) (lf 8265096193911231774748) (lf 1515671) (lf 1515671)) (node (lf 16443482325) (lf 9372081014206750490710) (lf 16443482325) (lf 16443482325)) (node (lf 2007267) (lf 891800691847462926) (lf 2007267) (lf 2007267))) (node (node (lf 123705863954589) (lf 783712106397941788) (lf 1153035862406791248) (lf 123705863954589)) (node (lf 68723570810909) (lf 7822194198753371848744) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103322218715) (lf 1112485875318915098) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846119099) (lf 15972810766) (lf 16846119099) (lf 16846119099))))) (node (node (node (node (lf 1106053) (lf 139104664527069) (lf 7674638249566820237332) (lf 1106053)) (node (lf 1351717) (lf 900806796221415454) (lf 17180917848) (lf 1351717)) (node (lf 139100905971869) (lf 8265096200508301541416) (lf 139100905971869) (lf 139100905971869)) (node (lf 105785658228184424664121374) (lf 1071955128343183392) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 3288604687) (lf 141303419248833) (lf 10335485978) (lf 3288604687)) (node (lf 10994520702001000833058) (lf 1144030862913814612) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 125358554317000) (lf 9150485876150976970798) (lf 125358554317000) (lf 125358554317000)) (node (lf 130307497681061) (lf 666607512983814152) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 84628054252200188107194376) (lf 3359035) (lf 8781541981979301953572) (lf 84628054252200188107194376)) (node (lf 132503030849709) (lf 7822194192156302082076) (lf 132503030849709) (lf 132503030849709)) (node (lf 6375989319) (lf 9372081002112122585152) (lf 6375989319) (lf 6375989319)) (node (lf 69826438291503) (lf 114358336749576) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 990895282853224596) (lf 3424627) (lf 999895880608448560) (lf 990895282853224596)) (node (lf 8120639513) (lf 9371972895929856196636) (lf 8120639513) (lf 8120639513)) (node (lf 66526963769431) (lf 1112492471180820488) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389566549) (lf 108856349114382) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 10000343173) (lf 141304358887615) (lf 1062930883168370708) (lf 10000343173)) (node (lf 125906229469349) (lf 1134999474403246120) (lf 9445804952201567518828) (lf 125906229469349)) (node (lf 8523341871) (lf 9297942734051098345516) (lf 8523341871) (lf 8523341871)) (node (lf 53332690051153) (lf 135804584968234) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 14161240211) (lf 3178765) (lf 936836688792338464) (lf 14161240211)) (node (lf 4094042157) (lf 7379400274593406222360) (lf 4094042157) (lf 4094042157)) (node (lf 1035941177416278150) (lf 9297996781644673400884) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1108016365720617126) (lf 81372987424776) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 50031738724379) (lf 3293511) (lf 130852890460196) (lf 50031738724379)) (node (lf 1532083) (lf 9150368772665060474908) (lf 1532083) (lf 1532083)) (node (lf 7583965257) (lf 9298239987019668127816) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946225) (lf 738671705165299726) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 122608365609119) (lf 3539325) (lf 990895278289256508) (lf 122608365609119)) (node (lf 94905178124557991190806554) (lf 6862963501421172195358) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1794139) (lf 135801497583630) (lf 1794139) (lf 1794139)) (node (lf 974951) (lf 1071953475719790606) (lf 974951) (lf 974951)))) (node (node (node (lf 1122313) (lf 70927023808577) (lf 87971265249306) (lf 1122313)) (node (lf 15503532199) (lf 864786795295408174) (lf 15503532199) (lf 15503532199)) (node (lf 96718788228421268288241712) (lf 8486457131592242069548) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 70925010280481) (lf 1112510066856788028) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 99516071190661) (lf 3490073) (lf 7674737335355692335136) (lf 99516071190661)) (node (lf 26941189349391) (lf 8855401009271242670104) (lf 26941189349391) (lf 26941189349391)) (node (lf 876623) (lf 8265105217603160948794) (lf 876623) (lf 876623)) (node (lf 68726792429613) (lf 8707583853505326350344) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 18143888236565) (lf 3277145) (lf 1071965570347876394) (lf 18143888236565)) (node (lf 9002857885867424759972) (lf 9150422815860589019164) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 9372026969911710318676) (lf 14430150867) (lf 14430150867)) (node (lf 132507057660081) (lf 846761396367736846) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 53330676293663) (lf 837753102903230488) (lf 1071965570348023878) (lf 53330676293663)) (node (lf 68723570860085) (lf 8486466131094915432478) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810525) (lf 974862) (lf 1810525) (lf 1810525)) (node (lf 140754200477880) (lf 120952453791758) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 900812294652502148) (lf 141304359002305) (lf 8707655920994969059354) (lf 900812294652502148)) (node (lf 92919941079177) (lf 900825487919087680) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115288670369) (lf 9298276000423524368428) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214564942032) (lf 120958292295768) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 10268893319) (lf 3457321) (lf 846766893926006820) (lf 10268893319)) (node (lf 3288719405) (lf 6346436651858344083484) (lf 3288719405) (lf 3288719405)) (node (lf 6241787981) (lf 8265042170506912530496) (lf 6241787981) (lf 6241787981)) (node (lf 139104396091597) (lf 792708307113869320) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 6241624093) (lf 3514795) (lf 1153052355081388074) (lf 6241624093)) (node (lf 1466519) (lf 9298113862040845713436) (lf 1466519) (lf 1466519)) (node (lf 1098999269653364884) (lf 9298240000213807661152) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023651) (lf 10737680398) (lf 2023651) (lf 2023651))) (node (node (lf 106113677893785) (lf 864776899690758172) (lf 122059750096976) (lf 106113677893785)) (node (lf 106115557187741) (lf 6641611585233067819048) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103322218653) (lf 999897533902471194) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889492573) (lf 5903651739295679725588) (lf 70926889492573) (lf 70926889492573))))) (node (node (node (node (lf 1138823) (lf 9445872513900345131196) (lf 8781442893991406600212) (lf 1138823)) (node (lf 88255274414894044227608610) (lf 1080950781316562974) (lf 9445732885811436437596) (lf 88255274414894044227608610)) (node (lf 9298023808194401697948) (lf 9298113868637915480104) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 123710025162911) (lf 806241101328810020) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 663561) (lf 9482770506746634698944) (lf 120956614574106) (lf 663561)) (node (lf 1417261) (lf 1080987065200279648) (lf 1417261) (lf 1417261)) (node (lf 125358554316932) (lf 9150539919346505515054) (lf 125358554316932) (lf 125358554316932)) (node (lf 15906676901) (lf 936823494652575752) (lf 15906676901) (lf 15906676901))) (node (node (lf 88520954912905) (lf 3350935) (lf 114360215797796) (lf 88520954912905)) (node (lf 106114751766697) (lf 8855211860285916020764) (lf 106114751766697) (lf 106114751766697)) (node (lf 6375989263) (lf 9150539933640156676168) (lf 6375989263) (lf 6375989263)) (node (lf 132507192058031) (lf 9127526408) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 52229017165851) (lf 3424633) (lf 8191345257408394657840) (lf 52229017165851)) (node (lf 16711622837) (lf 9150666010240467468316) (lf 16711622837) (lf 16711622837)) (node (lf 66526426882073) (lf 16577003528) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980582645) (lf 344078) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1220741) (lf 9445881521099734106334) (lf 9445723839029763080212) (lf 1220741)) (node (lf 6641602578041397330052) (lf 864785695783780396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575583) (lf 7084387488397454164012) (lf 12953575583) (lf 12953575583)) (node (lf 70925010329689) (lf 936847140595564592) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 46732801155093) (lf 3293453) (lf 1153009474127347744) (lf 46732801155093)) (node (lf 7315234853) (lf 8264916047727113371672) (lf 7315234853) (lf 7315234853)) (node (lf 48933703852103) (lf 9371846808334429126708) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315742763) (lf 7674539163777948139528) (lf 7315742763) (lf 7315742763))) (node (node (lf 10404368998033204142098) (lf 3244363) (lf 936845484885409834) (lf 10404368998033204142098)) (node (lf 33538661720085) (lf 7084360458003596869660) (lf 33538661720085) (lf 33538661720085)) (node (lf 132506252353743) (lf 8265105231896812109908) (lf 132506252353743) (lf 132506252353743)) (node (lf 70926084186161) (lf 891794094777597966) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 8191210140627843104918) (lf 3441023) (lf 122058407919676) (lf 8191210140627843104918)) (node (lf 855787295844221082) (lf 9150359766565317345310) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8255168603) (lf 114361222430734) (lf 8255168603) (lf 8255168603)) (node (lf 2023655) (lf 12616957966) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4899282953) (lf 70926889590897) (lf 90170288537626) (lf 4899282953)) (node (lf 15503581351) (lf 1116988374428614702) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228420168508112928) (lf 9371900847131911159852) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 106390194929471083827036192) (lf 135802974306374) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 6641530511650192507012) (lf 3277083) (lf 114359947362336) (lf 6641530511650192507012)) (node (lf 61026049810447) (lf 6198817663272125448220) (lf 61026049810447) (lf 61026049810447)) (node (lf 12175328519692063703106) (lf 8486511182484352008250) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 110016824881924623630434348) (lf 738665111585325064) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 33537051025429) (lf 3277149) (lf 13959299114) (lf 33537051025429)) (node (lf 516153) (lf 7822320292945868685340) (lf 516153) (lf 516153)) (node (lf 14430134419) (lf 8486511197877514797142) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919390896) (lf 990876586591076366) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 6509830173) (lf 963853892469833752) (lf 129755660517446) (lf 6509830173)) (node (lf 35738221977645) (lf 8412724190796216795166) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725987057693) (lf 140749501890574) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114833147) (lf 130849266401294) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 630829) (lf 141304358904033) (lf 8707709964190497603610) (lf 630829)) (node (lf 101716168319113) (lf 1035933476740448320) (lf 101716168319113) (lf 101716168319113)) (node (lf 7121298999747529801888) (lf 7084360467899201519662) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1153045214430625952) (lf 135805524607064) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 10671546503) (lf 3309867) (lf 11006197796) (lf 10671546503)) (node (lf 62125695688745) (lf 8264898035527627112476) (lf 62125695688745) (lf 62125695688745)) (node (lf 761933) (lf 8265105220901695832128) (lf 761933) (lf 761933)) (node (lf 9298240007368016167084) (lf 8707655911099364409352) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 121506840682651) (lf 3195245) (lf 8707709976285125509168) (lf 121506840682651)) (node (lf 1368215) (lf 9150548916650155622428) (lf 1368215) (lf 1368215)) (node (lf 122609976631495) (lf 9372081019704308629600) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056403) (lf 90162772344846) (lf 2056403) (lf 2056403))) (node (node (lf 864779649745649816) (lf 1008892087766876188) (lf 140751448047696) (lf 864779649745649816)) (node (lf 139100906021045) (lf 8412499016312405999656) (lf 139100906021045) (lf 139100906021045)) (node (lf 9298167940976811344028) (lf 806241101060374560) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 114852675792889672658419804) (lf 8117261028144852451348) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))))) (node (node (node (node (node (lf 155655) (lf 139105067180253) (lf 720657310145576980) (lf 155655)) (node (lf 1335331) (lf 1144000076588236828) (lf 1071977664975962200) (lf 1335331)) (node (lf 106115557138589) (lf 8264979106917989695528) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332690034775) (lf 98417028825120) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 9961593105864873598982) (lf 141304224751809) (lf 936833390794637338) (lf 9961593105864873598982)) (node (lf 828755251310133384) (lf 1008916277022687304) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 9445602263833815416992) (lf 9150422825756193669166) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15772475619) (lf 1071977669606621276) (lf 15772475619) (lf 15772475619))) (node (node (lf 13745439023113) (lf 3391797) (lf 8707655926492527198244) (lf 13745439023113)) (node (lf 4362477613) (lf 9297915703657241051164) (lf 4362477613) (lf 4362477613)) (node (lf 1810637) (lf 9298167925027583557696) (lf 1810637) (lf 1810637)) (node (lf 1957999) (lf 7674737322161552801800) (lf 1957999) (lf 1957999))) (node (node (lf 121506840682645) (lf 3211631) (lf 8781541988576371720240) (lf 121506840682645)) (node (lf 4362543157) (lf 8855446047466539712540) (lf 4362543157) (lf 4362543157)) (node (lf 1108003719927611542) (lf 9372063014101892137072) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9224480056518695862450) (lf 90165859352590) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1335443) (lf 2089087) (lf 8781541973183208931348) (lf 1335443)) (node (lf 125905424130211) (lf 783718703467708456) (lf 129757271130206) (lf 125905424130211)) (node (lf 4362592315) (lf 9298167911833444024360) (lf 4362592315) (lf 4362592315)) (node (lf 8265145767599913156766) (lf 1062947929356861476) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1204243) (lf 3227907) (lf 9445804907121590779930) (lf 1204243)) (node (lf 33538124898341) (lf 1117024658312331376) (lf 33538124898341) (lf 33538124898341)) (node (lf 98531217785703672605851654) (lf 9150620984139798331438) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400238163494748198) (lf 1152996279987585032) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 720660063086346376) (lf 3506497) (lf 1062939679261392932) (lf 720660063086346376)) (node (lf 1080961229026328744) (lf 7084333436405832597532) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14966972615) (lf 9150548940839411433544) (lf 14966972615) (lf 14966972615)) (node (lf 8855513644349823500462) (lf 122054918258696) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 52228882915343) (lf 3187075) (lf 8781650074967428808752) (lf 52228882915343)) (node (lf 16711622825) (lf 9372080982320913285148) (lf 16711622825) (lf 16711622825)) (node (lf 48933972287513) (lf 98417028366350) (lf 48933972287513) (lf 48933972287513)) (node (lf 16980549845) (lf 891809487940616206) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 4764852231) (lf 2105473) (lf 9445804903823055896596) (lf 4764852231)) (node (lf 8412526040113757855876) (lf 1035922481624170540) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819226783) (lf 9297996777246626889772) (lf 12819226783) (lf 12819226783)) (node (lf 53332555800657) (lf 999897535378866224) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 83418980840616371454885892) (lf 3326223) (lf 8191147090228696973344) (lf 83418980840616371454885892)) (node (lf 130304812884133) (lf 9150485864056349065240) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455614601) (lf 9298059835337991585850) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943843) (lf 8707556831907562078216) (lf 16040943843) (lf 16040943843))) (node (node (lf 120407060603027) (lf 3211601) (lf 1062946276330831914) (lf 120407060603027)) (node (lf 103916265447573) (lf 9297969746852769595420) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008921229322191048) (lf 9298167936022699835476) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507192107217) (lf 1062930883167813646) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2214846493) (lf 94567328669740) (lf 8117504250012521594950) (lf 2214846493)) (node (lf 1548349) (lf 8264979101420431556638) (lf 1548349) (lf 1548349)) (node (lf 14832853147) (lf 16576610318) (lf 14832853147) (lf 14832853147)) (node (lf 113643749955258445950812216) (lf 13288128526) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 110511187370117) (lf 70926889394241) (lf 1071941381091835930) (lf 110511187370117)) (node (lf 89462576903014139050622984) (lf 1135006071473012788) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 141300197744817) (lf 9150593961442522431532) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345490641) (lf 990906279244038224) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7822230220957885309060) (lf 3490079) (lf 8191345248612301635616) (lf 7822230220957885309060)) (node (lf 104465417232550) (lf 7895918118056491204636) (lf 104465417232550) (lf 104465417232550)) (node (lf 1794255) (lf 9298194943326812946490) (lf 1794255) (lf 1794255)) (node (lf 132507057873069) (lf 936823494652805128) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2214830101) (lf 3244383) (lf 130849266401322) (lf 2214830101)) (node (lf 1515699) (lf 9150485866255372320796) (lf 1515699) (lf 1515699)) (node (lf 14832804051) (lf 9150666042126304673878) (lf 14832804051) (lf 14832804051)) (node (lf 111830139851395718072385586) (lf 87963749056526) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6510092321) (lf 711654512359882780) (lf 13959364688) (lf 6510092321)) (node (lf 68723839311901) (lf 9298275992726942973982) (lf 68723839311901) (lf 68723839311901)) (node (lf 105181121531399715726917660) (lf 98416223518740) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 17114816731) (lf 14898937870) (lf 17114816731) (lf 17114816731))))) (node (node (node (node (lf 548883) (lf 141304224653533) (lf 81369766379540) (lf 548883)) (node (lf 15235063971) (lf 810734803673841694) (lf 1071978764487606360) (lf 15235063971)) (node (lf 139101174472861) (lf 9371783751342576058408) (lf 139101174472861) (lf 139101174472861)) (node (lf 69825364418591) (lf 16577200160) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 663567) (lf 141303956250849) (lf 9445669799132769419290) (lf 663567)) (node (lf 32438613270563) (lf 1008922874092453972) (lf 32438613270563) (lf 32438613270563)) (node (lf 15369674953) (lf 9298023799943902789678) (lf 15369674953) (lf 15369674953)) (node (lf 59930162520101) (lf 15973376110) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 84628054144109948558278664) (lf 3359031) (lf 8781496945983028166692) (lf 84628054144109948558278664)) (node (lf 7583834161) (lf 6862963500321660567580) (lf 7583834161) (lf 7583834161)) (node (lf 5436465223) (lf 9372026958916594040896) (lf 5436465223) (lf 5436465223)) (node (lf 62129856897071) (lf 9445624753240890982408) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 990879889489084564) (lf 3441009) (lf 114361021104176) (lf 990879889489084564)) (node (lf 4362543129) (lf 8855464061865049227292) (lf 4362543129) (lf 4362543129)) (node (lf 66526426882133) (lf 1112477078017802248) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121131093) (lf 1153011673150554126) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 172037) (lf 141304358985967) (lf 990873288056700948) (lf 172037)) (node (lf 99517413531813) (lf 1008898684836642856) (lf 9445804944504986124382) (lf 99517413531813)) (node (lf 4228341807) (lf 8264925065921484406828) (lf 4228341807) (lf 4228341807)) (node (lf 9371950412022486253726) (lf 114361222430762) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 14161191059) (lf 3514795) (lf 90170691190816) (lf 14161191059)) (node (lf 59927477723179) (lf 1144050654123114616) (lf 59927477723179) (lf 59927477723179)) (node (lf 127008023044231) (lf 9372080992216517935150) (lf 127008023044231) (lf 127008023044231)) (node (lf 1108016365720846534) (lf 6936642379230459625480) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 828750302635262088) (lf 3211591) (lf 8707854084876131860516) (lf 828750302635262088)) (node (lf 434227) (lf 8412499009715336232988) (lf 434227) (lf 434227)) (node (lf 1712209) (lf 9371954905720602493000) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 140746616209416) (lf 1974385) (lf 1974385))) (node (node (lf 105014166282395) (lf 3416479) (lf 8781713125362212110384) (lf 105014166282395)) (node (lf 33539064422427) (lf 8264898036627138740254) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526963769369) (lf 12012830734) (lf 66526963769369) (lf 66526963769369)) (node (lf 16443416757) (lf 999895880608120846) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13355901063) (lf 70927023841345) (lf 6936696432321592819738) (lf 13355901063)) (node (lf 11342766243) (lf 1144008872681259052) (lf 11342766243) (lf 11342766243)) (node (lf 70922862567473) (lf 9371810775139363586092) (lf 70922862567473) (lf 70922862567473)) (node (lf 70925010313249) (lf 1062947930162167856) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 117108525670547) (lf 3293461) (lf 103364830920736) (lf 117108525670547)) (node (lf 129754989961380) (lf 8855392002071987912728) (lf 129754989961380) (lf 129754989961380)) (node (lf 745549) (lf 9150539925943575281722) (lf 745549) (lf 745549)) (node (lf 68727060930661) (lf 720650713075810312) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 8043618171440365453450) (lf 3391829) (lf 1071960072789655594) (lf 8043618171440365453450)) (node (lf 134702859460757) (lf 8264979100320919928860) (lf 134702859460757) (lf 134702859460757)) (node (lf 1080987069898653896) (lf 9298194957620464107604) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507191877809) (lf 738675003700232206) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 53328528793625) (lf 756688309610414104) (lf 990900775847395398) (lf 53328528793625)) (node (lf 68723839311931) (lf 8855392005370522796062) (lf 68723839311931) (lf 68723839311931)) (node (lf 14698569883) (lf 135804584968206) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315284664) (lf 114355115524110) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 900812293645844612) (lf 70926084087873) (lf 8117360110635189665818) (lf 900812293645844612)) (node (lf 10920724719606218145800) (lf 1116994971498381370) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 106115557105825) (lf 9150666019036560490540) (lf 106115557105825) (lf 106115557105825)) (node (lf 123709890896033) (lf 16577593424) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 5838725143) (lf 3309861) (lf 130852622024736) (lf 5838725143)) (node (lf 130854635823270) (lf 9150296715071022415900) (lf 130854635823270) (lf 130854635823270)) (node (lf 1794187) (lf 9372062984415078187066) (lf 1794187) (lf 1794187)) (node (lf 139104396091621) (lf 1152996279987814408) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 51131384602653) (lf 3375457) (lf 1071978764487606314) (lf 51131384602653)) (node (lf 2023609) (lf 8412670146501176623132) (lf 2023609) (lf 2023609)) (node (lf 14832803989) (lf 9298185957018279116896) (lf 14832803989) (lf 14832803989)) (node (lf 2007251) (lf 87966836064270) (lf 2007251) (lf 2007251))) (node (node (lf 106113677910169) (lf 783712101566103580) (lf 8191345275000580702288) (lf 106113677910169)) (node (lf 68723570745373) (lf 8264916056523206393896) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218709) (lf 936847139119169562) (lf 139103322218709) (lf 139103322218709)) (node (lf 9372081034554964132026) (lf 17180917774) (lf 9372081034554964132026) (lf 9372081034554964132026))))) (node (node (node (node (lf 1138821) (lf 139104664395965) (lf 792714904183635988) (lf 1138821)) (node (lf 55528357437477) (lf 954849991749959710) (lf 1071986461069115480) (lf 55528357437477)) (node (lf 139100905906333) (lf 8486457129393218813992) (lf 139100905906333) (lf 139100905906333)) (node (lf 105785658228184424395685918) (lf 1153019921635999776) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 5436219407) (lf 9482770506747171700960) (lf 1062934181703254042) (lf 5436219407)) (node (lf 10994736874783114616866) (lf 1008923973604081750) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 116561924391044) (lf 9371846805035894243374) (lf 116561924391044) (lf 116561924391044)) (node (lf 15369789605) (lf 693629111150690312) (lf 15369789605) (lf 15369789605))) (node (node (lf 88520954929301) (lf 3391803) (lf 936838888352776228) (lf 88520954929301)) (node (lf 106114751783081) (lf 8264916049926136627228) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449731143) (lf 7896161336625625464904) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332567638062) (lf 8707800026287440527368) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1302559) (lf 3252619) (lf 11811881008) (lf 1302559)) (node (lf 12953526453) (lf 9150620974244193681436) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348761) (lf 936847137911209992) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389566517) (lf 114354578341902) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 11074084997) (lf 141304358756543) (lf 1153002877057957908) (lf 11074084997)) (node (lf 99517413499013) (lf 783720902490964012) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341855) (lf 6862999537914772619308) (lf 8523341855) (lf 8523341855)) (node (lf 70925010329693) (lf 1466410) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 7748434236364146507923) (lf 3195149) (lf 87966836146208) (lf 7748434236364146507923)) (node (lf 7315267629) (lf 7895909108658213191704) (lf 7315267629) (lf 7315267629)) (node (lf 1035945575462789254) (lf 8265006135112823734324) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9076870067985174806694) (lf 6493947543058389352456) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 32437673615379) (lf 3342663) (lf 140748495257636) (lf 32437673615379)) (node (lf 1466531) (lf 9297942725255005323292) (lf 1466531) (lf 1466531)) (node (lf 7584096337) (lf 9372026963314640552008) (lf 7584096337) (lf 7584096337)) (node (lf 70926084202577) (lf 81366679191566) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 122608365592731) (lf 3359103) (lf 999902477678215228) (lf 122608365592731)) (node (lf 105016045559963) (lf 7822194193255813709854) (lf 105016045559963) (lf 105016045559963)) (node (lf 6376104027) (lf 103366105989134) (lf 6376104027) (lf 6376104027)) (node (lf 974935) (lf 891816085010481166) (lf 974935) (lf 974935)))) (node (node (node (lf 1677795335) (lf 70927023743073) (lf 8707583863400931000346) (lf 1677795335)) (node (lf 11745419427) (lf 963865987097739310) (lf 11745419427) (lf 11745419427)) (node (lf 96718788228421268288241696) (lf 8855392013067104190508) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106389051217826615441096736) (lf 12617932860) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 117108257235077) (lf 3162395) (lf 108862389141536) (lf 117108257235077)) (node (lf 61026184060971) (lf 9150548914451132366872) (lf 61026184060971) (lf 61026184060971)) (node (lf 745539) (lf 9150548933142830039098) (lf 745539) (lf 745539)) (node (lf 110016824881924623630630988) (lf 6493992579054663139336) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 2214830107) (lf 3178845) (lf 1153030364848504874) (lf 2214830107)) (node (lf 9002857885867424759956) (lf 9297996768450533867548) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698586323) (lf 9298276022413756923988) (lf 14698586323) (lf 14698586323)) (node (lf 141303419117745) (lf 891797393312530446) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2214830105) (lf 864774700667502616) (lf 120959567364166) (lf 2214830105)) (node (lf 33539064438813) (lf 8855401012569777553438) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718605909) (lf 2023438) (lf 68725718605909) (lf 68725718605909)) (node (lf 8523849851) (lf 122052099637262) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1269899) (lf 141304358969585) (lf 8781442897289941483546) (lf 1269899)) (node (lf 97318121824393) (lf 954868683447631936) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197695665) (lf 9372062976718496792620) (lf 141300197695665) (lf 141300197695665)) (node (lf 1013431976714698912) (lf 135804584968280) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 14429659287) (lf 3162411) (lf 936838887815594020) (lf 14429659287)) (node (lf 62125695688749) (lf 6420223628153316507676) (lf 62125695688749) (lf 62125695688749)) (node (lf 7315529805) (lf 8855337980866691924032) (lf 7315529805) (lf 7315529805)) (node (lf 139104396091565) (lf 8117360100739585015816) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 85837127663781805736280084) (lf 3359079) (lf 7674692308155511570480) (lf 85837127663781805736280084)) (node (lf 1564839) (lf 9371900838335818137628) (lf 1564839) (lf 1564839)) (node (lf 1761367) (lf 9372026976508780085344) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 1062937480237678606) (lf 2023635) (lf 2023635))) (node (node (lf 123705863938201) (lf 900805696709787676) (lf 9445732879214366670928) (lf 123705863938201)) (node (lf 139101174472891) (lf 6862972514117985091624) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103053717661) (lf 1112511164086730778) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889492541) (lf 6493947549655459119124) (lf 70926889492541) (lf 70926889492541))))) (node (node (node (node (lf 1204359) (lf 9445872513900345000124) (lf 8117414150532183326740) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1116979578335592478) (lf 129757136912476) (lf 88255274378863047984037892)) (node (lf 9298023808194401632412) (lf 9371900844932887904296) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140202833862863) (lf 936847139790258212) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 401441) (lf 9482770504547611443392) (lf 9445723842328297963546) (lf 401441)) (node (lf 26941055131685) (lf 1117015862219309152) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630279) (lf 9298113871936450363438) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 74772696383496) (lf 16443547813) (lf 16443547813))) (node (node (lf 101715631349909) (lf 3375425) (lf 8707800041680603316260) (lf 101715631349909)) (node (lf 132503030833321) (lf 9150359765465805717532) (lf 132503030833321) (lf 132503030833321)) (node (lf 7449731087) (lf 9371900862525073948744) (lf 7449731087) (lf 7449731087)) (node (lf 140203907735759) (lf 1062924286098604040) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 52229017165847) (lf 3449251) (lf 120958090969136) (lf 52229017165847)) (node (lf 12953526441) (lf 9298239962830412316700) (lf 12953526441) (lf 12953526441)) (node (lf 53332287332425) (lf 1062947927477813256) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712114405) (lf 129749620178958) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1351813) (lf 9445881521099734106302) (lf 122055723565076) (lf 1351813)) (node (lf 8412526040113757855906) (lf 900814492802809900) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114341567) (lf 7822257251347178405932) (lf 17114341567) (lf 17114341567)) (node (lf 53332690018337) (lf 135801497911344) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 46732801187861) (lf 3326221) (lf 6936768493214165762080) (lf 46732801187861)) (node (lf 7315365933) (lf 9150359763266782461976) (lf 7315365933) (lf 7315365933)) (node (lf 44535120453641) (lf 9298167918430513791028) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960491) (lf 693629115311538184) (lf 7449960491) (lf 7449960491))) (node (node (lf 10404369013426501156891) (lf 3260747) (lf 96762929217578) (lf 10404369013426501156891)) (node (lf 93091568025198314593337380) (lf 7896017197248293535772) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556937) (lf 8855401042256591503444) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577380161132323242032) (lf 81369766199310) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 999903581619609754) (lf 3473791) (lf 129754989428796) (lf 999903581619609754)) (node (lf 1126004373065261234) (lf 9297933719155262193694) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6376087579) (lf 135803645329422) (lf 6376087579) (lf 6376087579)) (node (lf 2023639) (lf 1071960072789655566) (lf 2023639) (lf 2023639)))) (node (node (node (lf 92919001325703) (lf 70926889590881) (lf 792718200034115610) (lf 92919001325703)) (node (lf 15503515783) (lf 1135002772938129454) (lf 15503515783) (lf 15503515783)) (node (lf 106115691421873) (lf 8265105209906579554348) (lf 106115691421873) (lf 106115691421873)) (node (lf 106390194929469984315408416) (lf 990900781685899334) (lf 106390194929469984315408416) (lf 106390194929469984315408416))) (node (node (lf 7822122132367603810436) (lf 3293467) (lf 990879885126467616) (lf 7822122132367603810436)) (node (lf 91276186993368266130636814) (lf 6346391615862070296604) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1695949) (lf 8855446063959214129210) (lf 1695949) (lf 1695949)) (node (lf 110016824868412175078228012) (lf 90169080578056) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 51129237069845) (lf 3293533) (lf 120952453791786) (lf 51129237069845)) (node (lf 466967) (lf 7896107269240841109532) (lf 466967) (lf 466967)) (node (lf 981902380739747986) (lf 9150593984532266614870) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1153054011731607728) (lf 999883785980035086) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 53330676293661) (lf 1008889888743620632) (lf 140750776959046) (lf 53330676293661)) (node (lf 35738221977629) (lf 9298167906335885885470) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718556701) (lf 140754065293326) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599019) (lf 140746079010830) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1207006484530167812) (lf 141304358904001) (lf 8781496940485470027802) (lf 1207006484530167812)) (node (lf 101716705222793) (lf 1080969473014235200) (lf 101716705222793) (lf 101716705222793)) (node (lf 9445602264933595545776) (lf 9150395804158429397038) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6913040483) (lf 135805658841176) (lf 6913040483) (lf 6913040483))) (node (node (lf 14429708439) (lf 3326251) (lf 1062939679261016100) (lf 14429708439)) (node (lf 4362477615) (lf 8412471988117571960860) (lf 4362477615) (lf 4362477615)) (node (lf 893005) (lf 9150548936441364922432) (lf 893005) (lf 893005)) (node (lf 8855504637150434525356) (lf 8781442887394336833544) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 103914386186389) (lf 3244397) (lf 8781496952580097933360) (lf 103914386186389)) (node (lf 2023591) (lf 9298122869240100470812) (lf 2023591) (lf 2023591)) (node (lf 122609976631447) (lf 9298240003512342544486) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056371) (lf 792723697592205326) (lf 2056371) (lf 2056371))) (node (node (lf 1008894837821505688) (lf 1026906486276390940) (lf 9445795929609149972560) (lf 1008894837821505688)) (node (lf 103916399599773) (lf 9150368779262130241576) (lf 103916399599773) (lf 103916399599773)) (node (lf 9298167940976811278492) (lf 1112485875721568288) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 114852675792889672658419772) (lf 84672327663636) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))))))
set_option maxRecDepth 524288 in
private def p32845 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f29b5ca59051a29129b4c7d124f54d9e054813ca6cb13942759358a6c720642ff5361887a12141b681b8a6bf04f49aec8d711694d6e07f9356a6b313242a353578aaa161a9aac5af13a14d4e22382e706fa06e2462c931132e23129a8c929125626d29a7c1c500ee009400b801d09d64d340dd8623089606e456881e103ce277a9a6c1d103ce286a9a5c1d103c227329a4c99f121102f605e8340922b26e448a534783aa27320e6c1cd03ca286a9a2caa103ca278a9a1c4270852294a9a0c44705cd4cd699a8a4ea67f278442a89e4a02b3ce40479014a67b17d499dd33b13ea07444f3533b838e076c509533980ee4cde1fe9296a66b28f442a8a4aa66709543595331846a1bfa997c43b26554cb620b8190a657094418b82e68f9f1ee43e753298f724982993c7a50dde206a992c7b9074e4982991c4490e4d4ace9598a9d154e21b453f52b3a5664c8c4348a7aa64721ac4368a9ca5b71e9496d52e9873e10fc191847ea4f74ba493d52ff89de139419987a907360d5c40f80d101b217ea4a8c7b10f1e154c3e4930f12a14ba697492fea643009400b92df06b21014120531f93fa217c502531d8f161e3c5495309888a4c221a0c32f06812a2e5458a34a6371eec3ee883c952b2a5442a8a76929f26bc4a7531993ea21ac500531780ee06ec07986210372281c21e885513e94b8e125805d25c54c562f8818e9e67071c79952b98bea07e495c5313866610241cb87a906ad4ae603b92b8a623284c4358a1ca0131bbc4104ff580e23a72799c0771e6640240d38ff4a61f26e44cc4aa99552218442e8a7e95532aa44358a82a5c70e4c3d892e293274b8413748f5932623d2986c48506d60b9a985c0770c4206ea984c077066a1fa41e25307940a2174500530580d63a72981ca5b10ba297a980c321059a009400b83210de6090c16452ff950a21b455252fd92464bee4cf899ca5f34be4552884915414be642f885315614bde012801d0e361c8413052f5a5ea2a7442f8aa8a5eb21744348aa0a5e729c442e8a6ca5e31e9440f52ef84860b3a976c1cf14254bae08988af13450d6e199835aa5d3214c42a8a7aa5cf1c8417552c580ee0cd496252e58fba2072971c26f0f924b8647a899313414b7e199839706ad4b7637b82cca5b71bbc40e52d98812104c51e886d14894b5e531885f14cd4b56483899aa5a74b4c550886114f54b4e42f886d15054b46522885f14994b3e079844b03714b3607981bf887a06e20ddc1bb06f206fa958c44b25613fe67fc8163203d4b2e3d4881e916322c449452c9a13a055c87452c7933e234a962c43907794ac603b80ff25614b0e02c8112a5831ee43d1839d0f9d4afe27784e5031217ea95ec6810d654aee4908907935e241a487c7e9108122ce459890f06c923ce4cf88f292ef26e44bb49919326264295cc40f03212a2e02e8a8aa56f1eb41ac52b58f76112442088430efe0b8c1c14e9d95123a72959ca8110de2a7a457c8af11a94ac631181c2a55f1f8c40d52ad86660d521acc33306b14aae02d89cea553058c75b50f3a1e60aa415e9146a54f2ab4557884f15014a968a39285857e44ea883c7d907630cc41d850f3a20e0ac48794ef390ce2ab274ece9d0146023c74d4a8981124a12519ca3300ba2a2274ece9d011a3bca951c4ff05621af436e42ed8fba20fa175c2eb06ee0bb2950c18704092afe1d2929e95772afc2d08abaa53f03dc095529d841a0982466c98911994a6e2e3814aa53306bc0d6814f104b0cd41df877307050d4e1998352904320943b58820a52f0cd43f183c2a52b1efc07b85550b094a4e3dc879f18494a463bd86a0a51f0cd41de4d878f72361a517c7a7104528b65178a330b4228b292cc42908b60d9492c891e98431ee461044878f7a096434486b0825f1dac3be8574824f04bc1b681268907121c1b48482a51b203c45085f91b0f0e9c3d087d2850f0da41bb82869a17342c6c2884f1b0d4a2e0c3856f0bf54a261d081ef02594a1e23b846707054a1604e809b1f514a0e1bb847ea5030e8c3ea527f8f7249f61d387d4a4f72abc54f885b150149de93b8379108549e604d80991ed149de3dd85850efa20f2145c2550d690a16142836b051530961d387d295a303cc078862709de00a2566cacd15a22b5c2c68ad898470ea43ea4c2187521f4a609cc13184630942c68c1a9827304c610858f1829304e2ca85a118252b365658ad30b1e2b32565c5950b422b2a93ac79f0f9923de4d388f6a4e7179c4aec8bb11fb26244ae48ab915623f2938c11d01b949be3aa854a91df25ac477526d8b921e1a935c52505dd49a63a386c10dfd23e64d488f8a493492447c52678d421d1c35852658b9a13ca931c6bf05ae0a5a930c79d0fa1497e1d28282925b269c496525d8042006c037525b8e6a1b6a92cc9b9121d495e13d806ea4ab23dc4d388b4a4a714143a392518a4a1522460c9a71181493e34e86fea49b046c1c148d7934e235a925c8d9249326a44615247930625ac45e48ed9172153e4cb88ec8a9b153426f854ea48b0d7c1b18456a48717643ca880092e725d44b9457b884e0cc414683cb0761154e2a9857aa4831ef412a8382a47f0e9407b8587247204ac293804d00d212d291ec3a103ea04a291dc2550d6108661c3832f04320f7419f523981ee161291bc387079211523e1c7b10f85) (ReplayFast.packedGroup 6 0x72c4eb83a901a62a0454a88510b4a29fc2a18a74942f46b441b81d11446288442a8a1f0f720ea49a549dd90e246b422884ef09d618ac9bd8a1b1426216c511487188a213bc27588710c564dec9a68a1290e321c4509938126f521c69a5937d108e20dc0e280770cce19b49bd938726fe288421689e7110a063c0c88a1f0172034c06883c7142e283c22a878f25760d0232ac2eb13be27749ce89d288a311440e2865526164e6232ac65508a34df40e28871261620dc22888730cce27369bd8a2088a327340e28871261620dc22881d1144111468d681c510e24c2c22887bb075229e49888a1e94f307444e6c1c510e24c2c3dd883700ee2a0c509887326f6186c4f283a9271a29e43308a810b1e4e1c53b89f501a6063a438c45127124df2228c837038a01dc228887110fa2a0c55081d5268a4b3c510445188a24e640e2930b0cab4d2c4eb81cb142511468d692e72612071432a930b139a114499d883703a24e2c5108a0d14220a342fa8a0b082e4e124f2c1c5267a19f24e6c1c50caa4c2c3dd88371506284c1d4937b271a2a0430d8a790b32163c53a8a770a8617bc33e4655a35a209c0e289cd0caa4d3c97693a0939b4d3c53d43a98752498241bc9e5106e4b3453d934f106e27949668a7b038a4df44e693890fe213bc03b801d09d62a949d1884f03764dcc07981b9235a18941bd83770e964e5c44d52cd838a27949be89cd271201dc9ca887f259a4e8e41b89e509de13ac50d862b26f54e564e683a1038a4e5241bc9cd038a20dc9d183a1272b121421f9394a74707144e68837235a219c42692ed0caa4e869c68a12a5db01dc07993610372112c5424837939a4df44f287f1038a13bc03b801d09d64bb40dd937301e606e41bd8377106e10f4312889b113a1d2c9cbc12d0fa61dbc3b685870d62131c25a52ed93ca13ac27792ed0c56074c9be84e50a961d2c9c582eb141a4e6c31f91a705ba3eba976c1d326fa279427284eb0a964d3c43f8a12939b4df44f284e509d6273497692b1039a4e5c9cfc87f0a954e5e9cb89cd13ca4bb495881cd087e07148d6848510be19541d1938d143d4e5e4e689e525da4ac44ef81cb14354bb64e689e50fe2071403b92ed089606e41be82e7273e277c54b8a59274229ec9cb936110f64e6c2ce8a9ea74327949a789cca73f273497681c513ca1fc40f189dd269e112c03b81b906fa0b9c4e989d7272e4d8443d939da73616544f05397a6e601dc0dd87bb106646b49b087d526e14bb64f284ef09d6189c9cb49cd93ca0714277807709d64bb431281bb26f6286450d89cd1446165c3049194a5db4bb44f281c509de13ac9a3862b272d4e6e89f8fab05ba466a9a3c077087a03fc0dc52ed93ca1fc40e284ef09ca01dc00b84eb004607340dd93730c4a1efc976889b0fa61e843d185f901c64e1c0c789fd03ce27d2976c7bf235a1f5493d41cda5da29ec0e689dea5db4bb49a389d6a5db07949765399a69e29ec0f189d6a72f071403b81bb26f6286c0f189cca72b27940e284ef09d646b49b0862b26f6286c4268a22a72710fc43f8484a7131394275854aa4f3034c0944ad18bfe4e1a504c025002e007427580f715a127969be927914124dec9c491ad13ca1fc40e280770cc24e1c4fa818f271a072c4eb80d314ee4e5453a854315524e4a9cac5a527272a049c8c3a926ed4e3e0698a76a71b01dc7d5819b20d92aae424885d15554de6557884b154d49e69c481c524f2121421c843f06f60de4986848314124dec9be938b038e072c33093790252022c8d687f11f5a1fd47d9938d140e21249408a02a71b13c427280170816034c3808543092d4de64e589d313aa102c14689d0a4f307149c4930d1412005c00e83a1073e072c03589d3010649e474d4a09a6f207149c489e514264c345068483235a1fc427784e527162824242837906f610fc21c8a23142221241468a1f1416102c4f381d7270e273430087d10ae204a2504c017003a0e841cf89cd141201ac02c808b1d354c3621d930ca717022c7c85389a6f227943f881c509e2139403b937d0cce19b49bd93871426279c44a81910816287450587010da6022c7d9538780ee055c0b6906ea70b071403b819120d2055c4f343b3866204cc1d9538386620eca9bcc1c500ee06ec9bc93818cce4df29bcc1c526e64c2c4f291ad26c22a144248a8126ef1ee43ea537380ee0db41b481b8a6c301dc9b049e5838a4dcc8d6884f10c24ddc9858aaf0f72071498589e4a6ef4dcc8d68861109e07449bc537383a24dcc0e28077108e4df433381bb085a21e4511937726fe11541e383e70322279a9bfc0770cce06ec1c38391071e283c50f89cd0f4630829bbc7d70f6601dc0e28667037610b4423844d1246247c4cf89b9133a26dc415870705d628343888a1d111e150c50f934b267628541c8878b0f8e063c2d280d3142d21e62168847261221e45088a1f079e1ec41c8878b08aa248c4cf899d0f8910b6213842d14224c245115375937226da9b9d37303a24dda9b9d37326f64df43369374a6fb022c0508fa8a6f701dc9bd907103363eba9bdc077033a06847a953799446287c3dd8c2326954dde9b9866326eb46b49a5884f10c2288c50f87bb18454dce0e28077261606ec33191ad109e218455787b913cb078461189e4a6e34b4c540536f8f421f329b6c5bf034e)) (q (ReplayFast.packedGroup 6 0x4dac205840514ea4b5c46a81ef01ba277c544c0bb20291f561f98e9d038e103c8d681dd09de13945568a9f109a218c5578aa7261210fc9738a6f08fe29743ea85ff14ea177453ecfad14f3023c8c548d580ee217c97c8a1b26124b9c5358a590266020c7a947d583d6102c50f88d514950fce27284eb0faa152c1f9840f235a077403b8a7314f207ac53e8a9f143e2134557930925ce29bc52e80831ea63e441d7828d1f4a102c5254a7d90be4be450d92e714b2020c7d84a79881e46b43ea84e514e613bc2ff8a7500ee41cc0b1919e94eb4c7c50149e580ee3d4c7d68fab02c619244fe47d587e6103c8d681dd00ee07e433781fb03e6279453a8db51ea63eb43fc81631f4a4c1c501846d0fa929d60ee840f07e607e433781fb03e627948d68077002e00740448a7314f221745559307143a4c2421f808325e629d49814a7980ee005c00e93791406287c984843f010629bc52e8a7582664cac0358eb694e71ee494049e5802e00742a1806d13ca29867d68a1781123bda4f2c017003a01b48d680770fea27947a98e9b02c6272c02d89f693cb01dc4f2899d01124aa24f2c2eb0e8e21ee0448efc90e30bac50643f390e2077403b8017004621ec0fc81fb03e628144f18a2100f629341f9840514e2299c06e813301763fda43dc871081e1394275854b10f627947c88a1707ea102c5388a4d05620a347d98a5f0e8e0baa50bc4ef09ca28142ff81631f5927960ee846d10f646b44f293771559279655081dd09de139497c92e714be020c51081eb03de28142ff89e302c616bc8c94871a2f6139427588710a964b14538840f235a077400b801d10f60ebc0b08f911c56281404481f51dc601ac93e92e925f22ab243dc07720e521c69628a7103ba01dc0fc866f03e628145108133106f41a40ba906e881f077423992c5106e103c53889e50ce607742398837258a103c53889e509ca13ac4388a4d10f60b324f2c07713ae0ebc7a989dd811e41aa4ebcf91011e44f2438c1dd08e64b1441b840f14e211a400b801d07ae28140fa81eb144221c474e806b2656297c46ac083051a3e42438c4e509d6152c3a8874b254a0bac1468a5e906f13942758fa52276023c8bb86730a961d443a582cd22fa0bac8bf82b110e1103e0ee8473258a13bc27284eb081e07ac0f981ef139a17fc16482cd11aa21ec4e68017003a008c74e806b045e037480a815d13e60f544f8440f83ba11cc96284f109ca005c00e8837139a0b24166840f0ce607ec44a8e9d0df608c4035440f83ba20dc23992c509de13942ff88d502c2279c4f983af081d27364e689f307b227aa4e6c3db07de28ea4cec9e7010627b246ac4e500ee13ac7a9906f011e1fec835907510f71d442a5483788e6139403b84eb03f207d441b905f1ea6023c156906b0a961d2c3a882eb20ee0b34438c2dd146d20de96284ef09ca13ac438840f075e29ac41b8a6f112221ec2a58a6d0c5629cc29b860d231920de96288710f1620da438c017003a28441ea83d9075e283c5058f91059208bc044806b1dc520de3d892c5108e064403b840f075e29ac4ea80eb0b5e0e543e3899d1346267c4ba897111aa044408980b91512064c29785d50cbd103e27784e509d63e440d3808f228644f49cf862a83c30b9c12e872283bb064486441cb81123b2a0e3c017003a0e841cf806a8323139427581c5106e06440e3887103ba072c51083a926fa4dcc9c9854a83bb07740c881c5081e078424141dd90e2071c0c881c5139a07849b08a1b03ba279a0f0c87103221394275888b03c12736438883709de13945688a0490e3071c0c88837038a21c40e58a2126fa199c9b04871838e06440e2888d26c2120c986840d07ee28349c5845194160a3450841c790e2071c2284871a6f6064441b81c5139a21c49c0930c939b07141d489cd081e21d424149cd83a62a82438c191106e071495c8a5f26fa4e2c333848308160fd4526828d14e111460c88837038a28140e9938b13fa2234241930d081a0fdc4f689eb051a27ca1d4c4ef09d618ac9a38624839720dc0e28077037627320c8c8370322072c54181e71541078e98789b683b726a44be41d7950a295453e87152355072e22881c503964dcc0c881d7235a0ea444f807709de06ec275862501fe06e4221887126fa4e2c3a581e314f629ac0ed936b13fa105c96e41e3839613bc03b81c50376114427581910c4a03fc438937303ce078c0ee8a551502275c4fa939b025216849c743a988a207140e593730322075c8d684eb09ca220c0f0c54b26f9075e423932924f506460eb883703220ea40f089e2875306440eb81cb00ee07140dd937308a20ea49c091ac8753211c99481e1267d06469be81c5039601dc07981b906f6075c0dd8451106e199c8d68191156221546118aac832301dc0e281cb037619849c38667235a03cc0dc844306f6075c438845107524e2c4ee8855262e29845398191051a105c52749dd80ee29745378a03051a064420b8a4a83af07140e5887100ee06ec41b8a8314aa075c4eb80f30372110c534937d271619841469387147a4cb44fa41d7838a072c4388a55106e2a0c03b81bb26fa4e2c0eb866113ea064420b8403147a0a34534487180ee4d4a0e5c451106e0714277807709d621c48d689dd142e2a0c5098a8526f627949c6862f0cc21efc9c389f5031e) (ReplayFast.packedGroup 6 0x1efc3dd8624941f0dcc3c186b093c7062410248dd931223724eec74d0e51275e419862a936f013426284b493070b04192494d8fa2257a23cc46908f20e0a494c339066e00a2487d2470db9193632686470ca6439a326d2010c9a4382484c909121e18ec323921c921f24248f9863323ed242631e86510c9247ba469d241070612d425b824f09d6149c014855d0b0921e601e85070ade125a438c06f00da0e940944841807212623e9c4ff005e01fc92386da8fa325ac4c1462d807e126a314c62d09ce18a238fc4e909da189a38cc71f0e3213ca32ad1e5011e3f5a207c0fb0b090ef63dd8445121d0d563dd884085b302b401442cb8fae1ecc42587111055077619980d107360d5a0ebc07703970cd41de41178e96152a086c189030a15d2074c191002e008c0a981dd081e03a41a380dd023e04840e58f6881d307741e381c7032203a40868847022e075c5098a21085a287c22c891f137226dc165888f10f2287451187b30fae20ac383871110e10b2e0e380e903220d540a984ef09ca0b2a0ebc10d01d20d540a981c7032213bc27281d7059717fc10089dc822f04340748355038e1f0416c8117142604cc0eb82cb14d10b6608680e906aa071c510813303ae29c4165d3091135045e086884703ba0f1c0c8839108ba24a449589b51246267c48487c101d2103c05c8355038e1e2c1a081172612226c0eb8a0f14460d341fc87d714161ffc36690f283af06440eb8f6913ba069c33190c683af19ac33881631f5a069c8ce4117821a211c207835503ba0f1c0a981c7083e10741a682cb0d9a058c402410d81d20d540e391ad022e2354099810d261229a4538886114dd0436953810d150621245424117881e07740a9801700461ee43e8834f0f420392074c40f06aa07740a981c70322275c4ee89e314ba0d3c074837b022e075c4a691ac83af045c0ee840f038e054c0c8835513ae27744f18a5d01d2112c1bd834f14e9045e0ee840f038e054c0c8835513ae27744f18a5d069a03a4221841f0596112c1bb837b069e045c3a882830fa6071c00b801d113607c49824117838e07740a980e90886107c207819106aa275c4ee89e314ba0d3416586f308960dec1a784e5002e46b49b486750a861262086c85510c22ac2074c1dd081e071c0a9819106aa275c4ee89e314ba0d3c1a680b9078e01dc00e84eb038603a41be838101fe045c17382d9083e0b2c32a91ad129a1f3c4f286750a861d1c259828310861ad40eb9343267e0e3c2298923133e234c0868a8b10c228ca4a6c7d110fb2aa45408aad10ca2a9a43bc56b0f0d195627881dd081e071c0a9819106aa275c4ee89e314ba0d3416c841f0596139403b81c301fe045c1be82e7129a195437d8023002e037c1c0834f05061f4c53386731141195643e88770e8a19524a6c1dd081e071c0a9819106aa275c4ee89e314ba0d3416c841f0596005c03b81c3022e0df41c0834f003a29d43a8894c94eb071c3e9889885b3071c0a981dd081e06441aa89d713ba278c52e83f926120d3c16c91ad0f9e01ec99a42d9838e054c0ee840f03220d544eb89dd13c6297403b83f90386045c1be82e701d20d3442382d894cf005c00e848f1fe90b660c881631f5a39148a08e4122060aa451e89d1146e0e3c16c925894bb01dc00b8023083a037422181170385278e0c8835513ae277420781dd02a6071c03b81b513c61dc43b5834f078a107232ac65502c63eb48a0919323460b7452e85af14b1278e4f18a0d8f721f4a4f1c9d703220d544ee840f02a6071c0b18fad13c646b43358205023a285a4f1c1c713c627969b892d31de62a7a4f1cfad0cd229e24eec1632189275e0a9819109de13942ff89d70cca19847b4808f2181275e27284ef02a6103c2ff81dd00ee005c00e8023037619bc0f880dd069a275c0e183771299275e00b801d06fa253674e828300d5250e1b68369038523565098a2110c2287a207c35502a6064427784e502c6056c80c90050bfe19bc80a435582a6064427784e500ee41341aa9071081e3fdc0b9906f106f19942ff440f82a601dc1aa90711ea6064482681c70112023c75b906b023a19a4102435580ee3d4c0c8904d03ba054c0e38017003a008c302835520de05cc7fb80891d6e04740fe80dd00d60d1c1a6828306fa0ddc0e1440b928613721aac0771ea6064482684ef09ca102a0eec153032213bc272807706aa41347a981dd081717fc33789dc87e722fc48e894c86ab06441aa8161217d0d5627284ef02a60d542ff866f02c23e940479176877b110c1de435582c605848bc41dd80ee20da0e3c3f3081e077400b801d1d3a071c20581fb00d60d547d847d5875e05844f94355a65e07cc0fd81f900ee1f54962847f06e227744ce89d7002e008c0ad901501ba037c3d78355045e23523eac1f903e61f544ce48d588a2020c0998a5288a3114450647d583e607ec0fc8077002e008c047807b20d6056c0b19015231603743328405231a069c505440b87e63a740e3840f09ca005c20587b90fa21e843cf849c88170fcc74e81c713ae103c8d681dd09de13943ea92f925ea4c2421f92e708fe23545388a5f051a293420584050bfe278c0f78a21010627924f1ca67140a005c01189e301ba2a2246ac3f31d3a071c20791ad0faa4be421f847f25ea4b9c98489d703ba005c011885f14d6))) (q (q (ReplayFast.packedGroup 6 0x39c00c80e08dd314243498699091e487430086e909e54ec62e78786a75f1104495536782b64d9a9c5c6c105864e2a9d6c9650c254b3e01c92cea757299c03553a98a164e9e40786faa74b1424262869d10814e8e3a485290d8201342848039098a4b3c24b806f0966048c08d929511a620ec1728728933f01342848039098a4b3c420849700de047434982770d62267a8bbc2c322ed4e861cc87af06ad4e7e01f869d09394e76450889f27371f744225399888a1fa442253978d021ac29cac4df09d21bfa9c7c5550b094e36360938b8e921bfa9c3c8dd09b945de01b874904f60c9c944832d05c645dc926c12324994d4e2db9352933f267c25b53858c264e064b48932a6ff142434c87030f4e12729bdc0db06ad4de63d3881ea6e7156405b5371906618929b7c0a902be04f29b4c38326c303e407e8028a6bf1fc436f5249810e492414b473d89f61fd439e86e0a6b7007c036535784120a5a9a9c6330bc54d3e2959264a69b125c9a3c7ab0d414d169258086a6870134014533fa52a12ca456c8ad08154cf6101810501854cce9998296a66b4a04035533391fe102a997c47b03f90d2600f802125020d24121848f01c54cb623d8202a6570b7414b52cf809a4b3a990c20d00514c7e2dc813ea62f11ec3a6832a9387246c4e1505f82e6417a611c17918454c4634b869f0f0d25d62e68974a61f20cc44e53038236299a97ac039009a4bd294cc5b9251b02a40a05277806e49da945c27b065949de13d806aa4cf02b40a5523f88ca4a2a53cc11d14f148de283803d0ade12728bbd28b00d53e9629484b2984702b406f4acb8b86171434b8786955719942e0852b0c55299e13b827f0705275e28388409373142c94649af80ee4a624d6c52b1f4926a63b99176934f1ee49b7499f8aaa48fa4cbc68124cd2656017930292a3163c4a84989872e4c8208bc525022d25d629589d692c714ac611482d8f7649da415c5af15951a9e3da86a68d4b1ed435243b586620ed22a9c7b70aa51f1e3d887c68f971ec43e547c58f621f123e4c7b10f911ece3d9882c89531ecc41544a7891212a2251c48909450cfe24484a6865f0cbc19f4343865e0d0a252c48909492556213923692570cd4555491d8a56299a48dc92b12351d9e4cf876686cb267c1b248ad923a22b247fc91d11fd238648e88e091a3247446848c7923a231a49cc9a91271004e4d4801291d726a447548e392ea238a4a0c9af1359245e4d78916920326e448048e59372239249fc98912a9229e4cb88a69263265c49848a5934e2292451c9a7114524f64d389628ecf26543b344dd927e137249dc93d09b924e649d84dc9223250426e48a5927213721b2c91106c9004e4528012915b22b400948a99152004a453c8a70025228e4518012a61b01dc0dd530b912229ca165c43505954c1e3de9332881f157420742ed8f760bb2974c3a70f9d4af63de92bca53721fc974527580ee4a6a91dc7b924e930963dc8c2485171ef4145414d80ee05320a4c0770291053e03b814e82a301dc0a8483d8f7620f21e2c33507890f0e19a83c2908b1eec422483f8f7620fa0a5c07702951f363dc87cc90871eec42140b7867202da1abc33306ad1ace3de86b28d6f1ef435b46af8f7a1aba10cc79b043148e63de923a8d631ef435846b58f7a1ad2109c3370425283e3df92388b071efc2c1458b8f7e162a2c2c7bf0b0916263df85888ef31de4507530591064c92216c42b085925a64c48968a607056c054935f00fd4be6026803704f64bd6262806ea5e700fc283856d25db1a7c24e52e58a5213ca90ec5c524394b5e13f8277035e06b41c152d3809a047401a92cf898a01b2966c12304fe01aa95dc57909ba129449d89a9125d262e26f84e70bf525ae4b5898aa573141c2658498a5531af415887d2a54f20a438b4075823a01d2945c47525030124940528988ca0b94195528180960e0a03ac0df003e01aa039c073002a01d293ec7a510394986281866d0a95091e3fd85e6847f091c00d823ea4b30e6406e52478aae174a90ec5c30f0d47ce45588de92270d94495891291b326a446c50cd8a02125a827d04f02ae05b483c504fa19a058c82748b7935222da8f7c03f093146362e085faa2ff026c75351798a024d62829c7e706a929e601a806a87830cd422183c089a705ac0ba816120a5133626a84d3099a1fec53c51778ef61b24359872ca2870cd41e043bf866a0efa2c3c7bf0b0d25e64cf8978a27b15543c34a7994f21b72863cebd075e3b9a860c021048142fe44a8b1c91cf25d4473507792b2251a4bec97d1352251a802c507200a17e283ac56d0ace3fd2839c0f3251141c601e849ca00b15b42b39004a0d71efc9ad50698c4a1efc07f8586a0bf00bc03f48cb932e232a80ad2fb12e1254e4cf8952906f170441b50059fea13ca7fbc7bf26ad3fd636486c70f0d3e962e08a6725ca18aa779c4c91c893b2e0c385fa9c8b140c33785469c8302347e049d78cd6275a611c83b0c552b4601b812304fa01d2557c50725152aae3f183be955313240374aa78c6e179a54ac56f01bd045e3398116951704740364a89899221e2542c6670a9522fe48e88be92b326a44ac4a81a5be08f253cc98111fa179a53ac5c10c55299e2e088330cc618aa52ec7a7103928ce03b80ad2535287e3df87bb0c5d287627084df1427) (ReplayFast.packedGroup 6 0x389471184c90a02210424b868d0f5615844cb911320ba01b40208f8b011a507488294bd22624494806866f225a15d4a618781226a494c350500da962447476f900d194a1534397875522664aa487e505da22615843d594b1223a5304652811b1fee449482e850d0a4614947c59131226a02340238579220a530c896866f0a9a1d5c3aa91370d4218f4414877b107a358aa61c57909fa4d4c31985b712ae24b449e88a5094e1c4c308505da24a52c488e8edf194a39142a385750cd207dc0f885590aae44c40a585791f1641740d38ae6932f13242808996a983389424491130992140401c89978a42013442084b5092e01bc2a487ab04aa265a9b7c5b926dd52fe2649252a973158c9a9541d8a1a147428c9131222619a426385469dbf42bca58911d283a3894711818702f2061482e8f8b011a02248828edf006a0474a5c9131099252f6334807300da153413f8323250206d410154b981123b7c896910b194a1324036804d2226449428e81a70b7213f431985790c26259445b895911b2179c9b6813f00020f6403f54b3916a01faa0ed4b3283a42bea5c90aea83b3894711941d297a06bc0d68f8b011a02248828edf14ce04742648072a97b389471194bca83b3894711941d297b3e2c0468089220a3b7c08e94bb03f95076a0e8f8aa96b1324036541da0ba52d489685b909fa32947128e23011a02248828edf297600d408e82050c6219a43399131224a1474a0e81c306d24ddc264806d009a444c2c48579156e2d7c2d88b7ca83b00d40cb8ca501fa03e403680df098e158488985e30af25072a5ace251c4619bc7c5808d0112441476f94bb023a0812652cca527573b7c0448f8a994b52cca5c90af194a52d408e803502a6389471194bb03fa0814337912d02c605d482e910b015a06bc0d694af25024eaaa5dc11d006a1194237847527924a0405593aaa973022c7c554b786d604aa652d00d02a605cc0ad817100f6059c896905d221642bca5b9133194a52d6882808d1f1532962e38e251c4611bca5a81b1035e06b47c59131011e022488e8edf0a0619bc53385ff040a204ca37924d226e449431e94b906561d3c87e913505ba20a465254b985c644d4398882918d60c546bb54b588de52d410054b7a01a05cc896815b20ba171c0b390af02e2442c0a9850b103217fca5ac66f29674474a58c08f1f1552be09094ad868e0372a55c6bd053552a62dc945aa94f210c41e83690ed61f3a382c78d0f851bf637e84e30e0952962e6814ca94700a449482570705073e07581cf022552863ef87e109e5527e21a84a8a93b0b5c14c549b8a0e13caa4cd2931b0e126aa4bc89f113a1e7461254958fba21cc40d54938a0619bc2a554918f221f22a47c7db270552360fc84070901522e3eb84a8a9131e541c783e10179521e87690f10fea43a2a42c76b0ede186c2c2837906a9520e2158456a9031c6441f547f8a022102a3ec41503b951ee2d087c6a8f31ea40ee5477828a0f02a3ac42b28e721841c887c725fa115aa38c6c10e0151be3ee8354a8db14142a24aa78b6e2a9aa35c5c10a5613ca95cc03f257151a631a8538a8cf112c422471f89d21c7c312844b107d242e47a890aa82b50549335465888624aaa31c17d0b8e17eaa30c4ed0bf5517e331937090ef15cc43b545d875a171c0a753718a564dc2a2dc4dd28b323f42f0545782f206c493353cb8e0a1bfc3ef93caa8ab0aa4104807f114e22e2a27c17d289d514e252940b0b2e030aa28d3530b6e5032a27c1b10401513636286c30ada512e2b3878680270824009544988f60cb2a23c8a512894fae34e93eaa5731a7495c421f8412087a4a4c931129151160ed86daa88716e449c54418d0a1a0401484b7096a149c207543f8cc617faa1ec527096950ee2e681c0a8731b0439454278f5a509aa1bc7e3228550d613c823ca773145c9dc5433803e038aa18c5cb0b92503aa17c7d1122150b63428257042550ae2e584f2a8531af4452493b926224eaa13c2392559509635e8938a8471af414b54218fea193c2f5541f87161f12a0ec613283724f44ab54198bfe17ec3d387df0f0d4fbe05493eea82f1fa4222883ea82b110c0a7541392821ffaa08c2dd2491173e2e885cf281d2346468840aa81f1a4c34c8786a81b23f426e53ad91b24eb2a05c59f0b1a1292a04c93111b5501e2628878a80b03fc2c4525b8d76496aa01c7a50d41500628d88a4a7ff0e6c1ab53fd91a225829fdc441077d4fe62ae8586a7ef0604056814ea7eb13cc0a787eb077d4fce2e085f8a7e308b401453ef833a16fc09e53dd8a124f729f6c03f09c217442e7931109394fae161823ea7d34f3427953e7888a1fa41df53e582424a029f1c02104854f867fa934e902b01441c145718a1620542b88600a7bf1b049a7c077269d157e2af8786a7bb1a749c553db8d3a48da9ecc39b02594f5e31b85e0a7ab22ac45452e58d824b929e9c8cd11754f4646588daa79f069c4ca53a3873e0a0a4cfd3a3133d4f3636293cb8d861e1a9e4c0dd01be4f1e3d792aca78b1eb41ad53c38152056c9b653c18fe217829dfc2a926554ef601c85090d3a0b0c13d849d047e09043d7802100d604740918356a77715e4252532b8d7e082499553b98d7e24e29dbc93912c94ed628484f281cf1424073455f815e157a9d9c0270481039e34e91ee81c3)) (q (ReplayFast.packedGroup 6 0xcec03b808f011a40a48439189005e02a40ad80c11192233446b88bb2786195455684fd23c6199495989fc955b456454191e91e22009400b807f053a0aa488b827b0d3a0902541c2b114ef13fc03f4a35811602847e74a218736005c00e8631085a04a4504865513fe190c0458fce93ff3dbc04790d8931310b49b28126885b13bc272807709d6262406881e92566064c208842d0f5e15d42aa862713fe3c4478c95390a9527fe1cd86e109ca0094aa1884100d20902216c98900ee03449598193082a07d427284eb073629dc216854b141a279445089fe885b2624068839b03d24acc27784e509d610b42a384c9253e4b6478c442d931203441cd81c503ea07a49598077032610542088a7706b20fec1e38f112a7e046c78884f109ca0ccc50689e5085a27fc13d8275046a226c38187bb225a1d72216c9e5085a4c7454885d9155910b62168a21149a2a0c5388aad146a10c4183838d08a64bf43e352d98c4e54e253bc4e50f5a1272216c5d914ee2a442169472a567034427784e5073606241ab94790f5e17e24c4c1c509de13941cd833325b24ddc78889890bf617fc3d786e126260d5c10088130f9e27fc959927b0f76112c92682ed04ea4bda4ffd1ed011e3f7a4c4cf112a7e1394012839b2a7a1ebc3708a0d06ae0f1caa1884100d209044c4841305820fe44ff80e90bba28d41858a8293ff280c4ff878d13ea28144f9842728e5550e11a9541891e01baa9ed53b0f524ce49898a0d06ae0f1c209953d13f2280c4f989f513d61e3c213886d07220c1ca3d92fd08a554fe8f1808f1fa954f62ed807b14814dde27284eb0a96151c2649376aa7754ec2ed85dd152554ee4fc85d914094dde96c84ef09ca0e6c0958a0901e654e41008f19262617fa96cc4ef09ca01dc275839b01b204742fd8f191e22152ca9d8e9f1d7e3ba404681631dea27e43ab87550bb24ddc7918f1f140a280c15892d9104154ee3978077011200ac04d8f5b1f323eac0b1875513f23f6c2ec82b10d7a243aa9ccf112a72022404d8fd71f5618dc3ab8fdeaa733a7c78d808d0c6e3bd43ab8f229e233c4404e808f1d3d3c467e780891e212866304860d143154de79080891fb93c6678c80891fa954d63d08c20aa670de42c25531a72249fc039552f918e25b2925c1a726da492ca60552d806e0d1413e823ca4c708249314817902e1e1aa94c5c10a4654a2a95cc21040954a6330862aa93b1afca4e55278cd2151aa92c88b0409548e1cd8352aa430134037512589ea44922d9c5630b65547e83b85e6aa3b0ae403f5447a88e14e2a8dc85b19f1430600a90c0890f008424384b4931b23fc4c655198a42131ca8bc04d09691abe34086ae93c711bc4f144d9835e07f226bc4d7001e1364a8983af11bf237ca8ac8ab0535544e1d781650281544605881ad0295543e1cc8352aa1b0d3411e469b8156046407146958d361a543c3550b88e611bc3af55098072126a1a1c38b0685541e3fd86bb121d244e1988431122547be1cd80d902551a9e126867f8cfe1a9a488c40d1041237628091ee89bb1af415783af09ba244446e88ab02820034a5555058b6e13ec12355038a02130c24a55018d261a64a7fd21d0bf153f63308546a9f714042618496a9f303dc43854f789c2151aa7ad13100fd53ce3d38574a9e3204437e54ef88d609e4196411581de154a087c11506be043a40ac38b0f8d013e0278814a9db1484291858aa9d709a4a74d2e10f91539e1d08480a9cb03dc2c354e386f20da409654e18a0e1272a6fc02704854f8e9f1806aa86700d4a19806aa9bb141ca6dc0390939388e28c8e22a9b3062c07054d78b521e3c3e3543d8bde1e9c40d46218c42112c42140d78b0e50f42c240cd81ae033401454d5a622534e01f849c9eb30f8c1f483d719613af67ac80891d7930de61b94d1161a0f2458854d1986e0f341e98c38a9970afca6554cfa99e45c415f914aa99f0ac415691bea6bb02a4017814126ba01fa61bcb0f186e0f7c61e52a5855a0ad495254cd8312107a87ac2bd056243d2a65c2ad057243faa64d4c9189a30ec1e48c46a993532461e83d5187153261e783e1186d4a161589284958703cc0e146e181b22b0a078c0f501e200a236cc6d909a21b826dfc08d014636faa63c1870ade00f40724e3d83122b6640985fc95af2b5c56c4d278e8a51c256cce3d011e36ca56bc08d014636f2563c0fb00512b0e3d78358958316b45608ad7158616545634ad78b3a165c6954ac18b5a348456085af1a4d16b656c85ad15a616ac56b45ad8b6216b46af4ad98b2616642cd8ad8a98b4dd44b754c1808e146404354bd8a2218ec29c54b1a41a069c7ed541f8f22507aa3bc9151355507627684e727571ef43dd87228087011c0218ef0a26f013c25a513580760372566c4ef06ea014c494482b959a20ac89a85970b22351289acd410b46357a415c5a91056167469e45458a4a1d2c2a251338d76144c45249dd90662772898c95d0bc544b641a8382a24b16dc2888938a23b24044784603808e0cfa2fec5fd09c2180a07ec0fd01e601b2857c7e328ed265e4cb90aea227053ca32814aa20b20a430a505d89921522487c4ff121e01fa4cbc997275540362378328932f00e44cb4f8b836a06cc5334edf82fa49d2712c5791c47011c2524ca58b9a06c43134997a9624474a608edf194a) (q (ReplayFast.packedGroup 6 0x28ac3f9c5430655193e27884e5073208bc16482cf255a0c7c3d687a90df51146334820283e713c42729331065904de03b813683771ebc06d92de824f01dc09381379eb601e400b801d0112023c75f94b5210d049e0938079002e00740b18f19296a54fa093c1bb0ade06ec3d7815300f213bc2728077024e114409b931325be17fc202846f07e207cc07482a31476282c04681331eb504de03b845102a6081433781368377054c03c8077002e008c06f81bb08a311440ab815b200d11467fd816720a106ee0a98023002e037c03b8085026f04dc0ad8f5b011e421a09bcf3f011e40a2093c077201e056c831407980f2049c09b81ba885b54ec55085df151d0b5627884e5051f1d4c408870083773c4408e89fe826f28d4093c077024e3d6c09b8077024e3d6c03c811d051d049e228842d024e01e406880d902c606ec08e80851e3106ee03b81bb05aa437a228c42d024e03cc03c80d101b201dc4fc8451037606e446682d5089610f450290df140e27d42ec884f13fa199c872445180f203440f8929e885b049c03c80d101b201dc0e281bb05aa4bdc0458fd5024e01dc07981c5037210f403c80d1089603640dd815713ea281c04588c9140a54ec42789fd0cce3f7a16ac4ef09ca19842fd41278fe6049c228864f00f203441cd842d02ae0b544f390e10cc2199c7ea8fdf119228143fc8fb9069e0d343e78f8714060aa443088d0919301e4068933913e60ebc7dc834d082623247c347f3824e1144327807901a2036427784e5216e1fcc0b081632196437c1a686610c0242ac87084130552282a3f9c127216e1144327807901a20e6c4f390e10cc2199c86f90e5119a28143fc87f321960d3c1a687cf2156280c154947511a327ac20289f4919b42dc03c80d11199193e03c80d101b213bc27285fb0c9e42dc86f816313fa54ec466d33913e60ebc865834d082642ac464c2a913d5193e27784e50bf613ac0ab82d513fa279c7ea81d50c9e54ec87089f51fbe21d4315445180ee3d6c09b812780f201dc08e81271eb60a3e0448ebe824f01e406c80d1010a047478c80810b7213f40b1929f13ce18c43398669051e049c4f582911d3e3eac7ef802b00fe22ec47e85e70ff21fd47dc82c529610a460d380891e350a3e7cc81a722c1049e15482ad024e0d347dc81a7236d049e7c381a72245021627784e50cde17ea040c08d01363a7a03cc12700ee02147fd8f5b010201e4510839b052242440b9929f0ce619a40fd899d011a022484c89f520da3afc08d92b5140e21544278a0326522812093c08114420e6c27284eb01e607c49ac812a810b020403c80851e7e056c94f81f1010a3cfc0ad8105067600bc05480c11196256c46688bb1192235c7cc808100f2288494f82910ce619a40fd8fd51fbe3f5c2dc84fd2532417c5539513075a0a743f8841f1f710216040807914420e6c082833b024e0de409589890cd219bc0f88451138a279c14781a7133a0214172916120624804907802f015216e427e86bf11a203024c4d3651441049e0408a21073613942758127025626240f8935893132884040839b024e04ac03c8333002e0074148845113ce4a7c14781a7133a19cc33481fb256a484473b89f5140e299c42c806f0a862802228c15b02c640ba148c4ef09ca19bc2ff931304010a3e04080791442279c94f81a7011a19a48ca41278102046c093815b01123aca093c0f30102046c03c8a2113ce4a7c0d380890cd23c6a040c07914420e6c082833b09de13ac09480f701e60a44216812705aa401c01780a902b603044e289e7119223348708081117618bc96c88a32612437c4f984fd051e417a093ca210676041403c839b02520de41be80f30522049c21684f109ca3cfc7b7802f0152056c99d80c113ce4c4c46690e11176282454186671fb612043aa82c50e01049e21682e7024e3dbc04f8faa885b42dc16a8f98824f0b5480390c302b6049a16ac1570336279a148c077026e3d6a093c2d513d901e603b807d00f23d6c093813781164142093c07700fa01e47ad8407082a28840fb92b3024e0234836412780ee1d5c84c92c113c901f603b912c80f328841cd812708a201e4094837906fa0b9c3a782ee80f31144093841107f6101c0fb81e922ee10b409c813709d61394510854709de005c00e8989139229ec522830700fa01e498e81a701120204042829122c244fc774862b0c4e1d5c3a784c7089253943be883e85230a3c14888aca63b3e647d582b10eaa3f6a228c41107f628841cd8017003a11440fb81e922ee10b44c4931d26d63e6298eca21002e00744c4808314b110b600b801d085a286a228c0770252063c07992d921c2114485b92f781163e6296cc6611411049e20883fb080e1054510839b00ee4acc094818f024e03cc96c50e1a1c23dbc0ce8fd6a1c3069c0cd90e0a5b313ac93092c110fa43947ef916903361142959c4e509d607dc2a5412789ca04a4093837906fa0b9c177925100d20cb294fc9fd002e00742165177802e00742168a6aa25b06340fb92b30325436640c8700955b06249b14a21820a0cec1998077002e00747888a21146a27fc5568f3f1eb63e646e38fcf005e02a40ad80a309f203047d588cd1176252c541807f1fb60a7415682a91f723e1c237827b22ee4a2c0378fdd0e5e12ec2898538955b28d44ff8a21020a) (ReplayFast.packedGroup 6 0x6ea759c4091d651b861cd86e0a8fb1ea4a3e554381ee3fda207c7bf081d4ba63cf92e8aa7f13a4380553d8d7e0a6a86cc50b21b154ee237832caa7301342639256aa6f148c334926eaa4f14842638548aa1b171c0be85feaa0b07c476f54d790324d62a5ac66f0a99175e2eb86d6a96316dc309547f8a42131c95a547985524ccaa39c6372209136601a8a8b023a05e4981923f09b1515e01a811d18454c8e9918722939f00dc4e75455835e119410053ef8a42131c72253d38d0248e29ddc5c1275f19942fd539f80765432519c18114654dde2628840a6d71324a3f5365a7a603029b1c5c5281d4d662e381830c014d460bd83b7035e0522981d35100da4c0c0375351809601249268a6700e54d2e0d885cd02f6052a99dc6610a954ad628292b4951700d45455339823a49da92bc03724ad4cc6a888382a6431484259531d8a9e23ea937c50524dd4c6606580288bdb17b4279415582aa4fba98ac52109861522986c74f24a14bde24485b70a2a229296fc68d09294b662e69456a5ab12749bc86faa56b1d542a452b38a124e7a94fc039098a125a94cc5230a95129e30884a70e1a1b6a94bc5550b05492e2db9400a36f1d3c264850124a145de2919526a25b02a4925512783de539a87cc401275d1cae21987db0762270c25447258e5613a439250df9d7e4b54a0f50cb8c6a44cc4ab9504a18702b40a450b180a24c82855c515277542a628486a0a0db210c1de843f083d20063ec8800a09f1e4c3ec86cf0ffd3ee63c98fb889a7134c827503180ee4c5208ac60b022940be0478fbaa0531ebc06c93fe80fb034403e500f89de13ac1d481ef0c55401e3c68ffb87261f127dcc6d50fb20f643ff4f8b872a535a7a6c07707ee4a5a09bc433026d3c6e3c587c683c313c427581e105d53c6607681109e0302247774ef591de22a2774c78b0f893b761c8878b079e1f6422b93510ffd3b3e0418f909d7f1e441974eb3872e37163d492ac9b83221c1d19328952b46cc0478fbc94f703440944a2b81a20632514c0771ece3dac1d78f4c94430ac47be4a11a1620ac48544a07857a0ac487b49ff83120d924ecc5af102b1e4440a49cf84f609024e5c79d0f9927269ba948a938f3a5c0478ebc938b3a640478ee6932b1f649c149898892210a476c7d70f6523a622083c491ab248c468d2fb0f890a66097943c852b23dc46b8299052a136c0068140919b4bec3e547f39f1601aa228c8ed04410e763c5947280b71014204805a86cb204c2ff42d5802e008c54a421b86fa0bba105c7db0f6507ce0d09092839b0e643d6823506b104de3ed860d0f6502063d18080824f071498681cc820f036c2fb812f145d02061ce8a0c80f30e743d192ac80b74b44525405780f2007402d82d51f32015c083808105460aa47d592771f0d041e01780311e7e0d347c3408185aa015c03c8017003a01b4040806b04c63e64093833b00fe22f447784c91f9e028c7d592771f0e082410d408189f213247e7405785aa3e6402d8137024e01e419d80811d3e3eac01581071f0e0824154805708220b144e58fdb00b22a0c476821a80af3e6415480991ede00ac4f589d1138e06240c280571faa3cfc27e80a928a9041e02d82d501023eac74f80991ede11bc0158dc51f3237041e38137024e01e4160834d1e7e02a40f98a3d13d627444e3838f07f6062402b810714763f5421384fd20be114c45a89231146082c1b241f385aa02047d5805b05823a7c04c8f6f08de3c447cc82b1263a07cc7ed42d580b6049c03c808b011a02240478451053a1fcc15882a905aa3c4477a8ecf1e3e3b74237875503e50b5603c8017003a01b4466801700f2007403584f109ca49dc89390ab222e0b543aa870108de49fc895841511934c6450147f3802e00744644451811e022403c8017003a2324044808d0116016c093833b09d61fcc7888ef51d9e114476e803111a222f403f8a8309fa3c7c78c87552925234601882090112023477a808b1d9e11bc78888ef1156086c9df82632a6e1d3c196832b058a0b4ca118f1e88a3016c044808d1dea022c767846f1e2204dc093807905820d344f58eb303123c642dc84fd279e265478d819708a11fce047808d00f2005c00e806d0fe6233626491888fe7005c03c801d00d6098c036808f00b6049c19d92770fe6132488b47f3811e022c1048031043623a447788f7117a01fc54184d109fa0a6c1d684c913fe54fc8f4846f10320b14a6642918e9e524a02dc079002e007402d8fb90112023c78094b52365016e03c801d00b60ab415c82b51f3244fc87c808924ee3ba202dc137024e01e403b8017003a016c0458089011e1fcc327806b1dd23c4476783af119a4b1499c81d7251e0f0c10183690ed619cc33487cf1e460a4446a48cd8112023477a8f111dd2139427589f3119a152c18a874f14a60b74a9b48cd8112022c7678f1103da19a41488a108fe701e400b801d0fe628ec1d788c99dd252d48ac47f380ee075c9478a0b0882020c51b405b826e01e403b801d1f320ebc02d83990c9e28ec98492c52672075c94783c3149e28f4526934b08821dac4278f6f146e4ab47ef820305fe19cc7d592771e21016e03b8017003a01ac0408e9f1e223eac04c8f6f00b6016402e89d913aa4b140eb928f040611043f9405b80ee28a44e792c503ae4a3c02d82030882))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4cb0c48179016205ab25c3e11641443687a910ca63f0e8409450d1830a0d3420c4f6b928607f2765cf6b1ee205ac7dd45698ad202bc06f4eaf8a163b2a754cea91d72056c757413f80fe56fc1d788bd116a020c45588d7027704ec09f800d0537136c14d507dab7e0ebc041931ea0af434483e816b20ad532eb2393b2829f50ec0a7510da9964534154910cabef09ec860823f24ee0cecafb5649abae04aab23c27904e60e0ab22c1af076e55a2b21c2a905724532b20c2a90572452a990c04d098e4c82ab3d5672365001e00390aaac7f528c12d8382ac5358a415682b91ef926be1b589aeabf7065cafd563d809a131c545563b811e022c86e56398b52168c63349af86d20bba2b8c9af0295157e28585710c02201c2af41418282003414d563582ea01fa9d7c5c1030e4eba7b5c16d02ea3daaab2c1752aca58d2b1bc18508de0812b1ac7f9154d58ce2bc863d1052358aa78c2c529e157d62768600a9770474afa94baac6310e4195562f855a3e728c6c661231958b6056962b82f20372b14cf812c4f0aa47c9562581123b4a1fec3fd01c95826b048f04ac4702247f556219032142c38151058a3e16fc0d39104a7cb00d403793e500e5587e21f8728ac3b053c0a58443038158561719614ab530ce4ad4561b88be4a02b0cc4710659585e19983370479548626395209f2f022c0508f96ac2b0b941c150b5811e42d2b09c2bf05623b92ab7d3290f9e1e84300546594664fdca32956ea677140c99d559f8666567ab08c4710651583e2fb8822aafb1da43b987bb2af94e760ba8161211130969ce9497184a1dac42240218e660082a59d40102ea52cab06c47b0eae0ca2aa5c2c12a9553ae1c994ea930711bc4c1557f8fea55fa010c73123f9006e010801b00d9582e3d693feac1302247de5607811e3a92b02c0891fa5580e47e85e8a70f16fc9c393c2ac03013425b55ff8efa206aafec08f2bb157ee16994c0abf302247974d9d81123c926cdc0891b3a366c1c155f7820a03223e4c5a90f9157d691f9276abe71aec39886d6abe319bc28185feabdf470c0b89044abdb150c3ac42918a4a0a429cfc34d273d01d601a8074abd7139c2708548a73f56249cf55e98e621aecaf24075830e01d2af3c2b1057e3e4aaf2c7f702e2243aaf1c6510e7614e21f9c3f30a7155fe398957eabc319bca49818713153b6e04780891db5577e0b8807eab8711bcae155dd8f721eec44f55db92524932aebd5d7040957660448f14abaf03cc10055d58eae5722510c2bd1441574e0be8f60aba3047403955cf8af252c2ae6c6bb0e661b72ae5d55102a15726339854cab8f137c31352a1823a4a82ae2d24d2669570e160832ca9a305d4a6855c185ca20d439255bf875e058414a94b2ab7b096ca5155bb8a0619b42a255b98b8e060c2ff556b869a55aaab7c1812add4fce281866127e556de2c1876f0aaa02ac34d8185255956d6239889c94eb199453a50d182c2055c8684ad983162b62ab4c17d2ad156ce0c385fcab6305ccad7c7f5121d56b628a9554ab57083c01455a98666038aad3c5c702a156963858610ab47078c25454c58f66531432c55a1831217f2acfc397070543fe15982a321fd5676a0e8a1e82bf042c0af80c2ab3719942e08962a93b0ebca4e559992fa14e2acbc7bf0f7618a2acac7fb02ca179a2a9c0ed0aa551a61d78b0e8a231444a34559390ea0bb2ac8d02906ae1ea42fe558f90262282ac6c2510505562e02290aaab13009c89a55878d76145c45249398d76145c49c5585912a120a421c43f1085560e107868aab031af415286dca87f1704a1f557f8d761b72abec823113144ce2dc9132aae355c429c50df87c2437aabdc0b1005155e61998337048555de1b68282868f1af435d9148823308bc1cc841106a502ae01a81190156037a090c121068e5362abac27d04ea0e0a0bfc17f029d4d5e0c585fa8c9b1af4155935689bb16e40b284dc8c87190c3265573801a031a93ac0f3016249d2ab8d133128955be2e38600aadb06742df8612aad702b40bf9134aad3171c0a64639a83213ca0b7c5fd23e205bc31c87fb17154fde2e393f6a7e308ec9f853b380324ecaab3c2ad057243daab2c95d00fd558e2dc81630bcd55862378422aabf138427687009d5305840b88ea8aabb144c39b86510a713b0e2dc85b71d85556e87481732015556616290d8aaaf142c37d84ed0bf154fe26f953eaaab16fc45254018b6e1afca00554b84f2552a210c333066a1082856c339066a053a824d0ad02c64122aa9c0ad02fe00ec1a680e4aaa317449d8554f89c255362768702aa970d1411f554989be13a4381492b887224aaaa3c7ad255955163df80ff0705544e2858819031220da953c51b254d541e0798128a9a30afca8354418eea5102836d31b20d93b764308edc9eb33d64a6853cf8b7e4f3a9aec15b26b944ce27b9132a8eb1e2ca3a50df8716437a774c5b92a25041e20a8106885b054c21644d790ba3ba2008c01109ad389628c8e24a54b0f1c9525285856e4a12a57c035295d43d615f90f4959b0dcc56652618eae4982a46c397291951ee3c7947aa62b140498a5127887a449a08ac58d02291a6e01a869a9d7f0e2c75f46038a32180a105c43304150d0e3c883429c7b19c471e549187165242a47c433291d417e27e905e92eb06c44ba41bb880e) (ReplayFast.packedGroup 6 0x20161cc8dc49007200c3b1880488bb11249cd4459882608bc03c435d88ba0d7422c43eb87d60f646584a23a5fa507a50cca19154a2a5c3078a1a9433286454d860b14452426302890917f5289e5248bc1144e0bdc5184bc1860a0bcc52d4a499492289417e8a3697732ee462f8bbb0c1e31aa5dccc63177218245e04c638c1618346314cb587960f941ee8cb49a17343468596971a1d5a9602684c500724b3c037929527a658029acc03926b141ae284906aab6f141cadb5695807213140268070a54b3c141328996a29b4a948a6568180725ad2686c8271a19593e42a9694aac7141cab1513b856644ea9b9c52526e557ce27d95f2ab9b13f4b2755ad891256b2a77c4f72b99144627a85108c87071432153b9858253ba76ec4271db9498e24493b8853f0a7c931567f8746437aa0ac0ad2829599e0b39666acd710ccb3f54fd8a0653f299dc523267553c63a994f0ab3706d4acd559d8a56567226bc39309ad4fe607f96a481f703ec9fc4e05acd63812738d6791ce1432e27a90caa987146ca6153f580ee4fd2469c04f11a526e6aee89b8a83313b4a0c558b8fca13ca611c4c12b1528ce3d58574918b171c01e856f14662abc0f88c228c07231430145b38c6616cab10c07326b64f2411780dcab0f1304b10542f8912561a4eec52b13b945f62809680a29b4a148a682a322f94cfe9bb950909be4cfa92dc6bb285e496ab5bc7810d415ad6264936b0a424c543a59682ad671c8c99190528a8b19cc2a256b189d21beab57c7810eda15d2b56d23b134e41c2b55c52109863912b54c56f007a53eaa01c6ef28055a9e2589137271d5a9630e938e959f346c56785b11aa15a8e1b482e6a6b700649ad50ff856e43fab50d6a11a1a5a6468985991a015a86686969919f55a7e08e818503f949ce0b9927320bd5a762ce8ac49a8305d4a8e4d1d8b7218cc68cc1a72421345e68c8d1d1a2e16ac6a04d1d8b26165468e512f8032007c0374ac3888e2b0a69ec2b3056e44ba68ccd3d1a3216646a2569b8876111c1015699ad2e342c688d6972d3134366888d0b2d2e3432688c85110b2212c688569990ca362ab4bc86b10aa5a5a686c85110923432b4bc8611b115a5642488531a0d5a4e1ba87850b095a466e9808d1c95563618c958c8303171c0c085fa82ff17440bf5359a6ee131402694412709157e90e855e87fb0ff49ac53c18ac24f02b47c2bf2d1b05c43e9568b8072210424b87ab2d131a0c35056878a561cb439388330ec15a162939683809a12d49e9806ea6af19849ab5681899245daadbc56f275d005600a8051272e1262ab1c4c929fb148ca7e4edf83623b7aa5bc41710414fde3a79314a61f19ac9875075a0ea51aa693c8111a4d4e169bb9347253d4dce3a3854aa6e313f4ab1468984b21a2435943fd831602b41fe93f6a67315bc03a4349806a4c0c08e933904f60d22908c51d0af24e1471148e3ab6e16220bbc34102ee238c48650df91221f3a7acc86121bd242e197890b04d930de34e936a969305840b88f30967b2e845ce8853170d2cee61b8f5916922cec1e58b3c96930f741e88b48a2770ae4154913a807700ec1a68244a3db023404d8e9697f74844904863523d92fbe9b88bef05ea2fea9b8c2fb060630ba908c6370c82478a8f2c90924224794325920082871b0c34540f986fa52da067c0f90286033c9b9506ba81e4dda48ec5c126e241ac48e546b8a0e51aaaadd55b02da059c81c567f8fb60ec247fc55d01f602da470c7a10f9d050647088ff028159f62b080c6ac5700d4b15567b811e02746c65679811e374ab15c33306720474b155271806a49c2ad0c8192b4159de72582a31c6d59960be9664aceb1b04285946aace7054c938567185de0c92b37d66f1c3a0aa4714566f85660a8c70d566d80ca017c014566b811e02846d355a7866a0ce4ad3543b841205660198158a15b0dc41ba833506720524a1d90acacd30b0cb0b4deb834e37aab0bc27b2c2d599e0a9817302b63824b328deaa5cb142c9725343866e0ce49a156658b8e42b2b31c0df07360392a59c2ad29654d7e346935f0bf105fe05683b902fd59863f28786acbf191c29c565d89ce1802456c0a90b7222b2b2dc4f5224a251c28848fb841223eaac8c39b2b21596601f850709310fce27c83f2ab1f203caab536388e2563a30ac5c326c505560ce81550b7e1852b2bd21d0a0e198c2fc889d0ace20c43c343f38c8e0fcc82f5655926625a430848fb81520ebc45388fb08a159461539650aca702b40bf5651875e1142b10c4890b6e24ecac5557f89f655faaf9c7f52be52ace559952316194f361c98268a75b4f34b10496d92da05529b3c5bf275a4d9ab27c17320be2574a5c46178a2e20a431e85790c2d59060b0951d80625472ab6c4f909fa47c28f9d1f3251951e635f820928f11c262518709297954f64ab94b892db55b44b3c8e112d924c63be881c91bf03dc2c4482d9a5e20b46904451841254f2110c5bf02ba0ebc10486bf054e237c9464159867a088209ec171067a114403f40078af20674ab685bf02b225944b388d91262001c09e5617806e585a30ac8d912ca1852885c15b20f141260b69048a1fb590487e82ad2215576e03395da9ffb11ec33882049ff33fe40b081751ff9384e71d82a91c4d38467088e1307055936162964cac230b143a99610ac9b)) (q (ReplayFast.packedGroup 6 0x1dc0a988252052193c30089cd09a607ec21691ba8c9f0e6c81484ef09ca01dc6e2962f02a617ec269847b0a6b4acc4104317862e01f42728017003a13ac412839b143627dc4f98a870a92280429a91b30c9e495c0378eb3063a2732327ca010a6a46cc4f98077153a193c4f4805d218d2a765008535236613c427289eb139a371454e805d13d208d437f94ce953b46cc1568ee6950f27dc00b801d06420c6c19189eb13da01bc4f4828d00ba3baa50dc31700fa13bc27284eb2052286c1908a8703f611ec2fd85471d7a01ec5224a87862e01dcb794a1b862e01f4272807709d6209481485492c5e13bc27280770bf6134c0f7847b1d7a2a745438a6b143614d409991b302ea422275ecebd2366470c325902e9d7b01dc26996c7023a3c4403b816102ea3af4328909eac5f07ecb7955f5849653aa316c24b279a0e4c3c794e8862f5bec1cd95f506ae032c412831703ba40a4b7f832106360c8c17896e7218659fcb7996eb0c5a022cb1756ffadf60e6cafa8357104a0c5c190831b255a0774191902903de11ec86192c110f20bc4b7e862d2566533a316cb1516262c7c3c7862cadfb05840ba909c9c735b6cacf87bf2b2e38e474582ad17715beeafa839b06ae5bec08e9608adf73ef404590ceabeb0c5c81487ad2dea57d2b7cd0c32def07bcb7355f586460c841cd95232182495c09552e389c657d2316cb15163e2c2c57a85a525c50c5e81483170f5a18b4a9196f581aa126ab78cb15169a0f645ba4f259e4a024c7f1539da73a46cab67c12d27e3299c9f2462da0520c5c3d6862c9d2756440fd8128862f0e6c956902925660e6c95696cf06ae11ec41281dd03de430c23280cb01aa5bd44108e9306260c5c9f8959f1d0a37e40b18e8ca7e3083412d93f104813a4eb67847b07364ab41ab92c1104a07740f790c303f6119406a90291d260ccc3dd96f69d272084b78959f1d263a146fc8e5902ca212ab78c2732de15bdeb238327047218b2b7ac39b10f20d5ab79d6f320f605ac82a56f382c2055c86756ed8f721eec44b56cf87360d5c06a92ad20525bb4a73843b2d9e5bc624d8239064d5afeb7883d916aa2c94b5f8af8ade32bd45858b1f2d7f092cb5f4b3d973e2e8c4288ba690972cf4b78886310962e32b78cba310d22e2ab75d0552172433c1d796eaad9f0e6cb6792acaddb0e6c95696ed04f604b2b76d6ed2ddf383c0458dd6addb0e6c199846706ae4f949ec56eb855a2c3ab74cb6916960f6458956e7887a5b5ab72d20922d20ab4ac3448b8bfa4b6c2e2848b0bf55b8e90c92092132059472a56e18c522e048de49cd939a293453883d714095b7e03096d4adbb21e4866867cadb71eec21f959eaae30e6c1ab87690666449c0f79287041a55c2133c39304ce4b843e356d988761ef412e959eadaf053c0dc56d583f604b2b69c061095a014a53dc1f514f55b46265850129a55b3e13d93d8ad9b131409656cb863610fc233872d0eb15b261cd8128ad8f05c47fc56c587360ccc1ab812b0ed2493410689cead870d5c3b780b6ad83551c83856b580d2126ab52cb4f16aa214c5ac414f829e05229b9cb9316a20f6458c526784b2499a412c39b08722094b5292aca4cf097c98c482588720e6c199937324ce0efc3b996b510495afe9e6878b2d7d2096962839b08720efc3b58357104a4c62b5fd2e10f853a367428e8d1caa3962b5ad28120e54dceb5281dc9c17382c0458dca9cab0afc3fd8b209c03380472a816b1c1538060b681751c01499eb5a843926e6499c94756bd81123be29b9c4e709c24dcab5dc07b17713d7676080891eb92e06b5d8b8116f2183c5c64b818c1a182c5c056bb95d22b9c3048af2ad7302247dd56b5873610e41ab96a58ed60efab4bc4ab0b0d2546077839312a158c604d8f02ac43151c74e5587962e2c842ec8b14aae30e6c1ab81250f5a273a412c20d104955be9f89546a93f0e6c199838314ce03e4129824f2633035498c50e184a64382a09c7d90866522c39589bb054a504a77ac7db122a4dd4b3582d7293d057e27b9570805b00b42b1815e843f082477a821e92cf14640d3863312cd4966039935b24b25882a58d6852d4951b62f88546a84313eca1047218e420ba2364c6c909e54dc632487f526e12a9e3fa8aa68f9b1f3491d879d0df5518611788049e33167478c50e1849e00a23e2c78d0f8941465b785a517211f963f2883c87471d1ca36422389c651820f9d0e120a207cc7ad421d874655ba001c22300060872a46c7572629504635f9410800f145400352918ed64a4207ac0f500a550163428212997f32fc1e48d068c3b1874a0254778f021dec2e9546ba91a038a9fac6bd27d31454ac34bc397ca2f0c3888bea931f525c19544af881e00a425781010b111d0625487410ecb26444df46a58e1e1d044c7897925f61a943b287c4a797470c85283af22e54e6e94784412c614dce94783bf015a17449fa536f86ee0da41405367a8624fa297ec56b0ae64f2a687d4310dd64ed2372c6e509e532c6360852b2769318e394872304ba1aca61dc509253d30e601e940f09312fee0a0840a9783069c9b349678af24dbc4b394b0954b3fd4a3540c3815205740614a9b8a0a4dca1f4ca9b154a0fbc1f48cb8954b2a6c62683ed18712a6e1f183e707be30ea54bc7d90ffe2926a3b93829463092c17d805d04dd) (ReplayFast.packedGroup 6 0x237c2c3876f255a0834b6d9287224e18aa29fc19909c2139426f8ebd062e2094814839b066607ecb6a96df0a7e04a4033931901965b9cab788e711025384b668677143e18bc9438587041a1dbc95648e7833213941cd83172dbe07ec09480cb2ade14fc91b867c8c5b280c71c805686bf0f6458b435190a62e9a16fd1c32de21684b714271a21a2c5a135cb8b035721245c641998736066478890292d81068e59e885d10922e820cccdf104d63af481488250c9e286c3169127258206640d181ab06a109ae1359029104a193c50d8ebd0c5a37c489392c10332068c0d5899d0b4227ca135d029104a193c50d8ebd0c5a37c489392c10332068c0d5899d07363c444fe8b8916da163c5bc87bf06262cb4135828d162e509c838426b95d22cb40418f5083572674190831b03562c5c596828d20c906ae18d8321042a06ac2d08ae5162a2ca4218828d13cd06ae5778b1f166a020c1468f50834706643168df125823af4327902904e2068c5c481ab238618f43288649237a46cc8c691ba835740a4412864f1d7a18b46f892c103322674893827103462bbc2188b8903a60854178839b075e27a4190831b06462c7c59a8b0507b2020c1258ba305be240c48288f311ce09ac134805506be04b40d584650c0a1834a378ba493d318b46f892c104e2068c75e864f033240a44128351933a2e744f481991d7a193c6f892c11712280c8148f1106a2215c4318ba5174610fcac9946f0fba539c7ae938b275e206a138c62d205220943278ebd1be24b040cc899d224e08545b98ae516da10c413883af13ce27ce5b8886913d10c4e06580d5062610ec79249e994364f2a4f3c2f106360c8c5948afb0496020c9e6911d05bd09c68e1863d0ca2217c43491bd23662dd45b8918d0eaa20820d1d0290c9e3af431681991c723c4418b81a304e258220d1d029104a193c75e862d1be24b040cc899d224e168457484310b1e2de43df8e390f620cc41cd8f11042a032c06a82f106660ebc4f3812d08ca591cacf8afd049208341c993cd005223c412d890111662cb40d182de93cf3c4418b827180c209c24cecb4d16aa16845a741999be24b04893839b0c9e3af4788821514360c5c178882503f65b54b6f94e700aa01a4212843b033209c67299318833327cc50189e913ce27b44ce83310f620e4c1258a2904e223c445981991ec137c61cd864f1d7a3c4431682150196035418b82f108f604b402a806900c238cc6f88895111a394c01489e9140228141c984d725c209c2729d029045a41c26f8cf110c5a38cc1cd90290c9e3af418b847b025a018441280cb2dce119c1998e39263208a410692870f7e37c271cc9f90b4227f2719c317073611ec0968061010240a43278ebd1c660ccc5b98a0317124c642c6820d16fa1efc9434e33862e0e6c23d812d00c2119c06580d51d7a193c4128893112a22345018b5517464c641148b1f1e4a0f6472c4df1adb638e4b70462da012085478880cb01aa3af4327831705e240a41cd80570c5a08b4a13823500525b7c030812d20e611946f88e332c120ab48b14df180ae032c06a831b04b63c94b6d87bf2b2e2e0473b462d80ae402410a8f1101aa3af450d864f062e0bc4412902907360ccc844902f213e37c421e843b08ca538c02a8e330c5a2ca457b878f072653a4138462d9ca618b4afa878d16dd394e57c8ff915b938ce57a8b150c5a2c2a6f8ca872b3e407c6f88e5328d238ca84fc225263140be03090c1025a1194817508980ae032c06a839b045239ec0148061025a4224232959ea113032c06a90b12da1402604080571e22032c75e8a1b0c9e0c5c412839b201207ec23281ef17122bbc84494272ade2c7c84f96db2b3e2e94acb860d2415427e5778b5504b63fe459a50899e2240a4838502f9cf6591a80fca872b3e394c1568e32a0132d5402b80cb01aa0e6c09680612dce4c645778229041a07cc58f8ff9166a10ec18d82ef2b3a528a7fcc083051a3e627aec39b062e3c44065956f00c204b423d90732dbe509c06a90292b2e4ebc8048f249e230e6c0958a1b07360d5c3b780b70f5a1e8c3b483171d7a548c3279029066601a4033806102521194b62924d062608a494e9697005227e450189fb0b1e015a75eca1b145707d45154a1b904a286c06580d12df1286e1cd8a1b02513a4eb1d8f7494370e6c1ab87692a462094814833303de07d4488d3ed0299193e412839b0666054c50d864f1222548c1ab95711d26556c3b487ad08ca591c75e49119222193e50d864f2de607ec2328ee701aa032c7888f251cb237e60b08df89e4b0e6cacf949f2b7a0c9a788d6f303f63b9c08e847b02a60c5c8148f2509163c42792d6f303f63b9c06a90292de60474a708f11adfa5822773c1532b222a72749c39b1d253af686181492766548a543c20d0481286e0a9839b143607eca138a87246e5642543ca1b104a07bc5438a9d023a3af40ba81631d7202247aa4ebd943620940f78a87153a047475e81611eb93af6b5c8f02953b5b1c7fc817322152a1e0a99029029a430c27095230472534a50dd6f3073604a4488c153104a032cb7c464f80ee58bc32784ef09ca01dc0a99029073617ec269847b143637141618910943701dc27784e52052054c2fd84d309d6193c190854b085a286c08e8f252739286e03b96c72216407a327c4ef09ca))) (q (q (ReplayFast.packedGroup 6 0x4dbc0348b6285e70e6c8148425284e08943c982f3173a2d4c5768ba1033e1d94581419f8fb20cc43d8824b07263fec4cc891526ea22cc476948b033e069482682d707690bce1cd9029084a509c112879307360bcc5d287651612092c1c98ffb05fa268447a826f00aa04b23b2c22f05910bce3678711059626fc4c883010e7d08965ab8ba7166e2dd45c98b9f17461f6c3cc8711095226f497d87051ff61694583812d00d22da203cc0a5145605ac18b96db02de2094179868d044a394c03c89cd03f627cc24186fd108e1d945ab8b21173e0a3436891468ecb45345918b1d0e220b2c36787650e7d273681496f11ca617f41af89cd0bb241bc4f48b0f075e45024f4c2ad228127365ab8b21051a451203cc825062e05ac0528a2b02de5b6c17982251ca60bd403c41e38b42214c4f4407985e640a4412816b014a28ac0b796db062e0894b7887991ca6193c21e842515be01e41ec81e3162e27cc1808b1c83c72c8459188490c1a16840f14225a05245ec11289cd16422c545918b0f16162c7c3ec884923863bd44d59243209e39624e6c9cd22f508968bd868d07361e8c03c82b7237e437c37e407980f20e6c3d1835713d62c2c17d8af5044a4c6402f828885e70294515816b062e5b6c0b7882505e645ec59e87a300f22c6411a967f139a2c2c57a82fd16392c665a88b2f16320a348a54b3da2f640a41cd8b3d165e0bd458c4b3daa8e08d41a889cd8546452a1a8cb21162a2c8c5878b0b163e2bd43ca88491dea26647fd42f3814a28ac0b5864f2db62094814839b26e65bc43d6835705e607ec23495b306be4b041ec85a1167a0d44b7242f38736551c3d68357046a08b4040816f09060854814882502d6029451596f1139a193c21e8425062e5b6c1cd8e3905e604b498c83d900c21694b7443d996aa2e8c1ec8b1e85e7211c7298e3505e62e8c5838df916410bce42396bf05e62b7c5918af50c1a0bf472cd0bf162d0bce1ec82f315f1394e5928b3707b22c2a71ac1e31c6a2c941ec8b369c731e3c3ca8ba29c6b078c71a8b5507b22e8a71ac7c31bf2266457c8b091c674dd410541e396422c8c58f88ed03c61f0a6fcc2f32be937c63ed8df09bef0e4ca3d4df1971a2cb45b68b89170e2bf43c787112b463fea6ccc7110e8314dc3a04d958b4216345078b7c96ff4b046ca8b8d165a2e2442491c3235a0f6417d8b1716fe2bf26cac5a10bb22e942e8884d1fc9350e5b68b2916ea2ddc42691c3235a5bc417d8afb16ff08bc1414b3d8bb2482453dc85f109a2e92514c5a50f85286e5c58af10c1a2e9a4a8cba315e22c1c5bf895116e90d7e5a7835f17151746577808316690296327843d104a0e6c2e884e114f6053204aca1b014a025404b90dc814b3f4c0528f748ba30e6c53d85d094374df486445d18c9e10f41bd882520520ccc8618149029a548c05a85d129a927ce0fd958493d31f0c0f1820a895b58ec7f3416b8c9e10f4412839b02a612b40fd816b218604a20b5c4ad02de07ec241888d112a0c5cb6d90290736054c26992e312121ca40b593a9284e142c380490989be5972256c1530c9e10f418b96db02de209481484ad0906242486184d30bfa088c4c5880f11161ca40b5c2cd20ae27a44f9816102d6412a4f9c2af02c2286c4f9816b2099286e0b5905893d345ec15b89e913e641fc0ab90d293e71cd416b8c3093d341840ab90b293cf139427785fa922324442ed85dd1a9124466a185df1add242625696c8920b054cac894a5153912b6327843d06f6209425681532a4640a419989111dcd240e481808d11e5240e7a081711f7523ce8bd8171203112b6327846902a610f41bd816f104a430c08e84ad1096239c04d917b02c241ba473cec102c23c0a425c11d0ee605d40b1809b1d711dce0ba917a8d2b30542ef8c268d17168442f92088cef137c270862a895b04740a9902907360ccc2fe87a91b8a12b4107921d0ced12b60a990291316088c2fe811d095a171433bc5fb0a063a72256c39b1b8a1ea408e90290666207497f850b1d5e4c642e1921d00a61a5434584ad2c41193e1cd816f08fa567c3b48357023a20940f781f5218607ecb6d90290c9e37e48bd809b1b29193eacb87b90f7e2e04b708e771bee38d41d7899c8a7f565c3df8b81091b366404d8e48862f05bc21d82e685bf0e6c98c80292a4600dc09242bb855a56fa0dec1ef087a06f20ccc43b04b6567a0b7ca1b04e206640b742718736032cb61419983320c5c2808ebd0a7e193c1cd833300c241cc096846504e2013c26542718a021efc3dd8a1d1702366404e8e6a82df066427284e109be138c9da83170a0e123475e864f073600a40b787690ee64ab441182291d1905be0cc8317091a139401484e109be138c9da85071d7a14fc50d864f104a40a41cd816f2d9a1314232847b0102567c410820d132e0b3c138884b2c120aec33b82df163d212eb118f2a8cef582415d87f7164105be4128ebd0332137c18b96f7091a139401484e109c64ed428085070a7e193c33b862702de119423d959f041a0b3c1388643921247920b7c19909c20c5c24684e5005219dc29f84df104a3af419996f70c4e138c9da85010a0e286c327902901021a240b796db250e567c5c088212d96212c915416f841a3acc16796eb04e2190c8d991f902de47d233bc53f0332138426f839b0666) (ReplayFast.packedGroup 6 0xc348cf41158b421f0c80a865881271fc471c88472052225c0498ae316b22d3c4ce8b55086e1d92049c7f11c720714814839b06621f640498ae917122e3457e84310f620e4c7fd8999134225dc48a9375116623d43d9948b034a2e04383948f06be509c0d583b5093e1a9c1758b85165a12ac5188b6081271f643f890290bfa0e6c2ec809315de2e94582860d026e26ec4de89c1128225e44a989732486045432c865b07b22df42cf942716ce06ac0a1867702d6161c3b794d3255905ae24f84ab0d4e2e5a0a1d19d012e3f82049c5d90fb21fc471c90290bfa0ccc3d885a10f8626644cd89a3134a25044b987fd0cb2197c36686051702194c297839301262bcc4898a0f034a1dbc3c0855d2b964242049d3750866522c383875c809f02041cd816f00f20ddc23e81f503de07ec23f88252052013c0498b5716ea2e7c71c887f12a1024e43a888b16e22e745a98aed170e2e843c7860d03c5013e040839b02de01e41bb847d03ea07bc0fd847f06fe2094814872f009e05ac0cf8dc5262621d410680d50196050c85883b5263206645948b25165a2cd40498b38833f09248148b3716ea28145d18b071716096c12b8e39263216841869523042a53aa0b5c39b02de01e41bb847d03ea40a4b6c816b166d013e1cd837708fa07d40f781fb2052013c0b58af116ea2e8c5838b8b0106168417d8faa82d707d40fd93130c5a499a049c78f03c5013e1cd837708fa07bc169872f08fe211c0fa81fb04920dfc199816b1b8a4c4c43a929d023a1c9402783b5044a1cbc1808eff1f6a024c0cf42258e221c3c5cd419fa34e464433b929882d72e8c5838b8b17320e4c17d85370d49050e1bb801d03c24a72052c9f7005101e60528a2b02d6193c21283172db605bc814839b00f21ea41128271033e050c423888b05be2db43c78b8885bf1d8c179878f174a2cd416f8b9c85e72ca45bb8b7105bf1c44180874082870e6c0b780790f524c4c1388225028509c644387ce833f05bc03c8225014a28ac0b5864f087a0dec18b96db104a0ccc0cf82f308f2222c1cd8dc5084a025442393890a9a09c4814839b025a01a403084c705be0ed411496eb03a62d3c6f88b8c83a7074c5728ae303c62bca179c16f00f208949898143814a28ac0b5864f06f640a4241862d023a09c474e80d5073637143d49029066614d428185fb131657842a385c5243a122c40e95ab041e5b4c0a1422583f62234241419f82d6029451596db174a193c21e8aef20522dcc03c93130736371418b816f171218340cf8847090604742e88e9d0a6a140c2fd95290b8636547eb419f82d6193c21e80a514565b6c5d2882516aa1f6c18b8b3500f210940b7819f235a222c6cc8b9c833f2d545d28b3515de04dc4dd8917033e089415a8b1e844b2bbc5d2860d166a40a4a308468833f45ec8e1966b11160a345ce8b1f05fa51845824079814a28ac0b5864f087a109418b96db02de2094814839b00f2509c11282f3010206ac4e6819f22f6224c5b98b5517462e945c485d914f63bd44d58800912705bc81488252db6193c21e816b014a28ac1cd8079284e089404081ab033e45ec4e68317084a0bcc1bd833313d22db45a78b8b171a212477a91c3133211e44498705137e16940348b6093d340a40b580a51456020441296db0c9e10f41cd8079284e08940d589cd084a27a45a68ae316b22674b5287658c1a1d924f4c16f20522094b6d864f087a05ac0528a2b073601e4a138225010206ac0cf917b139a0c5c21282f30bfa25443ec885f112627a477a8b770bb227ce2d091b493d3217c4cc89ab0e0a3fec92185ab15f601a45ae41ab96a22bac5ca8b6f17222e0c3068e3903c5067e0408225014a28ac0b5864f087a5b6c4129029139a067cb52895114f606ac5c449cd8f1a1e645b947658f86078c4cc8b5726ea23b2329cb090c1a2b72234c2fb16122c140f18afa833f020481488252db60c5c3278425087a05ac0528a2b073601e4a13822505e605bc44984690eca047495682d109061e2444b87510506067c51a90e2833f17f44ce8951137e194c5728b7716e6067c57d49bf95d22e2457e819f1719194e2ec90e90ca647c24a8cba7137e2dd2234c081014a28ac81482250bfa01e414e816b0c9e10f418b96db02de20941cd810506760d5c094878908d225444ce8d4316fe2e9c4dfca1b1716078c5d14951a13240dc90480a9005e4d9482f48938c9e05bc1cd812d08d246b4449809b1e45224e327839b025a11a40528a2b205217f40b5843d062e5b6c0b78825133a224c6a18b7f17451d968148229145618b498c811d009a1d92449c0a5145640a42fe816b0c9e10f418b96db02de20941cd812d08d2350c2d08b7f17151d961178a2b205217f41cd9427087a0ed43b2862912a2486c3fd92270f2714248384765887a539446f855b0c56148c04a43b58c0a237c5c042f396522b845928b39166e2cbc59687990fb2183442685d911da078c4dd8b3512821ff43678b3311224b02112c39b00f2509c0528a2b02d6193c21e8425062e5b6c0b78825205207ec4f98483108e224c11282f316522b8459c8b35165e2ccc3cc876515ee3fec4cc937511da522c302860f0e0e1c345958b31141e1e0435842f3873640a42129427044a0bcc5a88aeb172a2dbc5c78b91059638e44de819f25f62bfc3e1822f20a2)) (q (ReplayFast.packedGroup 6 0x94c1998409080e1014b6d81370251089601b90c100dd04de0fd846f03de11849268137044a39240468dce844b1efc1124253812e5b6c0278409080a101c9ec81fb08de07bc23081372b3e1efc2468225ad762e020b7c2b306a1025e1cd809702de04ac06a814283c704cc54b416fa3de025e04b804f080a05bc370820d006e09020b7c04f081210140b786c10a121c0a0d5c85f060646b20d4c16302b640f20cfd0e702ae426a0b7d36b009e10141bb839b06fe0ccc20486fd012e542c0b793e5025105be033814282d7027c050918a8287142424e4137aa9219dcaa6862a812f0e6c04b806501aa04aa04bc39b026e1b8406c8096826f5ad40278409080a1bf4191839b050a0d3409540ef83f622542424093812617742ed8cd117a6316c64f8d171ff1024e0498ccb18a6326468b8ff91799024e2ef8d7919c62f7c6348ca31ac202462c78ff880f32e4c5b785d91705013e1cd882502de01e41bb847d03f607bc0fa804f0122024ca91809784ea04aa049d0290bfa093c12980d50196430c08e80810126212c014809701d1024603c804f073605bc1bb847d03ea07ec23f8825205237149898887111608cc0658091012718b4870409186ee11f40f781f5218603bc049404f873605bc03c837708fa07d40f7847f104a40a402780912626222c0a18093823a1dcc049813682870ddc23e81ef03ea430c23f888b01df047442580970127578474e4091809e0e6c0b7807906ee11f40fa81ef03f6209481485fd01221e8c1ab90c3023a024c42580978136239a049c39b02de01e41bb847d03ea07ec81485fd03de2094861884b026d02461cd816f00f20ddc23e81f503f640a42fe804f08fe211c0f781c5104a024c04880ef19c633b460685db0b4237dc09b89a312e6025c32f40ef809e0e6c0b7807906ee11fc423847d03ea07bc0fd81c5104a177c0778ce114de2f246058137061a0bec6748c8710fe096c12b8cef2632050c1ab858d0ede335c4828a0e81df1e5402785df073605bc03c837708fe211c23e81ef03f6071441280ef180e2eac2d08143181e21fc60485370cbe25cc4d187c282871f5c3068437298903be2ef839b02de01e41bb847f108e11f40fa81ef03f607141248825028603bc535813706060c3417d8c4119be3214a13887f2db2096c12b8cdb19ca337498c9007086e0d5c4cc876f12ee4dd4482867f11da127c307858b19a904de8bd8161026d03be0b7839b00f20ddc23f847d038a177c42380ee8287211c5e380ef8b4237dc4d189730cbe464c04bc0971fa90246049839b02de01e41bb847d03ea07ec81485fd009e11fc42381ef0122177c3ca83db0fb2067c8bd89b113564bec48a80ef06ae1eb408a814313e62ebc8038bdc828705bc8bd804f073601e41bb847d03de07ec23f8bb1061a2f8c43f8ee717d204c4a47411588620eca077c11d2c6102461988093009e0e6c0b7807906ee11fc423847d03de07ec0e28249022a35e46138bdf15421ec43c78393086204cc0a180d50196499c6b88ffb133226844bb88e5116623d40778d6102d64ab410a90b104da4f3446f80910c0a06a20b5c76f0f5a161c6b7849f0cfd050e1c9839b2a460d5c10a87ad1ade401c4d088f504da01540954115809e024c2ed839b02de01e41bb847f108e11f40f781c502862f9c5d985a10f1e37dc4cd89a3129e25cc08a865f0c0a14dc5f2887f17d618245ec8a0f0aa21dbc2b280b906ad050e0278093026620940b7839b00f20ddc23e81ef03ea07ec81485fd0bb6050c861909c828705bc1cd807906ee11f40fa81fb205217f42ed8902826f41bc86188f28127013c1cd816f00f20ddc23f884708fa07bc0fd8249104a40a40a18d471aae33445e98c1d02660e4c0b583d718b6509c6a49007133226849ba88f5132204dc6ad887f1aa614dc186826901261d0a0b5c84722f60c346a9887f1ab604dc4e1948e82870e6c0b7807906ee11f40fa81fb205217f4027847f108e07bc4128143182a35145e68ccb0f1610c409983db0fb24e0c8bd891912360c0c97d89b518a6401c0cf94271221050e027839b02de01e41bb847f108e11f40fa81ef104a40a42ee814317a2333c218813307b61f649c190791236430c4da83570f12067a0a1c04f0bba0e6c0b7807906ee11fc423847d03de092441290290f1605ac3c585dd108e07bc7fd899913364dd44a0819f178a050c43f8cd30c1a10dc4764143908e17743c58ffb133625040cf8ccd0a6e050a0cfc3db100105ae5d68c05086204cc1ed87d9149220020a1c78b108e0e4c7fd830d134245ec47a899107b60fbc1348743187e024e10a86cd05a1013e1cd816f00f20ddc23f884708fa07d40f781fb104a40a4040804f0fe2024c5a68ae516da2dcc57d878b1ff626644d09375132204dc5bb887f16e20c3429b917b0e865bc4367942716dd024e1cd816f00f20ddc23e81f503f640a402787f10bfa020423f884703de0714124837f104a38e4049887f033e17640b581430bb21ec42d087c3134626944b9865f0a6e06ac1c98b028357181429b8b5315da244c30581a516f6103c0a49090833f1fc4124839b13fa2e245c38afd1ff60c341c98999134245ec4bb88f513220d7c13793cd284e015402e821517062d84a9186cf24ce1d0c5c2852f0cfe127c265416b8fe238e442381c50bb204540a1cb9d160a) (q (ReplayFast.packedGroup 6 0x4c43028707037a0ba4576824904a20694581839311650c261cd804f078e10241f88407080a02040fd8271108e2254440855106122c7c58a8b2116461e2c3ec8433086a26649ba84a905961c3458596d9163510d658f8ffb15ea12745148b1286130c241cd804f078e10241f88407080a02040fd8271108e22544408551086a2e8c5ba8ba71c7215744cc8565160e12745148b688abb1f6c219891526ea0ec42548b370e1a5b645cc44358fb21b4c3ff8e390f162dca184c39b009e0f1c20483f1080e101404081fb04e2211c44a88810aa226c44d589b325f624544c88309086a15943ec84d707622cd4b6c855c8acb013c42381fb04e202042038409174612ac5ba455d860a135c3698b97174a1c3439f4435963e135c590430993564dd4199839b009e0f1c20483f1080e101404081fb04e2211c23188951102154421a830916462bd4219948b24821c3458d4435960e2e9c92084330fb612a43868b98861326ac9ba89150736013c1e3840907e2101c202808103f609c44238895110215441848b09086a10cca4596d90e1a2c02184c39b009e10240fd847100ce08d40e680d5019604b418481c721c25014b364551961e2d4c5ab8b59169a2d5436987d71c721ffc4d892fb09ae2be424e8a29169510d6584843515ed0ec6146842f076110d6146966a85c30c141c984ab1332268448088f513220b8464496d919ce093413780552da90b861828711049610d4170873f05564f3229ac04f08120f1c21987db022a523c10584a9026218140de8bc317ca5b643868be089571e3c7fd44958fb624549ba8115291e082c24a8bd2893b01a4b6a4495826218140de416f83f60e6c094816f009e0d3444a846303f609c403387ad080a101c204839b25c604b486c84950eea1a8224ac04f0812101c1af834d0196035403387ad073608443504479a152125a0b7c1fb009e11c40b7446988d20acc15190fa88d3440c1549140876741240b681630552412a1a8c605177210fc1aa431388760664a5142f596e22e1c2ec8b9e80cf019c17a91ee85fb118413a924c85eb013c20280670dc205ac06c87af05fa0bd413a959e85eb013c03380d90736118409442758eee15d20b5c03704e9019e03396f5009e5b24237816a844b4384141416f844a05bc86242258116027c7d641e38e0a405432f416b80ce542424a85011d39025e13d822480f301e453040678102019a03cc09b011a3a82033c2fd009e101420384090736078c03380792daa04b421b846f14c101e6033816b05fa013c202840707e210241cd806900f210dc0fd867d0252150c065813708be0c9c0a782532dde27ac189407983c60bf403c936b14f901e617e804f08de4dacb1d8fe280cf05ac0f1807900ce0bf404b82f523420ac48a042f5809e05ac0f1807900ce0bf404b839b08de04a41a68217932e0af490f407985fa0e6c0fd83b32da9019e04b804f080e10241cd8067025204b41a6806908fa01e410b8a11011602849b58f8480f3244403c4067809e11bc04b82f500d2019c879846108de1014543959f1ca20ac471542f5809e11bc1cd812b069a43ca0f1c16b05fa025c0278405080e0fc4204839b05e20d440fd81ef03c604ac1a690c305ea34f4181828508f90bd621b846905ea2eec5db8bbf0d162ef2234cc47188230fc3458c44886f561c21b846918d110de2ef85dd18a50bd617a8133162a2c7c58b84318d162c8217ac09b1d81078e027835108c207bc0fd82f102d60bf4202840707e210241e3806900ce10dc54382e72db611e417a830303c62ea42188bf6886f013c2028351023a01a423081ef03f60bf404b840707e210241cd83590ed21dbc21b8d3d060611f624e847d0bba176457d449d983a309c2ed8b06886f0474030806700d2127421b80b7029a1384a6d449d811a028c9b58fd0891b2fbc241848d10be1272246cbf105f630ca23cc47917de120c246849d97e60bec61a448d90be213463b4483811a3f921a8c2f102d60bf40278405080e0fc420483c7073604b42428069084a10f421f843b06a2078e17a830318062fe45d48af718022ff45fb8bff0f32212436a81e286a30d441d98479ab0e11e45f743b3a6d619f21a8c09f02df02347b8416b85fa025c027839b08e604a409680d5019601a4030816f080a101c1a7834d08c611c423983f108120ccc1a8816b0766561c21b842d02da058c108904d2ca605fc9d8447d8d2a2bf221bd587085a10dc23cc5dd08d3176c62d4437a9462fba0b5c16b218a028c9b590da82d74dac0b5416f809e1014203839b08e604a406a834d0196118c23882fd07e210241e38881112a10dc0b78351294505be4cb814f04a605ba21bc1c703c2289a1f7ca27038d0f6e278802887b33e5c85a8f6687af2d541468b3486a3393404f8e0e85fb0bf40fd827129ba0d421d9d0ff21e50846199959f25020844014435f89ca13bc300435185fa0c5e0fd93d885fb013c20384090bfa47bc0278407081217f43708405006e0bf413ac275150d0bf6027833305fa11bc230924d26d60c366df8e4c85fb013c203840904e217f2179d1a522da0a8c1a842df869a084c98c4253a592094c0b6905484e30e6c06c812884b70d3409442578a3a4e1a09bc137011a027c7ba425382c64b220b7c16f026f43240458fb0812f025c06a80d90285025e1cd804f012e) (ReplayFast.packedGroup 6 0x2560278407080a04942048303086e02340518fd1009e102420384050102049402f8473011a0c0c21b80670736047495b823b039a12346e581991551016e0468fd480af07342038409003a071c02b806f091e18b4516842d0606016c241405f809e0e6c12d804f00be118c23881250102019c3d68405080e10241cd8333256e1b8406a8ad90262025403092810eea11e2098c62d00ae10b42348a41148a168452540958736019c95b80cb01aa1b843d680290d0a02542648478812b013c02f84710129017e1cd804f04b6017a049cb2d166e217c59a4091962e2d3c1468b2c80bf017c092808100ce1eb40278405080e0fc4204839b06664adc37080d5019604c40b78211042e1bc40498479253e0184264819f090a1d24b7b814f0d5e06fc16f837f037a20fc3be94e50416024413383d8812317f4048826b0492074c2fe843708622c52124cb5704922d32135cb37165209262ec868a81232de458b8b6d15d22d3c0488b2c837b5bdc124852d0c0a082c0de41d3851a0f620dec3d904ce06f4749963b03a609ac7f7426787ae2c7a124d6f7276a50c410583b50959082e2fe8252837f17f4012862d085a382c124419f86ee10fc22f82df257a1d7c275872c8127013c1f8840500ce0e6c098816f080e4adc06580d50dc2017c092808108120f1c3ba87810ef61a0434296f9037e092421f845f033e018402694e50c52024c1da82f2812717f4105809308d1067e0278407081204942fe8081005218b421683a9141e28640cf42498666092210bc7ad042205bc19986a10eea1a04342821708be0926acf928104c1085e0b793930eb61d84292872c84231b8cb44420b8bfa10dc1a8819e8263013c1f884070736019c95b80cb08121014040812500be1b8406a81312dee082c0308327285a10143d6840907b6084485487010d4108461f8845f080e053c20485fd080a0ccc3ba877b0422585441f84eb09ca18b41d4854b0e02085c3218a448417117c95b833304160dfc9f8420b8f5a101420383f108125b6cacf87bf2b2e082c5c08e8a8263121421d83ef026201842a6809482630ddc124405f80ce0e6c11a81cd00ca01a437080cb092e04c402f806509ca0926a02802882630ddc13b8484824b0e6c0fd8129024a07ec138804f080e10241cd82492daa132433e867b25c62424098424981aa04940fd82712db9082e3ba820b0d41085e1d982168417557cb29825325c64362098c35f026106f671c878b16e90696b67812882df10ec18d848482d3020c61a41318b82526a092c1fb04e20204027840507e2211c2388895110205bc0d28131024a177c10581bd0f7a05a45f68c5d18b230fc62a84d708661c344e4899882d3177c20283f108120f1c369826f1bfe39440b181692abe37b4b298de2837b082c0b781a5024a177c0988881009e118c42381fb04e2020420283f1078e567c124831700aa099c369826f02c606f46028ccf09ae0e4c4c941bd85c21e2c6ac81bd291e353448b96d913760b2c64e42e18fb21ffc54b89b108664bec6ac84d7183d09be18282f71836307c6028bf90f165b64a09870d182d099e5f68c5d18b230fc26b83930fae1e2c21989991342266c9ba88f5128212a413787350ffd082e027840700ce0734065816f034a17540fd83f12df2094a0dec4330e1a523c4e1948a824b013c231847103f609c403384090736049454981bd183a08d40e680d501964384acf82810eea017c16f41bd809e0f1c20481fb04e2211c0d2812507e233444408d5b092a23c40408d57080a316c098846307360c141c9812d00aa09bc124824d2b3e1ef46a74125826222040278847010210141f88409073604946238ced19e206f41708c0c837b013c20483f1024a02046768a7108c611c4033839b0666490411a81cd093a339c06a80cb198e43842d2959f05021efcb0082e919b104960988881112a013c2318471108e07ec040840508120e6c0de8c791b161e3c105959f0f7e1ef46b68d830b1e04941a68267093a0a0469d960105d3128472e426798560c1471f41258102013c2048d8b080a31e4033839b256e0734092821518560154182824d04cd082e1cd812906fe013c2048ab1080a31e41cd80d50196499c87083131b0630ac3928caf0e1e0c141469148837b04c40d2816f110222540278463108e0f1c21987db037a266410584a91376245c0b1948e8417020402784090e221c3410584ab195a5b646c0420b809e1014204839b041601ec636420b86665b649208c00837b24549ba8534826306940b78881112a211c0fd82710102013c1f88409078e0c241748999122a4dd409885df1b1214d467541319aaa33343ed948f041604540988605037a2f3a184cd850bbe3542174c1a502de220444a804f08c6211c0fd8271080a0fc420483c707360ccc174830906620ec42ef8c19093a094468d959f0f7e1f0c2cc8d3e8763225417488471aa630a424e8a291a690cc61d885df18e230a46558d8919d6490414683311afd0ec662b8c19193635546669241051a352c198c7150e550c26027840903f609c444a82e9108e3fea174c78f0f16354a0d2c04f078e101c423847108c622541cd840907e2101404081fb04e222042a88309173a2c745d08b9f0fb206944cc878b16e23fec581849d14522d920d2c4330f620cc448a93750762523c10584a91666)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x414a0d0c44726d1067e3cb83e1065d01b601a806c833b05140e5410182022b1a0cdd39118421e7444e40d78aaa035a0b7c403286d055e1538450829f15e426d84d109aa12f431d814f12d218443858713297a2524251414f897a15e426884d51266252c384413188f64c3a077c6bf0a2e102a06ace4b00ce05bc01c8199012a14048db84c9262a152443c90cd09d6148c2b089290082066c07780d5029e376a077cdb90116380a06ac095236e06640339315099221e428085490a4600e4866856109d624a4020819b01de03540ce81570262122404594c31b85067670385791c19035619c8335012a019c26495eb0a021524291837506e206648db931510f200e4866856109d624a4020819b038205443bf88450f0a161c1b987830d6e03540ce8da71bd638320cec3750f0a025403393150332161c1b98783236e1adc2648339066a57ac28085490a460dc443c8039219a158427589290082066c0e081510efe211406a81f3091203bc0ab94c30263022c6e640ef86ea0dc40e0877f108a1e142c383730f061adc0338e091d0e397c077813101a9066e04881531cc23a0c73c8e891d1e1224a614095acf206646de819d1cce13f40cd8e1f2cd2585c13d80951ce20a74160868d1c5e46cc35e81750ff61b7c4bd898511ae22fc541800101163ba4702962b1bdd066e0cc819b1bde067c717419b9b7a58ac0cd419f80620aa40cc8dbd033a399c0b184fd00fe22d446b808b1c0a02440c2907d236506761998339298e066e0458e04833359e4736803900ce1e141ba8501236e4dac2648549219a13a4a7685230efe0dc442280670a9a1e0c3b8837306ce1e141ba8a0d0aea19bc33685f10bde0704094807304f61a84aac82ef090206640cd8dc32d4237720ccc0670332379a0cdd66700ce17440d1808b1c2d0666b508de882af054c0b6966702ae42b46f988791bc104c609881a1033a3724ad38da482633734740819b2b4e37d2092c669253103be73a85791d0103565eb8bdb0e1a2f52049c50120b901e668696991a29019e03c967700cd01e603380790eaa024c10a82bd1c25024e03c83670eae0dc43aa8067053a0dcc1ba80d51c4e585c6cf8e3b055a46fc04980991c2103560928067053a03bcb0b807901aa019c14e87550eae024c0988d91013237ea098c2b100cd0496033829d066a0ccc09281310646106c15882bf1c5904c619b8333007e08f2092c06701df0ac470d409388de024a06ac77f0ee21d543ab881c81271dfc3b883350666106c20c81891035019eb4887830ee205bc03c875500ce585c049406780ce04c46e982dd1c6d019eb48831f06420c5403c816f00ce1de43ab875500aa049410a80370582140426484970ee21dfc40e83670f9e395c06a80ee82df0dcc1b3837106ea366c6e9414f81163852098c0671d1d04963c18771012503be3bf8771066a0ccc63e8c8307aa0f4c647960f164d035619a833301de0e340928c81191232b465483c90f220352092c38d066a0ccc0928ca7190e31fc12683cf0f2e242a092c335066621847ac91c3079e31ea077cbf517fe3d6460040d5849a242a065c4170409025601b957881230ccc19c927080cf024403c874f00ce393c0468dd880cf01e43a5874f0a4a0244033872f0ee21e141998339012a035435e80cb006e14049b584c9092e151c34680ef235a36cc27f808b0db637f44c0917d1c8a23f47238e430aea59cc55340ef8efe00dc2648501092e50f49b5837306e20b9c3c1836702621acc09280ef00e608c40a7848508fe07e4210414f866a0ccc20d94c9011a36da077c0370ee20dc41b383370f0a0dd419a83330672550c077814f2cda08f4166841d021a49e20a7c037003a01bc1188a43147e12845234131a6d600dc1b883672a424b3c9a1823101de28dc17f8a3c824b02346dc40d58e9e38a40468dae819736ac0468e1c812b1dc403c809100ce1e0c10a80938d424daa048c7490e8e2b5a03cd6791cd9019e033809b011a3632033d67b00ce01e40448db280f359ec3a78e6c80cf365c3a78d9280bf12f429c40578d324d9a027c057073604b4027846f00be015c0928081080a101c204839b23de04ac06a80cb069a04c403390e10501019e02b91ef009e07bc237805f024a1014203840900f210dc03d80670f7614fa033c04f080e1014092840900ae47bc02f846f00f210dc23e8303073604ac1a6806722020aa489f4067809e10141cd80570256032c06a83f108de11cc2038125081247bc02f81ef00f210dc23e8303235a020403d8067069a04c4324831301223b3c049406795e22bbc5748add03562b7a02fc057024a013c203840923de17f202bc12500ce013c203840907360ccc02f846f08c2047495b8057012a018494085070bfe139c722830c812b17f411d81cd2a81015e033839b00be047495b823b039a1eb4027833300ae0bf4247805b809601ba02bc3330736013c1f8840700be07bc230811d00ce4adc116823b010204942378473080a015c0a7840900b602540b7919f235a10dc324807b16da2de42c78b8882df46b41cd92b7047607341999193202e38fc0b9928100de4acc26491990ec2462439d82f480b70ccc1cd804f07e2101c02f81ef08c2047403392b7045a08ec040812508de11cc02b814f039a102423e8c1300b6464a0a7c7bf250200a420794a511fd) (ReplayFast.packedGroup 6 0xe9456483a71a721e444308d3b0dee0e14483899b121a22bc0e2841716d607f405d8f191a524fe41c7c7c91a3d0e1605e83411a3e02ec2f794b716d50c0667d830f1a6e0c2c60882ff192e0c1c6288239039e113c12882f10602266c4838283042a08c41178d31197a1e6c197431788265182180ccfb061e34dc1858c1105fe325c1838c510472073c2348d2f108e09441788a8d05060a241178cbd24fe34e44308d3b0dee1d843ad83170cde19a429e871d1a3e2084a8b8417084252442c78d2884730e1418041cf839e248c97d934919f60bfc64b830b182209441838c51061e34dc17896a304a20a0c117823919790e263e28d308473507c69c93051a760a0c10a819e839f33ec17f8c9706163044128830718a20c3c69b82f1038a08e41d281cf06030e1c65e822f2b1908e667d82ff192e0c2c6088251060e314417881c515920e3c0e7c1ad1992110417341ad884e115c1e383c9079e32f4a308d3a833b0ffc0ce40fd9a5e34e467d886d038a16bc1ca889f113603f465e89d9134a22c4076845706ba109c1838cc918a21004857410f85fe10a422d40fd90da10543d490af1992109c07e8c9705fe116c491891f25f62454a3d87c71a3e1d8c3c680db0af634c41ad823918a103f620a90af1992109c07e8c110616116c466892281fb1054a30831918a20c1c1f640979a5e211c0e28ac900aa0e2404b8d390b5e27644d189a5115e22c40e78113021e2f2c05d8b6b03d633ec92280ed878e12a204bc0972d3601cc12880550f720e9c1e984c7040603b4033831901fa0e0a076c203040a33ec5648389108e071469b889d06020c3c69480d501da0e0c08981ad115e05bc49389551991131e23d82e687a701cc6978ac90b4608ca180c44d061e080c06a9544812f34bc42381c5159201cc64b830107a633ec102838f05fe10a422d892326924bec04b8cbd13b234e42639305292d131e67d8d3b291208ce6c38d1e812f33ec17f8399098e1054a308dc507da08cc04b44c78102226a1f6c41528c242bc8bd8c51079633221e9c1eb08e62dac1e9807b18a10c0664b8d2f108e07145648055179607fc101932d07da03ac0418cbd060206ec4488d1f1a723e2c2d0839525d512a60f58cfb07920f8466490af1a750fb664b8d2f108e0714564838900aa2f2c101932d01d6020c18088911a7216bc9758814860334bc69b854d060214dc7d443d380e60e7c1f68cbd07a60e7c5b58ac900e60fb465e80bb204111fe9948d3a87db08bca87439f806a496218ec39f063a11fa1e9cb6b078e0f4c1ef83ed199212a467d429988a6248c9a48341017e02e468f85ef053112b62ce84ab8aea155469444a9925634ea250c7a3045e4ab224ec387010232f224ac631089a066c0cb86310a9a079c69b8537089a080c86e448d8496121666490f9192d120e69b8d2f0a9a14dc8d944818b8217fa23ed58b290110161cb840508fd11a6433886d061634ec69c930518210976391825d0e51118e284924e88c3142461c445f8a12125a21bc08d235d0c36719896e81fb0df418680fc886b02347de443380724332186c03705050c2618683088863139ca7b442d95860802210c8df0c3a07f2207d4a11035101e2b795e0880748dc55792f315950ff62b795b287e31714a50860087df065c0fe43d99ae635d44308d0287af226ca33820086cb19c41b243b38f4254aa1a8c3510766056c84643b382b6023c7b043a98a0e4a7c2b3856d26ee0134262803909ce13bc2e2838d268651043c3439da476269ca70435182e60d440ad909c86a30d440ad909486a3059c0ad905506a202e40a983a91d523a5c28180b9076620dc1ce866f08de278c10095d7128604aa1d9c5030cde204c40583b3011a3adc23789e30402575c09596ab06d2250c41f85c10a464634aa1862487670a441ce43a982b60ea47b043b18d5e348a1d4c15302b6059c82a83b10e0e19bc0b884c90a9a391404684e72be20ea41b8917a8753054c0ad816720aa558c1d8866f0992391427395f127de00e486685670b061c1caea931b21420ea485243b182ce056c82a817102a60ec414890a287631324337854d1c8a139c29295f106e241fa1d4c63d1052358c2bc9082873b47b475b435181120d421c9d21d0c710e363df87bd09610dce30a954e86e32064409875a86a3056c7b043379af635f44308d0886631d24a38431ba43a159c7fa949a83830db41b481c0817f02fc1a04317a87a1d843f087df0a820c4e29e84f2861b0c34626884918950c3642a884f18e90c2663c8c4f10c231da182c03d0a0e15bc1fe4303a86232c217ec521098e5a0a163c6bd05561b6a01dc2c700750be62db87f527ad0bde3d4835685eb528452e426981a2548a125c24b05f209a2179c5b70a36516a174c3c508390b8636085050e8e1f3216fc5c113fd00b6054802c859704e4043409784f6025c92e8073047a1eb40ee428d8ac24b7a140d445130d09c601c94b0822b1f6408a426f84a20a02135c5230b9213ca133c2a3011a3d9a12dc25b174a216c5c4425b90aa21b45c6424d8a0a49a2028c0510d5a12d2124c7470e51085e28785790c76184a108c5b709f61cf43fa863728b22602105c0f1025107ce280936b0d024e120ecc5012619074e26492b4839702c4a6541c98be617b20dfc391037b0724a4141ab8b3a07641ce41a3887e)) (q (ReplayFast.packedGroup 6 0x1ee1f283e31a7651f45b5405580aa30446978cfb1592079469c85af012e32f403289a51162268c457886d07220c2c22d8363258501566978cfb1592079469c8097197a01944d288b1134622bc436839900aa08bc628807b01770c1c1ae407b87220f1c1f283e3017a34ec5b58bcb0f5203ac05f835680ab025c65e83991a5e33ec56481e51a7216bc03289a51162268c457886d072201541e38353255a37143d78d3b1136347c2ec868b2b66439202ac45706ba491421482f10226325c02a826e80cb33ec697886d0722019456485af0f95019667d83911a5e21b4a3d8d1f151a0e6c37080d900ca30448038d31045a08ec078807b07221f2a032ccfb072221b4a3d8d1f01b20734698878d0f8e165469483a501ee019409440979a7233ec697886d283e34e467d8d2f01b62b2404b886d0722269445880ed16d6077c0de835d08ae2f2c2128429084e03cc64b8cc9066a02ec1858307182231440cf8251074a226c70c838281db26944588d39012e21b407681e706b903b669c8391012e2694458886d03ce520c22b8bcb084e33240ce830718a1036e04b879110da0e442d789d903ca266c4d189a5120e22bc458832f06ba491410a82f10226015413282851821025e4368391078e0f741ef83e1079231445b58d3b199243e48578c971796075404b89a51162043a04bc9d928f620545648d1f0b2a034c2fb87a7095501ee2ca812b1a5201bc026954280cb02ec06a8cfb038a019462880971a720e4403d8d2f10da03b465e80db16d608141f1835d12464beca3d8d1f0dc208d41c440ed90da0e44546879107ba0d74491934925f608641a0947b13b21f1c69880b91a3e2b242ca87ab1a521efc2aa8abf252a550c2ba8aa504e1036e04b8d3919f601ec697886d00ca31440e280db28fa034469d889b039a0f9469891c30daa0fec76e8cc881b7025c69c8cfb00f634bc436839100ca314405d81c51592080c2d780fd017a0d748e18923082a4bec78d8d3a817b0f940a28d3a80f7025c69c806518a202ec67d81c5017a34c403d81f703da2b245e580db078e0f741e583e5197a332469d83990f520d5c0bc933681b703ac215839108a6248c9a492c7043232f41cc80bf01b651d469d841505ed036e2d48d1f0f5e17c425640bf8172036c08885a91a3d02f667d80971a720e440328c510176071405f80ed12464d2497d811502de32f43c88341017201ec0fb81ed15922f2c05e8d1f0f5617c4b5784ad0f8e51d44358d3b280634da03dc06500f631420b7c0971a7233ec0328c51017e02ec0768923269204541cc9547039a061403dc07b16d5057e289815e822b085411a8ebf197903b61c881c506ba114c423886b10c210a469b8d3b192e1bbc3d2831901da19bc3b040ed87220d74229886b10c2109c69b8d3b19921bbc95740bf87ca066c69d409780ca02ec67d809701da08cc62881151a761b5434683e5038a05bc69b86fd10ca46fc1ae892312424d244a080bf1f72200c65e8cc90bbe0fec5b5416f911e49fa04bc06518a202ec67d81c51a5e025c98292931a6212545e581ab028b0f2c1f18cc916d60514221816e835734dc3688d2f0a6e33ec43780bb038a0d7449289910e85066e1e383dd197a08d440240979a5e0e9c6288cfb1a76219c1f2835d124624849a48941012e03b69498d30812f0f9443382191f721b5465e8cc910061e8c2ee85d916d6347c1fd937a80cb02ec67d80651a6e025c69c81ad1a5e1534437853701da34ec44e81ab235a4ba424182c51a621b3c8ff40ed80ca34dc67d80bb012e34e40d68d2f01da120c20b819b040903b622c8cbd07be2dac0768495179506b61d381ad108e219423f41ad838a045469d81ab06ba248c9a48081197a08cc05fc797070e522405f41ab874e0f1c1f084a1197904564429324812f019469b80bb19f607141c8886b012e0c5c0cf8cbd12461e44468409799f634dc43583910f82071469d88990f1646b41888c9711aa043a032c0bb01aa33ec0e2831f022a34bc04b8d39072221b48d6889b062e32f40cf892326924bec40a947b0b2a347c69487a70aaa2764564831f00ca08541188343017259642ba419f821e06b42424065874a21b41c88a8d2b1a0a0c1428c9706fa0dfc1bb824f00ca043cb3688d3124603ec97d8d290b2a205204bc1151a5e0c7c05d8cfb038a4c1469d8867235a12740408cbd07c20d744919349033e0854142809700ca526208accfb022a0e1c1c88cbd047234e208ac31f017633ec0e281cf197a0e6411783171a7608e469c8861235a19c40d58d1f05322b240fb81f116d62f2c1f381bf22f6247c1fc8915022a332214cc8611f1616a44d291931162177c0d6845b16d63324215819d179506ae67d87af0dc24ab456483c707f210446648b6b03fa109c9fc81ab1a5108e644792c0839f073c3cb87911a764c1469c41cf817633ec0e2831f039e34ec1f08239108e223c69c8a2306b902fe05f8ac903ee2daa11cd1ad10c249fc69c41cf91121bdc0e783c7082e10045b58cc9084e0a620e7c82122f617d41ef8b6a817733ec18582ff061e0c1c6088c971a6e314411c81cf108e113c2348d2f06020e641d283a7197a2b2469c88610f2234ec37b8385120e266c05d88210bde0e3a05dccfb060e31441858c1105fe325c1878d370472073c423844f08d234bc1808399197a) (ReplayFast.packedGroup 6 0x4ae222bc01929bd1156362942a87f3203c338847b113a20d401c93030a16203c1fc86710d321a4c24794fe8843544c0be842088a7525ca2444498d321a4c2af437386e61802222d4af250110f6162900c88773fbc39b8fec886b171c1364433857a590a215c2b92c4d10a63f889590bc1109e37d93c10f250fee30886a307f51096b4e8d3288433b7c33281b1294a03ec9f38628883b20ec39444159152136ca8a40138066004a208c15d015208241d788a711b64a32200c1db0d7a175ca1241998a5606621ffc7fb23850e6e0b2839a87f7209c39243f98d824e9a14fcf9d1f620a7c7f64237806608da1fbc0fb02a10fb63da87b709450fae295941d14250fa629593ab24da13ca1f1c74907c50f9e2978e92870f00e413d838687cb0b04b0c43878a0e0b0c959869d0ace51343818807070d0f8e162880928e10f7e1db815087bb058c82a43d385a60aea1e6c2a726550f2e2df8d1887871fb41e143bb8b6e18d42f343a7802213721d1c4f52cbd0e6e35f85b9075e05040774395854e50ea1c9c43f10ea51ba1c8c5c128bd0e3e34e86fc848f05d412343898ff613dc36e84cd2b310e1e120823f041e1ebc3c34385878e0f0c59d43658f5e0e641ac425584aa4af21b1c6310ea6203cb7696790a161a743498699243a17e42b78567091e5134a07955906b60d9429b853319760d8c8de863b23710d8e69a83e107aa33dc66284770fd20d8a1b2d6ed2cae11dc4188363941a225a1b0c8cb2ae50d769a6884086a71eac89e4343a64254649b5823b27a64a54b4a40c981920d0c682859319fd0d0e2d5859919f9032667c8cf50b2a33ca062c0c90002031219ad4172cea0ef212fc399046a551a12cc25904be00a2197c4492c7d0c66829958b06a90c5e017835100fd0c3e24485b725750c2e31e9210817f170405f4065a6d6019411d430780960982180c08f1f4d0be60478fb0802b148428084c30966005425842f788e62282176c09b01123eaa16fc7e308720fdc1df40f3887a03ccb6b428986da0df414442a58b0e03fc31542a1ac763a4c0508fd2827b00cc09e429989da1c7a048c091297508b615f822c851f1124390426f85425272136c18906c909a627d82f882631d340984265858a0a3a128c66305bd03be24480ee849f0f941f541f190b207c20f2c5c103c9077e01781de849714941d142498a06463211dc4c9086501462948050847310fcac94237854e23ea119c0612bb508be2db90ca827b0ae409e422d805e5792114c4fd2965086601795b0842b138ca0c41f18e5e34420f3c4fd24e50796281935683c7198c48e41df857e57a20eec7b92af907562448938839f58ac26c41bf8876587a0dec7dd25b506b622582ec83570dac941419d8b7251e20cdd3c3281238920ccc5cb0d91015e2848056828b08a411b8028817f00e427085c9108228cc24b40b78332299a05acb45168621745a3406f823a046c082803922fa007c0ce866503ee07c40fd866b033601bc0a284df09c2138c28480b50936156409796af287a15d43d787a1016e529422283b7088218bc06b92390e5202fc92b831f221a067e18491c307d22c44b258ab2816b00e400f806f0336142427084df0926073497480b5016e23fc3b787810c5e5254222841d00de11e492b82311676067a05ac37b0672529405a83bb088a0edc98882cf104243f418492232bde48cc72a91c2833b047408d8039033a137c293852b092e066c07d8559016e05f40d89569106e18a422295930401067e21a917a833b0ce4011811d023600e40ce8841092e066c2b685590b82526c05b8a130d0605f41c9419d803e047401c84e10a0e06740da89630c4e03ec25a806f2d0a126cb579238833b142450e8339003e047408d8123007201bc469957501f6329405b876f0f021564350849a828b0ce400f811d0236048c01c866500de49040a2819b09be1384317951701f5066e01c8841092e1eac2ac8574828b046c19c81230072007c03792410cd6008c08e917d0f76187c30d8619249a4c0caba82510336051441f849b08be4a420cdccb12d0e05be271968a828b189c31786650cd604bc41f412982e2547208cc0770b8e4b9208ac76f1261044e36085250491001e31f800682231494076c25d257a1c8a075c0eb01da31ac4288c66821f022478540fd9d6a02247a240ed90ae21a463b40eb98de31cc4298c6481c702348bf40db8d661ad4343883b0a561ca2068c0811b0e038a05fd4850ec21ca205ec0d3247902ee55d85a30b5e316204bc27d006e01cc92e839b047901ee03b80492af50196b57934680ab34e467d8391012e32f403289a111ea015403d8c5101760f1c05e8d3b07ce0f3c5b58cc901a2077408c82690ed6304410a824b27f6325a05ec39b078e0e44a3e83171b8a2dac6088215079a123205dc07b18a2025c65e8055073634e403289a51162268447a8cfb1a5e21b41c880bb28fa0c5c2098b6b182240a4a138dc503be347c698821508ae16842ed81e306c2027413640bb80f6314469c8097197a01944cd894119f634bc4368d3b11361e2c8e183f9082233245b585dd100101ee02a8d39012e32f403289a51162266c4a08999122a33ec697886d072201ec05d8d3b11361e2c8e180bd16d60fec66484270fb2441c22a82a50ffd02f60ef85dd06ba0adc40140bb80f651f45b581df0175))) (q (q (ReplayFast.packedGroup 6 0x1344a2b8179276a4e3437d847504fe4b342b081fd040a16d414e87f1065601040cb86310bc20b4c4ab8961118222fc0438f831f6e00c4b1a4103858a0f8c21e953b26fe040c9c643318a520ca60478fc6862302b4a2b8179039e123c26e4303811e36ea03fc07f05410be6172883508ce263a12fc161042f0ab409f407f842e138c03f93dd231e085e051807f27ba0be20ccc1752a3a25749a9407f80fe0664aec8fd2833301fc059c08f013a3a9203fc0b3023a00d427082f101aa1d243608509033202cc284807f023a00d427083e92366559c18184bb093201cc9ad825f04fe4f24b168153042e478c27e83111f9d085e360849f0e920bc406a811d097601cc5458049042e142401a84970ad6161ca4c84990b5a39bc19486748623421c88b9159006204fa181c4e100fe02cc7e983e905e203543a486c1069639bc8fa91e72ada47c42db86331a3a0cc4846427782ea058c7aa42178a564eac13b8a670a560b9406d932280ff02cc08e803509c20bc406a87490d82142403f8199aab20b1421e826507c658dca9d937f271a19d4081c27f020501fe0478fd909f2023c27080b307d21424287803505e203543a4849f0d8212f410b852b275601fc1fc842b14f200740cc830325961bea03fc52b023a00d43a4849f0d8211ec335930f106608143f8949701da11dc0a98a792892050c351801d00820a742b08cb1067e16d449788b712b201fc2f480311f11085e0478fe7097a13e404784e101660fa4284850f023a00d417880d50e921b0431d82171bae0e5cb56867506224a2453c9335247e250c10143118af2142408e8749093e1b0413f88e31a422b4c6af882b0b52123c9c683110df50e5e23d857907d2047401a8749072e10ac9448a79266a0cb40208943053a42ac0fe892f02a622dc46c807f000200c47c08f7d1e9e3ba47c4439788f6142408e80350e921b041cb83e90a1200d424f87490d820ca40a1938d0df61584188c3110fe23f8c2db85e112ae24b449e83fb09450ca613f847b023a00d419482e52c2a10449814217897a047401a807702f2515c056962d09a210ac1b78073042e123c2da84dd27690e5e944933500e650cc4a183ab091e4cb444286fa86530954349874906521c9437c882f10ee0e5a10bc11d006a05e4268809103fa4b340cb8041042e4e0485543e9823a48dc2b781872672097c07043318a12515c19881cf0ac2123c46184290df50d2e284811d006a1d2424f86c10a564eac1f483f908564a2453c9335003a0d2c0cc8303103e1bea215c27f04be4f1c0a143f98a125ab43a486c10a564eac08e803507f24a2453c9335247e0eaa1fcc7490d8214ac9d58509006a09dc13f83f905ca0c44b0a9303271a1046247869a87f314ac28486c10e4e11a495e92d487d314ac360847b0cd62774419820305a611dc0cb86a30c0653021cbc69b28664a4c533883511310cc608e803502f258b4268839704fe07f4afd832a8167138417880d5093e1d24360850900720fe4aac82c5087a09941f1953b26fe4e3419882e505c609fc12a87f1280a040c1aa872309d602cc1f48e211cd238c46f28e6b1ce616dc154863703cd0fa627082f101aa1d241fc843d0a120f8c162938d2a7609fc24f82e3280a1b0412a82e504ca00e49bf810306aa1c8c27580b306621fc4aac8411011e36b46e58db11b9e16dc31a82a903cd02ce17280390165040e34982e305ca14243a486c10a560fa49d58023003a5854a07924d036615fc08140b3ac2a503c94080b3005110460478f4487f3138417880d507f210447a283610a7e265c7de84f908560c5c45a892d117a22ac2878749067a14d42ae85510a8215e425e84a51ec23e74004829a8a830c5c45e88ab1eb615047cc455dacea1994531853714c9154618b88bd11563d7c7cd854184120a6a29ac33d085614cc01c85090e921b040c9853513e22c342958cb12756343c2e4814329e61bea29fc9970d8214249a7842b1f7a127c0b8833d0a6a05f42e395111fce3f6426cc58909b114d67f18fe72b9a3f62208c08f07f33f4c1fc84e086c314241ad87af0d32536a09ec33d025204f41b088b887f3011c8d985090e92122436089971cde40b48ae90fd0822082403b934f23ea0fe425d91e71c4a573449791f111d6004c0be85c72876029ca4d868d09b90fe603b80390a120bc406a8749093e1264981868d0d260b940d79289027a4c1cab6872507f20cd4ab4453386a22d2479d413b810604ea208c99722ba104484644e189c2145e04780a31f6105960b2936c89c702347e94449ab6e1122270cfd3011a463a26ec4df09ce444c37d441589fa16e40b194f485370ebc14d935c882300cc10483af054e1044054841489b315e459f44d7814e5172224c039023a061c2b4856f246e160c22444d58982479a080c1010b111346056817927910fa60cc83e8898f1d2428482c52a7605ec21e938d04ee09fc17285cf266102be05780ad0ba512c63ee8873103d0b6603b82d8895b21cca3744ab80ee173c27944a9a54a45ea250c377257a4c8a24ecec502c6239a24dc1631d89125613d898289270d340c29134891b25d47f7448582fe21dcaa9403b830a00ec1a6811d2b11120e15a82a3229d11fe08e956a88f3142ca6b44778d821d143914469907226a222fd2f3007e5384ac1944a88b716e4aca4459870e) (ReplayFast.packedGroup 6 0x4eea155c17d0cca06c4a52883705be0802019c20905564cac01993d48c37186cb204577857e15da30fc2bf1db1004e155801289bb11bc3a684dc8c3b26bc506461ba4aa59421b9c507058a20640c483728c3306c4ab444b7857a0afc88744798f7e12da20dc2c508e2584423c88e9083518568b582dd244111e60e692b7135e0c921dcc8c508f20ee42b6856706b20dbca0793ac8c274e648368811083d0d8e318880f0ea60d8c9d496ed289a563a307c671101e0ff20c0c56f0301163601881630b1900460b185b9002118367758ec5055e3c12305c0a72cfa050a0e5c69d0395127676385b90baa3bb48df8ec7093a004635f82ad075e00445fd45cf8562173a233c6bb05ba0aac104933300164922072c03d0f26598c23380e4877f0a7420c41a5877e1fac0d243ff8fea0ffa304c97d00bd180e1549154878b0dec1e241cb858217341db81cb269518067a292d91ec117f6959869d25f90abe15783a68beb1ccca6845f38312170441b86650a56284c40b45ed88e6204c136867111361eec90e458d857a44cc2c645e9856257322f3d429116a2a0a21ac5070869035e262804d136e580406b856887671a3427f83b2827b13fc09e45df8ff6191c1c445dd8fee1fe48d045db8aaa17e2060c33d02e203022ecc073225e54122ebc4cf23e5174644495248b37495482f429f853e265a2afc8090e0113369c892c124fe48ec9f1438989ee0e2426684db2a3e14e202fc50f00bd15462a8859b0abd173e0b987f520be086445d84db2c051726239866b094516c6283935f29c116ae239866b0b3d0f663fd84890b72510c452892f12ae0f622cfc1b102f60802128c50704a1162e33581b11dbe05f42c580fb040221d4314458b8b8206c476f950d01f6571a251c11d0b15053e31d8579097a053c24485b72cb64494497896509461c34308459d918e53022c6c8b514ed162e0c2820489bf137c273826c8aff09c49bb44b78f7a12da2bdc4eb0d0226da2bbc02f2bbd040e3fd81750205144628a893b18450ece2b0813c84eb1da413a41038a2241dc08142f78ce2062423982f7076638f22b4c4df253d13563ee84d489bb19c4aee84dc85ef19c440982f68acb15e456a8d670b5234fa215c76f2d6d0ede0d783b708550f8678a83e12395157e2cc8ada89af4af412a805a8283050449b401391f2082400984d72955157625d830e83830704a83413d82e204f22a8cd2515aa16c46b345418d024d1a29fc039009a1314967940729f23e9229ac12f06a50f661ec940b0bd1138e9fe85e889bb204c979803f0a0e11cc1368e3d0ce217142e1921d11424c4410780811b0e090a26ac823145e4bb2263c11d09250ae627e82b8897f5134aab44778a125404aab446d8a124ddc1388c3a88d31a6437d44678d3a551a1d2c8471aee210c98d94a7074910a61a8842888b71f9441e87e709e5113635f82dd277e263438b42b980620ae4ab243458a3e069c882952f010d02ee05d8344885705ec0a6424f849e21a442b8ba4885340ec0b19000883b17e40fc8600871f0b0c1c741a5834a4a3c208c07709e50fee26f96b087f3061408e939e87c7139cb594387acd20e1a123c4fb048d0e9e27d83a681e707bc079423fa47608fa1f0c4bf09a90f6627d845a86a71efc1a942e185c201fa1e8c74d2b810cd69848334833f108c0cf415f8e66057a06dc37701b50f3e27b95e284e3123c13841f383e654621ddc51f282107de0fb807286634d840e142e78eda1dec40f40a3877a1104392407f866201fc051405580aa0b9cb27951a85cf34bc69688491a5506fe0df82e6847f4b0493f823e875714745e04345957a58e4629427d84fa0d142368123075506a60d4835120050ea62b8950702950e961ec83a51af221ac68343a590ca218c42e8d0486972a3c54f85a913bd0cde19b964f1af2213c682407f80fe4e941a54397872e32fc6714397872e0f841ea8cc0872f32cc1e78cb686970cc474e42e784ba0b9c394433fadfa41ec0b191ba86634f7403f4303906619ac44f424f971221445c641f1860653241278cb907a2330a03ccd0d00f2342c0f8885d1a250c0e2268cb5299106963f683be827f219c1e791c2820713d41dd409d889651ba03fc09d00fe3c54b02809d813a01fcb0340f7927a15dc308407f860614a4026810300fe1b04284929f098a04fc96792f51f4a0e343a48095074a03dc0d292952c2a1072188d64d25262262051c07f01450c0e081807f06023f0404590d4860302841f342c9a2763e0415a8f7e82330c0c72d41038a12040c18084c5009a14a494f89b707523e94028838d0232159c9728311067e544cacd82c906620b9c835836700ce392c1418a26867f4a542c295772d290cc640386c1059251c438d87ef03ae4a3c5559532862302544cf430180fe085e19491ca820701fc081813f8146131496792f500a2497a051c0a31c824602051c0a30601040e03f8331012a0c44888803922a20aa48e384fd00623f043a485090d82085c9ef908102c604fc08191b286231314294838d133d085e198850900fe1b0488891c91f8214748a882a9238a5734811811d069601fc04a915109fa44440188e5b1f821d2436091b302ea085c8408311067d0cc603f80950e921b0419893ab133e0ca21a5c2650cea58da19fc11d0e921b049d5899f0072142403b84c70956)) (q (ReplayFast.packedGroup 6 0x32c7f391252b9a25947a295cf032e5a7a065c74d08de04c418180cb101a3082037c3010166023c51080a1078e13e429780950012265c7ce8fc71ba237547f18fd90d7a0824244850f04e2055c1288fe700de3fbc39d83cf0276511c4a386910d1e16fc2de85bb03b623e43b392a3052e52ac48c842f132901be3a682f680a31314026852900a23e944db86a900dd072e160827b007212541fc82c705ca0b8c266827d2b8a371c6ef8da31b62158c2e740a1816614bc004807f0142040e262804d0a5201447d289b70d520a84037c04d098a00e492b92cf04264e14272806e81430ca40f185d5016614bc04a80090a1e023c05083e72bce3e747de8dd70d7a0e9c7b081cb04f609c47ec81030e5e1cec9448fef069208bc7a295cd1fcd072e0478fbd0ff605d427c8997039600c445a890f25ee1cec2468fe6820702cc04785d50a5e025400481750ff6040c16d83890caa192c1178fde85b705d42ef41e3860213e405980090072023c7e38fbd1fc612242878271057e0fa47ec8f450aee05c445e88b5116e1f444a383cf1fde19c47ce86bd285216d42d881e3252e3f9c31d85792aaa574c5bc42c78e9a5122065c1cd08de04c433580ca8557007c222406f805201bc257429ba38645cc15790a4845f09ec3a6897508f619ac98b83eb05f20b8c1a4924d032608120e6c74d08f620cc3358452838709ec01c849509ba0b94171839d04fa57120abc18908de141c29585c12b360b7c33288370ada159c4f18a132bae205c5528123249a299c01296150d560c1a09dc4f70c121b6a094c80f0ce217e202fc8d711ee04ec14a4009801208ba027c58b1dbe06c430c941701f618a2004c5170012017c05980390a5e04a41c392f30d3a09ec16193db07020dbc1bd837f21824fac1ab806b009e193a094c0b300be0024b3c812902ae127c1808159858a2064a89846f0312533421183b902b20e041b7837b0ed2070cb4f835882b30b1440c846f299a062421183b90a0e11241b9856d02b104d60e6836529b904a629782a101660024b3c805f0a0e0fa41b081290e5e14dc047843b1f7a375c407847b0ce222841cb84772a1a361c9cd412980be02cc1f481570a26023c138813509f214e44a388b71e8a265c0948fbc826b023c004967902ae127c02f852f0a620d8c09a91b91f0e3e647ef861b0c823d6c2108654826b194431d8f8f1f46470c7f4861b08423d92004c5170166017c2978009026a09ec99c82a0826b017c00488790ade48dc0ab80b3093e141c297842b0602047499c83e92b6e061c23789e305aa53649498e3d0a5a160c22d95ed069e1a8434181c900f2023c21d8fdf0aca3fa2004c15700be04d4155808f1fd6023c13884f90a26002429c8947116e3ef42bb8f448013023c138849f01420f9c27c85131f7a3d147ec82bf005e15dc0b881df0c7622f445a88b91fde3f9c455892d1196162c7b08f9d01520a6c004945284534f141ad856d29b904d6297813504520a8209ac13505571ccc0af4135826a017c04780a107ce09467ec863b0ca23f9c1288fee826b055c02f850701420f9c4cb83c70a2613e404782710a72251c4a2892d07da23e40ed88b700623e747a28dd11fd60ac4931864d08a229dc95182c7062e0b6c09a87d9132a1a4434782ab12323f9c2dd876684e312f47ec415782ae0ca2114c0b304f6017c297818908de1254ae187590ce23ff412884350859056623781892ac220dc3708f6b06b1055e059805f0a0e05462bf929e829f141c9bb93590af64e12066c3cd263a0e5202fc05f011e3f8a02fc22f019a017c180852f016613840a7808f1f8e4ef428984f5007258a42448fbd132e3e740e5817500621afc1cd8209045222f445a88b9114a3d847f388ef1156232c2da86010362055c0ac833d075a1a34305815083973ef46a08996829f0c04066808f1f8e072c1388f450a2613d40598fd9097a55740a78fef0b923f9a138c1cb019a0c040478fc70912144c27a8945128e3e7435f9401288609c20e5c0cd00be0c040478fc70a5e138405c81cb058a11bc05985130a1213d47ec84bd2aba053c1d18fef1fce1cbc13294f1102216ac94586c50835072e4a388b720be2514066805f0602023c7e384890a5e1384289967909ea3e7435f94010552510c6eb8fe7132e072c7b0405f80be08be0478fec80bf017c0afc08f1fd5017e04780cd01420f9c0af822f1fb21ccc27a864700be251c0ed8fbd0ff60afca77422f9f6e1fec2fa82bf02ea001401794ef045e3cf44bd8fc525b244cc7ab415f811e033405083e7016614bc2708fc707e609ecae187591fb2122428984bd0c8e053c0af85b91ec216ac7f343f3819a02841f3808f1f8e265c7ec84890b1a0af43998513097a053c1f982718c023f9a06bc46b2c35033606680b3098a013423c80390a5e138404a930315164bd41bc837701ae4e5c91c96af2a11033605984c50072033496784872d0609c42b44487809a131499f40cd8166013426280390a4e12cc2c092cf2d0621c424388412a121394066465b825e15d4365855709e5196620682cc8ca71bb46244639927a18e2309c189058a2064ab089e30dc25682188c2c50c2620443a9831129e1193e03f82c52ce1190e35d93b7220918e62db95a5249518d6177837902565a6a197c7bb065d18b6b0a931684e709cc54342df8312) (q (ReplayFast.packedGroup 6 0x19d40cb85b706220fb435d92cf06c212249db95ce8023047401a830109fa147c3838a9502ea0c0c16e86bf00220e9c0bc945725b213442b08329135e4d4c2db89ef281904f64ae811f8bd6133c2f240fd8042265c0af842306de0336154859b277d030e0468ef08043030c01080cd01122a2476940cd818600840668089151200f4b54866f155e2b340c3856f0446262c04283fd2b6e48dc43c85030e0e03f408f860f2b421bbc37c86e90f9a116c89d80eb1b41047e38392370cde0ff4adb96a9155e170c2c18a89050a061c2b780850a06262c1f888c52bc21d6c44183711116174460982d1023e12a4aa38384819b19bc0c3856f10f248dc54496a92b6e2abc4c595e1097616d4930848b08de08040cb80891e4e3cbc1858f0a818f4b044d380e081870084270808905e203544cb8e930e0e031c1ca80c307d1031e462856f0a0e4ebc28f8707018e0f3c4e383f30b7e069c27f84671389031e2b78507275e061c43c84bb246e501c99c811d07d214b494982d52c6e53647fe846f08b618c4af6834f2d3e1a840cb8683039213cc03c85b506b648441f3408f867a023c2c880c68043008406681038112023477d40fd811a3b5a066c02101fa033401095fd2c4a1d5428587070cde54dca4996ab0c26139c27484f50f9a0224337854d0976524c27387071e4e3c2c7828f2f033620a431e81711d8a0e940be815d049d033601080fd0042265cafe9625019a5aac044846f0cde062410081971e563c2c15e804707763baa066d6ab0183022405acf2b1e0a3c2c27f81df0aee011c79788b50eae5754496933b097642ac793408f8062030203dc4ff0aed00ce30f8ee0804300844cb81370e0e138433784c90862153403d8189006501ee270936b0d1a02348bd901b019a4512019c3712be100864cb8033016a0bc406a87070206141c01c81830b8e0bc406a80211d2613249b5956306ba1a1403d8871003e5872010c5070b8e147c23783b704da023c26e83f907020e1c0108829089a0dba05ac033132e02d409e8e932016433c9b5868d019a42e209ec2290b8e1c1c0be951108a612f454a8217084605c419e842109b20e1a05ac031016a3a4c80590ed219e4dac1d9823a816b053c11485c702fa544425e8a9507f2085c21184ff03be15dc0b8833d070222d4338858b285e2d041c385890c0e2cfa019c997016a0bc406a87070066040e40c82c501863a4c064c1d30eaa54fa061c45302b100ce17880d500664154749900b21da558c27f82bd279e43aa019c14f0066410421190251ffe13fc26495630912575481f8103208900ce0c4846f029e141c1a880330cde13249b5823b2ac613744f182012baa153434692972722112c39780c904b645cc954923280670ec41fc821701521224023803306dd02d64cb80c3031a3a4c264936b047608a43468561027a1d54235854d0cda269c80596f3219e0cf406680b5217904f6018900b21da04f486740c3818608da27ac80f08f604a44dc93a911420cac3d5861c89cb1d5c09240c3a7de19bc018870709924dac11d9563097a5754a98854d0ac24a5c2fb8ac10eaa04140fa9291107a01548e190a52456030c8224237952a1c1c22983b10846085c2448047046e0dba26ec03909920d743ba9302897b19bc264936b08621534aea95f125b61deca0144af857e29da246c50500fd1206292807e86fb148426188dd007e0054a7d86970aaa16141be86b1226d07c693e807903e2470a23cca5714b2165c4e943f7a82e0fda23bcd250a7a3482236c661090111ae264823b0bde1532229c46d029d1146023834480ab015419b80c90b26219c42d8d6c87c318f462f43bb84120eea10cc2190c4d057633795f1035a08e410040c38152057406193d126d9002600483e0889300249ce44458012431a21dc009140d10be0048656885b00248fd4423801240b220dc0090cb90fe600491f887e7002478b43ed8012447a1f5c00923d10f9e00491f6879f002478943cd801240aa1e0c0091d610ee600491ea8763002484643ad801238c21d3c00920b50e8e004908a873700248474397801242021cac0091e290e2600491e6870f00248fa4381801247f21bfc0091cdd0dce004915a86df00248ae4365801247221b1c0091e0d0d86004911086b700248e643298012446a183c00922410c0e00490f68603002488c42db8012387a163c0091c410aae0048fd2854318f441483a4852f09ec99c41038a3e18f40814271a2fa0d0a128d6af0a69086ea0b83c114e908660d68624842708ec264936b252e0ec20f1c2c308c5076e1438c2483971aec398861701064a9a0afc00923e1055e33085030a461704a94862503663fdc2c382df022a4fca09dc08d219104c68bd85dd2359035e06b832c820716fc32140db85ca036c1e840b385e2035401a806e81430b0413d836b06d211acb38409586f2086a047c665289d0026297800909c101be237969f030a04740da82ab0fe50026037852f001201fc0af406f81660024297809509f20284047806f02060a8413d81cb0e5e570a081c0b3001214bc04a80a1011e01bc1808dd703863f8a037c0b30a5e002403f8103060201bc2ea80b3011e2884050852f08de265c7ce8fc700621af40988fef0e761fd410c890f1e8a058c25186010ce904c604780091f3a1af4050850f091211bc0598fd90c8e) (ReplayFast.packedGroup 6 0x13fc95486d70fe253348b54199abaa00fc1ab823d053a013c8b882dd243e477491992270cde52d42bc863d02d70c54650404fabaa1aec27f802105ba00ec8e191bd0e620a04953403b8d7657540ef81710fa61cbca5a9222804345cc0ef914a801b138400680112bfa4be410b400d808e122424f82f101aa004428f8707001a1a7416180e7099609ec9de89cf02d6260c9d9803b040e0bbc1bd935108b20dbc21183b12ada057c35f802f1159003617880d5002257f4023851f04f600341fc83870d7613fc0108423052e04740af855d00e5008627f86bb070e1224010815f02e6492ca9e402189fe1aec1c3848904ae0ec41bf827b008e00fc283817d004242ac25d93030bb25152010c4ff0d76122412b83b10b8e24bc49a8933116e25ac4b4857703962a541368380801b011c28f83f906fe1aec27f800d052e4b64059815f0762008454a400d87f2011c28f8423005e013c0af81730ac60dbc16e82b1150622f445a88b90fa222ac46088cb2afe508c0438381001a065c23d866b2679013e211802f07f213fc023849f0a3e1c1c332804f07620d441b782dd05622a0c45a88c1285e0b2c14a40c3807e130c00a94fb11ba15f434f857480db132413d95d080430cfc1ec401b836217340cd40118186006c008802100da265cb12823b0ac243a48758151219e04dc26485050eaa074c2a684e904ca19e20a8c4fd033101b64cb90e900da08a40a880891daa3b4415e95cd046e3aaa114c4fd21d643b41148ed280db13f428f81f326d61a3487590ed21ae16dc31986bb057a011c2bc81d525ee01b2061c01100360084061962482a3022476640c38276265c11d856109921404291870703a605442a3854902de18c4333872f21d2435c27e80310a3e122487694870d760af4a2d890f0b6a1044129401b811a0084008801b049e467c16380c32d7a0b4416d80890986147c98a82b90e5e46b4414844d1dc50bce0448efa85b70b440448efd057a57347568237807a08da061c0c32d7a0b4416d80891de10b6e319851f0af20b6c6118efa85b716dc4978933116e25a40c6861122f6209c41491ad0ce61d4440895b485a3022476b40c380865af406182d109823bea061c08901850b4627e851f061e1aec43d42c7a33e1c1c13884c903e20ae48d68649234a20a48c285b709fa147c2bc861112ca498c8a242b98ea257220f8c27104764a5c01c936b09920194948811d15164d6c039801d0096089494993a306d20e64560884501ba58b4339818522861d6c16881f0849f004400d8223811207ee046917d1df5006e17880d50022008400d822280df3c34787806f1e11076e4a695f280db25ec4978965094d006e1278707003601b40fd8755262a096c0ed810f011213f428f8f2f1e4e19242db8579105218444b292631dd5076e3aa867308f6076c142c32b04ff1874109425b8d3215cc3c941fb80da00f40fd810f046f14041424213913e117445041fb80da13f401e85010e0e127c13f82372d5a032412d8497093215342b99297252220f440d8079042607ec26085510e623caa11bc4fd046e575213fc48900da13f401e85010eae096c24b85610192192410984c101fb3cac79386bb01f9084e27e821284b713f411bc4bb042702240d0c0470a3e3cac11b8f2681933cbc9198229245501b628092d92a6e04943978757132e57e404480311e56126c35d82bd2b5d006e01e811d2c7a45f4264806d003601ccaea801d0082012c13f82c70eaa03244cb91d904260ae48d88e6308de10f40d0969e842739940e7908522ae07260d382a9077503260e98755099245f4b1e823b252e0474aea89a7158218c42b084fd0a3e12244cb81c90b6e15e410985510c72255c2f093530fe2054c06482c5073d084e2bc823b252e1324109882704b5072627e851f1d16073c850916d0b720722163c4c922fa58f411d9297023a57544d38ac100da00742b5936b0a021c1c26e816f25220dec232883d287a073c2e984f30a7a01e48ef8ac10c6213f428f8489132e00c4915825b0af2154431c9233214a22d415e816314ed093e1278d9c850b148426194fb09321504b53424f8e0e0474b1e917d09924dac11d806d2baa48ec94b8041158218c490d92231d0a073c84e86150689084e11d929709921c1c1098d2908ee1c3c4c48c90846f1aec187422385e2035411b8223132e022475a80cd1dd5088e17880d5046e1c1c032827122fa132411d80390eaa5754a988275025e4a5c981883d08ca265c1278223204a03348a942238af2088c82280cd22e5096e28f80470af20c3c692870b1a51093e81f80cd22d908de6ce870700ca09c48be84c926d608ec01c87552baa54c42a6869904ea04bc3188575260620f42ac84652436488c03c92f1087a4d448eb82d308a24272037c06f2be508a635d93e8844720a46b58d0110d635a20cdcca507ee18aa0acc579126624fc2d940fd8fea0bca037c94d04d1004674984e102b2004407e802100de4b4cafe406f85e203540cd821709fa01bcafe41c985ba51e2037c18508de00f428f8707023a5a7c102837f032e18c403783870cea16dcae7831112ca07541fc419b952a063445e88ab277e0dba0c6c4fd1a810566010815e829f4c6419881fc802303f401084e11db60c0427e82db058e147c3838035023a0044237818500de58dcb4f83290c62))))) (q (q (q (ReplayFast.packedGroup 6 0x30dc769402182d600347698011007e0034383827b099201cc92e9257003a082c1d080a1135e0cac39787572016003401086bf219e43b411690f08043008485d416b801a3a4a0b4d3e52aa2505202bc5010a4609ac02b41578e0e0a82005c1a704ae4f0c0059344801b0714006414589f60f62098c4890a2100de01b84cc825312ec2a841138a2a573a087c51f0899031e9c880c6821b142c094410789da0f8a043c771010d0406283818081fb123469340f9890250e2078c48d28e10326089807e818b093403f40c3849601fa060ca9b00fd02d6929807e812b1d1c03f406f9e6601dc1a840538ada0c6a021c515061d00ee28484aa801f1bd4372400d80221c1c006800f0076088c1be8053186e023407384bb27b60224021851f1dc63bc477c8ef70d7e13f418740538e0e0bac04687070a02035404382f3009f0df401f84c926d608ec5458a89023a2b4494b801f00e62834263823504622b048a680dd0ce607b4098882102d22efa01dc223007630dc081403b820613249b58ad10d3e1a5c506803b009e02348d49145203617a48d2404f811a467a01dc70726d61a3426485010cde153439780670eb617b4046917b2352406c35d92852d19003e0068501002200fc38382f101aa00ec2ea800f009e02d4029869d05864acc3aa838f08c617f413986c506f64de4177843c80a7013c03680890e0e0df401f8f2f00de192425d88dd219a1a342b08052810f1da43b7876b0ae65352037c70706fa0302027c06d0a0219a4a9b812522ee1d5c25d84c32d5a0254a69868d01121cbc96c84fd0a3e3cbc0438649009e01bc2c78f0b1e563bac2448047094a100449740958a3e15840448087a5b213f479786491e163cac76284890d761fd4a54406f893613f45c48c67030a584c24e404f8582183424e400f807613f42ea803f0a3e1c1c061837d010e02d4027869d05864acc3aa838f08c64e541398561025e1fc4a7993790d7249bc2ac846f277210f4318809505de04ac223935103fa054c044811f1d86255ca2d88d70912003c784936d1d75013e383803b018602d4043803f06fa13f406288dd219a1a342b0804f2bf2192403740c58076030c383837d010e022425d80c0816b0df4280867308f61d5c05a94d3021a361c3d08284816b1a7c05a4087807e14042ea870706fa13f428f84c926d608ec13d8c37225e497492b95d500e61a7c34b923b0ac204bc13a9297003a010491f81050aea20f440d93030cb6155c064823d25160c9419d90290a7a0b4c9a88055035248ac9a9895712b623044658087018a069c80140c9a4ae012c56895d504f644bc28f829d05820324067c1f70a7a15c403c829b24650326aea854d00aa1cbc82291c3005e5734a68922c8187175428087070cd2148c8be9537024a030c397875700360324346808909363ad479592a91dd50326a698561011213f47978eb51e56173c775405389fa014a060c4fd0342043a037c0530982043a029c06f091203f4064404f811213f40d0806e80771c1c0b5803b009e033c0298d9d0a02534c34f803f092e19bc0c388c52b66030420180851316528423783c521a1033e383816b0a0200fc160805329a6125c34f80c11b3902d633980b4818319bc0c38407016a122a029c16b0ade3672027c03b02d656dc6ce403b82d6014c08381451b3a1a7434f870706fa140401f866f0076013ca3180b5073a033c060949309d6262c0808189105603c4b0594348183030423783231501030633780c10312278c95f8201128603c2067c2c1018102d623d875704fe5834118832a809f00ec337870706fa1a74346803f091e4a5caea8e45134e13ac0cd80f901e2055c23a827913060c9414e80cf016a130402791dc819f033c16e8c9519221654649403b8cde1a74383837d0a0200fc0138227045608340ab8983064a00ec193960d14e6125c24581f51056160c2ad8115083900ee383868d091e4a5caea8431134e066c42181f503de052c1a896e1076a533c01d922682af26bc31a410782d6041c0a2c0891d690436280803f0ce611ec3ab854b09d2066444f88a1021a0b0c16084d4821b5774109889f11420cac3ee828b08bd041e0b5810705861d549ca94931b39041e6ce850129a619bc9798567020e1c1c1be80c0820f11bcaa5810d2c92278a067c0891dde3bb40ef8ee480a705ac2809537024a45dc3ab84c300a6123c6ce93f302ae0b7c3ee927c80a71404a699177098604943ab953702d600fc38380531b3a055c2e081cb02ba090412281892741014e28081250eae45dca6989a7098654dc334816b007e0b0418f8321062a081c12187af20520d5c101820506da0dac06781071fee014c0a2847913ca0b7478042078a02534c6ce81cb841e009429192f302ae159c2e087bb2cc2526a0cdcac10cde3672078c0f102550666339847b0eae084cb06416b807e1c1c138917d09924dac11d8c3700da4a5c0cc95d524ae012c383827b00e649740b5823d2c1612544c482ef088e410480882b1207240fc3378bb882d7575481c9025207e4114808866f296a15e431e82dd02d5066613d84c900e6041401f95d524ae012c11d85610e0e09c49b5869f0d1a2b448be929724ba44bc0368c3703320b0423784952a7608f44c482ef0e5e0cec220935106a2031446787d10336487c8ee9233244e19bcb19419b8d76) (ReplayFast.packedGroup 6 0x575c0918061249a01a401285f32c2a1aac1304051805e097a023c4e103ca01441ca4001811200040238075010302348d44075a36e3caa023c3f9000300040238063811a4692023c08d008d0136280803909923bcc032816f06ba04745458073003a012c14184f3073258b4a3b4047800202242708efb0a02079408b91ad0a4a132411d8ef30a921584397919f0fea09a44af87d125464512001c4e127de1404a9380670005010eb3282068067269c91d9502800700e4b1e80872641000600180010a4a14043a791b70a924fdc01980891e4d00ce25d808909f63c2c02380430d7a3baa004c4890c6616dc28e84fb0d7a509410489652666020c0894001870e022400186330b6e147427d85d503ca00cc0048039000219d4026806308460474b1b8a9510421fec1238aa312ae50a41b7406382e652e44ab88d727860ec2026c5d50cea079431985b7009a04740bc945703fe031c1029297032e02442d69211023101360f2863309f60bc406a8423005e158c0b995cd29720a7415882bf12b62a54465817b28aa2db421d83ad2606123cafb400989f600241b18047027a010a000c1e508f618cc28e84fb0baa0134ae68063084601d4000969f032e085c1d8836f0912044c35e944312c900062db84fb0baa2a54224824712ae258446b88bf14ee54740008165074d01d63a6847b05e2035413d83e5251207741a4406383ca0134ae680390e9a1754211806306fe04740bc932f0e9a11ec0d780ad023a0bc406a92d7266a0cb40f782ce80c704740bc932f035e11ec17880d5069211fc0ee404d8e9a11ec14e82b1057a4a2c1814033809a0e52009c2872511000e0f28003236e0a446ce400382be0224019839503ca00e4026801300060f341b292370ade061c08e8075052e1224023868d01be098c19480a7057a00c410f8372800702040f28039084621e42b783e9030e047403a800301be038423782d500c60dec013814e8007079417880d510f248dc2b783e9030e047403a8121052e024425d868d015603841318a6704aa58540fe833b0896110c392843b0e5e0c7c20f87f10db225ec4bf892d0a9e389400183608103079446284228027079402684ff05e20354009838701022a541bf81c3014618f4183808f0735028e0f282f101aa020454a81c3014615e41d583b0814713fc1b08397011f0af49e7408189fe0afc9e783b080270134040838703ca05f4a2a850728c654341bf856d03ca171c0be9511017200e417880d5260602dc25d848f002605f42e382f101aa070c889801f08ae4ffc93b4081870e0134047837f0b8e141c03b871903ca05f405c8039073a0bc406a8081002612ec4eb84970bb24a44a1e813506464b5c18f81fd087604140cf401383ca05f410b8489008e3894497836f0026265a047c37f03ca05f42e3804d00720bc406a808f0976275c2ec930309ae4b5c051814c811f07942e3817d2a2202e417880d5042e38944978937116e231c03d8a9508de591405b832b05a60b8c0f694c08103079417880d504f6070c2ec8a95097601ec45a892d1c4a085a019c50703ca0bc406a847b0e9a19c4aee808f01520f3c1e08101246e15bc01e8403030e2abc1fe89c701021e9435086810d0a00cc4f383c3034e2a541e88331059e11145da40a983ca19c423d92a10845023e0f286710e9a11ecaee84ff05e2035404783cf0152271c9e7820d85622712054c3cf0ce2141c0be8435040e518c54a8529252e05c41b18009099615e45af408f805e0794338874d08f6577427f82f101aa00e402682f705f22a5498182bf00f605c425d88b5117224b4465820d041e0e8c1b280a91c46023c194827b06e60f4c98b420fa79e38941cb420d8ce21d3423d95dd05e203540be82011ffa575c96b81230c59081e283807728c606e4363805283ef1494722418d831a257412341ef830a52b20f6d24d07dd0136294804d098a4be496784b3090e10ac50741e5801a022c877813b827602240458ed283c304142b085a3069504ee045963b236e04ea0e5c04709120d440178317015222d445188c100be0a4ca6041b980ee171c27940c380fe030c261825b0d82149404a93ab0a0a48dc2b78693243a17e4407818081f3078407c419993f227ec2c78a02814b00740118199014906a603f8505012a1b0406284170df5068655a8ab90b322ada0cdc55702d506664fd85991405060607684a128dd01be4fb806f142905d604691a282d753cc234857481b314942a380d924a105a60568077007a12141a6956b0d2e083cb368242828b19842e090692a5102060c5847110264d8c2ff889d0102171441a82e881af0b0406b40db8b8219843a785250ade48dc08081e527e61e944d680db0722189441c927c81b703fc0dc858701b6045209ec6bd138903663a58678802314042b7830528c90036046800d0116004486440d38a464992008c08b00210286162855e810f130c28094fb04a21262019c433006500860ba87fb027a2a0a008c08900220bc406a800d02d614040108087186e0b0c3aa8d8f0bf9021e0068ed301421754008816b0a020084043803f05e20354006851f04f654e49b5823b0992497492b869700e6010406980d9047a0b040c090b91c1e433c87690d70d7e05a40a290548303134c700816881430034769802102d6003454490e8804300440b5800d0042)) (q (ReplayFast.packedGroup 6 0x1584039935b003a08940f7808d234e44248d1815122f5004e004805f006e2a2400c40098052004c0f2805f006e00243aa840705e20354a9b8505000200340e9936b047613a4349856124423a444cb922910ee054405091c0806f0224028802900020034796805f00121d540f2931505e20354a9b8505000200340e984c9047600e427494b50ac209d40b593030ab2488401b9043132e48a44b3815121464d448e04037a04e44548ed86032b9900a602f80090002003461b8f2c80130224004801380020034796400980120794000805f22fa4dac11d806900261eac0f8802905d60234027402d856e0842014c001001a01d2009c0090002003421b805f04764dac03480090ac21a340f284c922fa14040008271001a00b433995c90a8e1cbc28680290912004c0b992a922de05cc27f8036805b08ec0f284c90ac245f4280800104e200343ad85490a1a00b427f8001001a00a4244922102e600deae69451056e0d1a004c001001a48c400681e50002017c034805505e2035426495d504e245f411d929726d614040048821006e019408e8a8b02de54c426e9291003a2b041bd8465107a18c40e7924709e614f403c9225245e44e48e185b7031900de0369042801300340f2800100be01a402a82f101aa1324aea823b26d645f4280827108de00dc032811d030a5a7c251953109ba4a440398621088650f420f829d063e01e4912922f227245d400491e0806f11bc17880d50992575411d936b007201b413d925715a200dcae18495058204bc823912f003a01248099327065e0ac4184405585e2035426495d504e245f411d929726d61eac3468501007202e413a96af025e15d40329303103620f42ab855904f6495c01b837708ca007432d808f2b86021c29e80552469023e13d925d2baa00dc56880b906ae08f414e808f00aa4894ae6922e811f14340679220810f119405c95d52b860edc397853d08520154954917480d3000402f800d151201a48214075811a4072034c001001a48c4034805180020034028402980020034014406980be0794337800104e245f411d929709924dac00695d52a622b0408d806909fe01d425e9291096e05f42fb80bd107a015491793cf214d01d627f84c903ca0004138917d04764a5c33795d52a622b0481481230a9a1cbc77984e715124dac3468039001a09ec92b912f24ba012c11e829d00ea0d449549067279e45ba03ac17d075101a6264827122fa08ec94b866f2baa54c4560854d00ce1cbc77984e726d61a34280846f03120804af887f100c2137437096450886106414e86d9130a22fc27f831680c33bcc27381892be2202c264866f0a9a019c11d856726d6495c988849500960dec935405f800200342164051811a46aa016c08d234d00a6046918680330004006808d01123bfa009c001001a05d2000c001010e00040608001016a000403f81e50052006400b86730cd219bc29280950d82130c0c081430f4e00b40d48012805b12c4047401383ca0004360809500fe1494014866f0cd219cc00c84c9002601d403b802d00be01844644019816a01fc33980950cd21b0429293b5020e19bc2618181003206a41738c630d660ddca3740198d82025403f85250cde19a433993b5098606040628069020e1a2426485052942014400c406983461034047405183364de49238491015e104c16c825901ea037200cc01300fe19cc3348525012a130c3608181018a01a4264866f0f26050c028801901920974631947726820522009c07f0ce6149404a866909861b040c080c5099219bc9ee8013058a51bc047c2e718c500a600080c1000202d4014808f000201fc0f286730cd21b0404a85050df61494261848f01da12841aa877d0b0602440fc887d00bd02460cc808d01d100a604780770046000403f81e50ce619a43378631012a141436086fb0d3a03c429281d327ee4c3400982c501da12ec24783550efa160c01480e503f221f40448f0f1e520f2c764402980ee009400b801d00522a740cc408f800201fc0f286730cd2025428286c10df6149498a80ed09420c62043c1e5018201fc28280950d8219cc3e640838696020c54885af13b5020e0f085a113c101d61c981be80d343e41de80c880c3022424d405f811a46b2028d46f013a0de41b4812b03f900a60c9807709e6051c014402d811a285a00fc56309c600b2000c001003e02240f2850103f6011e3a78124803f007c1fc40438ede57fa00fc089003d00861d789d4803f13840238043072a00040f2803900a2007c0108a95042e057c1d88519055e0dba013c7fb057e12bc48788bb09b623f4123402183ca00841bf815f07020ec405987f50c9216e40f3842280430bc406a829d056210ec11f83ad04f6125413e82e305ca571200fc1e50002014496c801f152a057c1c0842306de158c324802f0041007e2e6852b0362287c96c807700720bc406a846f269605ec1db801f004e02c407d81fd26064b3405b862f04665854130871b0655014617880d5039a032c11782ce8087011c000852b03ca56dc2e086651426010c27f8051041a0d8c1e089c5138e122428c815b062e1af445a88bf0816017c09c81ca80a307940008061152a13fc29585c10cca284c02195b70762108c028836e80c314ac2e0866514260bc406a959b00724c0c283846f05be06244f190750ace) (q (ReplayFast.packedGroup 6 0xb5c0b889ed03ff061c0d141fd8136070a0a2c587028a0de441f41fb822a176a0fcc43907ea06920c9c4890a2a51420b8c3af02e200bc16b826f0bae0aea086c80f0ea219bc28482b90a96139c1fd848f021905d63378aac829b053431980ce81630bb4058414d810e148c04e413b8136040a07dc1890a0619bc3ad837104da50fc23985c507ae06249858205272254d471e40df891204ec0ba80df2b5a56dc07d413b9de6558c544850d033a55540cd40698a2a01a2048c0df029a064c083819b033a04ec0aa82a70d7e0ebc04841f18e6203220f7c9a713964fca0f6c7571509079e15b82b10235079602985070d8e06e2000c0012bcd0786000829e83bb000413b41db800214ca0e9c001059107360008eca839700047b241c980023f220e1c0011f6506fe0008f76835f000474d41a980023eaa0d3c0011b69068e0008f4a833f00047a3419d80023d0a0cdc0011e6106660008f388327000479d418d80023f2a0c2c0011f7d05f60008f5082f700047b1417980023d4a0bac0011d2d05ae0008da482cb00047b0415f80023d7a0adc0011bad05660008f9282ab000479e414f80023f0a0a6c0011e6905260008f7a828f00047b4414380023dba0a0c0011e8904f60008f488277000479f413980023ed209ac0011fe504ae0008fa0825300047bc412380023f72090c0011f79046e0008f90823300047ce411780023d9a087c0011f29041e0008f36820b00047eb410380023eba080c0011ee503ee0008ea281eb00047f440ef80023e9a074c0011ed903960008fcc81c300047f840df80023a5206dc0011f45035e0008e9881ab00047cc40cf80023f62066c0011fd9032e0008ea4819300047f740c780023e32062c0011f0502f60008fda817300047cf40b780023faa059c0011d4d02c60008e9e815f00046db40ad80023f7a055c0011b5102a60008dd2814f00046d740a38002369a038c03929321e7c6108070814320a428d864502a9027600082aa811b04a42128d2481172b3c0458d330b522b12045c5a50b4e2b6a03fc07900be1cbc03f854c811300047ba408780023f9a040c0011f8d01fe00087390cda3fba03cc0011f6101a62bc96552155016e35b93d300b5018617884e080bf00047f14041808213ca02ac1db2841010614c80410c49010e3be85cb00820a9431240418b96562a01bc7810d9609aa016c739089e322a014c95712f657cc1468268800300040434009ad52036a001c03d00be1182000c00100d2002400191b7242500260008389005a01e4b1e806900520b7428f800100da1324544917d1cf62a2caea81cf008200dc004912b0392426201bd1d121264804891848909fa0672004c07909922a2c0208069000258f473d81cf151200a416e800900c20d1401b86310c6e13fc2a6804300a901860009094806f0b7400081a7068a16fc31b8061239d00a603c851f00d20004014823b09922a248be85612baa39ec0e7906322be45848b481630b72069c27e86370bc6506c01b402d800200b203cc009000240ca030c2dd0b3a03ba001c00100060ee202ad0351512481201bc5b728e5003603f866f0185002604580090002438a005c5030bf1000e0008003006d0026044800b00f21324005807900aa153433780010012003461b9203132e03348b14055801601e4004800d00870ae43aa872f000230dc04680a1220246b4414810f227d0036004800b00f252fc00091670002002c03c8009297e132411d856122fa483c61b9129055202348cd8755296a1534903863109fa05cc82f85b72261002600080090711002e00083888013002c001800900023c8426480550139002e0048001001a485c8db8080801300040058f1f0992010c004400b80f201a426486bb0a3e0bc406a95d5017200049b5917d047600e434687ab00c201942ba827524ae1564981800b2372077c90a400b84f613fc17880d50002035c24a93510e5e0b4c1a892a922c2002c831406184764dac3d5868d0a020bc406a80010cde52d4397968f2372018426e846506d202e41ac80a303125914100835108860efc3e940a3a37243d4b46404380aa0004383827123a645f4906851f0172459416e804306a244b484b40439cfa0bc406a80392606010c337817d28a9010e03b823b2baa39f417880d500724c0c1b488e108ca0ddc8be920d26d61eac280921900ca15d4b57812f240a09ec2ab85590086196c41e8637076e033c19b4055800201548db921680ab0bc406a8001000639fc9b580390d1a4c0c02a866f296a1cbc8b392a902a651541a840558002000c13891d522fa483c017920702e616dc02a9166814345f48ca409d811a466a048c5bf0282308a03ac5bf0261018e08584c102b2308a016c08b21c5000e03a8103012201d409d800100061384280936b099208ec8be81170d1a49442b0872f00c6457c89f9161005a45a2031c4ff00020ac435e80630db625ec046918325ee464a048c13b00ea040c047c4e10a4a3bca03ac075010f022403cc0011e3901d600091b7071101a6000808d232d017e2b590cc809b14948be804c80ab13fc24485190bcd0146a73946a809f1b049d5803a806f01fc1f540298002022c85b401982da0f72009c30d083500360008f1e801302348cc40018112002400c80130052002402f8037007a00040f2800d099208ec8be811d1516) (ReplayFast.packedGroup 6 0x182046c75700f1022e04380858002022200ac0cb0136033404180cb00f200540674029a62a020200ac6bb0b6e13f40988633013a140428d808510520204261801501ee00a2042c6bb0b6e13f4098809d0102523406440838196033405b8061013a13f4041808102321afc9f480ce8107130c290809b256a01e203ec09b00f101ae04d814680c3032c04380598002011e04c8088808702640df40418132032a01bc52303d900be03b80d2805b023494b808a80570314154810e804f050c04f81a880430264074401b854602e2009c2b308290006000801300f1003e04d80ca800302740078021013a54dc3348523000200ac28084e5008e04942a3872f0986006c0ee802d01c2048c0c281350c92009a016c0b7005653440904021813a54dc05b809d0a4619a4280854709860494397804709ca00ac000846f0b3e05940b180c90fea033435d8021121e0ac408740218b7213f4a1780cf12ae4dc200fc5b9003d0006009805f0002027428184e500f1004e04d8061001f45f4065400180be19942e0809d0a06003c01680370026011c0f78021005e0004158818908de036c0ae927a8043199404e94fd0a06011c2919493006e003c2e0831f0042010410c8043010a5aacaa14043804a005c0c481e900fa0b3ca9481bd0485010601280170a0611b49f9818900fa123c9774021813a148ca498321063e1994281804703de00dc03b8017003a278c03582050406075c0c3804113ca072c06d80ad238602cc0d1810b004101062fb81ad010649ec056402f8cca140c02381ef005e292c4e88a450b5e010c056402f8cca2914281804729fa282401789a714960104021c86d10a64b4451e8239149d0106056859509863fdc521402f8a06148c33285c10bf20b7c08a82192d565392009c09d0a46524c01b802d001e19940f3802f0312075c1668a451476010451e813f149a17dc520801303d201f4a948a3925ce0f2451b82ff22f5004e51e8a45038a181410189d10b4610bc4b889530aa6290c3118013149d01060c485232926005c00e81eb03ea06aca9489d1051e4a6c51b806b144a016417d81ae805f00b40f3809d0a4600dc03b80170046003c2e086651426071430295f1010a1e9c4d3802f0cb229144f58a4b06a201040ed881d03561f74a94900f036606d4acf80dc80833d3451d89eb00460f1c2048a3907161e441a08177121a04cc4b98a0b085e03cc9aa402f813a148ca498037010a269c2e095f10fe200b40f3872f00ee1994020802f06a2243c4fe89f514061af443680da8083027401b80850cca08042919493134e1704af887f1005a1cbc03b801d09fe010493d815d25621c6c25c95b7020e06640aa86bd2b02026c06f897a808346b407192a10345004e42d8012806f02742819177006e027428185230cca170402086250e320492020c665006e02740f784c30a46140c2e084f30d8e0a44016800f1426010400082cd03f6161ca72804306ea4012021c2f50176033a020c5030cca062416f80a706ea3fda01bc00f013a140c33291770986140c29185c10082010c01b8144814f17042918a13018100b605b800f805a003c0d2812a801f003ca89802d02b20274291866524de046c15a80af0c3205f40b080db089e170439c80a701ae28f453f92dd03de279206bc017003a046c29181eb03ea54a4a49929b00d6026c06b40a7abe2280437b89ea801f544c0168159013a148c332926f02360ad406d844f014e1704509850309e659d422a82990d8604ac39c800f02d6030612485550429003e29185030b8213cc0538a13038e003c329402d813a544c05786190a4619949378503005a03e4060967508aa04d409c8185090605ec41f83af087e03aa060c02d2a2619940b880c1030905c604e86650a4649bca8980af0c3200b407c80c102e1069633280c082e30ab409a813902f6113c1d78a69147610fc18e84052602524a07cc02d013a544c05786190a4619949379529036a05c407c81a5030903e604a80f8834b04d409c817b089e1f541d781eb14d105c6016809d2a2602bc30c85230cca49bc2e085032cea04d409c8185090605ec1d7816101d605ac10e96a4815f140c2918335034a110ca94402daa260274291866524de140c38382eb03761154057802d066a086c0d89528815f148c28185c1037613cca89866524de45ec8e1873905460b5c0578c31185e003c2368c3503de05ac42f8867191902be05785c10a46284c37386eb0dda12fa016c619013a148c332926f0e0e0bac01681cb235a0ebc0b082d702e207fc592402d855a186404e85230a061704332926f0e0e0bac0dd84f3005a0ebc0b080eb02d657c43768b0e82d7140c29185c103d6524ca94843f08f903ae2e08665013a148c0758c41187a21bc4338c43001e311a075c09d0a06148c2e084f30dce0492016c2ad0a46140c2e084f30e0e1994937817905ae113c075802d0dce30b2075c5230a061704279866502d6003c11c86ed1b8203aa0b5c16b0b8219942918a13038f51349f941bbaa26148c332926f0a06170403b820702420ab40eb81c702f21ce416b844f0412296c51b8a5525ba10742368a5f03760f5452841c7855a49bc1d78209147629ac1068a69038e1bdca49420d90de219c53692dd14e1075e0eb93092a51082616b844f14a64b1452a420780ee072c8e191ad02c2)))) (q (q (ReplayFast.packedGroup 6 0x11c0654019816e02bc00d809d0a0201ec2ea800504764dac2b0856b0ae61a3400f87f50c92009405181470156099c39e821112f6260408088f711fa047c0e6801902d24f840f04025813a08ec2b0936b000201e434682b70422021a00fc09d26d61a34002823b0ae6132400d850100f613f42ea801f235a052415b8001023a58f454580f500e64d6c0729297003a16dc24485150af2496c09a8525009a103c249823107fe318200fc09d0476132400d8005007a140403d801f028e009429186670a8d0096002803d013a132411d801f004a5a040744025820216dc133809d26d61a34264850109fa1754244851524b60364094401f800a0274000811d2c7a19cc039935b252e0344560401b813a140403d84fd000a050c05e81a900020adc08285b7016258f4264823b26d6053c2b0868d09121454108925b015a151409140178b6a16dc2dc84f300ee057a002c01700be001400080890132032c00d809d000a148c049401b800a016400280010112019c00d809d0eaa00149b586e3013e069c0c880568037027400d80050cce148c8bc401b828202dc3978173003613ec04e936b0d1a08ec2b08005000202b40a187f52842257c3e886d70d7a035200dc00500020274264801726d60224032801b044e497200dc109013a132400280bf0a02148c000823b007205cc4d38067002e5abc9b5812f06a6151c00d84f30d721eac2ba855900ca09d405b868d0e5e0f6c024804b003e019c39780010fa606540c7829d2a5a0e0c0db83de803f001400087d3053a025c10581a08037009481880a4800b005c02f80cf000a050400d95cd010d006e01580cf0036032c04e8141003e4f7404a86c10a4a140414e90fd01e21bfc07e93f70301007e0b984fd012a1b0404e85250a0200cc14e80f108c61bfc3f8966f003e013c04d81788067573409d402b8036032c067802b033a067c2db84fb006605542448515184624bca128106806700ac00d80cb013a1404261809b261a0662015c01b019e027401584c3010e032c03180808057033c00d80cb010e00ac04d95cd03ce070a015c1d90139006e0678141010e027426480b5013a46dcae681e70036070a002c087028200cc00280cf013a005411d801726d61eac2ba85572d5e00540b9809d26d60d0c11d92970ac200e4264850109fa573402d803f0392039c015403fa6a6255c49e851b0c6616dc2448579032618e430886b90e2635946ae8a99062500ce00280cf013a0054264813d01c2039c06395cd055204aa002c5b7013a005411d80cf0686158427d8005027a0634244851502e64d4c0198956800b13ec06786330b6e027400a823b002e4dac3d585750ab2155c1a1800502a605cc0b18155033607540a58965032e044a002c09d0d76146c27d80150476033c2b0834326a651440c98961000a22fc541810e806750a409540278c6205342a34017828201fc04e805d01961324019806104764a5c01f801d26d601c48db808f00ee009400b85250a060d44013946d01490176023807f013a0a4403e4053813202aa01fc033013a01fc2928061028200fc1488ef3015d00fe0678081010e15e428a815b0152027429280890c7e25b40b281e5011208ec0204033813a130c03f80b5006601ac04e84c311ba1a5c01f94fb00fe14941c680a900a500ce04e806b007e53ec2b384c311ba1a5c030807f2b7600cc292838d003a12cc25a9693141e4e3c1a9837901fe021433785f100de14fc9fb80cb05120174955408580ee159c03f809d2b7601842a6874f0e3602142fb881725ba45340ed89ea810b13c42778077013a149428185ff0fde07e4947812724f606240a4406b813a01fc0f980cb09860214046804100d5023604e93f700fd02160fb809c80ff0274030807f0686002a03fc0910102018404e823b252e0504067807f00c2021c2bc80850c7e0222042c07f01120274264823b00c2042405085f10a9a027404f8079011a1d5404240a182ce0274066807f00c22de455b866d03822b9c06481d116b64c7c04380a124ea059203fc0b3014e027403f84c9015f003c03c407f819e0184043809d001615e424f80a7013a19bc030850304764daca5a9297086201fc05b810d186e1bcc0ba80c903a60f8203fc09d26d61a3405385d5019a01fca5a86cd0d7603ec05c40a7819a02bc05b80b3013a024426494b50e5e4dac34680610d76029c05cc1412d1e0482053c09d099219bc21895d52d5608ec94b818902ba029a059c09d2d560202057c09d0eaa52d4264800a8123002c04e408582ce027428180cd016e021c0648645014220a40ef81650242060cadc931b171901ee04f807880c3021404e806109920102030d4fd0139002e0658099011601ec065809b00f202040658099011201843aa808b292613a40f1808b00c204343aa866f292652d4005850509ce05d420380908017139c005848f07f5024602c80cd263602bc2fd946302a602440438997024204641108164815f4a5c053c0cf010e58cc064408b802a017a030c0cb002a018404c805f00f75aac04440618196026402c8015019a0224040805f016e026c03c84ff0132018493087570116137c0678c23125e22dc203812100f60502030c6bb0cde140c04380cf019207c403a8579098220a431e815702ca20b403b94630a76116c94b8d6280b301640654015802a) (ReplayFast.packedGroup 4 0x13f40678011093e027428280050a4a1b0400784bb0992032c02280990112000400b80870c66308c034892f104e256407684268023002404e8011012a00a2008c0810022027400280152c7a022a00ac01100121b3402f808300120274a3f81368023001404e96a90101003e05a80088017001404e8a8900150026002809d002a2a240058005013a005454480cb0012010c002809d002a002454480cb052207f2004c015000a027454480cb019e13fc007801d0912006c004801f1846145449780110cde0a4455785b5284a046a008c015001e001404e801109fe007400d8009003e2a2406580cf20aa006403a4009802a001404e801b001e00040048146803f027408082910205006e002809d0036005200ec00f002a001404e8a8901965aa407782910041003e002809d002a2a240074015802a017a00dca890081006635e8116802b033c00c84fd013a006c00080b7003a032c00a93f70102021c9fa8118803b027400d80052c7a047400c8035016e00042ea8501099208ec03691b7004e2a2caea8561252e0d740b7801d2d5a1dd456081cf28ee009427981f10a7a00b200dc0b70112027400d936b0032001401e91b705fa1a3411d85610a0213f40b6801f01010096063817b00620af420a401f813a033435d80550326032401b80868037)) (q (ReplayFast.packedGroup 3 0xf40dc80c3001a19b425682e106be062c003805110f9001e00880ad01ea072c0a480072385000e002856f013a2a2401e833906660dd41b395a9298e04b2000c009013a14143668005019e056c054805f000202543aa8751010601e4064936b099208ec61b86490dc6000c2b0899700620acc20a8165005e05fc043815102410006004805f09fa02a40ad80cf0022127c04e85050d9a001400080cd01064dac264823b186e1abc0018561132e003c2738523010e4a5c0a8803f0242058c0bf8164801f002404e8c37132e00c400280a902b6132400186c5047615849b592b50076153403c81650c62004a000c00900be) (q (ReplayFast.packedGroup 1 0x150c1fe85f900a64872001c0010016000404e933b013a149400486c10a0a001412d92370d264eac001921d09e6008c43c84bb0022127c25081110ade) (ReplayFast.packedGroup 0 0x2740048505000a0004001806704b62a2491b88790ade4f6c06586932806)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32845 : (runProg 6 (evenMask 217) (s32845,get4 s32845 0) p32845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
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
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h52 h70 h71 h85 h98 h108 h116
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s32845 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3181,Z7186,(R u1 Z5 1)⟩,⟨(R Z827 u72 72),Z4174,(R Z7818 u108 108),(R Z827 u72 72)⟩,⟨Z1535,Z5338,Z1535,Z1535⟩,⟨Z2380,Z6308,Z2380,Z2380⟩⟩,⟨⟨(R u8 Z305 8),Z3300,Z7362,(R u8 Z305 8)⟩,⟨Z1036,Z4542,Z1036,Z1036⟩,⟨Z1655,Z5519,Z1655,Z1655⟩,⟨(R u121 Z2516 121),Z6654,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u91 Z558 91),Z3536,(R Z7505 u108 108),(R u91 Z558 91)⟩,⟨(R u8 Z1211 8),Z5083,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u101 (R u98 Z1932 98) 101),Z5731,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,⟨Z2803,(R Z6832 u108 108),Z2803,Z2803⟩⟩,⟨⟨Z704,Z3814,Z7652,Z704⟩,⟨(R u91 Z1392 91),Z5171,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2214,Z5866,Z2214,Z2214⟩,⟨(R u121 Z2942 121),(R Z7084 u71 71),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3208,(R (R Z7244 u52 52) u116 116),(R u65 Z26 65)⟩,⟨Z908,Z4246,(R (R Z7838 u52 52) u116 116),Z908⟩,⟨Z1551,Z5390,Z1551,Z1551⟩,⟨Z2418,Z6372,Z2418,Z2418⟩⟩,⟨⟨(R u8 (R u6 Z368 6) 8),Z3316,(R (R Z7388 u52 52) u116 116),(R u8 (R u6 Z368 6) 8)⟩,⟨Z1097,Z4666,Z1097,Z1097⟩,⟨Z1773,Z5559,Z1773,Z1773⟩,⟨(R Z2589 u116 116),(R Z6742 u71 71),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z605,Z3615,Z7545,Z605⟩,⟨Z1242,Z5100,Z1242,Z1242⟩,⟨(R u101 Z1985 101),Z5761,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2841,(R Z6867 u108 108),Z2841,Z2841⟩⟩,⟨⟨Z733,Z3862,Z7675,Z733⟩,⟨(R u91 Z1426 91),Z5189,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2235,Z6028,Z2235,Z2235⟩,⟨(R u121 Z2975 121),(R (R Z7105 u71 71) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨Z88,Z3260,(R (R Z7287 u52 52) u116 116),Z88⟩,⟨Z932,Z4334,Z932,Z932⟩,⟨(R u91 Z1590 91),Z5447,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2443,Z6469,Z2443,Z2443⟩⟩,⟨⟨Z480,Z3382,Z7426,Z480⟩,⟨Z1132,Z5013,Z1132,Z1132⟩,⟨Z1827,Z5656,Z1827,Z1827⟩,⟨(R u101 Z2729 101),Z6773,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z643 u5 5),Z3668,(R Z7572 u85 85),(R Z643 u5 5)⟩,⟨Z1330,Z5120,Z1330,Z1330⟩,⟨Z2051,Z5793,Z2051,Z2051⟩,⟨(R Z2884 u52 52),(R Z7047 u71 71),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R Z775 u71 71),Z3885,(R (R Z7728 u52 52) u116 116),(R Z775 u71 71)⟩,⟨Z1496,Z5221,Z1496,Z1496⟩,⟨(R u101 Z2304 101),(R (R Z6141 u71 71) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3052,(R Z7137 u71 71),Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z176,Z3277,(R Z7321 u85 85),Z176⟩,⟨Z985,Z4418,Z985,Z985⟩,⟨Z1635,Z5486,Z1635,Z1635⟩,⟨Z2463,(R (R Z6586 u52 52) u116 116),Z2463,Z2463⟩⟩,⟨⟨Z508,Z3449,(R Z7469 u108 108),Z508⟩,⟨Z1170,Z5059,Z1170,Z1170⟩,⟨(R u101 Z1891 101),Z5690,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2779,Z6803,Z2779,Z2779⟩⟩,⟨⟨(R u6 Z679 6),Z3749,(R (R Z7613 u85 85) u108 108),(R u6 Z679 6)⟩,⟨(R u27 Z1371 27),Z5150,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2117,Z5821,Z2117,Z2117⟩,⟨(R Z2911 u116 116),(R (R (R Z7064 u52 52) u71 71) u116 116),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u8 Z794 8),Z4110,Z7796,(R u8 Z794 8)⟩,⟨Z1513,Z5305,Z1513,Z1513⟩,⟨Z2350,Z6170,Z2350,Z2350⟩,⟨(R u121 Z3137 121),(R Z7158 u71 71),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3193,Z7197,(R u1 Z10 1)⟩,⟨(R u1 Z836 1),Z4190,(R Z7822 u108 108),(R u1 Z836 1)⟩,⟨Z1539,Z5359,Z1539,Z1539⟩,⟨Z2388,Z6326,Z2388,Z2388⟩⟩,⟨⟨(R u8 (R u6 Z354 6) 8),Z3304,Z7371,(R u8 (R u6 Z354 6) 8)⟩,⟨(R Z1040 u116 116),Z4578,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5530,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2529 121),(R (R Z6674 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z578,Z3566,Z7510,Z578⟩,⟨(R u8 Z1217 8),Z5087,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u101 (R u98 Z1937 98) 101),Z5737,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨Z2807,Z6851,Z2807,Z2807⟩⟩,⟨⟨Z713,Z3823,(R Z7660 u108 108),Z713⟩,⟨(R u27 Z1397 27),Z5175,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2221 u108 108),Z5871,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2946,(R Z7089 u71 71),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3219,(R Z7265 u108 108),(R (R u65 Z34 65) u97 97)⟩,⟨Z914,Z4266,(R (R Z7844 u52 52) u116 116),Z914⟩,⟨(R u27 Z1558 27),Z5413,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2431,(R Z6402 u85 85),Z2431,Z2431⟩⟩,⟨⟨(R u1 Z411 1),Z3325,(R Z7398 u85 85),(R u1 Z411 1)⟩,⟨(R u6 Z1101 6),Z4714,(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨Z1791,Z5579,Z1791,Z1791⟩,⟨Z2632,Z6748,Z2632,Z2632⟩⟩,⟨⟨(R Z614 u108 108),Z3619,(R Z7550 u108 108),(R Z614 u108 108)⟩,⟨(R Z1251 u72 72),Z5106,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z1996 101),Z5767,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2856,Z6877,Z2856,Z2856⟩⟩,⟨⟨Z748,Z3868,(R (R Z7682 u52 52) u116 116),Z748⟩,⟨(R u91 Z1430 91),Z5194,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2239,(R Z6112 u71 71),Z2239,Z2239⟩,⟨(R u121 Z2979 121),(R Z7110 u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3265,Z7293,(R u65 Z116 65)⟩,⟨Z936,Z4354,Z936,Z936⟩,⟨(R u91 Z1597 91),Z5460,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2447,Z6476,Z2447,Z2447⟩⟩,⟨⟨Z485,Z3412,(R (R Z7430 u52 52) u116 116),Z485⟩,⟨(R (R Z1142 u70 70) u85 85),Z5020,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u98 Z1857 98),Z5671,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u101 Z2740 101),Z6778,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z665,Z3691,(R Z7576 u85 85),Z665⟩,⟨Z1347,Z5127,Z1347,Z1347⟩,⟨(R Z2060 u72 72),Z5805,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨Z2889,(R Z7051 u71 71),Z2889,Z2889⟩⟩,⟨⟨Z780,Z3947,Z7771,Z780⟩,⟨Z1501,Z5255,Z1501,Z1501⟩,⟨(R u101 Z2313 101),(R Z6146 u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3076 u52 52),(R Z7142 u71 71),(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩⟩,⟨⟨⟨Z187,Z3281,Z7332,Z187⟩,⟨(R Z1011 u52 52),Z4470,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1642,Z5492,Z1642,Z1642⟩,⟨Z2470,Z6608,Z2470,Z2470⟩⟩,⟨⟨Z512,Z3488,(R (R Z7475 u52 52) u116 116),Z512⟩,⟨(R Z1196 u85 85),Z5066,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1896 101),Z5702,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2784,(R (R Z6811 u85 85) u108 108),Z2784,Z2784⟩⟩,⟨⟨Z684,Z3754,(R (R Z7617 u85 85) u108 108),Z684⟩,⟨(R u91 Z1379 91),Z5155,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2150,Z5834,Z2150,Z2150⟩,⟨(R u121 Z2930 121),(R Z7070 u71 71),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z804,Z4126,(R Z7800 u108 108),Z804⟩,⟨Z1517,Z5311,Z1517,Z1517⟩,⟨Z2354,Z6230,Z2354,Z2354⟩,⟨(R u121 Z3144 121),(R Z7166 u71 71),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3199,(R (R (R Z7223 u52 52) u85 85) u116 116),(R u1 Z17 1)⟩,⟨(R u65 Z872 65),Z4206,(R Z7826 u108 108),(R u65 Z872 65)⟩,⟨Z1543,Z5381,Z1543,Z1543⟩,⟨Z2403,Z6338,Z2403,Z2403⟩⟩,⟨⟨(R u8 Z359 8),Z3308,(R Z7377 u108 108),(R u8 Z359 8)⟩,⟨Z1051,Z4610,Z1051,Z1051⟩,⟨(R u98 Z1753 98),Z5543,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2559,(R (R Z6696 u52 52) u116 116),Z2559,Z2559⟩⟩,⟨⟨Z588,Z3575,Z7531,Z588⟩,⟨Z1228,Z5091,Z1228,Z1228⟩,⟨(R u37 Z1960 37),Z5750,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2815,(R Z6856 u108 108),Z2815,Z2815⟩⟩,⟨⟨(R Z721 u70 70),Z3829,Z7665,(R Z721 u70 70)⟩,⟨(R u27 Z1401 27),Z5180,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2227,(R Z5978 u85 85),Z2227,Z2227⟩,⟨(R u57 Z2950 57),(R (R Z7095 u71 71) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3240,(R Z7273 u108 108),(R u6 (R u1 Z41 1) 6)⟩,⟨Z922,Z4298,(R (R Z7849 u52 52) u116 116),Z922⟩,⟨(R u27 Z1565 27),Z5427,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2435,(R Z6420 u85 85),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z443 65),Z3339,Z7408,(R u65 Z443 65)⟩,⟨(R u6 Z1105 6),Z4730,(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨(R Z1812 u97 97),Z5587,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2642 u116 116),Z6756,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z618,Z3645,(R (R Z7557 u52 52) u116 116),Z618⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5110,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u8 Z2026 8),Z5778,(R u8 Z2026 8),(R u8 Z2026 8)⟩,⟨Z2861,(R Z7037 u71 71),Z2861,Z2861⟩⟩,⟨⟨Z754,Z3876,(R (R Z7701 u52 52) u116 116),Z754⟩,⟨Z1469,Z5205,Z1469,Z1469⟩,⟨Z2243,(R (R Z6120 u71 71) u85 85),Z2243,Z2243⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7114 u52 52) u71 71) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3269,(R Z7300 u108 108),(R u65 Z130 65)⟩,⟨(R u91 Z967 91),Z4370,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1622,Z5472,Z1622,Z1622⟩,⟨Z2452,Z6484,Z2452,Z2452⟩⟩,⟨⟨Z497,Z3420,Z7441,Z497⟩,⟨(R Z1147 u70 70),Z5026,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u37 Z1876 37),Z5678,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2766,Z6788,Z2766,Z2766⟩⟩,⟨⟨Z670,Z3716,(R Z7597 u85 85),Z670⟩,⟨Z1353,Z5132,Z1353,Z1353⟩,⟨Z2064,Z5811,Z2064,Z2064⟩,⟨Z2899,(R (R Z7055 u71 71) u85 85),Z2899,Z2899⟩⟩,⟨⟨(R u8 Z785 8),Z4062,(R Z7777 u108 108),(R u8 Z785 8)⟩,⟨Z1505,Z5282,Z1505,Z1505⟩,⟨(R u101 Z2322 101),(R (R (R Z6153 u52 52) u71 71) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3101 u108 108),(R Z7146 u71 71),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨Z191,Z3292,Z7338,Z191⟩,⟨(R Z1015 u52 52),Z4506,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1647,Z5504,Z1647,Z1647⟩,⟨Z2477,Z6618,Z2477,Z2477⟩⟩,⟨⟨(R u91 Z541 91),Z3508,(R (R Z7485 u52 52) u116 116),(R u91 Z541 91)⟩,⟨Z1201,Z5071,Z1201,Z1201⟩,⟨(R u101 Z1903 101),Z5707,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2791,Z6820,Z2791,Z2791⟩⟩,⟨⟨(R u6 Z688 6),Z3760,(R (R (R Z7627 u52 52) u85 85) u116 116),(R u6 Z688 6)⟩,⟨(R u91 Z1383 91),Z5161,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2162,Z5845,Z2162,Z2162⟩,⟨(R u121 Z2934 121),(R Z7076 u71 71),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z810,Z4138,(R (R Z7804 u52 52) u116 116),Z810⟩,⟨Z1527,Z5324,Z1527,Z1527⟩,⟨Z2368,(R Z6268 u108 108),Z2368,Z2368⟩,⟨Z3158,(R Z7170 u71 71),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3204,Z7232,(R u65 Z21 65)⟩,⟨Z901,Z4222,(R Z7831 u108 108),Z901⟩,⟨Z1547,Z5386,Z1547,Z1547⟩,⟨Z2411,Z6348,Z2411,Z2411⟩⟩,⟨⟨(R u8 (R u6 Z364 6) 8),Z3312,(R Z7382 u108 108),(R u8 (R u6 Z364 6) 8)⟩,⟨(R Z1066 u5 5),Z4630,(R Z1066 u5 5),(R Z1066 u5 5)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5552,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u98 Z2584 98),(R (R Z6735 u71 71) u85 85),(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨Z593,Z3593,Z7540,Z593⟩,⟨Z1234,Z5096,Z1234,Z1234⟩,⟨(R u37 Z1971 37),Z5754,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2834,(R Z6863 u108 108),Z2834,Z2834⟩⟩,⟨⟨Z725,Z3858,(R Z7670 u108 108),Z725⟩,⟨(R u91 Z1422 91),Z5185,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2231,Z6012,Z2231,Z2231⟩,⟨(R u57 Z2954 57),(R (R (R Z7100 u71 71) u85 85) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3251,(R (R Z7279 u52 52) u116 116),(R u98 (R u65 Z65 65) 98)⟩,⟨Z927,Z4318,Z927,Z927⟩,⟨(R u91 Z1580 91),Z5432,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2439,(R (R (R Z6436 u52 52) u85 85) u116 116),Z2439,Z2439⟩⟩,⟨⟨Z459,Z3375,(R (R (R Z7419 u52 52) u85 85) u116 116),Z459⟩,⟨(R u6 Z1112 6),Z4918,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R Z1817 u97 97),Z5606,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2700,Z6768,Z2700,Z2700⟩⟩,⟨⟨Z634,Z3661,Z7566,Z634⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5114,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2032,Z5787,Z2032,Z2032⟩,⟨Z2868,(R Z7041 u71 71),Z2868,Z2868⟩⟩,⟨⟨(R Z771 u71 71),Z3881,(R (R (R Z7714 u52 52) u108 108) u116 116),(R Z771 u71 71)⟩,⟨Z1483,Z5214,Z1483,Z1483⟩,⟨(R u37 Z2285 37),(R Z6134 u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7121 u71 71) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3273,Z7305,(R u8 Z158 8)⟩,⟨(R u91 Z977 91),Z4394,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1630,Z5478,Z1630,Z1630⟩,⟨Z2458,(R (R Z6520 u52 52) u116 116),Z2458,Z2458⟩⟩,⟨⟨Z501,Z3443,(R Z7461 u108 108),Z501⟩,⟨Z1160,Z5039,Z1160,Z1160⟩,⟨(R u37 Z1883 37),Z5685,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2775,Z6795,Z2775,Z2775⟩⟩,⟨⟨Z674,Z3743,(R (R Z7605 u85 85) u108 108),Z674⟩,⟨Z1357,Z5137,Z1357,Z1357⟩,⟨(R u121 Z2100 121),Z5815,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2906 u116 116),(R Z7060 u71 71),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z789,Z4082,(R (R Z7787 u52 52) u116 116),Z789⟩,⟨Z1509,Z5290,Z1509,Z1509⟩,⟨Z2341,(R Z6158 u71 71),Z2341,Z2341⟩,⟨(R u57 Z3112 57),(R (R (R (R Z7154 u52 52) u71 71) u108 108) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u8 (R u6 Z259 6) 8),Z3296,Z7347,(R u8 (R u6 Z259 6) 8)⟩,⟨Z1026,Z4522,Z1026,Z1026⟩,⟨Z1651,Z5508,Z1651,Z1651⟩,⟨(R Z2484 u108 108),(R (R (R Z6638 u52 52) u108 108) u116 116),(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨(R u91 Z550 91),Z3519,(R (R Z7494 u85 85) u108 108),(R u91 Z550 91)⟩,⟨Z1206,Z5076,Z1206,Z1206⟩,⟨(R u37 (R u6 Z1909 6) 37),Z5714,(R u37 (R u6 Z1909 6) 37),(R u37 (R u6 Z1909 6) 37)⟩,⟨Z2797,Z6824,Z2797,Z2797⟩⟩,⟨⟨Z698,Z3787,Z7637,Z698⟩,⟨(R u91 Z1388 91),Z5165,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2175,Z5850,Z2175,Z2175⟩,⟨(R u121 Z2938 121),(R Z7080 u71 71),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z819,Z4154,(R (R Z7812 u52 52) u116 116),Z819⟩,⟨Z1531,Z5331,Z1531,Z1531⟩,⟨Z2376,(R (R Z6280 u52 52) u116 116),Z2376,Z2376⟩,⟨Z3174,Z7177,Z3174,Z3174⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3182,Z7187,(R u1 Z6 1)⟩,⟨(R Z828 u72 72),Z4178,(R (R (R Z7819 u52 52) u108 108) u116 116),(R Z828 u72 72)⟩,⟨Z1536,Z5339,Z1536,Z1536⟩,⟨Z2381,Z6314,Z2381,Z2381⟩⟩,⟨⟨(R u8 Z308 8),Z3301,(R (R Z7366 u52 52) u116 116),(R u8 Z308 8)⟩,⟨(R Z1037 u116 116),Z4546,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1656,Z5521,Z1656,Z1656⟩,⟨(R u121 Z2519 121),(R (R Z6658 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z560,Z3539,Z7506,Z560⟩,⟨(R u8 Z1213 8),Z5084,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u101 Z1933 101),Z5734,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2804,Z6833,Z2804,Z2804⟩⟩,⟨⟨Z707,Z3816,(R Z7653 u108 108),Z707⟩,⟨(R u91 Z1393 91),Z5172,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2217 u108 108),Z5868,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2943 121),(R Z7086 u71 71),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3209,Z7257,(R u65 Z28 65)⟩,⟨Z909,Z4250,(R (R Z7839 u52 52) u116 116),Z909⟩,⟨Z1552,Z5394,Z1552,Z1552⟩,⟨Z2427,(R (R Z6386 u52 52) u116 116),Z2427,Z2427⟩⟩,⟨⟨(R u8 (R u6 Z369 6) 8),Z3317,(R (R Z7393 u52 52) u116 116),(R u8 (R u6 Z369 6) 8)⟩,⟨(R u6 Z1098 6),Z4667,(R u6 Z1098 6),(R u6 Z1098 6)⟩,⟨Z1786,Z5570,Z1786,Z1786⟩,⟨Z2594,(R Z6743 u71 71),Z2594,Z2594⟩⟩,⟨⟨Z608,Z3616,(R Z7547 u108 108),Z608⟩,⟨Z1245,Z5101,Z1245,Z1245⟩,⟨(R u101 Z1986 101),Z5763,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2853,(R Z6868 u108 108),Z2853,Z2853⟩⟩,⟨⟨Z735,Z3863,Z7676,Z735⟩,⟨(R u91 Z1427 91),Z5190,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2236,(R Z6104 u71 71),Z2236,Z2236⟩,⟨(R u121 Z2976 121),(R (R Z7106 u71 71) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3262,(R (R Z7288 u52 52) u116 116),(R u1 Z89 1)⟩,⟨Z933,Z4338,Z933,Z933⟩,⟨(R u91 Z1591 91),Z5450,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2444,Z6470,Z2444,Z2444⟩⟩,⟨⟨Z481,Z3384,(R Z7427 u108 108),Z481⟩,⟨Z1134,Z5014,Z1134,Z1134⟩,⟨(R u98 Z1845 98),Z5661,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u101 Z2732 101),Z6774,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z645,Z3670,(R Z7573 u85 85),Z645⟩,⟨Z1331,Z5123,Z1331,Z1331⟩,⟨Z2054,Z5796,Z2054,Z2054⟩,⟨(R Z2885 u52 52),(R Z7048 u71 71),(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R Z776 u71 71),Z3886,(R (R Z7729 u52 52) u116 116),(R Z776 u71 71)⟩,⟨(R Z1498 u85 85),Z5233,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2307 101),(R (R Z6142 u71 71) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3073 u52 52),(R (R Z7138 u71 71) u108 108),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩⟩,⟨⟨⟨Z177,Z3278,(R (R Z7325 u85 85) u108 108),Z177⟩,⟨Z989,Z4442,Z989,Z989⟩,⟨Z1636,Z5487,Z1636,Z1636⟩,⟨Z2464,(R (R Z6588 u52 52) u116 116),Z2464,Z2464⟩⟩,⟨⟨Z509,Z3456,(R (R (R Z7470 u52 52) u108 108) u116 116),Z509⟩,⟨Z1181,Z5061,Z1181,Z1181⟩,⟨(R u101 Z1892 101),Z5691,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2780,(R Z6806 u85 85),Z2780,Z2780⟩⟩,⟨⟨(R u6 Z680 6),Z3750,(R (R (R (R Z7614 u52 52) u85 85) u108 108) u116 116),(R u6 Z680 6)⟩,⟨(R u27 Z1372 27),Z5151,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2130,Z5822,Z2130,Z2130⟩,⟨(R u57 Z2915 57),(R Z7066 u71 71),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u8 Z795 8),Z4114,(R Z7797 u108 108),(R u8 Z795 8)⟩,⟨Z1514,Z5307,Z1514,Z1514⟩,⟨Z2351,Z6188,Z2351,Z2351⟩,⟨(R u121 Z3138 121),(R (R (R Z7159 u52 52) u71 71) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3194,(R (R Z7198 u52 52) u116 116),(R u1 Z11 1)⟩,⟨(R u1 Z842 1),Z4194,(R (R (R Z7823 u52 52) u108 108) u116 116),(R u1 Z842 1)⟩,⟨Z1540,Z5360,Z1540,Z1540⟩,⟨Z2389,Z6328,Z2389,Z2389⟩⟩,⟨⟨(R u8 (R u6 Z355 6) 8),Z3305,Z7372,(R u8 (R u6 Z355 6) 8)⟩,⟨(R Z1041 u116 116),Z4582,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u98 Z1750 98),Z5538,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R Z2537 u97 97),(R (R Z6676 u52 52) u116 116),(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨Z580,Z3568,(R (R Z7518 u52 52) u116 116),Z580⟩,⟨(R u8 Z1218 8),Z5088,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z1939 101),Z5747,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2808,(R (R Z6852 u52 52) u116 116),Z2808,Z2808⟩⟩,⟨⟨Z716,Z3824,Z7661,Z716⟩,⟨(R u27 Z1398 27),Z5176,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2222,Z5872,Z2222,Z2222⟩,⟨(R u57 Z2947 57),(R (R (R Z7091 u52 52) u71 71) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3233,Z7267,(R u6 (R u1 Z36 1) 6)⟩,⟨Z916,Z4274,(R (R Z7845 u52 52) u116 116),Z916⟩,⟨(R u27 Z1559 27),Z5417,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2432,(R Z6404 u85 85),Z2432,Z2432⟩⟩,⟨⟨(R u65 Z434 65),Z3326,(R Z7404 u108 108),(R u65 Z434 65)⟩,⟨Z1102,Z4718,Z1102,Z1102⟩,⟨Z1799,Z5582,Z1799,Z1799⟩,⟨Z2633,Z6749,Z2633,Z2633⟩⟩,⟨⟨(R Z615 u108 108),Z3620,(R Z7551 u108 108),(R Z615 u108 108)⟩,⟨(R Z1252 u72 72),Z5107,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z1998 101),Z5771,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2857,(R (R Z6878 u52 52) u116 116),Z2857,Z2857⟩⟩,⟨⟨Z749,Z3873,(R (R Z7683 u52 52) u116 116),Z749⟩,⟨Z1446,Z5196,Z1446,Z1446⟩,⟨Z2240,(R Z6114 u71 71),Z2240,Z2240⟩,⟨(R u121 Z2980 121),(R (R Z7111 u71 71) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3266,(R Z7294 u85 85),(R u65 Z117 65)⟩,⟨(R u27 Z941 27),Z4358,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1598 91),Z5461,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2449,(R (R Z6478 u52 52) u116 116),Z2449,Z2449⟩⟩,⟨⟨Z488,Z3415,(R Z7437 u108 108),Z488⟩,⟨(R (R Z1144 u70 70) u85 85),Z5021,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5673,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2748 u85 85),Z6781,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z666,Z3692,(R (R (R Z7584 u52 52) u85 85) u116 116),Z666⟩,⟨Z1349,Z5128,Z1349,Z1349⟩,⟨(R Z2061 u72 72),Z5807,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨Z2893,(R Z7052 u71 71),Z2893,Z2893⟩⟩,⟨⟨(R u8 Z782 8),Z4050,(R (R Z7772 u52 52) u116 116),(R u8 Z782 8)⟩,⟨Z1502,Z5276,Z1502,Z1502⟩,⟨(R u101 Z2316 101),(R Z6148 u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3077 u52 52),(R Z7143 u71 71),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3282,Z7335,(R Z188 u72 72)⟩,⟨(R Z1012 u52 52),Z4486,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1643,Z5493,Z1643,Z1643⟩,⟨Z2471,Z6612,Z2471,Z2471⟩⟩,⟨⟨(R u27 Z518 27),Z3489,(R (R Z7479 u52 52) u116 116),(R u27 Z518 27)⟩,⟨(R (R Z1197 u71 71) u85 85),Z5067,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u101 Z1897 101),Z5703,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2786,(R (R (R Z6814 u52 52) u85 85) u116 116),Z2786,Z2786⟩⟩,⟨⟨(R u6 Z685 6),Z3756,(R (R (R Z7619 u52 52) u85 85) u116 116),(R u6 Z685 6)⟩,⟨(R u91 Z1380 91),Z5156,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u98 Z2152 98),Z5836,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 Z2931 121),(R Z7071 u71 71),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z806,Z4130,(R Z7801 u108 108),Z806⟩,⟨Z1518,Z5312,Z1518,Z1518⟩,⟨Z2355,Z6234,Z2355,Z2355⟩,⟨(R u121 Z3149 121),(R (R (R Z7167 u52 52) u71 71) u116 116),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3200,(R Z7225 u85 85),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z878 u85 85),Z4210,(R (R (R Z7828 u52 52) u108 108) u116 116),(R Z878 u85 85)⟩,⟨Z1544,Z5382,Z1544,Z1544⟩,⟨Z2404,Z6340,Z2404,Z2404⟩⟩,⟨⟨(R u8 Z360 8),Z3309,(R Z7378 u108 108),(R u8 Z360 8)⟩,⟨Z1053,Z4614,Z1053,Z1053⟩,⟨(R u98 Z1755 98),Z5544,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u98 Z2573 98),(R (R Z6700 u52 52) u116 116),(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨Z590,Z3579,(R (R Z7535 u52 52) u116 116),Z590⟩,⟨Z1229,Z5092,Z1229,Z1229⟩,⟨(R u37 Z1961 37),Z5751,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2817,Z6858,Z2817,Z2817⟩⟩,⟨⟨(R Z722 u70 70),Z3830,(R Z7667 u108 108),(R Z722 u70 70)⟩,⟨(R u27 Z1403 27),Z5181,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2228,Z5982,Z2228,Z2228⟩,⟨(R u57 Z2951 57),(R (R Z7096 u71 71) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3245,(R (R (R Z7274 u52 52) u108 108) u116 116),(R u1 Z43 1)⟩,⟨Z923,Z4302,(R (R Z7850 u52 52) u116 116),Z923⟩,⟨(R u27 Z1566 27),Z5428,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2436,(R (R Z6424 u85 85) u108 108),Z2436,Z2436⟩⟩,⟨⟨(R u65 Z447 65),Z3341,(R Z7412 u85 85),(R u65 Z447 65)⟩,⟨(R u6 Z1107 6),Z4906,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R Z1813 u97 97),Z5591,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R Z2644 u116 116),(R Z6757 u108 108),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z621,Z3647,(R (R Z7561 u52 52) u116 116),Z621⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5111,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u8 Z2029 8),Z5783,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2862,(R Z7038 u71 71),Z2862,Z2862⟩⟩,⟨⟨Z757,Z3877,(R (R Z7708 u52 52) u116 116),Z757⟩,⟨Z1470,Z5206,Z1470,Z1470⟩,⟨Z2245,(R Z6122 u71 71),Z2245,Z2245⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7115 u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3270,Z7301,(R Z139 u71 71)⟩,⟨(R u91 Z970 91),Z4374,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1627,Z5474,Z1627,Z1627⟩,⟨Z2453,(R Z6508 u108 108),Z2453,Z2453⟩⟩,⟨⟨Z498,Z3434,Z7442,Z498⟩,⟨Z1148,Z5029,Z1148,Z1148⟩,⟨(R u37 Z1879 37),Z5679,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2768,(R (R Z6789 u52 52) u116 116),Z2768,Z2768⟩⟩,⟨⟨Z671,Z3719,(R (R (R Z7601 u52 52) u85 85) u116 116),Z671⟩,⟨Z1354,Z5134,Z1354,Z1354⟩,⟨(R u57 Z2067 57),Z5812,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2900,(R Z7056 u71 71),Z2900,Z2900⟩⟩,⟨⟨(R u8 Z786 8),Z4066,(R Z7779 u108 108),(R u8 Z786 8)⟩,⟨Z1506,Z5283,Z1506,Z1506⟩,⟨Z2325,(R (R (R Z6154 u52 52) u71 71) u116 116),Z2325,Z2325⟩,⟨(R (R Z3102 u108 108) u116 116),(R (R (R Z7148 u52 52) u71 71) u116 116),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3293,(R (R Z7339 u52 52) u116 116),(R Z192 u72 72)⟩,⟨Z1016,Z4510,Z1016,Z1016⟩,⟨Z1648,Z5505,Z1648,Z1648⟩,⟨Z2481,Z6628,Z2481,Z2481⟩⟩,⟨⟨(R u91 Z544 91),Z3510,(R Z7489 u85 85),(R u91 Z544 91)⟩,⟨Z1202,Z5072,Z1202,Z1202⟩,⟨(R u101 (R Z1904 u97 97) 101),Z5709,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨Z2792,Z6821,Z2792,Z2792⟩⟩,⟨⟨(R u6 Z689 6),Z3762,(R (R (R Z7629 u52 52) u85 85) u116 116),(R u6 Z689 6)⟩,⟨(R u91 Z1384 91),Z5162,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u98 Z2163 98),Z5847,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 Z2935 121),(R Z7077 u71 71),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z813,Z4142,Z7807,Z813⟩,⟨Z1528,Z5325,Z1528,Z1528⟩,⟨Z2369,Z6270,Z2369,Z2369⟩,⟨Z3170,(R Z7172 u71 71),Z3170,Z3170⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3205,(R (R Z7234 u52 52) u116 116),(R u65 Z22 65)⟩,⟨Z904,Z4226,(R (R Z7833 u52 52) u116 116),Z904⟩,⟨Z1548,Z5387,Z1548,Z1548⟩,⟨Z2414,(R Z6350 u85 85),Z2414,Z2414⟩⟩,⟨⟨(R u8 (R u6 Z365 6) 8),Z3313,Z7383,(R u8 (R u6 Z365 6) 8)⟩,⟨(R Z1067 u5 5),Z4646,(R Z1067 u5 5),(R Z1067 u5 5)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5555,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2585,(R Z6736 u71 71),Z2585,Z2585⟩⟩,⟨⟨Z596,Z3596,Z7541,Z596⟩,⟨Z1236,Z5097,Z1236,Z1236⟩,⟨(R u37 Z1972 37),Z5757,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2837,(R Z6864 u108 108),Z2837,Z2837⟩⟩,⟨⟨Z726,Z3859,(R Z7671 u108 108),Z726⟩,⟨(R u91 Z1423 91),Z5186,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2232,(R (R Z6014 u52 52) u116 116),Z2232,Z2232⟩,⟨(R u57 Z2955 57),(R (R Z7102 u71 71) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3257,Z7281,(R u65 Z69 65)⟩,⟨Z929,Z4322,Z929,Z929⟩,⟨(R u91 Z1584 91),Z5441,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2440,(R Z6438 u85 85),Z2440,Z2440⟩⟩,⟨⟨Z471,Z3376,(R Z7420 u85 85),Z471⟩,⟨Z1113,Z4957,Z1113,Z1113⟩,⟨Z1818,Z5613,Z1818,Z1818⟩,⟨(R u37 Z2703 37),Z6770,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z639 u5 5),Z3663,(R Z7567 u85 85),(R Z639 u5 5)⟩,⟨Z1307,Z5115,Z1307,Z1307⟩,⟨Z2043,Z5788,Z2043,Z2043⟩,⟨Z2873,(R Z7042 u71 71),Z2873,Z2873⟩⟩,⟨⟨(R Z772 u71 71),Z3882,(R (R Z7719 u52 52) u116 116),(R Z772 u71 71)⟩,⟨Z1489,Z5215,Z1489,Z1489⟩,⟨(R u37 Z2287 37),(R Z6136 u71 71),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7122 u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3274,Z7312,(R u8 Z159 8)⟩,⟨(R u91 Z979 91),Z4406,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1631,Z5479,Z1631,Z1631⟩,⟨Z2459,Z6572,Z2459,Z2459⟩⟩,⟨⟨Z504,Z3445,Z7462,Z504⟩,⟨Z1163,Z5051,Z1163,Z1163⟩,⟨(R u37 Z1885 37),Z5687,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2776,Z6798,Z2776,Z2776⟩⟩,⟨⟨(R u6 Z676 6),Z3745,(R Z7607 u85 85),(R u6 Z676 6)⟩,⟨Z1358,Z5140,Z1358,Z1358⟩,⟨(R u121 Z2102 121),Z5816,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2907 u116 116),(R (R Z7061 u71 71) u108 108),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u8 Z791 8),Z4086,Z7789,(R u8 Z791 8)⟩,⟨Z1510,Z5291,Z1510,Z1510⟩,⟨Z2342,(R Z6162 u71 71),Z2342,Z2342⟩,⟨(R u57 Z3118 57),(R (R Z7155 u71 71) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u8 (R u6 Z261 6) 8),Z3297,(R (R Z7349 u52 52) u116 116),(R u8 (R u6 Z261 6) 8)⟩,⟨Z1027,Z4526,Z1027,Z1027⟩,⟨Z1652,Z5509,Z1652,Z1652⟩,⟨(R Z2486 u108 108),(R (R (R Z6640 u52 52) u108 108) u116 116),(R Z2486 u108 108),(R Z2486 u108 108)⟩⟩,⟨⟨(R u91 Z554 91),Z3521,(R Z7495 u85 85),(R u91 Z554 91)⟩,⟨(R u8 Z1207 8),Z5079,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u37 Z1913 37),Z5716,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2800,(R (R Z6825 u52 52) u116 116),Z2800,Z2800⟩⟩,⟨⟨Z700,Z3810,(R (R Z7639 u52 52) u116 116),Z700⟩,⟨(R u91 Z1389 91),Z5168,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2193,Z5851,Z2193,Z2193⟩,⟨(R u121 Z2939 121),(R Z7081 u71 71),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z822,Z4158,(R (R Z7813 u52 52) u116 116),Z822⟩,⟨Z1532,Z5333,Z1532,Z1532⟩,⟨Z2377,(R Z6298 u85 85),Z2377,Z2377⟩,⟨Z3178,(R Z7181 u108 108),Z3178,Z3178⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3184,Z7190,(R u1 Z7 1)⟩,⟨(R Z829 u72 72),Z4182,(R Z7820 u108 108),(R Z829 u72 72)⟩,⟨Z1537,Z5354,Z1537,Z1537⟩,⟨Z2382,Z6318,Z2382,Z2382⟩⟩,⟨⟨(R u8 Z309 8),Z3302,Z7369,(R u8 Z309 8)⟩,⟨(R Z1038 u116 116),Z4550,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1657,Z5525,Z1657,Z1657⟩,⟨(R u121 Z2523 121),(R (R Z6660 u52 52) u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z565,Z3542,(R (R Z7508 u52 52) u116 116),Z565⟩,⟨Z1214,Z5085,Z1214,Z1214⟩,⟨(R u101 Z1934 101),Z5735,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2805,(R (R Z6835 u52 52) u116 116),Z2805,Z2805⟩⟩,⟨⟨Z709,Z3817,(R (R Z7656 u52 52) u116 116),Z709⟩,⟨Z1394,Z5173,Z1394,Z1394⟩,⟨(R Z2219 u108 108),Z5869,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2944 121),(R Z7087 u71 71),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3210,(R (R Z7261 u52 52) u116 116),(R u65 Z29 65)⟩,⟨Z911,Z4254,Z7842,Z911⟩,⟨Z1553,Z5400,Z1553,Z1553⟩,⟨Z2429,(R (R Z6388 u52 52) u116 116),Z2429,Z2429⟩⟩,⟨⟨(R u8 Z373 8),Z3319,(R (R Z7394 u52 52) u116 116),(R u8 Z373 8)⟩,⟨Z1099,Z4670,Z1099,Z1099⟩,⟨Z1787,Z5571,Z1787,Z1787⟩,⟨(R Z2616 u52 52),(R (R (R Z6744 u52 52) u71 71) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z612,Z3617,(R (R (R Z7548 u52 52) u108 108) u116 116),Z612⟩,⟨(R Z1248 u72 72),Z5103,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z1987 101),Z5764,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2854,(R (R Z6870 u52 52) u116 116),Z2854,Z2854⟩⟩,⟨⟨Z737,Z3864,(R (R Z7678 u52 52) u116 116),Z737⟩,⟨(R u91 Z1428 91),Z5191,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2237,(R Z6106 u71 71),Z2237,Z2237⟩,⟨(R u121 Z2977 121),(R Z7107 u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3263,(R (R Z7289 u52 52) u116 116),(R u1 Z92 1)⟩,⟨Z934,Z4342,Z934,Z934⟩,⟨(R u91 Z1592 91),Z5451,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2445,Z6471,Z2445,Z2445⟩⟩,⟨⟨Z482,Z3385,Z7428,Z482⟩,⟨Z1136,Z5017,Z1136,Z1136⟩,⟨(R u98 Z1848 98),Z5668,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u101 Z2734 101),(R (R Z6775 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z647,Z3689,(R (R (R Z7574 u52 52) u85 85) u116 116),Z647⟩,⟨Z1344,Z5124,Z1344,Z1344⟩,⟨Z2058,Z5799,Z2058,Z2058⟩,⟨Z2887,(R (R (R Z7049 u52 52) u71 71) u116 116),Z2887,Z2887⟩⟩,⟨⟨Z777,Z3903,(R Z7769 u108 108),Z777⟩,⟨(R Z1499 u85 85),Z5249,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2310 101),(R (R Z6143 u71 71) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3074 u52 52),(R Z7140 u71 71),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩⟩,⟨⟨⟨Z181,Z3279,(R (R (R Z7328 u52 52) u85 85) u116 116),Z181⟩,⟨Z1001,Z4454,Z1001,Z1001⟩,⟨Z1640,Z5490,Z1640,Z1640⟩,⟨Z2465,Z6600,Z2465,Z2465⟩⟩,⟨⟨Z510,Z3460,(R Z7473 u108 108),Z510⟩,⟨Z1183,Z5064,Z1183,Z1183⟩,⟨(R u101 Z1893 101),Z5692,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2781,(R Z6807 u85 85),Z2781,Z2781⟩⟩,⟨⟨Z681,Z3752,(R (R Z7615 u85 85) u108 108),Z681⟩,⟨(R u27 Z1377 27),Z5153,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2140,Z5828,Z2140,Z2140⟩,⟨(R u57 Z2916 57),(R Z7067 u71 71),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z796,Z4118,(R Z7798 u108 108),Z796⟩,⟨Z1515,Z5308,Z1515,Z1515⟩,⟨Z2352,Z6204,Z2352,Z2352⟩,⟨(R u121 Z3142 121),(R Z7162 u71 71),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3197,(R (R Z7211 u52 52) u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z859 65),Z4198,(R Z7824 u108 108),(R u65 Z859 65)⟩,⟨Z1541,Z5361,Z1541,Z1541⟩,⟨Z2392,Z6330,Z2392,Z2392⟩⟩,⟨⟨(R u8 (R u6 Z356 6) 8),Z3306,(R (R Z7373 u52 52) u116 116),(R u8 (R u6 Z356 6) 8)⟩,⟨Z1044,Z4586,Z1044,Z1044⟩,⟨(R u98 Z1751 98),Z5539,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2541,(R (R Z6692 u52 52) u116 116),Z2541,Z2541⟩⟩,⟨⟨Z586,Z3569,Z7519,Z586⟩,⟨(R u8 Z1220 8),Z5089,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z1958,Z5748,Z1958,Z1958⟩,⟨Z2811,Z6853,Z2811,Z2811⟩⟩,⟨⟨(R Z718 u70 70),Z3825,Z7662,(R Z718 u70 70)⟩,⟨(R u27 Z1399 27),Z5177,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2224,(R Z5958 u71 71),Z2224,Z2224⟩,⟨(R u57 Z2948 57),(R Z7093 u71 71),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3234,(R (R Z7268 u52 52) u116 116),(R u1 Z37 1)⟩,⟨Z918,Z4278,Z7847,Z918⟩,⟨(R u27 Z1560 27),Z5420,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2433,(R Z6406 u85 85),Z2433,Z2433⟩⟩,⟨⟨(R u65 Z437 65),Z3327,Z7405,(R u65 Z437 65)⟩,⟨(R u6 Z1103 6),Z4722,(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨Z1801,Z5584,Z1801,Z1801⟩,⟨Z2639,Z6752,Z2639,Z2639⟩⟩,⟨⟨(R Z616 u108 108),Z3642,(R (R Z7553 u52 52) u116 116),(R Z616 u108 108)⟩,⟨(R Z1253 u72 72),Z5108,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2009 u71 71),Z5772,(R Z2009 u71 71),(R Z2009 u71 71)⟩,⟨Z2858,(R (R Z6879 u52 52) u116 116),Z2858,Z2858⟩⟩,⟨⟨Z751,Z3874,(R (R Z7684 u52 52) u116 116),Z751⟩,⟨Z1447,Z5199,Z1447,Z1447⟩,⟨Z2241,(R Z6116 u71 71),Z2241,Z2241⟩,⟨(R u121 Z2981 121),(R Z7112 u71 71),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3267,Z7295,(R u65 Z118 65)⟩,⟨(R u27 Z945 27),Z4362,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1606,Z5462,Z1606,Z1606⟩,⟨Z2450,(R (R Z6480 u52 52) u116 116),Z2450,Z2450⟩⟩,⟨⟨Z489,Z3417,Z7438,Z489⟩,⟨(R (R Z1145 u70 70) u85 85),Z5022,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u37 Z1873 37),Z5676,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2753,Z6784,Z2753,Z2753⟩⟩,⟨⟨Z668,Z3696,(R Z7585 u85 85),Z668⟩,⟨Z1350,Z5129,Z1350,Z1350⟩,⟨(R Z2062 u72 72),Z5808,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨Z2894,(R Z7053 u71 71),Z2894,Z2894⟩⟩,⟨⟨Z783,Z4054,Z7775,Z783⟩,⟨Z1503,Z5278,Z1503,Z1503⟩,⟨(R u101 Z2317 101),(R Z6150 u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z7144 u71 71),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3283,(R Z7336 u108 108),(R Z189 u72 72)⟩,⟨(R Z1013 u52 52),Z4498,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1644,Z5501,Z1644,Z1644⟩,⟨Z2475,(R (R Z6614 u52 52) u116 116),Z2475,Z2475⟩⟩,⟨⟨(R u27 Z522 27),Z3491,(R (R Z7483 u52 52) u116 116),(R u27 Z522 27)⟩,⟨(R (R Z1198 u71 71) u85 85),Z5069,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u101 Z1901 101),Z5705,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2788,(R Z6815 u85 85),Z2788,Z2788⟩⟩,⟨⟨(R u6 Z686 6),Z3757,(R (R (R Z7623 u52 52) u85 85) u116 116),(R u6 Z686 6)⟩,⟨(R u91 Z1381 91),Z5158,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u98 Z2160 98),Z5837,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2932 121),(R Z7073 u71 71),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z807,Z4134,(R Z7802 u108 108),Z807⟩,⟨Z1519,Z5318,Z1519,Z1519⟩,⟨Z2358,Z6248,Z2358,Z2358⟩,⟨(R u121 Z3150 121),(R (R (R Z7168 u52 52) u71 71) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3201,Z7230,(R u65 Z19 65)⟩,⟨Z883,Z4214,(R (R (R Z7829 u52 52) u108 108) u116 116),Z883⟩,⟨Z1545,Z5383,Z1545,Z1545⟩,⟨Z2406,Z6342,Z2406,Z2406⟩⟩,⟨⟨(R u8 Z361 8),Z3310,(R (R (R Z7379 u52 52) u108 108) u116 116),(R u8 Z361 8)⟩,⟨(R Z1063 u5 5),Z4618,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5548,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2574,(R Z6731 u71 71),Z2574,Z2574⟩⟩,⟨⟨Z591,Z3589,Z7537,Z591⟩,⟨Z1231,Z5093,Z1231,Z1231⟩,⟨(R u37 Z1969 37),Z5752,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2824,(R (R Z6859 u52 52) u116 116),Z2824,Z2824⟩⟩,⟨⟨(R Z723 u70 70),Z3837,(R Z7668 u108 108),(R Z723 u70 70)⟩,⟨(R u27 Z1404 27),Z5182,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2229,Z5988,Z2229,Z2229⟩,⟨(R u57 Z2952 57),(R (R Z7098 u71 71) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3246,(R Z7275 u108 108),(R u65 Z63 65)⟩,⟨Z924,Z4306,Z7852,Z924⟩,⟨(R u27 Z1571 27),Z5429,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2437,(R Z6432 u85 85),Z2437,Z2437⟩⟩,⟨⟨(R u65 Z450 65),Z3372,(R Z7415 u85 85),(R u65 Z450 65)⟩,⟨(R u6 Z1109 6),Z4911,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R Z1814 u97 97),Z5596,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R Z2645 u116 116),(R (R Z6760 u52 52) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z628,Z3649,(R (R Z7562 u52 52) u116 116),Z628⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5112,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u8 Z2030 8),Z5784,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2863,(R Z7039 u71 71),Z2863,Z2863⟩⟩,⟨⟨Z760,Z3879,(R Z7712 u108 108),Z760⟩,⟨Z1473,Z5210,Z1473,Z1473⟩,⟨Z2276,(R Z6124 u71 71),Z2276,Z2276⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7116 u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨Z141,Z3271,(R (R Z7303 u52 52) u116 116),Z141⟩,⟨(R u91 Z971 91),Z4378,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1628,Z5476,Z1628,Z1628⟩,⟨Z2454,Z6512,Z2454,Z2454⟩⟩,⟨⟨Z499,Z3437,Z7453,Z499⟩,⟨Z1151,Z5032,Z1151,Z1151⟩,⟨(R u37 Z1880 37),Z5680,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2771,Z6790,Z2771,Z2771⟩⟩,⟨⟨Z672,Z3729,(R Z7603 u85 85),Z672⟩,⟨Z1355,Z5135,Z1355,Z1355⟩,⟨(R u121 Z2093 121),Z5813,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2901,(R Z7057 u71 71),Z2901,Z2901⟩⟩,⟨⟨Z787,Z4074,(R Z7780 u108 108),Z787⟩,⟨Z1507,Z5287,Z1507,Z1507⟩,⟨Z2329,(R (R (R Z6155 u52 52) u71 71) u116 116),Z2329,Z2329⟩,⟨(R (R Z3103 u108 108) u116 116),(R (R Z7152 u71 71) u108 108),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3294,Z7340,(R Z193 u72 72)⟩,⟨Z1018,Z4514,Z1018,Z1018⟩,⟨Z1649,Z5506,Z1649,Z1649⟩,⟨(R Z2482 u108 108),(R Z6630 u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u91 Z546 91),Z3512,(R Z7490 u85 85),(R u91 Z546 91)⟩,⟨(R u8 Z1204 8),Z5073,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u37 Z1907 37),Z5710,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2793,(R Z6822 u108 108),Z2793,Z2793⟩⟩,⟨⟨(R u6 Z691 6),Z3763,(R Z7632 u85 85),(R u6 Z691 6)⟩,⟨(R u91 Z1385 91),Z5163,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2166 u108 108),Z5848,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2936 121),(R (R (R Z7078 u52 52) u71 71) u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z815,Z4146,(R (R Z7808 u52 52) u116 116),Z815⟩,⟨Z1529,Z5327,Z1529,Z1529⟩,⟨Z2371,Z6274,Z2371,Z2371⟩,⟨Z3172,Z7173,Z3172,Z3172⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3206,Z7236,(R u65 Z24 65)⟩,⟨Z905,Z4238,Z7836,Z905⟩,⟨Z1549,Z5388,Z1549,Z1549⟩,⟨Z2415,Z6354,Z2415,Z2415⟩⟩,⟨⟨(R u8 (R u6 Z366 6) 8),Z3314,(R (R Z7384 u52 52) u116 116),(R u8 (R u6 Z366 6) 8)⟩,⟨Z1095,Z4658,Z1095,Z1095⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5556,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u98 Z2586 98),(R Z6740 u71 71),(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨Z602,Z3613,(R (R Z7542 u52 52) u116 116),Z602⟩,⟨Z1238,Z5098,Z1238,Z1238⟩,⟨(R u37 Z1973 37),Z5758,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2839,(R (R (R Z6865 u52 52) u108 108) u116 116),Z2839,Z2839⟩⟩,⟨⟨Z728,Z3860,Z7673,Z728⟩,⟨(R u91 Z1424 91),Z5187,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2233,(R (R Z6016 u52 52) u116 116),Z2233,Z2233⟩,⟨(R u121 Z2973 121),(R (R (R (R Z7103 u52 52) u71 71) u85 85) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3258,Z7282,(R u98 (R u65 Z70 65) 98)⟩,⟨Z930,Z4326,Z930,Z930⟩,⟨(R u91 Z1585 91),Z5443,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2441,Z6462,Z2441,Z2441⟩⟩,⟨⟨Z475,Z3378,(R Z7422 u85 85),Z475⟩,⟨(R u6 Z1114 6),Z4959,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨Z1823,Z5616,Z1823,Z1823⟩,⟨(R u37 Z2710 37),Z6771,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R Z640 u5 5),Z3665,(R Z7570 u85 85),(R Z640 u5 5)⟩,⟨Z1324,Z5116,Z1324,Z1324⟩,⟨Z2045,Z5789,Z2045,Z2045⟩,⟨Z2874,(R Z7044 u71 71),Z2874,Z2874⟩⟩,⟨⟨Z773,Z3883,(R (R Z7723 u52 52) u116 116),Z773⟩,⟨(R Z1494 u85 85),Z5219,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u37 Z2290 37),(R Z6138 u71 71),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7124 u52 52) u71 71) u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3275,(R (R Z7316 u52 52) u116 116),(R u8 Z160 8)⟩,⟨(R u91 Z980 91),Z4410,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1632,Z5480,Z1632,Z1632⟩,⟨Z2460,(R Z6576 u108 108),Z2460,Z2460⟩⟩,⟨⟨Z506,Z3446,(R (R Z7464 u52 52) u116 116),Z506⟩,⟨Z1164,Z5057,Z1164,Z1164⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5688,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2777,(R Z6799 u108 108),Z2777,Z2777⟩⟩,⟨⟨Z677,Z3746,(R (R (R Z7608 u52 52) u85 85) u116 116),Z677⟩,⟨(R u27 Z1363 27),Z5148,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u121 Z2106 121),Z5818,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2908 u116 116),(R Z7062 u71 71),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u8 Z792 8),Z4090,(R (R Z7791 u52 52) u116 116),(R u8 Z792 8)⟩,⟨Z1511,Z5292,Z1511,Z1511⟩,⟨Z2345,(R Z6166 u71 71),Z2345,Z2345⟩,⟨(R u121 Z3132 121),(R (R Z7156 u71 71) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u6 Z263 6) 8),Z3298,Z7350,(R u8 (R u6 Z263 6) 8)⟩,⟨Z1029,Z4534,Z1029,Z1029⟩,⟨Z1653,Z5510,Z1653,Z1653⟩,⟨(R Z2487 u108 108),(R Z6644 u108 108),(R Z2487 u108 108),(R Z2487 u108 108)⟩⟩,⟨⟨(R u91 Z555 91),Z3524,(R (R (R Z7497 u52 52) u85 85) u116 116),(R u91 Z555 91)⟩,⟨Z1208,Z5081,Z1208,Z1208⟩,⟨(R u37 (R u6 Z1914 6) 37),Z5725,(R u37 (R u6 Z1914 6) 37),(R u37 (R u6 Z1914 6) 37)⟩,⟨Z2801,Z6826,Z2801,Z2801⟩⟩,⟨⟨Z701,Z3811,Z7640,Z701⟩,⟨(R u91 Z1390 91),Z5169,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2207,Z5852,Z2207,Z2207⟩,⟨(R u121 Z2940 121),(R (R Z7082 u71 71) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4162,(R (R Z7814 u52 52) u116 116),(R Z824 u72 72)⟩,⟨Z1533,Z5334,Z1533,Z1533⟩,⟨Z2378,Z6302,Z2378,Z2378⟩,⟨Z3179,Z7182,Z3179,Z3179⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3192,(R Z7195 u108 108),(R u1 Z9 1)⟩,⟨Z830,Z4186,(R Z7821 u108 108),Z830⟩,⟨Z1538,Z5356,Z1538,Z1538⟩,⟨Z2383,(R Z6322 u108 108),Z2383,Z2383⟩⟩,⟨⟨(R Z326 u5 5),Z3303,(R Z7370 u108 108),(R Z326 u5 5)⟩,⟨(R Z1039 u116 116),Z4562,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1658,Z5529,Z1658,Z1658⟩,⟨(R u121 Z2525 121),Z6666,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z567,Z3564,Z7509,Z567⟩,⟨(R u8 Z1215 8),Z5086,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u101 (R u98 Z1936 98) 101),Z5736,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨Z2806,Z6848,Z2806,Z2806⟩⟩,⟨⟨Z710,Z3820,Z7658,Z710⟩,⟨(R u27 Z1395 27),Z5174,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2220 u108 108),Z5870,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2945 121),(R (R Z7088 u71 71) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3211,Z7263,(R u65 Z31 65)⟩,⟨Z913,Z4258,(R (R Z7843 u52 52) u116 116),Z913⟩,⟨(R u27 Z1554 27),Z5401,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2430,Z6390,Z2430,Z2430⟩⟩,⟨⟨Z406,Z3321,Z7397,Z406⟩,⟨Z1100,Z4710,Z1100,Z1100⟩,⟨Z1788,Z5578,Z1788,Z1788⟩,⟨(R Z2618 u52 52),(R Z6747 u71 71),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R Z613 u108 108),Z3618,(R Z7549 u108 108),(R Z613 u108 108)⟩,⟨(R Z1250 u72 72),Z5104,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z1995 101),Z5765,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2855,(R (R Z6874 u52 52) u116 116),Z2855,Z2855⟩⟩,⟨⟨Z739,Z3866,Z7680,Z739⟩,⟨(R u91 Z1429 91),Z5192,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2238,(R Z6110 u71 71),Z2238,Z2238⟩,⟨(R u121 Z2978 121),(R Z7109 u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3264,Z7292,(R u1 Z101 1)⟩,⟨Z935,Z4350,Z935,Z935⟩,⟨(R u91 Z1596 91),Z5452,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2446,Z6474,Z2446,Z2446⟩⟩,⟨⟨Z484,Z3390,Z7429,Z484⟩,⟨Z1139,Z5018,Z1139,Z1139⟩,⟨Z1851,Z5670,Z1851,Z1851⟩,⟨(R u101 Z2738 101),Z6776,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z651,Z3690,(R Z7575 u85 85),Z651⟩,⟨Z1345,Z5125,Z1345,Z1345⟩,⟨(R Z2059 u72 72),Z5800,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z2888,(R Z7050 u71 71),Z2888,Z2888⟩⟩,⟨⟨(R u8 Z779 8),Z3915,Z7770,(R u8 Z779 8)⟩,⟨Z1500,Z5251,Z1500,Z1500⟩,⟨(R u101 Z2311 101),(R (R Z6144 u71 71) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3075,(R (R (R Z7141 u52 52) u71 71) u116 116),Z3075,Z3075⟩⟩⟩,⟨⟨⟨Z182,Z3280,(R Z7330 u85 85),Z182⟩,⟨Z1010,Z4462,Z1010,Z1010⟩,⟨Z1641,Z5491,Z1641,Z1641⟩,⟨Z2469,Z6606,Z2469,Z2469⟩⟩,⟨⟨Z511,Z3465,Z7474,Z511⟩,⟨(R (R Z1195 u71 71) u85 85),Z5065,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u101 Z1895 101),Z5700,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2783,(R Z6810 u85 85),Z2783,Z2783⟩⟩,⟨⟨(R u6 Z682 6),Z3753,(R (R Z7616 u85 85) u108 108),(R u6 Z682 6)⟩,⟨(R u91 Z1378 91),Z5154,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u98 Z2148 98),Z5832,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u57 Z2929 57),(R (R Z7069 u71 71) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u8 Z797 8),Z4122,(R (R (R Z7799 u52 52) u108 108) u116 116),(R u8 Z797 8)⟩,⟨Z1516,Z5310,Z1516,Z1516⟩,⟨Z2353,(R Z6206 u108 108),Z2353,Z2353⟩,⟨(R u121 Z3143 121),(R (R (R Z7163 u52 52) u71 71) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3198,(R (R Z7220 u85 85) u108 108),(R u1 Z16 1)⟩,⟨(R u65 Z866 65),Z4202,(R Z7825 u108 108),(R u65 Z866 65)⟩,⟨Z1542,Z5362,Z1542,Z1542⟩,⟨Z2401,(R (R Z6336 u52 52) u116 116),Z2401,Z2401⟩⟩,⟨⟨(R u8 (R u6 Z357 6) 8),Z3307,Z7376,(R u8 (R u6 Z357 6) 8)⟩,⟨Z1047,Z4594,Z1047,Z1047⟩,⟨(R u98 Z1752 98),Z5540,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2548,(R (R Z6694 u52 52) u116 116),Z2548,Z2548⟩⟩,⟨⟨Z587,Z3572,Z7520,Z587⟩,⟨(R u8 Z1221 8),Z5090,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u37 Z1959 37),Z5749,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2813,Z6855,Z2813,Z2813⟩⟩,⟨⟨(R Z719 u70 70),Z3828,(R (R Z7663 u52 52) u116 116),(R Z719 u70 70)⟩,⟨(R u27 Z1400 27),Z5179,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2226,Z5972,Z2226,Z2226⟩,⟨(R u57 Z2949 57),(R Z7094 u71 71),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3239,(R Z7272 u108 108),(R u6 (R u1 Z40 1) 6)⟩,⟨Z920,Z4286,Z7848,Z920⟩,⟨(R u27 Z1564 27),Z5424,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2434,(R Z6418 u85 85),Z2434,Z2434⟩⟩,⟨⟨(R u65 Z441 65),Z3337,(R (R Z7407 u52 52) u116 116),(R u65 Z441 65)⟩,⟨Z1104,Z4726,Z1104,Z1104⟩,⟨Z1811,Z5586,Z1811,Z1811⟩,⟨(R Z2641 u116 116),Z6753,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R Z617 u108 108),Z3644,Z7554,(R Z617 u108 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5109,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2011,Z5773,Z2011,Z2011⟩,⟨Z2859,(R (R Z6880 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨Z753,Z3875,Z7685,Z753⟩,⟨Z1455,Z5201,Z1455,Z1455⟩,⟨Z2242,(R (R Z6118 u71 71) u85 85),Z2242,Z2242⟩,⟨(R u121 Z2982 121),(R Z7113 u71 71),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3268,Z7296,(R u65 Z129 65)⟩,⟨(R u91 Z964 91),Z4366,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1621,Z5463,Z1621,Z1621⟩,⟨Z2451,Z6482,Z2451,Z2451⟩⟩,⟨⟨Z492,Z3418,(R (R Z7440 u52 52) u116 116),Z492⟩,⟨(R (R Z1146 u70 70) u85 85),Z5025,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u37 Z1875 37),Z5677,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2764,(R Z6786 u108 108),Z2764,Z2764⟩⟩,⟨⟨Z669,Z3708,(R Z7586 u85 85),Z669⟩,⟨Z1352,Z5131,Z1352,Z1352⟩,⟨(R Z2063 u72 72),Z5809,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨Z2895,(R Z7054 u71 71),Z2895,Z2895⟩⟩,⟨⟨Z784,Z4058,(R Z7776 u108 108),Z784⟩,⟨Z1504,Z5281,Z1504,Z1504⟩,⟨(R u101 Z2320 101),(R Z6152 u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3100 u116 116),(R (R Z7145 u71 71) u108 108),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3284,Z7337,(R Z190 u72 72)⟩,⟨(R Z1014 u52 52),Z4502,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1646,Z5503,Z1646,Z1646⟩,⟨Z2476,(R (R Z6616 u52 52) u116 116),Z2476,Z2476⟩⟩,⟨⟨(R u27 Z531 27),Z3495,(R (R Z7484 u52 52) u116 116),(R u27 Z531 27)⟩,⟨(R (R Z1200 u71 71) u85 85),Z5070,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u101 Z1902 101),Z5706,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2790,(R Z6817 u85 85),Z2790,Z2790⟩⟩,⟨⟨Z687,Z3758,(R Z7625 u85 85),Z687⟩,⟨(R u91 Z1382 91),Z5159,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u98 Z2161 98),Z5841,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 Z2933 121),(R (R Z7075 u71 71) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z809,Z4135,Z7803,Z809⟩,⟨Z1520,Z5320,Z1520,Z1520⟩,⟨Z2367,Z6262,Z2367,Z2367⟩,⟨Z3155,(R (R (R Z7169 u52 52) u71 71) u116 116),Z3155,Z3155⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3203,(R Z7231 u108 108),(R u65 Z20 65)⟩,⟨Z896,Z4218,(R Z7830 u108 108),Z896⟩,⟨Z1546,Z5385,Z1546,Z1546⟩,⟨Z2407,Z6346,Z2407,Z2407⟩⟩,⟨⟨(R u8 Z363 8),Z3311,(R Z7380 u108 108),(R u8 Z363 8)⟩,⟨(R Z1065 u5 5),Z4622,(R Z1065 u5 5),(R Z1065 u5 5)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5550,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u98 Z2577 98),(R Z6732 u71 71),(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨Z592,Z3591,(R Z7539 u108 108),Z592⟩,⟨Z1232,Z5095,Z1232,Z1232⟩,⟨(R u37 Z1970 37),Z5753,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2830,Z6860,Z2830,Z2830⟩⟩,⟨⟨Z724,Z3854,(R (R (R Z7669 u52 52) u108 108) u116 116),Z724⟩,⟨(R u91 Z1421 91),Z5184,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2230,Z5998,Z2230,Z2230⟩,⟨(R u57 Z2953 57),(R (R Z7099 u71 71) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3247,(R Z7277 u108 108),(R u65 Z64 65)⟩,⟨Z926,Z4314,Z926,Z926⟩,⟨(R u27 Z1572 27),Z5431,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2438,(R (R (R Z6434 u52 52) u85 85) u116 116),Z2438,Z2438⟩⟩,⟨⟨Z455,Z3373,(R (R Z7416 u85 85) u108 108),Z455⟩,⟨(R u6 Z1111 6),Z4913,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R Z1815 u97 97),Z5601,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2646,Z6767,Z2646,Z2646⟩⟩,⟨⟨Z630,Z3651,(R (R Z7563 u52 52) u116 116),Z630⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5113,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u8 Z2031 8),Z5785,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2867,(R (R Z7040 u71 71) u85 85),Z2867,Z2867⟩⟩,⟨⟨Z766,Z3880,(R Z7713 u108 108),Z766⟩,⟨Z1476,Z5213,Z1476,Z1476⟩,⟨(R u37 Z2278 37),(R Z6126 u71 71),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7119 u71 71),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3272,Z7304,(R u8 Z146 8)⟩,⟨(R u91 Z973 91),Z4390,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1629,Z5477,Z1629,Z1629⟩,⟨Z2457,(R (R Z6518 u52 52) u116 116),Z2457,Z2457⟩⟩,⟨⟨Z500,Z3441,(R (R Z7457 u52 52) u116 116),Z500⟩,⟨Z1152,Z5033,Z1152,Z1152⟩,⟨(R u37 Z1882 37),Z5684,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2774,Z6794,Z2774,Z2774⟩⟩,⟨⟨(R u6 Z673 6),Z3742,(R Z7604 u85 85),(R u6 Z673 6)⟩,⟨Z1356,Z5136,Z1356,Z1356⟩,⟨(R u121 Z2096 121),Z5814,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2905,(R Z7059 u71 71),Z2905,Z2905⟩⟩,⟨⟨(R u8 Z788 8),Z4078,(R (R Z7783 u52 52) u116 116),(R u8 Z788 8)⟩,⟨Z1508,Z5288,Z1508,Z1508⟩,⟨Z2335,(R (R (R Z6156 u52 52) u71 71) u116 116),Z2335,Z2335⟩,⟨(R u57 Z3106 57),(R (R Z7153 u71 71) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3295,Z7341,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1021,Z4518,Z1021,Z1021⟩,⟨Z1650,Z5507,Z1650,Z1650⟩,⟨(R Z2483 u108 108),(R Z6636 u108 108),(R Z2483 u108 108),(R Z2483 u108 108)⟩⟩,⟨⟨(R u91 Z548 91),Z3517,(R Z7493 u85 85),(R u91 Z548 91)⟩,⟨Z1205,Z5074,Z1205,Z1205⟩,⟨(R u37 Z1908 37),Z5713,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2794,Z6823,Z2794,Z2794⟩⟩,⟨⟨Z694,Z3784,Z7635,Z694⟩,⟨(R u91 Z1387 91),Z5164,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2170,Z5849,Z2170,Z2170⟩,⟨(R u121 Z2937 121),(R Z7079 u71 71),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z816,Z4150,Z7811,Z816⟩,⟨Z1530,Z5328,Z1530,Z1530⟩,⟨Z2374,Z6276,Z2374,Z2374⟩,⟨Z3173,Z7176,Z3173,Z3173⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3207,Z7242,(R u65 Z25 65)⟩,⟨Z906,Z4242,(R (R Z7837 u52 52) u116 116),Z906⟩,⟨Z1550,Z5389,Z1550,Z1550⟩,⟨Z2416,Z6370,Z2416,Z2416⟩⟩,⟨⟨(R u8 (R u6 Z367 6) 8),Z3315,Z7387,(R u8 (R u6 Z367 6) 8)⟩,⟨Z1096,Z4662,Z1096,Z1096⟩,⟨Z1765,Z5557,Z1765,Z1765⟩,⟨(R u98 Z2587 98),(R (R Z6741 u71 71) u108 108),(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨Z603,Z3614,Z7543,Z603⟩,⟨Z1240,Z5099,Z1240,Z1240⟩,⟨(R u37 Z1974 37),Z5760,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2840,(R Z6866 u108 108),Z2840,Z2840⟩⟩,⟨⟨Z731,Z3861,(R (R Z7674 u52 52) u116 116),Z731⟩,⟨(R u91 Z1425 91),Z5188,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2234,Z6018,Z2234,Z2234⟩,⟨(R u121 Z2974 121),(R (R Z7104 u71 71) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3259,(R (R Z7283 u52 52) u116 116),(R u98 (R u65 Z71 65) 98)⟩,⟨Z931,Z4330,Z931,Z931⟩,⟨(R u91 Z1586 91),Z5445,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2442,(R Z6468 u108 108),Z2442,Z2442⟩⟩,⟨⟨Z478,Z3380,Z7423,Z478⟩,⟨(R u6 Z1115 6),Z4963,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨Z1825,Z5636,Z1825,Z1825⟩,⟨(R u37 Z2716 37),(R Z6772 u108 108),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R Z642 u5 5),Z3666,(R (R Z7571 u85 85) u108 108),(R Z642 u5 5)⟩,⟨Z1329,Z5119,Z1329,Z1329⟩,⟨Z2048,Z5792,Z2048,Z2048⟩,⟨(R Z2881 u52 52),(R (R Z7046 u71 71) u108 108),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R Z774 u71 71),Z3884,(R (R Z7727 u52 52) u116 116),(R Z774 u71 71)⟩,⟨(R Z1495 u85 85),Z5220,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u37 Z2291 37),(R Z6140 u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7126 u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨Z175,Z3276,(R Z7320 u85 85),Z175⟩,⟨(R u91 Z982 91),Z4414,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1634,Z5481,Z1634,Z1634⟩,⟨Z2461,Z6578,Z2461,Z2461⟩⟩,⟨⟨Z507,Z3447,(R Z7468 u108 108),Z507⟩,⟨Z1169,Z5058,Z1169,Z1169⟩,⟨(R u101 Z1889 101),Z5689,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2778,(R (R Z6802 u52 52) u116 116),Z2778,Z2778⟩⟩,⟨⟨Z678,Z3747,(R (R Z7612 u85 85) u108 108),Z678⟩,⟨(R u27 Z1365 27),Z5149,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2112 u97 97),Z5820,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R Z2910 u116 116),(R Z7063 u71 71),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z793,Z4094,(R (R Z7793 u52 52) u116 116),Z793⟩,⟨Z1512,Z5296,Z1512,Z1512⟩,⟨Z2348,(R Z6168 u71 71),Z2348,Z2348⟩,⟨(R u121 Z3136 121),(R (R Z7157 u71 71) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u6 (R Z272 u5 5) 6),Z3299,Z7351,(R u6 (R Z272 u5 5) 6)⟩,⟨Z1032,Z4538,Z1032,Z1032⟩,⟨Z1654,Z5518,Z1654,Z1654⟩,⟨(R u57 Z2490 57),(R Z6648 u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u91 Z557 91),Z3525,(R Z7498 u85 85),(R u91 Z557 91)⟩,⟨(R u8 Z1209 8),Z5082,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 (R u6 Z1915 6) 37),Z5729,(R u37 (R u6 Z1915 6) 37),(R u37 (R u6 Z1915 6) 37)⟩,⟨Z2802,Z6827,Z2802,Z2802⟩⟩,⟨⟨Z703,Z3813,Z7641,Z703⟩,⟨(R u91 Z1391 91),Z5170,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2209,Z5864,Z2209,Z2209⟩,⟨(R u121 Z2941 121),(R Z7083 u71 71),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z825 u72 72),Z4166,Z7816,(R Z825 u72 72)⟩,⟨Z1534,Z5337,Z1534,Z1534⟩,⟨Z2379,Z6304,Z2379,Z2379⟩,⟨Z3180,(R (R Z7184 u52 52) u116 116),Z3180,Z3180⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32845 ok32845)
