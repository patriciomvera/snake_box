import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s24775 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (node (lf 6641602578041397330052) (lf 8855401024664405458996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120453641) (lf 792708308590264328) (lf 44535120453641) (lf 44535120453641)) (node (lf 141303419314353) (lf 96762392526896) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1433759) (lf 8855401009271242670104) (lf 1433759) (lf 1433759)) (node (lf 1062952877965025444) (lf 9372081006510169096264) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8120967193) (lf 8707709956493916209164) (lf 8120967193) (lf 8120967193)) (lf 2072701)) (node (node (lf 3825410069) (lf 8855473069064303984668) (lf 3825410069) (lf 3825410069)) (node (lf 1564839) (lf 806229005090111500) (lf 1564839) (lf 1564839)) (node (lf 140752589652128) (lf 738675005982015514) (lf 140752589652128) (lf 140752589652128)) (lf 141304224751841)) (node (node (lf 121508719730837) (lf 9150666016837537234984) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472861) (lf 12013387856) (lf 139101174472861) (lf 139101174472861)) (node (lf 136904835899593) (lf 8707854082677108604960) (lf 136904835899593) (lf 136904835899593)) (lf 3350935))) (node (node (node (lf 1335443) (lf 1080980466318344203) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 9298023806540972556346) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436448781) (lf 666609716033650700) (lf 5436448781) (lf 5436448781)) (node (lf 2023603) (lf 1044938474622861372) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 6641584557038233780252) (lf 10134659219) (lf 10134659219)) (node (lf 7583703087) (lf 8855464093750886432854) (lf 7583703087) (lf 7583703087)) (node (lf 68725987057693) (lf 8707908114877520871436) (lf 68725987057693) (lf 68725987057693)) (lf 141304224522429)) (node (node (lf 85232590957988797898440714) (lf 8855401012569777553438) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416622761) (lf 76973196337164) (lf 12416622761) (lf 12416622761)) (node (lf 15369789605) (lf 792718204194914330) (lf 15369789605) (lf 15369789605)) (lf 3514795)) (node (node (lf 2214846489) (lf 7896071249239915102252) (lf 2214846489) (lf 2214846489)) (node (lf 12953575599) (lf 630578722004631560) (lf 12953575599) (lf 12953575599)) (node (lf 110016382146554406048989228) (lf 792723699739787300) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3178833))) (node (node (node (lf 1220741) (lf 7379454317788934766616) (lf 1220741) (lf 1220741)) (node (lf 128104447385737) (lf 9371909865326282195008) (lf 128104447385737) (lf 128104447385737)) (node (lf 6241820693) (lf 8117288045344570212364) (lf 6241820693) (lf 6241820693)) (node (lf 16712114357) (lf 129749754937414) (lf 16712114357) (lf 16712114357))) (node (node (lf 83418980840616371656237060) (lf 8412526031313100505116) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1080969475564880044) (lf 9372063005305799114848) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8523620439) (lf 103364025614356) (lf 8523620439) (lf 8523620439)) (lf 140754603163894)) (node (node (lf 33537051025421) (lf 9371756729744811786280) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224227824150620029082) (lf 98417297195044) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1108013067185963174) (lf 1062934181837635610) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3227925)) (node (node (lf 123708011454617) (lf 9150548925446248644652) (lf 123708011454617) (lf 123708011454617)) (node (lf 96718788228421268019740704) (lf 8117261021547782684680) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 69826572574767) (lf 120958090969136) (lf 69826572574767) (lf 69826572574767)) (lf 3244383))) (node (node (node (lf 756688309476966532) (lf 8265006119719660945432) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59926672416781) (lf 8855401035659521736776) (lf 59926672416781) (lf 59926672416781)) (node (lf 16510541974) (lf 9395896332) (lf 16510541974) (lf 16510541974)) (lf 8658034793)) (node (node (lf 7822230220957885309060) (lf 8855337961075482624028) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759972) (lf 806225706286743560) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 794657) (lf 81369229738004) (lf 794657) (lf 794657)) (lf 70926889590881)) (node (node (lf 103914654638235) (lf 8486403086197690269736) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723839311925) (lf 96762392371248) (lf 68723839311925) (lf 68723839311925)) (node (lf 62129454227497) (lf 792721500716531744) (lf 62129454227497) (lf 62129454227497)) (lf 3260709)) (node (node (lf 88255274378863047984037892) (lf 9371954891426951331886) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9445602264933327044768) (lf 9445471630853560107016) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 70926084202577) (lf 14764703824) (lf 70926084202577) (lf 70926084202577)) (lf 3162479)))) (node (node (node (node (lf 155655) (lf 3277185) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 8855446060660679245876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047094345) (lf 990866690986868744) (lf 7047094345) (lf 7047094345)) (node (lf 140753663525040) (lf 96764405792816) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 5435924489) (lf 8855446045267516456984) (lf 5435924489) (lf 5435924489)) (node (lf 8707709976289488437388) (lf 8855446078252865290324) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12691900407449786056728) (lf 1044912086343794700) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 70926889361469)) (node (node (lf 88520954929289) (lf 9372026939125384740892) (lf 88520954929289) (lf 88520954929289)) (node (lf 2023591) (lf 806234502648332300) (lf 2023591) (lf 2023591)) (node (lf 15369789603) (lf 10335338522) (lf 15369789603) (lf 15369789603)) (lf 141303956250849)) (node (node (lf 8117414157133615890572) (lf 9372080988917983051816) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7084401006900703232156) (lf 135805256188008) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9150666052579048063144) (lf 1044923081863004192) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3506497))) (node (node (node (lf 2483101701) (lf 1080987063388209163) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 9372026955618059157562) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965261) (lf 84671790792716) (lf 7583965261) (lf 7583965261)) (node (lf 1859795) (lf 8707854098070271393852) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 8486258964412544385052) (lf 14161207443) (lf 14161207443)) (node (lf 7583834161) (lf 9371981935014948159574) (lf 7583834161) (lf 7583834161)) (node (lf 105181121531399715726917660) (lf 9445795892225754628108) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 139104127525053)) (node (node (lf 86871888846994) (lf 9372026940224896368670) (lf 86871888846994) (lf 86871888846994)) (node (lf 12953526425) (lf 1153057303689166860) (lf 12953526425) (lf 12953526425)) (node (lf 15638241445) (lf 846761399723458586) (lf 15638241445) (lf 15638241445)) (lf 3227913)) (node (node (lf 6509830173) (lf 9150449846254446313516) (lf 6509830173) (lf 6509830173)) (node (lf 12819325087) (lf 6051198663690790535176) (lf 12819325087) (lf 12819325087)) (node (lf 132507057823917) (lf 8707709969688055742500) (lf 132507057823917) (lf 132507057823917)) (lf 3293521))) (node (node (node (lf 4765048839) (lf 7895981166252251250712) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160329) (lf 9298167925027583557696) (lf 128105521160329) (lf 128105521160329)) (node (lf 16443482325) (lf 9445453618654073847820) (lf 16443482325) (lf 16443482325)) (node (lf 16443547861) (lf 120953661784144) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136283283) (lf 9371756723147742019612) (lf 117110136283283) (lf 117110136283283)) (node (lf 434227) (lf 9150666049822886068324) (lf 434227) (lf 434227)) (node (lf 6107619359) (lf 127553281785876) (lf 6107619359) (lf 6107619359)) (lf 140204511772862)) (node (node (lf 33537319477269) (lf 8264979106917989695528) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738222026805) (lf 2023494) (lf 35738222026805) (lf 35738222026805)) (node (lf 62129454243941) (lf 8707601881097975398432) (lf 62129454243941) (lf 62129454243941)) (lf 3375385)) (node (node (lf 1008911880453079192) (lf 8855473077860397006892) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197744801) (lf 87970057289736) (lf 141300197744801) (lf 141300197744801)) (node (lf 13503521126143666995246) (lf 140749300564016) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3514795))) (node (node (node (lf 900812294652502150) (lf 8265042148516679974936) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59927477723149) (lf 8855446071655795523656) (lf 59927477723149) (lf 59927477723149)) (node (lf 6510272585) (lf 9396142092) (lf 6510272585) (lf 6510272585)) (lf 9445854497302812360888)) (node (node (lf 10268893319) (lf 8265105201110486532124) (lf 10268893319) (lf 10268893319)) (node (lf 516153) (lf 720650715156185096) (lf 516153) (lf 516153)) (node (lf 6510321745) (lf 990873288056635412) (lf 6510321745) (lf 6510321745)) (lf 70926889394241)) (node (node (lf 121506572230805) (lf 8265105207707556298792) (lf 121506572230805) (lf 121506572230805)) (node (lf 33538661785629) (lf 990895284127760444) (lf 33538661785629) (lf 33538661785629)) (node (lf 66528037642313) (lf 792721502729797664) (lf 66528037642313) (lf 66528037642313)) (lf 3522857)) (node (node (lf 125905424130211) (lf 9297996781644673400884) (lf 125905424130211) (lf 125905424130211)) (node (lf 15302557896) (lf 9127460872) (lf 15302557896) (lf 15302557896)) (node (lf 62129722695761) (lf 17180917840) (lf 62129722695761) (lf 62129722695761)) (lf 3309935)))) (node (node (node (node (lf 286739) (lf 864783491727163403) (lf 286739) (lf 286739)) (node (lf 11342766243) (lf 8855473082258443518004) (lf 11342766243) (lf 11342766243)) (node (lf 15638012041) (lf 1152996279988125704) (lf 15638012041) (lf 15638012041)) (node (lf 2023669) (lf 96764405874736) (lf 2023669) (lf 2023669))) (node (node (lf 3288604681) (lf 9150620972045170425880) (lf 3288604681) (lf 3288604681)) (node (lf 12819243183) (lf 9372026969911710318676) (lf 12819243183) (lf 12819243183)) (node (lf 6241869851) (lf 990868890010124300) (lf 6241869851) (lf 6241869851)) (lf 141304224768237)) (node (node (lf 720660063086346376) (lf 9297915704756752678942) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3825639465) (lf 1112485874379390988) (lf 3825639465) (lf 3825639465)) (node (lf 59930162520101) (lf 129752707727386) (lf 59930162520101) (lf 59930162520101)) (lf 9482770506747171700928)) (node (node (lf 10805829787) (lf 7084360466799689891884) (lf 10805829787) (lf 10805829787)) (node (lf 4362592315) (lf 76974940848136) (lf 4362592315) (lf 4362592315)) (node (lf 8255299691) (lf 11006427172) (lf 8255299691) (lf 8255299691)) (lf 3227975))) (node (node (node (lf 9463472261) (lf 7084252369413516525592) (lf 9463472261) (lf 9463472261)) (node (lf 97318121824421) (lf 8265096213702441074752) (lf 97318121824421) (lf 97318121824421)) (node (lf 12396716473473078755400) (lf 8117261023746805940236) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 8389599349) (lf 120952453726278) (lf 8389599349) (lf 8389599349))) (node (node (lf 29139004497941) (lf 6641602571436743295004) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783081) (lf 8855464099248444571744) (lf 106114751783081) (lf 106114751783081)) (node (lf 123709890928797) (lf 693635711844433940) (lf 123709890928797) (lf 123709890928797)) (lf 9445872513899808129212)) (node (node (lf 1286173) (lf 8855211866882985787432) (lf 1286173) (lf 1286173)) (node (lf 16711622809) (lf 98416626106394) (lf 16711622809) (lf 16711622809)) (node (lf 16443547813) (lf 990876586591518746) (lf 16443547813) (lf 16443547813)) (lf 3244301)) (node (node (lf 106113677910173) (lf 8265042159511796252716) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325151) (lf 666607517010395144) (lf 17114325151) (lf 17114325151)) (node (lf 1135039063399366828) (lf 990882084149657636) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3178845))) (node (node (node (lf 1237127) (lf 9150359763266782461976) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034123400) (lf 9298239982621621616704) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1098999269653364884) (lf 738667309400621068) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1040503) (lf 1153049056546455632) (lf 1040503) (lf 1040503))) (node (node (lf 99516071190661) (lf 9297996768450533867548) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466531) (lf 9298276037806919712880) (lf 1466531) (lf 1466531)) (node (lf 1576329145255411742) (lf 792714903646765076) (lf 1576329145255411742) (lf 1576329145255411742)) (lf 70927023841345)) (node (node (lf 51131384602653) (lf 7822284270745919422504) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064504365) (lf 14765416540) (lf 33539064504365) (lf 33539064504365)) (node (lf 66528037642343) (lf 10737991712) (lf 66528037642343) (lf 66528037642343)) (lf 3195163)) (node (node (lf 15235063971) (lf 9298276000423524368428) (lf 15235063971) (lf 15235063971)) (node (lf 141300197728433) (lf 720650712538939400) (lf 141300197728433) (lf 141300197728433)) (node (lf 1974385) (lf 127555966140476) (lf 1974385) (lf 1974385)) (lf 3228009))) (node (node (node (lf 1155085) (lf 9150485864056349065240) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 9150611991234194735176) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839069209) (lf 792710505600253964) (lf 5839069209) (lf 5839069209)) (lf 8523849851)) (node (node (lf 10671546503) (lf 8486511165991677591580) (lf 10671546503) (lf 10671546503)) (node (lf 1515699) (lf 1112485874110955528) (lf 1515699) (lf 1515699)) (node (lf 53332555735073) (lf 1153002877057892372) (lf 53332555735073) (lf 53332555735073)) (lf 70926084087873)) (node (node (lf 88521223348365) (lf 9150593959243499175976) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557187765) (lf 12013142086) (lf 106115557187765) (lf 106115557187765)) (node (lf 108807456308923179341512744) (lf 87966299504672) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3506485)) (node (node (lf 99517413531813) (lf 8486367063997741006900) (lf 99517413531813) (lf 99517413531813)) (node (lf 15302557828) (lf 9127706632) (lf 15302557828) (lf 15302557828)) (node (lf 62129722499121) (lf 129757942218856) (lf 62129722499121) (lf 62129722499121)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 1134999473395925003) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 9372026952319524274228) (lf 11745419427) (lf 11745419427)) (node (lf 876635) (lf 5903624713299868942348) (lf 876635) (lf 876635)) (node (lf 2007219) (lf 8707908134668730171440) (lf 2007219) (lf 2007219))) (node (node (lf 1225005489071423496) (lf 7895918118056491204636) (lf 1225005489071423496) (lf 1225005489071423496)) (node (lf 35737416622121) (lf 9150593984532266614870) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107586587) (lf 1152998479011381260) (lf 6107586587) (lf 6107586587)) (lf 139105067049149)) (node (node (lf 828750302635262088) (lf 9298023791147809767454) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4362543129) (lf 135799081926668) (lf 4362543129) (lf 4362543129)) (node (lf 13134604257418583777316) (lf 792718202181648410) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 9482761497348356702400)) (node (node (lf 10671579287) (lf 9297969755648862617644) (lf 10671579287) (lf 10671579287)) (node (lf 4228341791) (lf 630578719991365640) (lf 4228341791) (lf 4228341791)) (node (lf 68727060930661) (lf 129753378816036) (lf 68727060930661) (lf 68727060930661)) (lf 3162443))) (node (node (node (lf 10000375941) (lf 8264843990133075312664) (lf 10000375941) (lf 10000375941)) (node (lf 101716705222821) (lf 8486466149786613104704) (lf 101716705222821) (lf 101716705222821)) (node (lf 117661972979858) (lf 87970325725196) (lf 117661972979858) (lf 117661972979858)) (node (lf 7852433461) (lf 140746078945350) (lf 7852433461) (lf 7852433461))) (node (node (lf 83417800140907063963435012) (lf 9297933718055750565916) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030833321) (lf 9150666047623862812768) (lf 132503030833321) (lf 132503030833321)) (node (lf 123160135106716) (lf 738671707447132180) (lf 123160135106716) (lf 123160135106716)) (lf 8658083951)) (node (node (lf 51129505521691) (lf 8264952085320225423400) (lf 51129505521691) (lf 51129505521691)) (node (lf 138001528627387) (lf 135800424022048) (lf 138001528627387) (lf 138001528627387)) (node (lf 57731273252903) (lf 1153006175592775706) (lf 57731273252903) (lf 57731273252903)) (lf 3440913)) (node (node (lf 123708011454623) (lf 8855392013067104190508) (lf 123708011454623) (lf 123708011454623)) (node (lf 70922862567457) (lf 84671522357256) (lf 70922862567457) (lf 70922862567457)) (node (lf 1135039063399366828) (lf 990882085357715492) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3293533))) (node (node (node (lf 92919001325703) (lf 8264952076524132401176) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941055082509) (lf 9372081002112122585152) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839052823) (lf 9445471633052583362572) (lf 5839052823) (lf 5839052823)) (node (lf 2089207) (lf 1062977062791118952) (lf 2089207) (lf 2089207))) (node (node (lf 7822122132367603810436) (lf 8855301932278463594524) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93091568025198314593337380) (lf 630578718045208584) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8657838173) (lf 792714905660030996) (lf 8657838173) (lf 8657838173)) (lf 70927023743073)) (node (node (lf 51131384569869) (lf 9150449844055423057960) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860077) (lf 2023534) (lf 68723570860077) (lf 68723570860077)) (node (lf 66527500754985) (lf 129753110380576) (lf 66527500754985) (lf 66527500754985)) (lf 3326235)) (node (node (lf 55528088969251) (lf 8486403089496225153070) (lf 55528088969251) (lf 55528088969251)) (node (lf 141300197630113) (lf 90169080578056) (lf 141300197630113) (lf 141300197630113)) (node (lf 62129856946225) (lf 14764703814) (lf 62129856946225) (lf 62129856946225)) (lf 3244397))) (node (node (node (lf 10470137988) (lf 8855392002071987912728) (lf 10470137988) (lf 10470137988)) (node (lf 130304812884133) (lf 9298239987019668127816) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510256153) (lf 792710507613519884) (lf 6510256153) (lf 6510256153)) (lf 17114833147)) (node (node (lf 1253401) (lf 8486529180390187106332) (lf 1253401) (lf 1253401)) (node (lf 2023609) (lf 135798813491208) (lf 2023609) (lf 2023609)) (node (lf 70925010214945) (lf 87971265249306) (lf 70925010214945) (lf 70925010214945)) (lf 141304358904033)) (node (node (lf 121506840682637) (lf 8855464068462118993960) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100906021037) (lf 127555362160720) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108608659625) (lf 1062937480238071840) (lf 128108608659625) (lf 128108608659625)) (lf 3391803)) (node (node (lf 125905424130181) (lf 9298059832039456702516) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027736542807803314182) (lf 792708306576998408) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 70926083956785) (lf 8117414165925346115632) (lf 70926083956785) (lf 70926083956785)) (lf 3449251))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 8412526040113757855906) (lf 9371909858729212428340) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7047028807) (lf 846751501434454024) (lf 7047028807) (lf 7047028807)) (node (lf 140753663525096) (lf 990888681219342384) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11678236806) (lf 9150548914451132366872) (lf 11678236806) (lf 11678236806)) (node (lf 1062946280693858444) (lf 8265105231896812109908) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8120770585) (lf 846753703142064140) (lf 8120770585) (lf 8120770585)) (lf 68727732019293)) (node (node (lf 2214797321) (lf 9150620974244193681436) (lf 2214797321) (lf 2214797321)) (node (lf 1564823) (lf 1112473779751305228) (lf 1564823) (lf 1564823)) (node (lf 17181712544) (lf 738675006653104154) (lf 17181712544) (lf 17181712544)) (lf 141304224751809)) (node (node (lf 121508719730829) (lf 9372026945722454507560) (lf 121508719730829) (lf 121508719730829)) (node (lf 103915996946589) (lf 16576790608) (lf 103915996946589) (lf 103915996946589)) (node (lf 136904835899561) (lf 990879886334459936) (lf 136904835899561) (lf 136904835899561)) (lf 3375425))) (node (node (node (lf 89070240841860) (lf 1008923970718318603) (lf 89070240841860) (lf 89070240841860)) (node (lf 1384489) (lf 9298167921729048674362) (lf 1384489) (lf 1384489)) (node (lf 7315628109) (lf 8559955859918876213260) (lf 7315628109) (lf 7315628109)) (node (lf 2056419) (lf 1062952873400778812) (lf 2056419) (lf 2056419))) (node (node (lf 10403094675) (lf 6862945485923151052828) (lf 10403094675) (lf 10403094675)) (node (lf 4362477613) (lf 8855473100950141190230) (lf 4362477613) (lf 4362477613)) (node (lf 68725718556701) (lf 1044912086746726412) (lf 68725718556701) (lf 68725718556701)) (lf 139104664527069)) (node (node (lf 87421711769747) (lf 8855446048566051340318) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416622745) (lf 98415686828044) (lf 12416622745) (lf 12416622745)) (node (lf 15906709733) (lf 846761397039104026) (lf 15906709733) (lf 15906709733)) (lf 3383707)) (node (node (lf 35736342749209) (lf 8265006130714777223212) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575583) (lf 9445363544462503018504) (lf 12953575583) (lf 12953575583)) (node (lf 110016824881924623630434348) (lf 8117360116132747804708) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3211601))) (node (node (node (lf 1351813) (lf 8855193843688383250456) (lf 1351813) (lf 1351813)) (node (lf 101716705222793) (lf 8486511185782886891584) (lf 101716705222793) (lf 101716705222793)) (node (lf 14832804051) (lf 8560009903114404757516) (lf 14832804051) (lf 14832804051)) (node (lf 16980549861) (lf 1153051255569743942) (lf 16980549861) (lf 16980549861))) (node (node (lf 86321931657363) (lf 8855247889082935050268) (lf 86321931657363) (lf 86321931657363)) (node (lf 1080969475564880040) (lf 9372081019704308629600) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6510272543) (lf 9932685332) (lf 6510272543) (lf 6510272543)) (lf 1153061709118619838)) (node (node (lf 51129237069837) (lf 7084387486198430908456) (lf 51129237069837) (lf 51129237069837)) (node (lf 1126003273486450842) (lf 12013928496) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 135255501365414) (lf 90170691190816) (lf 135255501365414) (lf 135255501365414)) (lf 3277077)) (node (node (lf 864779649745649816) (lf 8855446056262632734764) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 96718788228420168508112928) (lf 8559982879317617229832) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 69826438324327) (lf 127555160834096) (lf 69826438324327) (lf 69826438324327)) (lf 3277151))) (node (node (node (lf 900803497552822404) (lf 8855301930079440338968) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 33538124849165) (lf 9150548940839411433544) (lf 33538124849165) (lf 33538124849165)) (node (lf 6510272597) (lf 120955675049996) (lf 6510272597) (lf 6510272597)) (lf 8121032761)) (node (node (lf 2080579607) (lf 9298059818845317169180) (lf 2080579607) (lf 2080579607)) (node (lf 9002857885867424759956) (lf 806229004821676040) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8657838161) (lf 1044916484390305812) (lf 8657838161) (lf 8657838161)) (lf 70926889590849)) (node (node (lf 121506840682651) (lf 8855337967672552390696) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738221912093) (lf 98418102501424) (lf 35738221912093) (lf 35738221912093)) (node (lf 66527500738633) (lf 8117360113933724549152) (lf 66527500738633) (lf 66527500738633)) (lf 3375401)) (node (node (lf 88255274414894044026257412) (lf 7084387492795500675124) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9445602263833815416992) (lf 96766150443016) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 70926084202545) (lf 15570108496) (lf 70926084202545) (lf 70926084202545)) (lf 3211631)))) (node (node (node (node (lf 286727) (lf 1008892084880957468) (lf 286727) (lf 286727)) (node (lf 8412526040113757855876) (lf 9150593965840568942644) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436416009) (lf 1044909887320621064) (lf 5436416009) (lf 5436416009)) (node (lf 140753663492272) (lf 990888681219424304) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 3288604685) (lf 9150593950447406153752) (lf 3288604685) (lf 3288604685)) (node (lf 1433647) (lf 9150593983432754987092) (lf 1433647) (lf 1433647)) (node (lf 12691900407449651839000) (lf 1062926485121712140) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 68727329366109)) (node (node (lf 88520954912905) (lf 9298275991627431346204) (lf 88520954912905) (lf 88520954912905)) (node (lf 2023575) (lf 12013633548) (lf 2023575) (lf 2023575)) (node (lf 15504007331) (lf 10335420442) (lf 15504007331) (lf 15504007331)) (lf 141303956250817)) (node (node (lf 1302559) (lf 7084333445201925619756) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401697948) (lf 5460866824533992112136) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9150666052578913616040) (lf 9445777888822361391136) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 1080987063388209219) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128457) (lf 8265042170506912530496) (lf 57727649128457) (lf 57727649128457)) (node (lf 6510223433) (lf 6493947545257412608012) (lf 6510223433) (lf 6510223433)) (node (lf 1859763) (lf 8707908141265799938108) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 8855193845887406506012) (lf 14161240211) (lf 14161240211)) (node (lf 97318524526761) (lf 9150666042126304673878) (lf 97318524526761) (lf 97318524526761)) (node (lf 105181121517887267174711324) (lf 1152998479011627020) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 9445872513900345131228)) (node (node (lf 102265185861787) (lf 6641602578033813061672) (lf 102265185861787) (lf 102265185861787)) (node (lf 16711688377) (lf 12013699092) (lf 16711688377) (lf 16711688377)) (node (lf 16443613413) (lf 84667764621338) (lf 16443613413) (lf 16443613413)) (lf 3326217)) (node (node (lf 4362346521) (lf 9298023798844391161900) (lf 4362346521) (lf 4362346521)) (node (lf 17114325179) (lf 81372987424776) (lf 17114325179) (lf 17114325179)) (node (lf 139104396091565) (lf 90165322760228) (lf 139104396091565) (lf 139104396091565)) (lf 3342673))) (node (node (node (lf 1122439) (lf 8264916047727113371672) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123428) (lf 9371954901322555981888) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14832803989) (lf 90169349013516) (lf 14832803989) (lf 14832803989)) (node (lf 16443547829) (lf 1153042459476590672) (lf 16443547829) (lf 16443547829))) (node (node (lf 86321931657349) (lf 7084387479601361141788) (lf 86321931657349) (lf 86321931657349)) (node (lf 483379) (lf 9150666050922397696102) (lf 483379) (lf 483379)) (node (lf 8523538463) (lf 9933013012) (lf 8523538463) (lf 8523538463)) (lf 2105473)) (node (node (lf 51129505521685) (lf 9150422822457658785832) (lf 51129505521685) (lf 51129505521685)) (node (lf 35738222026797) (lf 655411) (lf 35738222026797) (lf 35738222026797)) (node (lf 66527500755045) (lf 738678307201253408) (lf 66527500755045) (lf 66527500755045)) (lf 3408153)) (node (node (lf 1008911880453062808) (lf 9150666019036560490540) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115557171377) (lf 6493974564656153624584) (lf 106115557171377) (lf 106115557171377)) (node (lf 13503584177088541573166) (lf 12617039932) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3391845))) (node (node (node (lf 900812294652502148) (lf 8412616101106624823320) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 103915728511141) (lf 9371954905720602493000) (lf 103915728511141) (lf 103915728511141)) (node (lf 8120967255) (lf 140746884644876) (lf 8120967255) (lf 8120967255)) (lf 1153058410315284664)) (node (node (lf 14429659287) (lf 8486466129995403804700) (lf 14429659287) (lf 14429659287)) (node (lf 466967) (lf 806234502379896840) (lf 466967) (lf 466967)) (node (lf 8657838173) (lf 1044916484390387732) (lf 8657838173) (lf 8657838173)) (lf 70926621089889)) (node (node (lf 103914386186381) (lf 8486466136592473571368) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570810925) (lf 1112510066856788028) (lf 68723570810925) (lf 68723570810925)) (node (lf 66528037642281) (lf 846764695573987360) (lf 66528037642281) (lf 66528037642281)) (lf 3359023)) (node (node (lf 99517413499043) (lf 7822284277342989189172) (lf 99517413499043) (lf 99517413499043)) (node (lf 14228717700) (lf 120955406614536) (lf 14228717700) (lf 14228717700)) (node (lf 62129722695729) (lf 127558113624156) (lf 62129722695729) (lf 62129722695729)) (lf 3359091)))) (node (node (node (node (lf 548883) (lf 864783491928686632) (lf 548883) (lf 548883)) (node (lf 11745435815) (lf 9298194940028278063156) (lf 11745435815) (lf 11745435815)) (node (lf 15570903176) (lf 1044909887723470856) (lf 15570903176) (lf 15570903176)) (node (lf 2056437) (lf 8560280138883256778800) (lf 2056437) (lf 2056437))) (node (node (lf 5436088329) (lf 9150666008041444212760) (lf 5436088329) (lf 5436088329)) (node (lf 104465417232550) (lf 8412724221582542372950) (lf 104465417232550) (lf 104465417232550)) (node (lf 745555) (lf 1044912086343876620) (lf 745555) (lf 745555)) (lf 141304224768221)) (node (node (lf 828750302635278484) (lf 8486276979910565527582) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3825639449) (lf 98415686500364) (lf 3825639449) (lf 3825639449)) (node (lf 59930430971941) (lf 10335666202) (lf 59930430971941) (lf 59930430971941)) (lf 9482770506747171569856)) (node (node (lf 105014166282395) (lf 8264952087519248678956) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592303) (lf 6493884492663606050824) (lf 4362592303) (lf 4362592303)) (node (lf 1941613) (lf 11006509092) (lf 1941613) (lf 1941613)) (lf 3260743))) (node (node (node (lf 10000343173) (lf 7379400274593406222360) (lf 10000343173) (lf 10000343173)) (node (lf 92919941079177) (lf 8855392024062220468288) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430150867) (lf 8559982881516640485388) (lf 14430150867) (lf 14430150867)) (node (lf 8121131061) (lf 127550328799302) (lf 8121131061) (lf 8121131061))) (node (node (lf 46731190542357) (lf 6862963500321660567580) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030849705) (lf 9371972933313251541088) (lf 132503030849705) (lf 132503030849705)) (node (lf 139103322218653) (lf 87970862596116) (lf 139103322218653) (lf 139103322218653)) (lf 9335178535360133824700)) (node (node (lf 18143888236565) (lf 9371720700947792756776) (lf 18143888236565) (lf 18143888236565)) (node (lf 11585104751533025091634) (lf 135800021450778) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9003074085041039229092) (lf 1044919782925271066) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260685)) (node (node (lf 123705863954589) (lf 8486403088396713525292) (lf 123705863954589) (lf 123705863954589)) (node (lf 1581121) (lf 8559955857719852957704) (lf 1581121) (lf 1581121)) (node (lf 131957302001836) (lf 1062939679261327396) (lf 131957302001836) (lf 131957302001836)) (lf 3195229))) (node (node (node (lf 1368199) (lf 7084360455804573614104) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034107016) (lf 9372026958916594040896) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1761367) (lf 738667310071709708) (lf 1761367) (lf 1761367)) (node (lf 974951) (lf 129749754937424) (lf 974951) (lf 974951))) (node (node (lf 117110136316053) (lf 7379562406379015110684) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466515) (lf 9372063014101892137072) (lf 1466515) (lf 1466515)) (node (lf 1843297) (lf 8117360107336654782484) (lf 1843297) (lf 1843297)) (lf 70927023808625)) (node (node (lf 33537050976269) (lf 7896071247040891846696) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504349) (lf 16577790056) (lf 33539064504349) (lf 33539064504349)) (node (lf 62129454243913) (lf 10738073632) (lf 62129454243913) (lf 62129454243913)) (lf 3244315)) (node (node (lf 1017911383462019235) (lf 9372062976718496792620) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197728417) (lf 8117288043145546956808) (lf 141300197728417) (lf 141300197728417)) (node (lf 62129856946281) (lf 12617367612) (lf 62129856946281) (lf 62129856946281)) (lf 3309929))) (node (node (node (lf 3020136461) (lf 7896161310237346398232) (lf 3020136461) (lf 3020136461)) (node (lf 130304812916909) (lf 8855473093253559795784) (lf 130304812916909) (lf 130304812916909)) (node (lf 8120885273) (lf 8117360102938608271372) (lf 8120885273) (lf 8120885273)) (lf 8389615707)) (node (node (lf 14429708439) (lf 8855446047466539712540) (lf 14429708439) (lf 14429708439)) (node (lf 1564857) (lf 846775145363636232) (lf 1564857) (lf 1564857)) (node (lf 8657838161) (lf 8560280123490093989908) (lf 8657838161) (lf 8657838161)) (lf 116061638501487749844697152)) (node (node (lf 103914654638229) (lf 9298167911833444024360) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557187757) (lf 7986610246) (lf 106115557187757) (lf 106115557187757)) (node (lf 108807751488355205487591464) (lf 1044923081460072480) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3359031)) (node (node (lf 95119098552453) (lf 8855301945472603127860) (lf 95119098552453) (lf 95119098552453)) (node (lf 56630687899719) (lf 140746616209416) (lf 56630687899719) (lf 56630687899719)) (node (lf 70926084153425) (lf 15570157672) (lf 70926084153425) (lf 70926084153425)) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 1134999473396146216) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 7896071256936496496698) (lf 15503515811) (lf 15503515811)) (node (lf 12175328519691929403402) (lf 81373255860236) (lf 12175328519691929403402) (lf 12175328519691929403402)) (node (lf 2056439) (lf 1044931877956026416) (lf 2056439) (lf 2056439))) (node (node (lf 1225023082331373576) (lf 8264852999531353325596) (lf 1225023082331373576) (lf 1225023082331373576)) (node (lf 3288719401) (lf 9298167937122211463254) (lf 3288719401) (lf 3288719401)) (node (lf 1810525) (lf 8560280119092047478796) (lf 1810525) (lf 1810525)) (lf 141304224719069)) (node (node (lf 32437673631771) (lf 8855337962174994251806) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120705081) (lf 1044933529236733964) (lf 8120705081) (lf 8120705081)) (node (lf 15638241507) (lf 8117360110635189665818) (lf 15638241507) (lf 15638241507)) (lf 3162371)) (node (node (lf 12819095707) (lf 7084387488397454164012) (lf 12819095707) (lf 12819095707)) (node (lf 8523341883) (lf 8117197971152999383048) (lf 8523341883) (lf 8523341883)) (node (lf 68726792429613) (lf 11006754852) (lf 68726792429613) (lf 68726792429613)) (lf 3195211))) (node (node (node (lf 11074117765) (lf 8855139800492854706200) (lf 11074117765) (lf 11074117765)) (node (lf 97318121808009) (lf 8855401031261475225664) (lf 97318121808009) (lf 97318121808009)) (node (lf 1744981) (lf 6493974566855176880140) (lf 1744981) (lf 1744981)) (node (lf 16980582645) (lf 1044956066809086022) (lf 16980582645) (lf 16980582645))) (node (node (lf 83418980732527781374738436) (lf 6862999529118679597084) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132504104607917) (lf 9298240000213807661152) (lf 132504104607917) (lf 132504104607917)) (node (lf 1135030266232471708) (lf 738671708118220820) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8658083903)) (node (node (lf 15944730714125) (lf 8855247895680004816936) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001394393243) (lf 1112516662047604768) (lf 138001394393243) (lf 138001394393243)) (node (lf 61029808365639) (lf 8560280126788628873242) (lf 61029808365639) (lf 61029808365639)) (lf 3490065)) (node (node (lf 106113677893785) (lf 9150539918246993887276) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862469153) (lf 6493947543058389352456) (lf 70922862469153) (lf 70922862469153)) (node (lf 62129856929895) (lf 103365904662576) (lf 62129856929895) (lf 62129856929895)) (lf 3342685))) (node (node (node (lf 92919001325701) (lf 8855247886883911794712) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926672416805) (lf 8855392028460266979400) (lf 59926672416805) (lf 59926672416805)) (node (lf 16510542034) (lf 96766418878476) (lf 16510542034) (lf 16510542034)) (lf 2023655)) (node (node (lf 7822230220957885309074) (lf 9298023790048298139676) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93091568025198314593337364) (lf 806221308240166920) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510321697) (lf 846758098504220692) (lf 6510321697) (lf 6510321697)) (lf 70927023743041)) (node (node (lf 85837127663781805736280076) (lf 9298023796645367906344) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860061) (lf 17181335680) (lf 68723570860061) (lf 68723570860061)) (node (lf 57731273269289) (lf 10738319392) (lf 57731273269289) (lf 57731273269289)) (lf 3490077)) (node (node (lf 29140078370853) (lf 8265105211006091182126) (lf 29140078370853) (lf 29140078370853)) (node (lf 7121298999747529801888) (lf 6936714436824497684488) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 70926084202601) (lf 15570108486) (lf 70926084202601) (lf 70926084202601)) (lf 3260781))) (node (node (node (lf 11543879812) (lf 9150539907251877609496) (lf 11543879812) (lf 11543879812)) (node (lf 130303739076749) (lf 9372026963314640552008) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120868889) (lf 846753700457709580) (lf 8120868889) (lf 8120868889)) (lf 16980598971)) (node (node (lf 18143619751945) (lf 8855464061865049227292) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564851) (lf 990890333439754248) (lf 1564851) (lf 1564851)) (node (lf 141302345474209) (lf 720660607472500762) (lf 141302345474209) (lf 141302345474209)) (lf 141304358904001)) (node (node (lf 121508719763613) (lf 9150611973642008690728) (lf 121508719763613) (lf 121508719763613)) (node (lf 139101174472885) (lf 135805256138832) (lf 139101174472885) (lf 139101174472885)) (node (lf 132506789404841) (lf 87968312852512) (lf 132506789404841) (lf 132506789404841)) (lf 3440955)) (node (node (lf 99517413499013) (lf 8855392017465150701620) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 8117360100739585015816) (lf 1646665) (lf 1646665)) (node (lf 141303419347177) (lf 8560136023695180660784) (lf 141303419347177) (lf 141303419347177)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 8412724202890844700724) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899528713) (lf 8707709954294892953608) (lf 4899528713) (lf 4899528713)) (node (lf 1153054011597586608) (lf 1044931877553094704) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 2214699017) (lf 9298122867041077215256) (lf 2214699017) (lf 2214699017)) (node (lf 1062952877965025420) (lf 8855401042256591503444) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 12691900407449786155080) (lf 76971183226892) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 70926889492573)) (node (node (lf 84626873552489231146975240) (lf 9150666010240467468316) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 2023615) (lf 806232303625043980) (lf 2023615) (lf 2023615)) (node (lf 140752589652128) (lf 96767358402586) (lf 140752589652128) (lf 140752589652128)) (lf 141304224686305)) (node (node (lf 6936696433977169445004) (lf 9298275998224501112872) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100905971885) (lf 140754065293392) (lf 139100905971885) (lf 139100905971885)) (node (lf 132506789159081) (lf 9445723845626832846880) (lf 132506789159081) (lf 132506789159081)) (lf 3408193))) (node (node (node (lf 872488965) (lf 1080981565829988363) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 9371954898024021098554) (lf 26940786647049) (lf 26940786647049)) (node (lf 6241755149) (lf 666609718046916620) (lf 6241755149) (lf 6241755149)) (node (lf 2056403) (lf 103361475559484) (lf 2056403) (lf 2056403))) (node (node (lf 14161191059) (lf 7084306414808068325404) (lf 14161191059) (lf 14161191059)) (node (lf 7583703085) (lf 9150621006130030886998) (lf 7583703085) (lf 7583703085)) (node (lf 105181121531399715726983244) (lf 9445777877827245113356) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 139104664527037)) (node (node (lf 102815008792731) (lf 8855473070163815612446) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622837) (lf 76973800800268) (lf 16711622837) (lf 16711622837)) (node (lf 130307766132901) (lf 8560136011600552755226) (lf 130307766132901) (lf 130307766132901)) (lf 3178761)) (node (node (lf 4362346527) (lf 8486367059599694495788) (lf 4362346527) (lf 4362346527)) (node (lf 17114341567) (lf 5682263782215928414216) (lf 17114341567) (lf 17114341567)) (node (lf 110016824881924623227781164) (lf 8707655926492527198244) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3244369))) (node (node (node (lf 1105927) (lf 6641602569237720039448) (lf 1105927) (lf 1105927)) (node (lf 128105521225897) (lf 8855446067257749012544) (lf 128105521225897) (lf 128105521225897)) (node (lf 121510330785941) (lf 8707583855704349605900) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549845) (lf 1044956066809086032) (lf 16980549845) (lf 16980549845))) (node (node (lf 99516071190675) (lf 9150395794262824747036) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080969475564863656) (lf 8855473108646722584676) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8523620383) (lf 9932767252) (lf 8523620383) (lf 8523620383)) (lf 1153061709118619838)) (node (node (lf 51131384569883) (lf 7822257249148155150376) (lf 51131384569883) (lf 51131384569883)) (node (lf 1126004372998078618) (lf 12617932860) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 135255434215590) (lf 738678304516898848) (lf 135255434215590) (lf 135255434215590)) (lf 3293461)) (node (node (lf 1008894837821505688) (lf 9150593961442522431532) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115691421857) (lf 693629116787933192) (lf 106115691421857) (lf 106115691421857)) (node (lf 69826438324271) (lf 129754184122416) (lf 69826438324271) (lf 69826438324271)) (lf 3318163))) (node (node (node (lf 900812293645844612) (lf 9150449835259330035736) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59927477723173) (lf 9371909869724328706120) (lf 59927477723173) (lf 59927477723173)) (node (lf 8120885333) (lf 127552744914956) (lf 8120885333) (lf 8120885333)) (lf 113643749955258445950943288)) (node (node (lf 10268893331) (lf 8265096193911231774748) (lf 10268893331) (lf 10268893331)) (node (lf 9002839869819446395028) (lf 720650710592782344) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223393) (lf 1062930883168223252) (lf 6510223393) (lf 6510223393)) (lf 70926889525345)) (node (node (lf 86322065875085) (lf 9150485872852442087464) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311917) (lf 96765009854512) (lf 68723839311917) (lf 68723839311917)) (node (lf 66527500738601) (lf 8560081971703559094304) (lf 66527500738601) (lf 66527500738601)) (lf 3408169)) (node (node (lf 88255274414894044227608580) (lf 8264979113515059462196) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 581699) (lf 103363220307976) (lf 581699) (lf 581699)) (node (lf 62129856716849) (lf 15838576720) (lf 62129856716849) (lf 62129856716849)) (lf 3244399)))) (node (node (node (node (lf 548871) (lf 837761893560287243) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 9298167918430513791028) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 1062924286098538504) (lf 57729796874249) (lf 57729796874249)) (node (lf 958563) (lf 1044931877553176624) (lf 958563) (lf 958563))) (node (node (lf 5436088333) (lf 9371954879332323426328) (lf 5436088333) (lf 5436088333)) (node (lf 11142328850567662002214) (lf 9150621005030519259220) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 761947) (lf 76973196492812) (lf 761947) (lf 761947)) (lf 68726792364093)) (node (node (lf 101715094446217) (lf 9372062967922403770396) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361316282518) (lf 16577036300) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 126459139874978) (lf 120956614574106) (lf 126459139874978) (lf 126459139874978)) (lf 141303419248833)) (node (node (lf 2214846491) (lf 8855220876281263800364) (lf 2214846491) (lf 2214846491)) (node (lf 9298023808194401632412) (lf 5903588682303826657288) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7449976939) (lf 96768029491236) (lf 7449976939) (lf 7449976939)) (lf 3162439))) (node (node (node (lf 2483134469) (lf 6346382606463792283672) (lf 2483134469) (lf 2483134469)) (node (lf 89464347826477860678582308) (lf 8486403099391829803072) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7583965257) (lf 693631313126834188) (lf 7583965257) (lf 7583965257)) (node (lf 1728691) (lf 1044938475025793084) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 9150341751067296202780) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 9298239994716249522262) (lf 106114751783085) (lf 106114751783085)) (node (lf 105181121531399715324264476) (lf 6493947549655459119124) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 9445872513900345131196)) (node (node (lf 102265051635858) (lf 6862963506918730334248) (lf 102265051635858) (lf 102265051635858)) (node (lf 12416524441) (lf 990890334245060628) (lf 12416524441) (lf 12416524441)) (node (lf 134706081079461) (lf 990876586591436826) (lf 134706081079461) (lf 134706081079461)) (lf 3178765)) (node (node (lf 6509830169) (lf 9371810775139363586092) (lf 6509830169) (lf 6509830169)) (node (lf 12819226783) (lf 6493920521460625080328) (lf 12819226783) (lf 12819226783)) (node (lf 139104127590573) (lf 990882084149575716) (lf 139104127590573) (lf 139104127590573)) (lf 3227993))) (node (node (node (lf 10134560903) (lf 8486276976612030644248) (lf 10134560903) (lf 10134560903)) (node (lf 8560081976655523119240) (lf 8855473088855513284672) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 134705007206549) (lf 6493992581253686394892) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443416757) (lf 1062977062656868432) (lf 16443416757) (lf 16443416757))) (node (node (lf 99516339658901) (lf 8412553052910864777244) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482931) (lf 9298240003512342544486) (lf 1482931) (lf 1482931)) (node (lf 1576329145255411798) (lf 6936768486617095995412) (lf 1576329145255411798) (lf 1576329145255411798)) (lf 70927023841401)) (node (node (lf 33537319477261) (lf 9297996775047603634216) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738222026781) (lf 1466448) (lf 35738222026781) (lf 35738222026781)) (node (lf 57731273498697) (lf 96767761055776) (lf 57731273498697) (lf 57731273498697)) (lf 3490073)) (node (node (lf 1335331) (lf 9298239971626505338924) (lf 1335331) (lf 1335331)) (node (lf 106115557171361) (lf 6936696422425988169736) (lf 106115557171361) (lf 106115557171361)) (node (lf 13503584177088541540398) (lf 12617121852) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3178857))) (node (node (node (lf 106507) (lf 8486403077401597247512) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 8486529204579442917448) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510272537) (lf 6936768482219049484300) (lf 6510272537) (lf 6510272537)) (lf 1121531563521933496)) (node (node (lf 10671546515) (lf 8855401011470265925660) (lf 10671546515) (lf 10671546515)) (node (lf 516119) (lf 12013600776) (lf 516119) (lf 516119)) (node (lf 6510321697) (lf 1062930883168305172) (lf 6510321697) (lf 6510321697)) (lf 70926621089857)) (node (node (lf 121506572230797) (lf 8855401018067335692328) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570810909) (lf 103366106398780) (lf 68723570810909) (lf 68723570810909)) (node (lf 62129453998121) (lf 8117414157129253093408) (lf 62129453998121) (lf 62129453998121)) (lf 3391797)) (node (node (lf 125905692565667) (lf 7896071253637961613364) (lf 125905692565667) (lf 125905692565667)) (node (lf 15302459524) (lf 127552476479496) (lf 15302459524) (lf 15302459524)) (node (lf 70926084186193) (lf 129757136912476) (lf 70926084186193) (lf 70926084186193)) (lf 3424627)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116985074618007563) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766215) (lf 9150666023434607001652) (lf 11342766215) (lf 11342766215)) (node (lf 745549) (lf 9445777875628221857800) (lf 745549) (lf 745549)) (node (lf 2007267) (lf 8707854091473201627184) (lf 2007267) (lf 2007267))) (node (node (lf 5436219401) (lf 9298239960631389061144) (lf 5436219401) (lf 5436219401)) (node (lf 1450033) (lf 8486511197877514797142) (lf 1450033) (lf 1450033)) (node (lf 1007707) (lf 1062926485121794060) (lf 1007707) (lf 1007707)) (lf 139105067180253)) (node (node (lf 828746454143238280) (lf 8855211861385427648542) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8120639541) (lf 135799081844748) (lf 8120639541) (lf 8120639541)) (node (lf 64328745918501) (lf 6936768489915630878746) (lf 64328745918501) (lf 64328745918501)) (lf 9482770506746634698944)) (node (node (lf 10805829783) (lf 8486313016404165951532) (lf 10805829783) (lf 10805829783)) (node (lf 4362592287) (lf 6936606350433440595976) (lf 4362592287) (lf 4362592287)) (node (lf 62129722712165) (lf 120957285662756) (lf 62129722712165) (lf 62129722712165)) (lf 3293511))) (node (node (node (lf 11074084997) (lf 7822122132363240767512) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824393) (lf 9150539929242110165056) (lf 97318121824393) (lf 97318121824393)) (node (lf 14295916691) (lf 693631315811188748) (lf 14295916691) (lf 14295916691)) (node (lf 8389566517) (lf 129749620490310) (lf 8389566517) (lf 8389566517))) (node (node (lf 46732801155093) (lf 7084324429206577840156) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607919) (lf 8855473106447699329120) (lf 132504104607919) (lf 132504104607919)) (node (lf 139103053717661) (lf 720657308937617428) (lf 139103053717661) (lf 139103053717661)) (lf 9445872510601273245884)) (node (node (lf 18143888236557) (lf 6862999535715749363752) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178124558541550665754) (lf 12013797408) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 61029942616135) (lf 1062934181703188506) (lf 61029942616135) (lf 61029942616135)) (lf 3293453)) (node (node (lf 106113677910169) (lf 8855337969871575646252) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738221944865) (lf 5903651732698609958920) (lf 35738221944865) (lf 35738221944865)) (node (lf 138554573168812) (lf 90167336108068) (lf 138554573168812) (lf 138554573168812)) (lf 3244381))) (node (node (node (lf 1122313) (lf 7379508360984463310872) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 9298276011418640646208) (lf 1417261) (lf 1417261)) (node (lf 712775) (lf 8560027917512914272268) (lf 712775) (lf 712775)) (node (lf 974935) (lf 1153051255569743952) (lf 974935) (lf 974935))) (node (node (lf 117110136348821) (lf 7822284264148849655836) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638464533) (lf 9372081028500401651824) (lf 31339638464533) (lf 31339638464533)) (node (lf 794717) (lf 8560081965106489327636) (lf 794717) (lf 794717)) (lf 70927023808609)) (node (node (lf 51129237020685) (lf 8265006128515753967656) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860085) (lf 15839158380) (lf 68723570860085) (lf 68723570860085)) (node (lf 62129454243881) (lf 120957017227296) (lf 62129454243881) (lf 62129454243881)) (lf 3277083)) (node (node (lf 1351717) (lf 9372080991117006307372) (lf 1351717) (lf 1351717)) (node (lf 106115288670369) (lf 8707583853505326350344) (lf 106115288670369) (lf 106115288670369)) (node (lf 70926084202605) (lf 140750105870396) (lf 70926084202605) (lf 70926084202605)) (lf 3178861))) (node (node (node (lf 81000834017453136196747268) (lf 8265096191712208519192) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130304007577741) (lf 9150620998433449492552) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510256201) (lf 8560081960708442816524) (lf 6510256201) (lf 6510256201)) (lf 8389615675)) (node (node (lf 14429642887) (lf 9150593952646429409308) (lf 14429642887) (lf 14429642887)) (node (lf 1515687) (lf 98415418064904) (lf 1515687) (lf 1515687)) (node (lf 6510223393) (lf 1044916484793237524) (lf 6510223393) (lf 6510223393)) (lf 141304359002353)) (node (node (lf 121506840682645) (lf 9371954888128416448552) (lf 121506840682645) (lf 121506840682645)) (node (lf 139101174472891) (lf 16576544838) (lf 139101174472891) (lf 139101174472891)) (node (lf 108807751488355205353373736) (lf 990879885126402080) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3506487)) (node (node (lf 125905692598437) (lf 9298023803242437673012) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736550504451858498) (lf 6936768480020026228744) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 70926084153393) (lf 15838593132) (lf 70926084153393) (lf 70926084153393)) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 1008916274136809483) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 8265006138411358617658) (lf 15503581351) (lf 15503581351)) (node (lf 6241787981) (lf 6493920523659648335884) (lf 6241787981) (lf 6241787981)) (node (lf 2023651) (lf 1062946276465541168) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 9371657643955939688476) (lf 1204243) (lf 1204243)) (node (lf 62125695688745) (lf 9371954913417183887446) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332555816989) (lf 8707854071681992327180) (lf 53332555816989) (lf 53332555816989)) (lf 141304224653533)) (node (node (lf 50031738724379) (lf 8265105202209998159902) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639529) (lf 1112516660705427468) (lf 8120639529) (lf 8120639529)) (node (lf 15906676963) (lf 8560081968405024210970) (lf 15906676963) (lf 15906676963)) (lf 3227907)) (node (node (lf 855771900802187414) (lf 8855274919476792344620) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8523341871) (lf 8559919828922833928200) (lf 8523341871) (lf 8523341871)) (node (lf 110016824881924623630630988) (lf 6936768495413189017636) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3244363))) (node (node (node (lf 1155205) (lf 9297870665461944008728) (lf 1155205) (lf 1155205)) (node (lf 128104984289445) (lf 9150548936441364922432) (lf 128104984289445) (lf 128104984289445)) (node (lf 6241820755) (lf 720652910891106316) (lf 6241820755) (lf 6241820755)) (node (lf 16712114405) (lf 1062970465587003462) (lf 16712114405) (lf 16712114405))) (node (node (lf 83418980840616371656237074) (lf 7084360458003596869660) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 864788446912544936) (lf 9372026976508780085344) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 138553499295900) (lf 8117306064141126238228) (lf 138553499295900) (lf 138553499295900)) (lf 8523833455)) (node (node (lf 33537051025429) (lf 9150395800859894513704) (lf 33537051025429) (lf 33537051025429)) (node (lf 855787295844221082) (lf 1112518861070893088) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 61029808136231) (lf 8707854079378573721626) (lf 61029808136231) (lf 61029808136231)) (lf 3178773)) (node (node (lf 123705863938201) (lf 8265105209906579554348) (lf 123705863938201) (lf 123705863938201)) (node (lf 96718788228421268288241696) (lf 6936669400828223897608) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 69826572574827) (lf 11811733552) (lf 69826572574827) (lf 69826572574827)) (lf 3162463))) (node (node (node (lf 110511187370117) (lf 7822284261949826400280) (lf 110511187370117) (lf 110511187370117)) (node (lf 33538393350157) (lf 8265105225299742343240) (lf 33538393350157) (lf 33538393350157)) (node (lf 135254360342678) (lf 103363488743436) (lf 135254360342678) (lf 135254360342678)) (lf 2023639)) (node (node (lf 7822230218758660702340) (lf 7896107269240841109532) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103915996881045) (lf 630578722608611336) (lf 103915996881045) (lf 103915996881045)) (node (lf 794705) (lf 8560136008302017871892) (lf 794705) (lf 794705)) (lf 70927023611969)) (node (node (lf 88521223397525) (lf 9371810772940340330536) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738221977645) (lf 96761721282608) (lf 35738221977645) (lf 35738221977645)) (node (lf 66528037642341) (lf 6936768493214165762080) (lf 66528037642341) (lf 66528037642341)) (lf 3195173)) (node (node (lf 55528894308389) (lf 8855401021365870575662) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602264933595545776) (lf 738665111048454152) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 62129856913489) (lf 15838576710) (lf 62129856913489) (lf 62129856913489)) (lf 3309933))) (node (node (node (lf 11544002701) (lf 8265105198911463276568) (lf 11544002701) (lf 11544002701)) (node (lf 130304812884109) (lf 9298276015816687157320) (lf 130304812884109) (lf 130304812884109)) (node (lf 8120967241) (lf 8117414146134136815628) (lf 8120967241) (lf 8120967241)) (lf 17114816699)) (node (node (lf 2214797333) (lf 9150611967044938924060) (lf 2214797333) (lf 2214797333)) (node (lf 1466535) (lf 1044933528968298504) (lf 1466535) (lf 1466535)) (node (lf 17181712604) (lf 8560009910810986151962) (lf 17181712604) (lf 17181712604)) (lf 141304358772929)) (node (node (lf 103914386137229) (lf 8855473075661373751336) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557073053) (lf 129754385449040) (lf 106115557073053) (lf 106115557073053)) (node (lf 132506789388489) (lf 1153009474127659040) (lf 132506789388489) (lf 132506789388489)) (lf 3506491)) (node (node (lf 125906229502117) (lf 8265105214304626065460) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416071) (lf 8560081958509419560968) (lf 5436416071) (lf 5436416071)) (node (lf 132507057856689) (lf 8707709976285125509168) (lf 132507057856689) (lf 132507057856689)) (lf 3219847))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 90119) (lf 90119)) (node (lf 8412526037914533249156) (lf 8486511179185817124916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259986953) (lf 74772159971336) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506990739632) (lf 1062946276331012144) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 3288440841) (lf 9371909843336049639448) (lf 3288440841) (lf 3288440841)) (node (lf 1062952877763625100) (lf 9150548947436481200212) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12691792315561036808216) (lf 990868890010042380) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 70926889492541)) (node (node (lf 84122774184073) (lf 9298239962830412316700) (lf 84122774184073) (lf 84122774184073)) (node (lf 1368215) (lf 1112477078286237708) (lf 1368215) (lf 1368215)) (node (lf 15504023779) (lf 103364428267546) (lf 15504023779) (lf 15504023779)) (lf 141304224686273)) (node (node (lf 8117414157133615939732) (lf 9372062974519473537064) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139100905906333) (lf 1112518865902731368) (lf 139100905906333) (lf 139100905906333)) (node (lf 136904835670185) (lf 8707908125872637149216) (lf 136904835670185) (lf 136904835670185)) (lf 3440961))) (node (node (node (lf 1409359877) (lf 1080981565829988419) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128485) (lf 9298239979323086733370) (lf 57727649128485) (lf 57727649128485)) (node (lf 7315496973) (lf 5903651734897633214476) (lf 7315496973) (lf 7315496973)) (node (lf 2056371) (lf 8560280145480326545468) (lf 2056371) (lf 2056371))) (node (node (lf 10403111059) (lf 8412471988117571960860) (lf 10403111059) (lf 10403111059)) (node (lf 4362477609) (lf 9298194958719975735382) (lf 4362477609) (lf 4362477609)) (node (lf 105180088500219139439820828) (lf 1062926485256241164) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 139104664395965)) (node (node (lf 102814874558611) (lf 9298239963929923944478) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526441) (lf 135799082172428) (lf 12953526441) (lf 12953526441)) (node (lf 16443580645) (lf 8707709964190497603610) (lf 16443580645) (lf 16443580645)) (lf 3211529)) (node (node (lf 2214830105) (lf 8855301941074556616748) (lf 2214830105) (lf 2214830105)) (node (lf 12819325103) (lf 5903624711100845686792) (lf 12819325103) (lf 12819325103)) (node (lf 139104396091621) (lf 792723701753053220) (lf 139104396091621) (lf 139104396091621)) (lf 3260753))) (node (node (node (lf 4764803079) (lf 7822194189957278826520) (lf 4764803079) (lf 4764803079)) (node (lf 128104984289417) (lf 9150593972437638709312) (lf 128104984289417) (lf 128104984289417)) (node (lf 14295916693) (lf 720652913575460876) (lf 14295916693) (lf 14295916693)) (node (lf 16980549813) (lf 1062970465587003472) (lf 16980549813) (lf 16980549813))) (node (node (lf 117108525670547) (lf 9297969746852769595420) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 9150621013826612281444) (lf 1466419) (lf 1466419)) (node (lf 8523571287) (lf 120956211920916) (lf 8523571287) (lf 8523571287)) (lf 140754603131070)) (node (node (lf 18143888187405) (lf 7896044225443127574568) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548349) (lf 1466438) (lf 1548349) (lf 1548349)) (node (lf 1908841) (lf 738678305187987488) (lf 1908841) (lf 1908841)) (lf 3326229)) (node (node (lf 1008911880453079196) (lf 9371954890327439704108) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691323553) (lf 6051252706886319079432) (lf 106115691323553) (lf 106115691323553)) (node (lf 13503584177088541573222) (lf 11812061232) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3342687))) (node (node (node (lf 7379454317793297612932) (lf 9298023787849274884120) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926403915789) (lf 8486511190180933402696) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167513) (lf 129751768203276) (lf 5839167513) (lf 5839167513)) (lf 1153058410315284712)) (node (node (lf 10671562903) (lf 8855392004271011168284) (lf 10671562903) (lf 10671562903)) (node (lf 9002857884217955877012) (lf 806232303356608520) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8657838113) (lf 81371243003924) (lf 8657838113) (lf 8657838113)) (lf 70926889525313)) (node (node (lf 103914386186389) (lf 8855392010868080934952) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311901) (lf 135801497845808) (lf 68723839311901) (lf 68723839311901)) (node (lf 57731139051561) (lf 8707655924293503942688) (lf 57731139051561) (lf 57731139051561)) (lf 3424553)) (node (node (lf 95119098552483) (lf 8855274923874838855732) (lf 95119098552483) (lf 95119098552483)) (node (lf 15369674953) (lf 9127378952) (lf 15369674953) (lf 15369674953)) (node (lf 70926084186217) (lf 901200) (lf 70926084186217) (lf 70926084186217)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 837761894164414504) (lf 155659) (lf 155659)) (node (lf 3154452519) (lf 9371954894725486215220) (lf 3154452519) (lf 3154452519)) (node (lf 7047028745) (lf 74774173319176) (lf 7047028745) (lf 7047028745)) (node (lf 111830139851395718072385586) (lf 1062946276331094064) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436219405) (lf 8855473066865280729112) (lf 5436219405) (lf 5436219405)) (node (lf 11879702695) (lf 9150666041026793046100) (lf 11879702695) (lf 11879702695)) (node (lf 6241869907) (lf 1152998479011299340) (lf 6241869907) (lf 6241869907)) (lf 114852675792889672658288700)) (node (node (lf 101715631349897) (lf 9372080982320913285148) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543157) (lf 806241099718197260) (lf 4362543157) (lf 4362543157)) (node (lf 1876069) (lf 127553684439066) (lf 1876069) (lf 1876069)) (lf 9482770506747171700960)) (node (node (lf 88521357615255) (lf 6862999537914772619308) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298023808193998979228) (lf 6051162634893771505672) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7449960547) (lf 103365099356196) (lf 7449960547) (lf 7449960547)) (lf 3211591))) (node (node (node (lf 2483200005) (lf 6641530511643681980440) (lf 2483200005) (lf 2483200005)) (node (lf 89464347826477860678582280) (lf 7896161332227578953792) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7584096337) (lf 693631313797922828) (lf 7584096337) (lf 7584096337)) (node (lf 9224480056518695862450) (lf 1062952873535307836) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1220629) (lf 9297915703657241051164) (lf 1220629) (lf 1220629)) (node (lf 132503030849709) (lf 9372026971011221946454) (lf 132503030849709) (lf 132503030849709)) (node (lf 139103322218709) (lf 693635711173345300) (lf 139103322218709) (lf 139103322218709)) (lf 9445872513900345000124)) (node (node (lf 102265185853586) (lf 7084324435803647606824) (lf 102265185853586) (lf 102265185853586)) (node (lf 16711622825) (lf 846775146571595802) (lf 16711622825) (lf 16711622825)) (node (lf 15906676901) (lf 1044919782925189146) (lf 15906676901) (lf 15906676901)) (lf 3195149)) (node (node (lf 88521357631641) (lf 7896107278036934131756) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325167) (lf 6936642379230459625480) (lf 17114325167) (lf 17114325167)) (node (lf 138554573168868) (lf 1062939679261245476) (lf 138554573168868) (lf 138554573168868)) (lf 3277145))) (node (node (node (lf 11208302727) (lf 8855211858086892765208) (lf 11208302727) (lf 11208302727)) (node (lf 8560118005452542083208) (lf 9150666030031676768320) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 16443416725) (lf 6936714439023520940044) (lf 16443416725) (lf 16443416725)) (node (lf 991351) (lf 127550731649104) (lf 991351) (lf 991351))) (node (node (lf 117108525703317) (lf 8855274910680699322396) (lf 117108525703317) (lf 117108525703317)) (node (lf 1532083) (lf 9372026979807314968678) (lf 1532083) (lf 1532083)) (node (lf 1576312652178309150) (lf 792714902975676436) (lf 1576312652178309150) (lf 1576312652178309150)) (lf 70927023841393)) (node (node (lf 51129505521677) (lf 9371783751342576058408) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311931) (lf 2023504) (lf 68723839311931) (lf 68723839311931)) (node (lf 57731273498665) (lf 103364830920736) (lf 57731273498665) (lf 57731273498665)) (lf 3162395)) (node (node (lf 11208532131) (lf 9372026947921477763116) (lf 11208532131) (lf 11208532131)) (node (lf 106115557105825) (lf 720650711867850760) (lf 106115557105825) (lf 106115557105825)) (node (lf 13503584176538450182190) (lf 120958896275516) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3211625))) (node (node (node (lf 221195) (lf 8855337958876459368472) (lf 221195) (lf 221195)) (node (lf 130304007577765) (lf 8855464086054305038408) (lf 130304007577765) (lf 130304007577765)) (node (lf 8120885321) (lf 792710504929165324) (lf 8120885321) (lf 8120885321)) (lf 1153058410315186360)) (node (node (lf 14429642899) (lf 9371909845535072895004) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123072213014) (lf 806241099449761800) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 70925010313297) (lf 81371243085844) (lf 70925010313297) (lf 70925010313297)) (lf 70926620958785)) (node (node (lf 121508719730843) (lf 8855446054063609479208) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570745373) (lf 5369282611) (lf 68723570745373) (lf 68723570745373)) (node (lf 66527500509225) (lf 8707709967489032486944) (lf 66527500509225) (lf 66527500509225)) (lf 3424565)) (node (node (lf 125906229436579) (lf 8265006135112823734324) (lf 125906229436579) (lf 125906229436579)) (node (lf 125358554284164) (lf 129751499767816) (lf 125358554284164) (lf 125358554284164)) (node (lf 70926084186161) (lf 14764851292) (lf 70926084186161) (lf 70926084186161)) (lf 3539315)))) (node (node (node (node (lf 1106053) (lf 1116985074618228776) (lf 1106053) (lf 1106053)) (node (lf 15503532199) (lf 9298239976024551850036) (lf 15503532199) (lf 15503532199)) (node (lf 876621) (lf 5682263784414951669772) (lf 876621) (lf 876621)) (node (lf 2007251) (lf 990888682427482160) (lf 2007251) (lf 2007251))) (node (node (lf 5436219425) (lf 9372026936926361485336) (lf 5436219425) (lf 5436219425)) (node (lf 3288719405) (lf 8855446079352376918102) (lf 3288719405) (lf 3288719405)) (node (lf 745499) (lf 76973196574732) (lf 745499) (lf 745499)) (lf 139105067180221)) (node (node (lf 828750302635278472) (lf 8855247890182446678046) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362543145) (lf 98415686582284) (lf 4362543145) (lf 4362543145)) (node (lf 13134568226422340206628) (lf 792718201510559770) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 9482770504547611443392)) (node (node (lf 12819112095) (lf 8855247897879028072492) (lf 12819112095) (lf 12819112095)) (node (lf 8523358271) (lf 630578719320277000) (lf 8523358271) (lf 8523358271)) (node (lf 59930565189677) (lf 127554355527716) (lf 59930565189677) (lf 59930565189677)) (lf 3342663))) (node (node (node (lf 1122437) (lf 7895909108658213191704) (lf 1122437) (lf 1122437)) (node (lf 128104447402121) (lf 8265105220901695832128) (lf 128104447402121) (lf 128104447402121)) (node (lf 14430134419) (lf 6051252709085342334988) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 7382630470) (lf 7852564533) (lf 7852564533))) (node (node (lf 46732801187861) (lf 8855211860285916020764) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766697) (lf 9150621011627589025888) (lf 106114751766697) (lf 106114751766697)) (node (lf 138553499295956) (lf 720657309608706068) (lf 138553499295956) (lf 138553499295956)) (lf 2089087)) (node (node (lf 33537319477275) (lf 7084360464600666636328) (lf 33537319477275) (lf 33537319477275)) (node (lf 105016045559963) (lf 806241101060374560) (lf 105016045559963) (lf 105016045559963)) (node (lf 61029942616103) (lf 84669777969178) (lf 61029942616103) (lf 61029942616103)) (lf 3326221)) (node (node (lf 123705863954585) (lf 7896161321232462676012) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862567473) (lf 6051225685288554807304) (lf 70922862567473) (lf 70922862567473)) (node (lf 138554371768492) (lf 1153011673150914596) (lf 138554371768492) (lf 138554371768492)) (lf 3277149))) (node (node (node (lf 79791760605869319544422404) (lf 7896017195049270280216) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 33538393350181) (lf 9372062987713613070400) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839052823) (lf 738667312084975628) (lf 5839052823) (lf 5839052823)) (node (lf 2040055) (lf 140746079191120) (lf 2040055) (lf 2040055))) (node (node (lf 6641530511650192507012) (lf 8486367050803601473564) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 33538661720085) (lf 9372081032898448162936) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510321745) (lf 8707655917696434176020) (lf 6510321745) (lf 6510321745)) (lf 70927023808577)) (node (node (lf 51131384569877) (lf 8855301938875533361192) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064438813) (lf 1466478) (lf 33539064438813) (lf 33539064438813)) (node (lf 66527500755017) (lf 127554087092256) (lf 66527500755017) (lf 66527500755017)) (lf 3293467)) (node (node (lf 29139809902627) (lf 8855301942174068244526) (lf 29139809902627) (lf 29139809902627)) (node (lf 141300197695649) (lf 720650714552205320) (lf 141300197695649) (lf 141300197695649)) (node (lf 62129856946257) (lf 655430) (lf 62129856946257) (lf 62129856946257)) (lf 3195245))) (node (node (node (lf 94568470126724) (lf 8486457120597125791768) (lf 94568470126724) (lf 94568470126724)) (node (lf 103915460010125) (lf 9150666034429723279432) (lf 103915460010125) (lf 103915460010125)) (node (lf 8120967253) (lf 8707655913298387664908) (lf 8120967253) (lf 8120967253)) (lf 8523833403)) (node (node (lf 7895918115861830975622) (lf 9371954881531346681884) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515671) (lf 98415418146824) (lf 1515671) (lf 1515671)) (node (lf 8657838113) (lf 1153002877058138132) (lf 8657838113) (lf 8657838113)) (lf 141304358969569)) (node (node (lf 103914654638221) (lf 8486529186987256873000) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100906021045) (lf 127550328799283) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108608659657) (lf 1044923081460154400) (lf 128108608659657) (lf 128108608659657)) (lf 3359035)) (node (node (lf 125906229469349) (lf 8855337974269622157364) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027664485213765386246) (lf 792708305905909768) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129454063665) (lf 846773491667009584) (lf 62129454063665) (lf 62129454063665)) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 1080973869248479299) (lf 1335431) (lf 1335431)) (node (lf 15503515783) (lf 8855301948771138011194) (lf 15503515783) (lf 15503515783)) (node (lf 7315529805) (lf 666609715362562060) (lf 7315529805) (lf 7315529805)) (node (lf 2023635) (lf 990895278289109052) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 6346436651858344083484) (lf 1812111379) (lf 1812111379)) (node (lf 4362477615) (lf 8486529212276024311894) (lf 4362477615) (lf 4362477615)) (node (lf 68725718605853) (lf 990868891218182156) (lf 68725718605853) (lf 68725718605853)) (lf 141304224653501)) (node (node (lf 85232590831888008332066826) (lf 8486466131094915432478) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526453) (lf 1112518859728715788) (lf 12953526453) (lf 12953526453)) (node (lf 130307497681061) (lf 8707655920994969059354) (lf 130307497681061) (lf 130307497681061)) (lf 3318163)) (node (node (lf 1318945) (lf 9297996777246626889772) (lf 1318945) (lf 1318945)) (node (lf 12953575611) (lf 8707493781512778776584) (lf 12953575611) (lf 12953575611)) (node (lf 110016824881924623630630956) (lf 792723699068698660) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3260747))) (node (node (node (lf 11074183301) (lf 6641584554839210524696) (lf 11074183301) (lf 11074183301)) (node (lf 101716168319113) (lf 9298122889031309770816) (lf 101716168319113) (lf 101716168319113)) (node (lf 7852499029) (lf 720652911562194956) (lf 7852499029) (lf 7852499029)) (node (lf 16712114389) (lf 1062977062656868422) (lf 16712114389) (lf 16712114389))) (node (node (lf 83418980840616371454885892) (lf 7379508363183486566428) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8855301943827497320616) (lf 9298276029010826690656) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 138553297895580) (lf 96766955749396) (lf 138553297895580) (lf 138553297895580)) (lf 8523735103)) (node (node (lf 51129237069845) (lf 9297969753449839362088) (lf 51129237069845) (lf 51129237069845)) (node (lf 1126004373065261234) (lf 12013830180) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 135255501365474) (lf 8707908122574102265882) (lf 135255501365474) (lf 135255501365474)) (lf 3195157)) (node (node (lf 123708011454621) (lf 8855401020266358947884) (lf 123708011454621) (lf 123708011454621)) (node (lf 96718788228421268288176160) (lf 693629114774667272) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 69826572574823) (lf 11811815472) (lf 69826572574823) (lf 69826572574823)) (lf 3211615))) (node (node (node (lf 110512261243017) (lf 7896071238244798824472) (lf 110512261243017) (lf 110512261243017)) (node (lf 59927477755949) (lf 8486466154184659615816) (lf 59927477755949) (lf 59927477755949)) (node (lf 135254360342678) (lf 9395814412) (lf 135254360342678) (lf 135254360342678)) (lf 2039929)) (node (node (lf 7822230220957683957892) (lf 8486403079600620503068) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 6936804533563976614036) (lf 1112466082901360648) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1056865) (lf 8707709960891962720276) (lf 1056865) (lf 1056865)) (lf 70926889590897)) (node (node (lf 88521223397517) (lf 8412616109902717845544) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738221977629) (lf 96765009772592) (lf 35738221977629) (lf 35738221977629)) (node (lf 62129454227529) (lf 792721500045443104) (lf 62129454227529) (lf 62129454227529)) (lf 3227941)) (node (node (lf 88253503491431971867082756) (lf 8855446057362144362542) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9445602264933595480224) (lf 8117306057544056471560) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 62129856913457) (lf 901190) (lf 62129856913457) (lf 62129856913457)) (lf 3342701))) (node (node (node (lf 94568470126724) (lf 8486466127796380549144) (lf 94568470126724) (lf 94568470126724)) (node (lf 846773498580074636) (lf 9372062992111659581512) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6510157849) (lf 8560136003903971360780) (lf 6510157849) (lf 6510157849)) (lf 139654890217658)) (node (node (lf 1677893641) (lf 9298185919634883772444) (lf 1677893641) (lf 1677893641)) (node (lf 1466519) (lf 1112516660436992008) (lf 1466519) (lf 1466519)) (node (lf 15101296800) (lf 6493992588950267789338) (lf 15101296800) (lf 15101296800)) (lf 141304224751857)) (node (node (lf 121506572181645) (lf 9150620980841263448104) (lf 121506572181645) (lf 121506572181645)) (node (lf 139101174472877) (lf 135805524607056) (lf 139101174472877) (lf 139101174472877)) (node (lf 132506789388457) (lf 8560280130087163756576) (lf 132506789388457) (lf 132506789388457)) (lf 3522875)) (node (node (lf 125906229436549) (lf 8486466143189543338036) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874311) (lf 8707655911099364409352) (lf 57729796874311) (lf 57729796874311)) (node (lf 141303419347121) (lf 846773494351364144) (lf 141303419347121) (lf 141303419347121)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p24775 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c323bfc78b0efd1da63c587688f031fe43cc47598f021d623a3c7810e8d1c763fe871c8ebb1ff43ae475b8f921d6a39dc7c90e751f4640188008f97200c3e5477990061de23b5c8070ed51ef63f388088f5f1f9c3d740158fe200523d6c7f10fa11e7e3f887ac8f231fc43c8471b8ff61c6a22ec7fb08b91e763fd87e08f371fec3de460f8fde183a3ccc7ed0c1d106e3cf841a8eeb1e7420d471d8f36106a38dc79908350bbe3ba82ee802b1c7400a445d8e36005219ac657066910de21b845c8d8719643614ea1865e3b2210ec65b043939ee32d8e7a86370c7418d4e798cae39e2741c6571d0521d632b887484a7196c12946c18cb21b021a2c2cf06890d0e16783428d931964364466d8cae19b2334c6570cd1199e32b86668d8f196436340ad85a602b2171c2cd05c5151632d85448a7f196c29f45418cb615022a1c65b0a85074e16881d283e719740f9445b8cba116a230c65d08c118863108efc8b07160c75047c38fce1f0a767c06d0276027c76780749ebb010c2248f5b8a620fc27a7c6b915a51fa60858f2d048608d47728f4f0385088614782208f8b1f143f44f598a36149c3174f5788263ba27aac41307d93d4e35c85ca9ea3064409441d780ae075c05c4f4f9dca0f1c158830d00a2020a7a6c28b0b913d1e0858f469e970134027830c9e8f3d1c06c4f498b1a172a7a3c01d00c13d160bc872b806201e2105c7810e55080e34684a88037082c00d82029e870c8406b4f4183320c3279fc08717a13cf6124830c9e770b5c05f47518ffa1d4279cc32707b52dae1308c5c8e5f1ff43974069809601a25b4cb6916d60c3279bc1f504993cd602183ec83f30b3c0fc4f3383223a4a798c68d0b453cbe17982929e5b012c01980609cfb195c73e433f859e0cfa3a7c74f01761fec39e445f8cba117a795c50f0ae9246600f820090cf24640d088669e5310447744f27826e05246584f258a1e1682791c08b1af53c860738ee69e3f129c78ec7b30f451f5e3eb87fd0f453c6e0478c7a8e4f1c9c39fc7fd0e7d3c6618183da9e2f084c1494f1580820fc23a0c7f10e813c4e025803100c93a8e32e8ea29e23023c6454f0f813e02e2035c035021e08fc0354f0d8cf60cfa785c94d069224fa784c32907b53c1e26c84a89e0b042c03147378f021cda3d9c7fd0f653c0e0a884a89e0300f429483ec9dff05e403c4efd85fa18ac2a04efb82f6072a04ec09d01b13be62898e3a8eab1f9c3aa4ef7806e019a77ac26b05793bce2d18ef18fba1ee2777c3c907ae0c32776c2d305a2008a3afc75f0b453bae26e84df09aa392a774c04108960faa773c06500c60cb40894ee5832a065c1864ee3806e0fb2770c427005601d43af85a08fbb1f143ee4edf80860fba22ec0ef08b91b1632c83ab0d893b7616680cd06460b8a19ec2cf06793b6e223862e9db31cdc3c087aa867b0ea419e466b8cae19aa441c65711051ca63f887288cdf195c3374ed7864e018276ac7fd0fad39ce32b8e72866b0cc473942cb8596046c19a4ed385960cd2768c1bf07bd3b3e08f8e5d0e59220e2c388829d9b1ef43fd87a08edf1fe43b74ecb816a0b6a3bbc8070eed3ac632b832f1d613b2632b85830cd13b1e2fc85ef0bc6394a762c6571d613b0e31286ae9d83191c1724ebf9636022457e4ebd82b2337275dc5a9050d0b6e16482da9d73196433c86c09d6f0b341bd831f0c8e0b8a75ac7870fef1fe43fb42e7859a0b9a759c2cd063e0b8a3f5c6570c820c9433447238e461fac307476d90061db2362c67d0d891dce391877305dd1d9e3c387f90ecd087610e85429d6318ec3344eaf8c4e0c32756c64b05c91d3632c83af0d8d1c86390874c85c30b3417042e5859a0b92755cdc504ce316a754c2691b750cce16583328d8719e4361474381ca0452110c1cf04411ad63f3874285bf0b3416f46b18d6a184c35848a5914a24dc1a989429d4f0b3c33d834286370c6c18a89369d4b19740758ea388661172750c6570c7a21d2321c6430d663a7e31185329d3b0b3c19e4e9b8cae3a6a733c6450d6525461c983c105de399c3c1487d8cae21f2285c65b0436142c2a043e392b2254c23289508233184c31284508223046417b811087bf0f8c17983de9d370cbc31f866c9d33292c55e86ed15813a5e5278ad10da22b4a74ac175089612e2749c0a302513a460bc8e8f807a01e2746c32d04a13a2e0b887d29d13033c3e9c03900f11c7e38f87d29d0f09ec01d807a9d0b0c041ee417f807205fc03c4e83865619ba740c03d07d939fe32b8882911700f403d4883865e19ba3e7c7d70ffa1f3a43dc26d00f5094e10b8542849b093417a825290eb0cbc336446390ea21ec4418463111539f6198866e90fb0cc4336487590e621f4232887490e711ac23b88729cf7141c2a04e798c7a199a73bc7330f6f1f9c3db4e758216035a739c63b0cd5091e12380649ce301940318e6f865a092a736c32907c11e363fd878c9cd7007c00d80649cd317642d04e67900e1dca732c23b00c9398e1208064936714d44d94e618a5e16ca72fc109061939763fd874e8ebf1f743e2873486831cc4176c7f10ebd0bae17582ed0779032e06180cb004507e61d5867d068107a60f481f90045396e19481bb022515262a48acb0ac225fa2a4c5490a9e26022a6c5490a9a29da0f9c0eb08b9079e0f381f30045) (q (ReplayFast.packedGroup 6 0x26c2215c42b085e26d24cfc45518dd23fe0bd838c8b4b16944d589990692267a2d2c5a513360d544c845a5869e0d844c740e981a623fa072c0e901ca008a2cfc59f082e169281fc1750896010406f4d9d82f61a8425d495f844e25e20f2c22705ae0792077c0ef00452546103861505c523fe32682e48ecf09a41338d9c87270e4c6fe82631b490e4e12e82591b510a661c98299041e1d9a466c299041e2542460c8ff11820d5446645678ace257a627c26104b6097c62741d78c66075a545c7770ffd25fe2b5855514e915b62a985690ada25fa543c03f01ad2a0e2018409081e301a327c45509ba0ff452e446388c6193c541846d08ce2a2a541ca8708f22a62327c47b0c9e11cc5414567a07e159c2b6855f12f5159e81f89810ace2b2281fc5690ade158c4bc495f92be40fc537856514ed40fe2b0856b14e1257e4b189650aba257a81ec58d0e351dae0a18491023d1d8e3b58762a077018c03282131cdd40e60188ff0a06f1ec4254503582da01e425e801918bb04b462e8128a067060c818c27100f940be196824e8ebf109c3af8074a05b0f3c160502b82c604a2814c04b00c516662208f648b2b16642ca841aa04f1cb403a50258d7223da811c2f50229408602383f68ecf0c5c3b3501f8b0e21d210cc0231dda08641864767845e1d9c1e0501d8b063a6c1f747178e2e1c5431d8874a03718a41838544a00b19dc7694397872e0ef2766c4311d9a1332783c48d1e0d3f5e02190049db7135c2184dbb8a6a363e2b88d6d8e3e1e526b5c6b91579341e27785e10861336e38d87d50b4531761d4878a8f97058c25c47658f961d9200ac01517c921ee2278eda8b7317f401e82750a4616e200acdcd01262f9462e84131b9a005420e841f10f600f46ae8d6d1ade09d429185fd0b7301fc1f884b50b7121ee43d8e911bf121ee7488d8e802b31746dd8c5d1b9a005466d8d6b1d22009c70f8e8f09d21104098815f01fe21ec691401598ba37341fd803d002a3a3a43dc491013e3f5a00ac131008e0f946608d4f10f63bfc01380ff02be373c68384e90882124400a87b5094d106e20d87b70949406629187f898bb31745f250178e5e1e8c8084eb78bfa148c2dc823d202e3adc00d5017847a09bc162501589ba373262ecc5d1b993fae7b2848d1fd5404e3d0878d1f353ec634e8fb0a0231374218500f808614a41f8500d8a463e22805c449088618ba804c0ff017531760448c5ca00f1c6c3d04dbb9d16353a6c7cf851c5121ee6dd887b1b1d3f262978fc8a00b14bc7aa50038f221e92800c0891b993ffe0468dcc9ffb08fc11981e701420c327fdc01d01b93fe610c81d28eeb1e443ba4fbb88223eea7fbc1651d1d3fd6018872982da01e20ebc3150a99005604f806f0e521d040eb80149fe7027c7e645798af2094a7f8c27500f53fbe3d787929fdb1474295862e9fd71edc20d4f8f8ea23e3a790cf2100c53fa60b68e8e9fcf14a41034fe588aa29827f1c03d10f53f86019844b0ff2036406f864b021a0b824dec45513793f7e186810d1e5903ce07984609cd316347344f3d846e3cf277ec4911f9a136c72e8efc9fbb028c01181cf061a066c14880829fb704d424b818d099e1efc3e087510f22047c00483f69fb30c8c1714fd7894e3f5605d8fd38e8e1eea7e8c04b0ff5399601a804b1cc93dfe26d8f7e9f9f05a4051812c83df07bc0114fcd831a125c08f4f4183363d027e5c0a31d2612fc096819b0f153f26137801a9f8f007c1034fc388823f0a7e2c09f01753f0e07e80ba889b1a8c22684be9f833e543174fbf8a5e1fe27dec7410ea53e5e3208f969f77148c7714fb988aa3eaa7dbc40308aa14d452f4fb581ae193406c4fb388aa3d947ce8faa9f6313ec25e4faf86420b827d6c53513913eae29a83f49f5319847a74fa781ae036432682e09f4b192c1734fa38bfe3e8634e85b49f3f00dc297826f04760fc400d82050c9a007c030810b021e0b8a7cec7910f693e6e22a83f69f331c743df4f97864a19aa7cac0a508713e4e01082049efb14bc79a40e184de3df206dc0e10032036a7c8c3a70f153dae09d8f6a9f1f1efc2674f0d83163c327c6c04b035e065c0ca8f8b8fe201827c4c69d0b5d3e1e07f80569f0b09d44454f83808614bc1f8467d8e321c5c33c86c887570eac33e86c89f0300c403d47558eaa106a7bfc48d094d397e0878e5e9ecb12347b24f7d8bfa14942d94f7b899e3de63e187929eef14ac2db864507e13dd632286ae8e4b1e343924f738bfa3dc629185b29edf10d405640f181da03c40114f6d88aa133a7b5c09f023d3da621186850bde16927b3c01d00c53d9626a84a69ec70fac32485329ec300bc0f280bf0a1e10ec1f84f5f890e3cce3cf87b49e1b0a2c0414efd8f62129a770c255111505760ae8e928fcf12343f34ecf82aa00ac03a4ec98a4214c43174b6b82121fc2404ce5d0922202408f4873891a1c72404c0130e35048604f8120900f14d41fc480387f220062e487fd8f8a1e523fdc035047601823fcc04108960fc23f8c23504860c323f7c23d05891fb62c687e787ca1c6a3e4c4970f911f860368ee08f9300ac767466584be2daa327c48110e515363278664824301bc09043f587ca0fd21fcc3e507f10b662a5854c823f01bc08f42c985920b621fbc3e507ed01d603680748f330574799478b859e) (ReplayFast.packedGroup 6 0x12928d1c419094946862ea858d0d0e054c3af4ed99db210c289dc5d52275467e0a98074a33b1e8c76a9192a3373b6403a51999dda397a8cbc1cb01ce071a25dc4bb0396422438c519588aa3b7a8c9c58d0bae168a8c8c58d0bae1682466c1591199194632886530b8d463e0b784bca21b0b748864fcb82d23f2a8c6c089180144a607b843388b6185c219912920ca05cc170518b8276442c8135189952e070451d518789c244928c2c4b9230612fa860c4db2181460e3508502a30302145fc517f82c604aa8bec175097545ee0b190f8a2f30554342875e9e7f022c79f51778096398a8bac5d90bd6393a2c8c2cd01b912562c884950e3545ce2de84cca2e3345c85e8ccea2df126485f4bff81122ffa5e5c089011a2f2a6ccc2591b5d09de12c8d98807700ec13b516d81fe04fc05d516b8b1a17228b4cef10b3d459e3eb84309e7b397c79e8060a0d3384c70185351c2d09de13b9068a2cb01bc2488cdaa2c7097c346859ea2c307c406d515f9e7a397c034515d8a6a15c28adc68d028a12a28acc1912055455e3d29010a2ab25bc1538a44a15300d408790a8a2a7084c12551518862453e3eb859ea29b0e841ee4f0f826e03ec16b8f0ea297011c7cd5149876e35f28a3c7511f9945162c6871ca2871ca45df5141874a1b1a89fc13d024114360e8850ca26f01bc89b513d8d1a44ee2c685a28fe7134c21847238e461fca89cc6b30e2144de2488efca227444c21850858606421289ac7dd0b3d3cbe17a8f2ea26705ac1405131859a0b44103512f8b1a371a896c183050144ae0be8076a25300cc08380a101b1449e12a8f24825b059c096512588aa444207bc107014203da891d06f14e544862f485d71c35447e0d58a44a23b17942fb8e58a2370e9c1495119875e0e843894f3184be3cc288bc437004504e6248813899b716342ec8cdaa22b004405f41398272129a889cefd0f411d3e04b8bf6826703ec85e8133013e1d3a888c18d092e133a3aac06f092e1d5485e4ef3a0ae1a34779510f8d72294a886c0a302ce2a1a885c06f21c1442604b8c46a20f05bc0955105829a054c65b41ff809600d477641ef83fe07ba7c9c0191f25440e16682d1041144061318d92a1ff39dc03a50fd8922050c25450fb879e0e3a87cc191025543de0a08153174943d62f084f30861374e6e98d9aa1e70a440cb80829ba7098c6e950f187aa091416250ef82163cb2876c2b320d943ae13990e98d5216c2873c273211543962ee8430a1c742f468550e1892e1c6a4f5c5fd13d5437e16982cf025942a611f8060807f028c0b3803f05ba037a782c04b1e09192e32582e0a147041c796506181ce044a466c26920c1079601781e4862f0c5c466480980de20224cdceb92151263e4cd898e9dfb107c81e4ea982723bf23b3c2610ecd25fe1308ea88adb15b44bf5065806641926cec4fb1b3940161cd90049d9f1094767437b86f6428a86ec7010669436e01e83ea81d30c8c07444378cba10da750c63d1d4143661e782c4a1af058c25e50d5848201a276fc48d099d1eae2948ede8e8f1d1c3d550d3807a01da868c16f097d2dae868806316d60192868c04f009a397c3f88068a19f09f403d50cd82fa1caa7b6c4e11ed93c160198f048ff7042c3fd4e63806a398a865c3310cd543260cb8f3ca18f012c123c0370822091a7a3c0331e8d431622084a6a187057c74740c5818a008a860c48d095142fe39187ff0d1d42f60998ff2a17718fc33350b988461ecc76a84a70832168285bc50f002a3a0285ac43308b542ce246871aa1630ffc40350af880e201a856c0650afe4152855c3791f2142a636386c5074a0e3231bc6750d1d0b6e31b82da9fb319340698fd8a14f18fc80f50a58c6a0b6a851c31f2143191c170509f8e060cac739509d8cc2328284dc2671b25426631d8666a12f17a463a50478232411a84ac6a904e60e3a849c63d10f91fbe30087ee86831a3c3e887f483c70d040f150918d4212f2320c3210c9607dc17243258c820c94336508f864a1904170508d874e3a72845c6a90b69422631f887ca10f39f473f8068a10b0c1c149407f830601fa353c6a70c5d420e43e81ca80ff00ec03f5081807609dc03d407f84ee01fa83fc707039541f619182de90e7107443941af80961cac0d78082a0f713d421850798882121a83bcf1d095141d61318074a00f401c21850739002414a838c6b9158141be283853e80af015c39380b88e4b1c9402b506d8096090c11a8ee501053bee1e78efa831f029c0c78128a0d70c8416f506982ee01da833c17307a60e3a832c0a1020e0372296c52d0a3e18ba831c03707dd4186346858d0ebd417e19180d3022941761bf86b080fb09f403e505b880a011c22a8f7b07ed41662488139023d415e0a884db091a108c101505588223b8a829c04707f14126340859c93d714942d84439815610e2322c64508a1214e34f85b0906300f41f840b3a09220c405980b113d520c64188853016e2172828c0171f8d413e0108206a09b3f1c0304ffb80663fec030504b806e0fc2824c831117a02d446a5047895e1914355504587621b1a821c18300fd410676489b180860fc24cdc36306d20d5c4f148b39166263c45883491169263e459834d06a626424bfc97f12ca15444b048b39166263c1af899a885f2d0c5a6809515d910ae21589c3085a))) (q (ReplayFast.packedGroup 6 0x326c79083fb01fa3db43f287bf0f8209cc39f879118fe472c8f94199991200dc621804b09ca020c79083fb23a610c42e88fad236231fc09b8c33033606643f88bcd00c1474e22a8c23188603f479083fb03161e8c3d0873f0f1a1e6c7cd8edf0012326c8f987e504e631fa8b5c28f0a86319462f85dd07fe14d461c84c70316457642584150351352e6cb85dd0842352a62ac5cf23f6431c62a85cea13710844254c55884247d4425c3ff0bba455c3b045cf98c2364c2e78dd68fcb3c840ed8fa300be140c42545cf9aa604d48fb90c70b9e00dc3f2841518a93ee6129854300c20bd48304c558096020c79083fb175d1f9601b804b01063c841fd818b005a1f9467687610352125c3c78cb10e5e066c0cc80750fe2441413981da8fcb00b40a3807523a61cb22e7c28f0a861f9420a8417084a375c6a98de5198a378407e8c550ba2176c6f4869d080614d414584e108aa1d843ca87930f8a1ebc2e784891f461adc32f82ad0e2131562018535098e2ebe0c581a88fcb354c6eb802d198a051c03a872d0f5b1e343b0c4031f71131e26382af056a244c0d289a4898f272449282ad034a29320d4c4551eda3de47d54135a18e163409a81a90ec2107c2eb87ad18a230dc62a83e507fe14d427a90e50f461ea43d087c50f1a171c7d58807000e131c8a247ad811a350a3b0d09b18a506a612a804b04ce31942e9851318c2107c0d4808318be0ffc29a8c39006e076c11185710e3e1ea483d41db80c22ebc15e41a9883e144c2e982670516317c60d8c3907fe14d4017916b0fc61f943e2873f0f221eb43d48807216210c400481db035a06a405c4135806e431c09a8d970ba61d8420f915d18a230dc1ff907b0f42474e3c68fb8a2bb107c2e98a9f1a970ffc0468d4b22af1e448ab4a9f811a35123b0c5d30b1a314c6a38cbb1b5601b4213802b028e01d43f087350e5a143c3e2878d0ba616341f28535207a171c1f683fb23a504d62c690c700962a7c1118243046a094c8f385d30a2647e420f85a10faa1f643ef8e5d0f1a0bb43d687370ec2020c7a08135216230b460f90bd187942c61ff915c826b00b403a81e1026a002c858476185560acc3b08c5f23f702346a851f9a3f2479e8638a9f048608d42c6804b23ee107c2eb91f51846310c64483e523ce3d0404182ab05620acc48a81a5134d47de8638de2953f00dc2c9804b00c201941fd91f70ba6144c8fd8083179a039c830860301d60bd417983230a86067454f841f23221f743d49010953f144c1fd91fd187e308464284e10a6a115454a8a9f13fe13fc38283e705ae43446e651fd8a26174c2c6802d084e16843ea87df0f1a1cdc03a91fd1f7235c28fec1471f7233828fdc5130ba60a2c8fc841f23221f543ee879d0f5245ac872853509ea35428fcc5130ba61634630802d084e16843ef8737198a01d40a38d52a3ef378c63291f5811a355a47dc8fb1156077446146258c4a1ab20d7ce5f051e06ba8f9c02f02920b5c05c51f189ba47be22a8a9681d703ac23051d7809643cc72f828f23ad078e0a982d703c601d28f6c4e1026d44ae138912a84330a4410c413788aa06348888497026e1efc3e087510f22472c08f51eb80620bfc185906d055601ea8f4c5d31de5479e621875518652c0e6ad8df30bd241ea580cb0316020c32586cb0d16160c328f0c6b9155d25ae4b58aa30ad62a928dcc03523713eb62ee91e08ec317747d646b58d6a1d828f2c4d10d7231247b68c8ea3c7044c03051e18bc232926b5c6c7194a17846b551df8be632aa8eecc23217a310a8edd07d00d14766025829101060e8c1614d4b9a8a3ee46a551cf81f2121a8d6d1cf1b2d46660c891ac9d87185c761405d80ba46628ebc04b010606d41614fdfa1463f7a1e8c27307a104be040812ea3ab1f142e351b184e617fc8d851d3898e3eaa87bc04b010606d415e4cfba2b206440e484fd19f604bc309867b075621d43884cfb825e04a40b0833e87a317fc1e846a78d52463a34cc6990d4d32d66ee82671b2132be84d8de4826b32d40a38135195d32d667d813b19693abe30d8eae91730d8445c4bcd8096020c1618baf81ce11161948112829b05345e68ba6814b111405280d8870715b453b8a730ab2258a11cd0f7177a04ec5d740dd87060372118c23904620c323b5c193066e45fa04ec4a70ed610ec04e51d1892212aa8e7c2631ba143661318dcc8c8305ec1e782730d520e3c875864121b1473618382f502253ade1378eb6a20344046e651cb80123e6a5e6c14d02a62f3245fc361117d3f0619a909f0395113622684bf0d2a3f028e4c2730b6543fe0ac90ff238f1a2478351c5a1d61e2c2d751c38d722a72429c27310a547061318d9686ef0ddc06f51bf92de25d436d8954a1d317f48745105a20a37322c8c2d30b2146160c09184a37b051c03a51bb82ce3a4a1e8c3d1058946e616682d104011fbe1e887eea36f09a45f2414d828e05345d751b59ce619ac31f84bea36709ac0b78f93025146c61e882c0a273184430d8659227146be0c8812ea35b05840e1471782b20504698467d8cfa1c5c43a86130d9146ae36591ab0bce393a77ac3cf1de93b061c68ec1071144ee342913aa26b44d439a51ab8ba617547284aff8f6e12aa57ecaff15fa0c328d4c58d0baa16728d3c6c507153af60a98e2699e73af467951a5891a) (q (ReplayFast.packedGroup 6 0xbbe10680e70096375c22b841f0842107401b8c8b190e0ac4041906d1f1a0bbc03042b1809643cc1478e5f1f1601840ca82ab05620acc0e18d090391115e14c820d1bae317c2ee802f0096039c87990c708ae020c836818b032a064401b8b6b1f163e341fd91d721ee06dc12a87c920221e8c39780751d9e054c6968d23097a09cc350860288af00bc02580e721e60a3c72f803716d63e2c03083fb032a0aac15882b30386072409884d321ca1e8c39787b300ea32d42da84b30b323762177d1d721ee06dc5d7420d853214d4025820d0bba0bbc20a839d882e245a177c20d10960a62106cd93053214d4073804b006e15cc20a8417041a1774177876100c21e5483687c51e9908366628573082a00dc14c804b01ce08341778061109a41b2177c04b21e6397c147808303161f92106c299006e15cc6308417082a431c07381350a6a012c8798427084210941068f8b00c20654129906d05560ac41598640841b00bc02590f316d60fec29a819f00aa0a5407c805f1cbe475c106828f0ba2020c87b818b1f1a06dc460809f02763dac04d87570ea61cec3e287410f2217242e38651169602e47d5839d05aa115c17748c19a6a2ebc6984573853215cc4258cc48ae700dc14c857310963182447c2d7141d213614588008ae7012c07390f316d60fec29a90c71182020c1478e5f0a86018411182ab05620acc0e484d30c821774872888f0f521e8438f878d0ae611cc7d546418392067c02a8295109a44043208cae918b33ec2da484d909a269448989c901360e5418c85db0e761e241e048c18096039c87990c7026a06547c687f11f16397c8eb81b5051e0af442582550ba2343c6f285ff04e616ac2d48e7d1d3a41f46e6815305ae230445085651189343e2c685130b42338e3d687d4922f137422a87610f2a1e4c3e287c30b923c3426742998532431c6ed4299a18e365c48b804b01ce43cc863803716d604d41fd91f70532020c1478e5f00c20aac15882b3038607240988d0f19c63322687c421083a328464d8d09896616d2671cce318ca37c48d686418b6a190467dc69f09f9338e0178d0f18ca01d4396872f0f1a1e8c1f2918b08aa32e61fa85bb20210a6602590f3033e01540ca80f30fe23e2c72f91d7036a06dc147829905792ebe2d584bc85330a6436584e30d72180c3638e7d1582292c2d586e31585245e8638d97218e039c01b8135009643cc5b583fb122e32247198ce31a5e109c133802d0bae404409d919a922f0f9407380370b1a431c8fb841f026a31946648d0f04ce131e016918a8533137422a8a3712d20a644ed4135809643cc0c88083051e397c7c58061014e0ac41598cfa81cf039c09a9039218e245c5d78db31a9217746d78535098d2ebe48b85d30b1a039c09a8031218e222c12a8baf1b56351465c841f081213d407e84310f461e9476a879f0b42143c1f8843b0916152c2634baf826a245c07390c70a6a174c2638fb91a8d245e07390c71b2d039e5d78135207237748638135175e35cc2e9858d0096245c04180e71aa2222c13880310096018412182df0572174c66190611b95245e445827104aa00c402582ab055e0184073907d1aa238847fa8d091986372c0c682d7122d38866eb8dcb1bb2107c7794d73a07238fc719858d083e175c445825504e2338c6b98e2101fa3bcc71d8ff51a5e027c85e8fbd23e52ebe09a90c7175e472c29a903923a6131c6ac51d38bba37928e5c5d30a6a131c8b5cd531f73107c42544c7911600c402584c701063ee40738061056e0ae452681ab111d131e44582550062012c14782ab0a86018407384c6975f04d481c90c71be2431c5d78d569aff40443d187a110e6442c6bf8ff519f92ebe09a888b04e200c4863804b22d6020c79083fb01ce0184121823505720b7c7a080f3175e175c8e1cdcd236347b4699506181fa0b5c42d40e79d1e00c483080e705ea0bcc0ce8ff50246008c0e986290c2a142422883f0a2d709c4018804b05560abc03080eb20fa2ebc2eb8de29ba3107c83d4baf9ba2332422a82d7140104d609a8baf18bd45763308ab89ad70f440308c8f0a0639f4363866120e12ebe09a90c71ad6012c041818b18ca2ebc6304fad8bfe140a7bdc3ff22b935ae86381350516318463288018bba14d44258761082e20026a5c04b010600dc62181db08aa090c11a8f41186647743e3d1110eb31d643e34bcd9886012c14884f5006e11545e682b3188613d42da90e70d3e13fc6b54bcd87a2018465286c70a0603ac8e14a9f8096020c0c58037187e076c2018243046a06a47a08497185d04d609a8bcd153e36aa5e6c135218e352c6c98135826a47ec6eb41358b9e426c2e78bcd0269315624b81a8979b098c6e68d53198a03f42018caf0ec2138422a87931fb61ebc6858489090e198421d84411bd2378434e90d08b9f431c0ccd1f51bc504d662a8c4b18aa173c01b8135218e45ac0cc8f7b191630f4272804b187a307c041818b01fa2f3412182351e8230b404f90bd092e1d4c3a887410f7e47cc8f291b118f52f3660f804b010601840ed9061179a0c8c19882730bfe31ec2818c8f05ae19845054f7b8b9e431c09a8c550332012c8b5808303162ebe42584150fcb1d8422a84dd1ef5066e1ff884b082a2ebc0414199809645ac041818b006e32846118c43191213940cc8415083a) (ReplayFast.packedGroup 6 0x4be0738e650096091c21383fb04763f446bb82991c9a11542708f8304de14bc7ed801b1a6615c47ec410da3ee04bc22b410781ce3f4408681070096066401a8fdc825f47dc29a80e71cca3f4407c83fb0ec2115427087950f263f6c3e287af090e10ec7c181a7025d076e35090d0834f0954073823b006a012c6858de50b1a174c13485c91b9a0a2c01f813783b6020a097c0e71cca0fec27084551fa203e48fb87610f261ebc243843b0f1e3b543978fdb025e039c7c18cc51a163794106803f0b1a174c2d18de10d1a3732097c02b2379039e0738b5901ce195c32d865d009601541238137025e04d40d38b15163a115429a85dd10962a94551841f0cc22c7c2ff8b28834f039c5a4812f01ce01540258247026a108442580e70096091c5a94135833e196432b865b0cba0a545ba8b7b0a6a11545528aa90136198c33086bf0e762e143c483d9078228e2097c13701ce04bc09a8165962a012c1238b1d0bba14d44258b070cb6197420f8b1f08aa047c7d68aa2826f00dc025824701ce187c30e861106120c2c81c8e8f0a66074c4188023018e11447fa80ac826b04bc0738135011a2ce209ac12f0096039c2108247011a212c59d412f969e039e0258199025e039c6ef412f81ce012c1238037026a08d41218165025e105420f841d0eae0ffc0d387ad026e311c0bf8d82826f06340258247006e059427281371eda1efc3e087510f223e6c0048fcd02623a3c64f85c71905069e7fb8c9f194e112c2b88fca825f039c0258247006e04d411a824302ca04bc6ad804b048e344c22a83fd09ca44443df87c10f861d443c8879f0f4e3e6c1fa901100123f3409881a71d1e12242a88ca2825f039c0258247006e04d411a824302ca028c011850b025e3cb48518065021a03ac1fd8219041a020c27f818b1fee328c64f8c4708aa139408f8edf12d21f0c2aa82b18f4e10c20b2cc971c9e35ec8958e8f080613846e68165026e34da121c243026a08d407381af811a356a09ac0e7026a0ac4634804b21e606ba158c0e7199604d407382b11bce107c63490391be90e7627a80fd08621d1c8f942b18486039c158839c8f5b30d481c8d408eaf328c81c8e58873b137422a8d131ab60bbe3e390bc8563090c09a804b048e039c6348df320723a3c7fa83ff1bea04c46f78b031e3a1662121c0e71bcd04d607382431996039c6cd80e705de039c01b804b21e6091c09a8de71be6344c26e8455073a09541338dd31bea0f3c3ab818b01060a3c1588e5f00c2072487688c48eaf125c7c78f6a873b04ec015804b21e62dac1fd80750f921a9c397818b1bde1e8c0419011056217a46fa424381ce090c1ce46a782aa3b3c73b85988ae309cc3538fa30a050e760738d5a85df10846f34243811a379a073c04b01ce066601b8eec81cf012c0738033046a06640bf90392256090c747824711160aac098825507f60bbc1ce841f083a38f21cecddd1aa2175c83d87a30f663b548c8850f106210ec7bf8ef91b590bbe6b88e311c6a38cc6e684230b1a47a2121c0e7033205fc11a804b09fe3a3c123888b219a05941218083031603cc15583fb05de012c15583fb1d1e0594866903902fe0e7420f841d1b0234f48f68e28873b012c15583fb1d1e059412383e520720e744258d8719fa16342eb806f1afd0e7602582ab07f64334123903909ca0e7403784970ae2212c09b8e2a8ae30f942eb8dd1207a1e821cece8f02ca012c1239039073a212c69f439d80960aac1fd888b04aa175c6e887a31daa464428788311d123cb415c91f085df354c17791c285573a3c0198063019e436a121c28f05220aac7ef419981ce08d40cc8c5f01ce08d40cc91fb04850af60a085ce8487039c11a81991bad08d6019804b21e643bc3f487f104863e3489441998332039c02582350c8214d432885dd057a309c24b839d10950af60cc823501ce190432882bd1ef6212c0c6841d18610af60738199046a190432883ff0bba14d43fc82bd0a1e088c2b887ad0f9919466178c3f0806063462a46418096091c6218c93186613941fe8455031a04dc8888c7f0f7e1f043a887911f36002482c85c71935173e0169074846b08d42e78457a136354a11ac1990b9e012c123865101ce00cc02584ff0c8208d412987570142008c0e9862908b6115a3abc64100961fc423082910eae020a320c0e700963cb485180eb0c821d5e27f819d08ae0c042a146518332173c29a804b048e039c2258ee90ff241bc15e824300be171c32590650fe2118414880830746115443f81ab14710af63fc804b2146171c15e86418106188e14782911fbd0af60ce83a30102476475d82bc8b8f112c8c241998096091c07380330146008c285812f1e5a03ac106819909fe319422b8c3f188215ce20e884a8333012c12380e70066028c011850b025e3cb4075820d09fe066429a8457213635d422a84d51529115e29a811f89c2047a177cde1091a06a214cc421084a3912106c44b230a3f2a097c235048600cc02580a31e82020c097829100463a4c0e981670c460cfa08fc4551529039e02580e721e6047c0d7c031041a06bc030420d809643cc8f587f0823f0834661820d0532039c86382ef1b56177462884211b56012c879802b006e2dac09a83fb1a02404404f813b092e1e8c39787b30ea201d42cc811f196a36b40c582b10105)))) (q (q (ReplayFast.packedGroup 6 0x3ec0138de10d1a123486087b10f6a40f43a0800f01710c2e0d3804900ba40cc7478be902da3734013830b1a163c3c39e8e5d21c50c2e68190bd0ea61e448a541a79fc6012602481a718c10b5620983ea853301747eb424788263cd20d3c04900ba2fa40428d530093012402e82470532069c0498b8b173a14d42ee83ff1fae044420984f501fa21a4436886f04a641bc3018709108221ac2b28870834f0a64123804905aa0ff402e8eb7173e2e2c27a80fd083e175c21887a50f3e14a402181a707e10b560498299848e012402e8b8d1832010c2008299188614d4088841301fe0fb4837886c853301745c68eb7046a3112123c08d011208320e7c26b0fdd012602e8049039e351c5ee808518a5073e02e81cf178e02345c742438a1e41220e7c089012630da024c0490486073a0b2c41f1a0e1f5c0b242438126022461c42358bae107c117c40122ae452a110c047215d073e0e78d528433109435341cf809206be0428c608093073c0d7805d1792012402e8111011a2e2c5cd814b09e20ff407e821904422e7420985dd10d221bc2ff85048443148c2fe88530a0a2e8c2f0888884332e6c5c58441022206245ca8839106620d416b850508260f9c41785ff045d06be0e7821900ba2e2c5c6804902220ff407e81af04e61aa41028b9d082614d4436906f0b6d06be02e8b8b171a03f41fe811100922e5416b81af0826148c2fe8221045e10a442d422fa11e0b9c16f83210b12185417a8544844301745ca85fd0a462e2c5c68111044217847c48ba284430b5c0a480fd09ea0ff41ce8431111220ec42d80090f4212c4847878d10f2224c23283f68433073c046820d80ba2f22024c05d009208345c68b8b173e2b6456e8b9b09e2052c20f85d7005e0ff407e844108621e8c3d087a50f661cfc3c6879f095a129c05d80c109161a2c3418685091e002416a83f9100e153429d8722841b017410684210bae099c0468ba717a60ff42748ed91d9d0126024814d80ba2e42080c41f0bae0ff427a839d08620024809404980ba053402e820d00ba086413385d7084200b403683e500ba0a540468ae915ca0ff4110843b046a137422a90110f461e843d28ed50eba45143c684950f3e46442498f9b090e144428a860f0016012408080b10ed2077c3b0822e846b0ff45728ae904ce175c2c68347084200b4036849b07ca1d7c03a87e10d021cb439785110a2a3bf43d1867321ea10c485f84d30932463c5da4221811a0ff41f28221026204ec25c8bb523064342110cae515d2099c2eb858d068e1084016806d09361d7c03a87e10d021cb439785110a2a434477e87a3176a19cc87a916e829b0534106c08d17a905360a685d704ce083210cc08d174d0836016842100ea1cbc3d183fd20210816139852321d1073e02e8be8835f2154173852b0c9a0fa20d4c45522961ae43c987c30999066e1f2848d0eea452a0b2c423227504de29a85d3080e08a42898d8f20a504d6203804704521c94403412f905a41f4458411f863a08b2086c157020f1a3425640e78c8e0b9a02ec10716b2017408380e71fc631a40868107035d04366f38107820e2d240738107009604bc08f82471fc604345c3884b08422c7a086c0e70476043402587fb020e187c30d8611060a3e0c137852f1f3e11447c983cf0d5245641a288fe825f047c20f884b0096091c5a98106823f0434083804b00aa091c09a410d820e039c7f1810d162a2ce40468b74821b039c7e8823b020e0be4185811303523f8c0868b7f167a023458f410d820e039c7f18b4f04320592083c10700bb039c7e8804b0ff642a4879823b006a3994123805d04420a3c0e7906f0a7e3bd44a8410781ce08ec01a8fd10096043408f82471fc6041c6218c3d0a6a08346228f8304de14bc7e48205064a3f6428583d11892140c2718242820f039c7f1804b048e047c086823b006a3f4410681071912322c27a8f831f923f6419180d302260c0c6b541078096066408f810d026e04bc0cd8106826f039c0258247023e08ec01a8235053204dc11a828b1002047a14cc04b0336177429a828f055e0ab42a18a4d034a3dea11ac20d01ce3f8c0258199048e047c086823b1fa2328427a8f8304de3f246a58bcd1fb108360738fe3021a083462f4107820e039c7f18640841b047c7dc80e71fc6012c123810d18c9069e21d8455090d047e08680e7023e3f8c61f411f821a039c11d80351fa2012c0d382471fc632146498c950a6a3e0c137852f1f923a941028fd90a160f44281811e834f04340738fe3190a012c123810d01ce3f8c64981a7020e19420d3c04b048e04340738fe3192639942c68fd101f20fec11d80eb041a10540d3420d8096091c086819901ce3f8c64985350ba639942c68fd101f20fec27084550ec21e3c3ca87931daa1f143d785c9090e0a2c21d8a9f224e412a086c10d041a3542086c10d01ce3f4473283fb0476012c1238219041a08d2121c661156d08d6210884b01f2361c7c18fc908aa137421d8fd9090e0f443d78d8b0f4e43d210cc20d0096091c8b58d56841b0234086c10d1bad06a67c1826f0a5e034c00d412f81ce08ec311410d81ce3f4407c8e6507f608ec025810d082a105c12380eb025e115c0d3c7610f261ebc3ca87c508aa14d402584e10352121c244818b0876197c041904b051641bc2e485d112d5) (q (ReplayFast.packedGroup 6 0x82676490410c5e19341044747865646d2004c4e1092e063420191250e8e1efc004914694ab184c74f497b8a12074a433ca0d0692292241ec32b0cd906ae43381a5035620f24bcc55512f525de4bb8a5512f2152c4be4a558aca156456249eb8aca27aa4bbc56b0aa215744bb49eb83ba365a4f4c17d0501278e2eb8a60933321547ce8598909b027c2488027109915ee747888b06df05dc140435f86be15ec1b7836913e915ee1af89ab06da26421afc36306ce0d7c4cc43c3864242821dfc57b04a50ba61e182e9077d269636d8ac286b30dac1ac89e28dfb1bf4363498f9d6a075a4b5c6d70db626024a8ceab1b190d2e1a5836506ba27a23b1c7691d2e1d8c52943939066313c1c98c6c922f10ec2524913844a08ac6cb47698d6e1da2247c355091d23fe2f691aa91b70f9488548cb883e4642462c5f122e9230620f91929167023c79f48b1811e2f2a43fc5f1223921b62f8912090d7107476d4133804e04ca2a6c1770a991256021849485a3010c168465d87361972429c5ff10a503de02680f690d309bc4f5485b885e2df202bc02700ad2156202914a826b00a409a48339b9a20cc6028093012a02246b78dfd19023a448618fe31d1e38a46938da91d1604c4248802919be027c426c44110823f4c8b64841883a13a4862483390663a3c098805d1c4637f41f280971ade3a4474585b91c52337c693841d09d21664037849107fa11543d887b70e361e343d383f5086216ec71748339902023c02e8dfc905f00dc294824107de006c7ec8ef6905b135483c40d780d21f947d381f101ad066e202819a900f104478048018c5214ca3fdc3bb1ba91fc6314861508a11fbe73c90bb1e291fa61308d988fcb00647b3427784c209da3ebc10b02e6070a3e6c47310dd1f26330840314ed1f1e22a85eb152d1d9e2018fb287271d9c1c943ad87420eb40e447c18ec63a5c3d6c7630f591da63e08e970ec61da23e0c6d30db61b3c52a47ad8dce2b5a3b1c6ed0dae1d8a3b4c6d30d9a29423b1c6e315a91d7e17f862d08bd1d5e17983c5074e3b023aac2b322a51d4e0b484b88e8f3e6c7bc8f6c8e4b00dc051816908963f841bbc37721a11c8e287883084fb09f4821417d82fa1f4a35fc58d0846176479846a78c7e19b2345c031219d1a0e21290fc86ef060405183771f9d10ce21984608ce722cc4c7867311760d2c45e467386ba0d4446546638cc619cc52386db158119ce36c86f114ad198e37686eb0da6292a076c3072045031e0768123018e3dba033c0351f8e019a32ec677066519460b8872a8c8f18fc3354637808608f424a442f833210bc0448aec885f06645aa8637085d1906587809515b518de7c2862385f60bc417f82fd161918760198e7480fb05dc03e461b85ae24ea307c16321bd171e12580608a9b0b3c16682710a9916e60af872a8b231864316852908a220c22a6c3cf071115165a18259167d14ee364870e80b7016c02c8022894f148c2d7448b894e122c04b808f160914561af8934894f122c04b84a68a230d841a789e6894f122c288804b094d144604a8ae68917122c02e8b3501262bb2253c03d1dd9061e138818689330104225859085a30b44166852f0411125616882cd1fcd08ee11d91b88927236c1aa88ca891f18d431b448b966e024c577819980960662244c0d90646037a0d7c1af009201740468093172d0036003800d1df906be024805d035d04b6051833b0259041e0a8810688af1a846e643c189b6392a1a2c5291e6908b60468b96835f301c0428c84829b1d8c116404980ba05345e481af009200e47f8814d1ab2053411a8d52835f01740a68bc9035e02240a68d52835f30e40a6c04900ba06bc0a6817f007244ac4458ff704aa2fa41a28beb07fa13c420f85d707ca0f042188bbd226e1e821a2c0391fe201745f7414d835e0d14046814c8853000403a434580ba2fa40d7c1af009200e47f8912b012605fc21483451bc910a66f28dcd1d1e04c47fb83e508521a3468584ed00de124481e9036885305fc6f041af812606ba1fcd1d50f290fde29185fd23910c2e0c086a9089612fa080cee90ff214a4209404980920404185888b04ea3562185c10100ba2f2411a830a873b175c1174101861601240808428834f107443987a31db50406185805d01262eac02e80490616069c0808093073a0fdc20983f887ef0ff4819841f17da2f94747851304ca05b48c88bb90fb21f7404f87410f5247cc0d690e4873b024c20f85d70b1a0f9402e8ba9073a3a3c0b683f682030c2c02481010853024c445805d04ea2fba1fcc41f00ba3a3c44590db1d0204c412a843b0a1e46443ed87b71efe2faa080c049061604041fc827111150fe62eb8093083e163402e888b04aa2fac7798be48783107c2eb84f10d1a4674218439d80ba2f7c445825504e23bcc5ed410186160ff4024830b00ba040420f80930781040602e839d17560e74024810100ba0f062dc8bee8203012474780490616069c1ce85d70b1a40cc02e8295026205b41e087a31daa1cfc1fc802f0202027c44582550b42143c7408831002a10ec79d410182022ef21fcc58d07ca0fde3aa8bb68783175c83d439d81260c2a18ec4231de50c2e6a98cc5061601742028be88617069c024805d06163a3c445813104ea09c45f48de5063a0d162118de0863b37341f28d9305ae) (ReplayFast.packedGroup 6 0x75e08e888b00ba0bf417d82f105fe0c3c0eb8afd01122c6a0ebc30f023a222c02e8b5706362b6c5898221026e1e3c5848ed503ae143c465431b8c42047402e8b57062a0c6c199c08915e90c6e1ff89b2862b047402e8412861f222c5bc8b17084e2dc40ffc11d00ba2bdc5ab858d0ba2088409b878f16823b5479281d78086164415c9102823b047417e82f103ae04740ff857f03323a0432041ff85fa0bc42c281d7849607fc128411d8332047421785930c0e1904217859306dd04765a1811d03ae066457b41d7845608945bc8495168105e616682d30c3904765a1897d0c4e18641668b4d091610bc2c98607023a075c1a3830f03aa0c54144817902e21acc533831b14da1a34385870d03762cb416b893d1272120441f431b94ce24444ad4315859e0b34496892b06920d54488892e861f125459f41d783ae066404a8af283af122c0bb81990c81047621781d7023a0b262c68b5683af0b3c166834d114a24440eb835506b622820ebc2cf059a24d41b688a2823b151c36582cf059a04741648943126a228c37d870b0e0e1c344a7894b129a2524338863303ae12841a042c9823a10bc18783330592107c2e886810e0e1bd42d18813102212744ae42c9823a122c18783330a8e10bc2c986cb059e0b341c8831b062a075c3fa876d072e24bc4ad838b05910e5e1e986fb0cba262416489328637256418d86fb0ffe26bc4c343918e161c2426e89548667151c365877b0efe1fdc40281d706660c6e4ac870706350cce365870b0e1229bc4aa84e9091d0c6e3658959115a2614386848f094225c2187c6cb059a24dc45086fb0e161c1c3868941127a24fc49c8677073618c4250833315161a3a08ec48b033e1b2c16782cd0766047449a8391072e24fc33a83330ef21e141de831b127a1c2418743978e0a0c3e26e8938823b0ecc2a3848b033e10bc20f86cb0ba20c3c1cb8391077a1e1c3c187850ede1fdc3bb87d103ae047434086f50dfe168c40a8817130e12763ea90e120090476217841f0d960b3c166838b16da127424790df1032206c4578b2f023a336a24ec593093a19d485282c91da604fc44f449d9032206c457898519b61c2424e8972859318d416481d505010e5e1d985470916067c17e82fb05e20bfc16782cd11460e5c4a6838b0946127c5b444a3859e122c27d84dd1291127e167880d101e10bc20f85d105fe128424f84a3200e25244a287091d46252c2378946872f0c3c36586f50dfe253c4a5898f072d0d3616782cd14e20d3428a4a71859e0b34450834911451b26364871294df1c2c37f895a92230d1c17d82f1059e0b3437d87070e1a0f6c4c4894d127e25cc1a988af036213144884a6d859e0b3449b83551285299e16782cd1e160b3c166834f06c224d24bec60912f3164c4bbc42f16991646021913086df122c7458e911d1e222c2c8836e8c8319045878b6301122bba320c977011e19024bbcb17010e2bda4a8c1771d1d243e1fe84309217013c03244db89b6358a483c3010495240e367890c91fb062c44e461f8c3e114247cc9511167096c6254077806201da1d0c3a307422272458c0711162154c459918091d33594706808d18e922a60448c7284ef09dc4a848a7811635da1ccc08b011a382a165c39905951526453854911f9229e47488a70a9622a2474c5590aca23e244ec04b0105154e2a988b3116235822a9cc3b171a025461f44db89b6135c6b042d985b2154a44dcdcd02ae0514658489980f205640a28c2a8adf156c36f86cd121115b66198c7f028a326a2b4c14102b234ea2b1ccdd18fe0554713455f8cae1964387455b920e242c369890e8a9f153c1c1856d0aae15bc4be454f870615b4565855b1301045e0e0811685b30b642a78a750aba29ca2a9c55f0aa62b142b48ac68aa7155c2a98ac88abf29c4536855114dd153e2af856315951526481854f115913064bb8549159225e4563428f873e0cfa10ac215051e23a426588f6851f131426188ee842b226c44c84c11139014e029828f010503460298082818b03440624211842a08424d7c7770cb9207620f91128563009c220916c80f301e46ae82b117ea20747488e8f1d1637e4098815f199a3454013809f01fe110405d873d0f1a21546fb481d85622fd48008c6c85630ac4025881d006e01921c9c04b00c10ac66e68393048237ec1588c6d084237fc4258df687270e4c40ec2b118da373421084111bee37ec4258dfe87273734025803700c60ac463684211bee03ac6ff845507fa212c6fd8fbb05120e4c4d747e588aa26fa3acd1370faa232a158c0791aba3d146fc85b91a2a12447458ccd1d1e04c46fb8dcd08aa135c1fe88410f621edc3c6879b0f4e0fd4266886b0b7e37fa06bc0690fca3d0c06b407980f23ffc63640799b9a13d41588df91d1e05b468a881d1bee01e43ac9124903b37340498bf48b77176c3308ad285633734049808d17ea31b47478df702620ac42088dfb0b763fdc0048d148b7702346368ad91d1e04c46fb84f1083a333407e84411efe11547af42b1833e126c0498bf5011a31b456c8df71d1e04c4278841d1e26436c7408dff087615e427f8f7f103a299c3d887b70fce16ec1584ad987fa37da341c4eb0d0a1a0a55bc6851e0d01e60188ff500f205fc68a81311fe63332554c6671cf218ec2d742118422008a54fc5090045))) (q (ReplayFast.packedGroup 6 0x1c8e0e08e6c8cb3175c63c456b8cae1964388425185ee0c1c12843f387e638ca0f1c02f03c514160de850486bf17e41af44a382f6128a22cc41d08b1047e2b5811e8e430c4c765470b80ba2f92383c423156d045e194811686b30d941ac468f8db61a3a381c13f10991976015865c8dfb0e9437e46318c7618c237fc02b2315078e13181e28df700ac8bc46f5882220ba347c5d10f5919de0a58fc28ce3177485841078846041a0d7c19f035d197613491a086e3195c89c42f588463cc20fdc3e52289079612b81e483d70e7c18f837107b9077e17a8e8482431d4409041a38c9a0b9a008c01103bd04160f581fb0045038e07181a30209117e026845e8cab3fbc2434493985e308409f8c9086bf17b42f08e1c825f124c1a4836111a1037606e8dd506be22d445c812e8c8310d4228463f82a6173a312c6170c4918de248813f108118d622080ff081613a424346338be63722318c70305f518ae3158631138e1b4c4e246318db21bac4e9462b9396273c36a89c28c470e1c31146278846436c740843b0a1e45a42554623896a3dd2067c0cf1cb518862bb906e8a0b12c4282439581c60e543b9461d9b2e09bc72644d19f321342196c63f0c7a0fa2072c32d01ca016c08a41f183e241aa06bc03301ad18660dd8f088c1f0c9c15b83da8c1b3a842d846058eb61df2300c4bd0231167628580228a33011c7c345178a2e183428c4277891609dc633448b84ee23e206ec48b01b91646183824a8b0b12440a2826522d212a22a0c69f05ba09e483344bb84f216c224fc44b22f9125655c8abb0dc6291209dc4950276127c5dc44a389f6424224fc4a3027601740a98dcd16662cc424f814719f204c42a08d3909f6131c7d884ba8a9b18fc84144bb87a61a8427d86070975150636584a30276017468c81531b9a2ccc598849f028e33e409885411a6600dc7dd841120aa131c1f58d350a1e110c21382610bde34dc30486b91cd21f54025879d00c634ac22d8f490382115414f8a3a8a8b0a9c51d45418a8e1b2c251813b00ba00dc28a86611a3217d42a086cb1a6e182c8a08f4e8a83151c36584a3027604c40a38cf900ba00dc28a86611a3217d469584550a8a070c07985408a8b03ac2a0c60b15550ce619c838a8947017425145159cf242ec1f844c7806e104482a83eb0a36110c34c84bc8947128c210813b011e347c02580371a2e0ff422a84a11a3a104482a83eb00c60194752857f13c63482251c4210276023c2514195832a4322251cfbb1a3a345c250c84b1a41127e0aa813b1a6212545e0808f00ba346a24ec6b907f314d41fc8220892b022409d8d0a891f1aa435086048917122c4d586cd1351122e36b86d113a103764ea89ad0dc6274a06cc0dd01b10dde020844b06ed116620484e921c9103e29a906f15950ef620c859c853b05ac818411f841e0a7408f40cd819a41f21cdd1590322007404143978a6a365a158c09f05610e4612d80788707154c4588c7101262e4a1b7c11910610d9e1a68ee118890d360478d52868321547ce8f64866726d479b89628637107478f8430862f12347b2836709490c5622a84dd099d0c3e072811285ff10441a241879116061c74742fd875e1b0a17dc32b0cd10bae31f90ca81eb0c643a580f485a30c643b8876d0e4203d63c282eb020903be07a80ee859f3ae42da42c98d1a2302163c43b0e450aee445912d1d1d0ae60c186a9097907fe22a8419082e0ff426e81ff0f8613342de85c32022400c1fa41ff87fa115420b87930f4e32e20ebc1d7009e01348af41d780c6019411b8e5e82cb137c0b241a9847a006a022cb4300ba01120b2c405035101160228b4302ca0bf417d82f105fe2d340eb808915f9075e5a18b4d085e059431b81d704ce2cfa0ebcb4302ca2d3431b82b90916075c0ff82bb058e0cca15dc42f083e122c16682d300ea02240a182bb207e2bea163c72d085e107c16488da85772b8c09d8ae0857300940168aea8477115455541ff81122b8a0ebc2cf05a646ba022cb4303ae2bd420181ff1dda01147cd87910f4a2bdc217841f0bd240420ebc16503ae02245b841ff8c56151c17e85410c320bc4336811d0086093c209838283af1d7c315854705fa1504207861905e219b408e84550826297c530855114c505965a68b4702ca00dc01e8adb085e107c1ce8b2282cb0594311848b1dfe3a2c2a681d70c4e186421785930d662d4459f811d059a2d1459582d70d1a285a0ebc42f0bae2d5a0b2cfe3161504de3b487c114b104760eb813702ca047412a82d10a89075e09b8b4302ca04741308b5482cb0bf417d82f105fe0594586413792f204747708137167e047442d826716150596770811c826f04dc08e825504762bb209bcb4d05fa0bec17882ff1fc60224586411d92ee047409b8b4d00ba2d1c2008aec826f047409b85d116ae18040eb8b4d168e2d6c1f2816516a2107c245858d00ba0bf417d82f105fe0b341698e910c1e40fc0ff80891602125c271806f103907fe56d8aeb15c2131c57141d7823a18dc09bc11d00ba2d5c0eb8af716f22dc409b81ff1682109c7f18b1683af164c30186cb023a075c15782b90576188402e8b57061e3afc18a8341063614d431682ff08be122c0cf82c7145a258452f89d90caa116418b4341881a0ffc57a431b86662c4a187c62b0c3209b401e85331ea9) (q (ReplayFast.packedGroup 6 0x14660138518872b0c641ca456f8cbe15ba4e8c21919c126be0de806892bb070c86e81c691ef23dc0ac895c935302244d7495d828a30b249fc0350fd63b14828833100c124f682890a891ef31ec69181431c3d228e11f8f4b1ff9032649580c9114523d61068d7091c731bc49f8e0291a7022411c48c79352321238bc2fb118d0f061e084e311a514b655c871715750f0629683c11af9234e27384d91ae9231e75082c48ec70c9438844db89ea136a368cabd15761b4452242a185421d8a45fc6731b991c5e3668abc8ddb1c5c6e644458ee611122b1c563127a308c0ab8c9a892b125445f8abf0dda292245fc6e70dca1b7c52346f18de21b6452c48bd8d9e1b9452548bb8d9e1b94507434f91c622fc469412f825e22ec463834f11790a867758780853f213c4e58473137d0a5e14f82a505460a5c4eb429f8542263414f89a685430aa4150898a90cf373403c808f18fd1e063b4886714451da63b4836106aa28723b4c9e5069e27ba3b1c7631b9914462888a170692289a2b6c781011227422b4c56d0ad234940a18e268d1f1a3c6e647638e3201e46ea85f909c6125238bc7171922055c610471782b2054c674468f8e2e257464845a58cc63a6455c86d714890d6647a86d311ed0d2e1a585a506b227d41a88a20826f1da409b87630d1e1b7c52b434b87660d2c2d2452d89ca14b24eacdc90cc2384a3a7c0930e9d274e2798dc88f3b10743ce49d1811e2ff24c2c491028a26124e2c661155226ce27e8ab8935f023c5fb49ab811a08324d4cb97012a31ba4c7c0930419262664986611931261e07e848687a30f442c187108c6717dc319493384ae316a3c0cc75012a2e723bdc4fd14d11cc6246815706351ad62d78681126510fe39886b5087e2bc2398cb1916ce021c57c46b5812a023c56f443f81122c4221ec43f087a1e0231fc2191bc10796173864d0a56412a0f1c2d70c7e078c3bd8730817f00bc16b81e50d6a02fa4c2c41d0d1241dc4bc497da16a12fa4bcc4ef0be610c2458c03d219d154e45885530706024404b8b9892ef25dc04a808f171525de5d68089183925ce36b890892e3086465b4961812e08324aec145185d256e173864d0d4612fa4acc85517d1050609d81411961113601b810b02ea029422587f908b611324aac0ef08c1253e0bb8dcc862f135418b494d84b2364a008c73f0eba00424a5c94d1b9925264a4894b181525361dc91491ac1142e22a8a368983081c28584c0929725245fc822717b925264898e0d0452368240dc81b1c31251e0708fd6897714bc25d494582862ee24a1c2dd02e62a1a0f7c1ef01bd250677287d6927f056403c403f825a21ec01f493d99e6055475e484d8b6621342db44bb8d5212ea104c04304d605bc8d981290256148401080ab0676082249bd0b51f0524d63308aaa9267107426b91a4925f05cc06d492d8922456a495c019209d244685a8a96920f17742fb8c7891fb01745d0444d8a3a113247cc41f083a3272468cc5d095e00641f848b984e640b2457c44b1b3922b629185fd1f11229613f85b2914719342284197832e2272450c28b1139227e0c1872a909b1a7c305483f9bd6212c6f7482f9c2a3a1c6d1481b8bd2177470e44f189e20832008c02f02ae095c16b801104ae0b5c7b0481985e60b7a40bc05d175120561d381d68ce308846b6867090270e8479c4785821645847a342f58d1a468c17a46f59f760a1437a43bd877a0b1c08343bd8d1a0ef43c24759a3da34721dcc7591b920ee403c460f8742183a32cc5f10cb1203e02e872b22663e023fdc05d1b850b260b58e8e84cb099416447858d1a3c0a002c2d700091d661da87fa841b08343c28bcf00ba1d641068c3d011e357a406c3e71f11083640687850419203640684210eb220542a9808f1ad2175c1fe8813009600dc208880f00c9205640684210eb2154c0478d671ad23eec409c84b11d120462088e62901f41541f590b50afe3f92406c7591871201651c87c5053e1722296c4d71b09061678b8060815302a42964127824e06123ffd06b23b51fde04780788feb123418d47d18be2097c34686268f5b0ff443547598f0a08343ac479d891a135c25447598f3a1eb46a8841f0b261d6415d88071ab6212c6ab47599a9a3a3c44585931ab61d640b58281100e1f423acc5f107ca095401e8cf91aaa44dc3ac87a10a1e0fb41fd886a8f3b35646a6803d219e3a1c3d68fbb1d1e04c444582550fea05fc3948cf91ab635446a18d4f1aae32cc113809f05ae1e743c787608feb1eb46ad8d511f761f466ab85731aa91f0614588fc8f5b1e145e4479d8e7e1d747b045fb8bf63e223c3c7b50e8200123c2c7850efb1df46ad4785812a35323c1c2712085080e0ac82028eff1a3420f91670b451df60248d508643058c25f42e58c9a0c84172477b8e824452302cf631dc516163268eb285971a342c240c189aa38c205ec4b1095e0e3a002c0c1000a02f210fc08f0112363402e8bd883ef0c840fb864a82b7046c0ad86050595086e10d821f0045159e2b38e7b0a9d1de6015813b00e91dde1e98718872309941c8477385ee3c6220dc48d09aa106a182c2f9060a0f721cfc3270c1e07d4483436784be0d9a1bac67b073e0dd419f47719ba631a23b7c75f1c1a2314726475f90fe21b470c475b9c1a380429a8e108e97358c70191ed1a35) (ReplayFast.packedGroup 6 0x46e04086cb0a0602042ac86cb033e192424d811b0be645040dc81bf03822b4c56a8897121224a40a68a1903d628a41ad86750fee056a324c8e50101156645886cb0a061b2c47284bb023617cc8a0831115a609342ac856c8be70d742f94559930615642d7906f159d17ce2b686cb026e1b1c45c83011cf60f1c2078535149a1b8c56643c79352231a1a9c28d002a138c3658353078e0f7c2818374878f138c00a828d06a61b2c1e38e9109fa1b421e3c6cb046200dc3688aa906ba07040f4804b1dad0db613f85b086bb1b2c0cb813686a70d4c4588359841a023404b8c7886a71b2c03e82c311ca12ec0bd8aa904620c4409b83ab208a0e2c0e180e9097d0c4601b83c50372070444e818580960612118c311011e08c2188d18d18f10b0e3658abb01020dd4366805115710a3600a85f90bc2371a107c15306b1005627186cb002a083c268850305862af435c828c858700542f0828c841f005427186cb041e0b0c35c850301010b0e00a828d9f0a161a107c0150bc217cc36b90390c9102a636786d3157d014617d852b0b5d0056054829509c61b2c02886b90bc2083c7dd852309a22af425388e520321a8c25984af121223447c183e91d4e0b9c00a8a2906a62862107c0510bc21ae47c280a909c61b2c040820f1d724264569828d0db212bc54882c3038211ec44b42c38966242425786cb21322b4c16185ad0ddd0b0e4e7835d00e6198463f428d80a21ae42f086cb09c613f4040420f8d96083c127d141059e19a4137824e841f2b54472811b15a604dc1ea81bf038225e444b814d143216bc0e4c52f0c9505361b680b108f61984548844b19b9046e3658aa881031b2c55e91411d722072028cf8501520a5436586db00a23eec29184d101c2046c25388e520321a8c25984af05ce23441f883e91d4e005c00a8351010205344b981b9055a020a0a6c8d3184a04f461a4081a13e2574441808082373e1407087710a46151c27189c3157a2ac435d85af029a046c2d2414d852a0ab415b837b13be25bc504820f051a0c440ee814c82371b2c84f8e73066a0724197808181020b0a028c6db0152138c365811b00a23ae42d683c711ca12bc377d04b08260fa21e3c5ad04de1b2c5588aa91572198c15b837b12de27ac504405189c602a436d811b04de164c21786cb0da22aa412783d5078e06e415682b700ba020c0298543082601442a78b890619093e36581370d8e1d3418082f30586017412746d18d960dd48a08e830a590dd636586d082373e1436586ef1cc2233c47286a30966199c3b888b7057206e41bd8375122a04ac4ce83510235239636584fc8237046c69448cf9f0a39843b889c28e2f198465146ef8d9616c4297852b0e2e1dc44e586ef0d2d1b46368881d8cd21252373cc8306c6198452746db9f0a17cc36b8fbb18d202245f846d79946022402e8c1289a33ae425342bf903a269452440a989c61b2c13980a909a21b5c35c8503057d1b5e26882731116161e2c3808d011201745eb458791fa311a162ceb1058913461e790e70d9609cc16784d10a4643c42d88e7313c913461e78273058a439c36582cf127a233a15cc6cb0dae1a5a054c6cb0bc217cc26880a9040a0ae42c340a984e6222c05446499b12024c60945879b12023465140a98bc202a404688fc89a317840cf90e71f0a02a62f980a9188e36247dd8a1c81531b2c13982cf01521b9c36d84fd079e09cc2718ac30b4a1b2c162842d1d62161c48640a98d96138c27e80a8858304ec64f813f186902a63658273059e0f3c2d2865704e6164c217805d01520b14160842d04260cbc127858714550d6636588f306b223941758838831b125c0c684d087971b2c13982cf0d5243ac15f84b71586192436f881d15820f2c335460d9c92178c70542bf8d9624b455e83b31d721d3424a860d057d288e042805d181d271e16789c69443140c1dc42b98a060ae21dcc3df0772291247ec09311f928760448bd693cf012c4b5d0a903d124fe24684971a6122e675c85ae8d2f0b3c4e741978d8e1d340cb4231812a2e820f4c3a107b902a645c829104e60f3c162823100a216cc2da81e90d2e02a249eceb113c924b655e91411489246616b8a1886bb273c162835d14a50f0e016826321fd0d761ae83c31431239e4ab896b130518ce319892d143a3832467c2730b691bbe36689cc8dbb2af449184cb152d0d5e41d890508f6239a1a8c351116e265c1a9899c86a30d441b4835713cd0d4646783511185149629286dd048239cc7cb893c8dbb3ac449f4525806a14942d68ea11d8a1fac48c46d793961b5636b89a68cc7198c2d286d50dde1b7456946d58b4a198c52986d5149d287e1b18357143d28762f18e4e93eb0584095490d94d228ac36d8a6a8db309bc730435986b21bac36c890c89b3136472449e59dd613f42d24973920a25cc46c49e393be0a6c4b749d9896e06fc25f49798ade241248cc919215124ce53b8a7b0d9a29e2496c5db0bea3842319c5f90c66178470d46698d8e1b0417986130cd123e685d8f82903721b440d48bd883a25e237ac8070de9159e2a385668407108c101439f856e0e7a378c6e50de1207637388bc8e43098c4994319884624b2071c31901c5146620285188c73108447c451f8c721c82286c51f0a1903761c780dc8917164c24542cb88460b2a32fc5d71039))))) (q (q (q (ReplayFast.packedGroup 6 0x373467c84d506310cd60698305180e0d240bf83348693222c7478131181227a42118bb10b320bee17d87b0866b2f442708c0708aa00f45d882ef22850cbe12a825f129e434a182c0d317d2021c63042fb8f1a2562167c4fb02f60f4c350919703961c641988114858b040c07e8bb081a7034c403857b0492034a161c4551b5509262088e81100e00dc0258f130556018c11b824912f60c3a15fc4ff04dd0ae654988230b29034e208917701a5078e0a981e281a70ae406985d9192d0ae612780d30572109c2ec8037082236d472b8b83170200b415f810b19de08647248ee309f60fac287851b0a4e10ec221862f09461a4c6e690d70282078a15fc037082240a215cc0d30bb23c8a069c41122ee034a15bc63f19890a36724821919dd083e27d8a9683bb298444084831555034e12780d3006e1044025806301d6083c13d81dd1c71083e2088f05049e0a3413d820e851b38c413dc45504c70a0c4df40d3806e104413185290482418c2c5881121aa39ac828833101a60c3a13ac26118c109be6ba8e3109c247ba131c411006e098c794804b1e423b9c842889c84c7098c6ba83991921098e12784ff09aa096e14189c2849f096c1308c52841f32143f489d0840b0ccc74041eb850626d20eec4fb0946313c14489c3136a077423a89b883bb13ec2518289189e26d44e1847f08d2213c75289be836b110418d415b911625444038280829b201c15d411f8d66399c7ad411b850a2732054c8e500a3005436580511f761344054811b2032047c35c84a70d52053426f8abd111a178c5fc80ff19a1053636583350cc60ca41ee83030229047e028811b20321b2c26885231f7600546078cef09be03fc25386a90d4637342d9811f04f63e0c64b843b096a083a08fcdcd05ce053208dc6cb1dd602a4365805109a2005408d86b9157a183424680511f76005405486cb09a21ae455e85e317f20594700411b823602a4365805109a23eec00a8e11181e3dc408f8dcd1d860edc22d8e3708aa2a7454b8a370da6427c54c411f8d9609e41bf8db50cc60894739832f237d046e25380508153137c054801500a2129c35182051b9a406436584d10a463eec2a38593023609bc173814d0d722af45598a0f02b62b0433182b7055a25d44f081dd023e1d9428b415ba13e39cc52582f306921e2c512414d8d96303c6778db501fe0b5c42c8a0f14120cd43698a0a82373dc402840a98d963bac00a805101521ae436584d10a46046c559814d04e609bc6e6815b056e0dec4ba8a0f03ba364a0adc6cb0cc6292c31d908f0d5e283c33d8349144905367b98050815302a47b9411b90d216c41398dcd01521ae455e8ab315860afc36f8689056e2b046d88975211e077450740a984ea39240ad8c9680a31b2c02886330152020635c84df010102a60548051002a137c7278e110d9618cc16186a91b9a0edc522863122b902a636580510c6602a435c8eeb010102a636580510c66005472784d91389014600a8f8503d6046c35c805109be1aa46e686a30d963ae42c980810bb6324c054826f0b5a18743fc8ceb05ce223a054ce612382271a028c11b0d723e140f580150d9602a412786cb029a1b9437886eb00a22b5a054c6cb079602a41618dcd04de176c6cb84b70892112c85d8ceb05ce125416b9141141d046e7c281eb002a1b2c1318eb909be1aa46e686a31c9e1b2c08d826f0b5a36d43fc8cef05ce0b5c5028a090aba15845058eb11271046e7c28c97036a0ecc08d4263802a393c7c281eb0d9612dc87384490896373485d8cef0b5e137c330852f0586125455f8db505ce450416b88ba83d71b2c77581eb0d72005404085db1bc507ae00a86cb192e392426c815b059e02a40da86310c5607ac5118d7a83d739846da83cf21b106d636582c50cc5056e212827304de37341e18db482371aa46e68e611b6a098c3158631134502a62d8852b0d960b3c054837505f614b2054c5b10a561b2c167811b057e0bec054414d8d962b5437486e114a60144569411b8d960b3c2d882bf158614ac36f82fb158100563658015051a046c75c815b1f7606d40a682310d72239435490190d4612cc257897712123e0c54880b705ce28620dac15b0a463eec365811b1d720a3400a84e3157a1ae4118803d11163a3c41890cf0c4612d408c8171077208320adc6cb02b6140c0ad86cb02363ae4146801503d61ae415c8037036a239425984af1212412c2d6869700960c1452981c11dae07a2182c2a306c601e215cc015051a046c0ad81eb0d721b2c0a68eb90ada104c5418a7a83d71b2c0a68eb90b2610bc1188037036a239425984af0a2a3e0c82585ad03d60704182837b089a0ae41ab871700e6023c42789970162336215cc905142a272c1b48073190507ae15c897300e61b9c65141b58d5213f20adc6cb02363ae400a815b007a222c74790cf0b5a0fc425a8f752176198c1ef8e8b06dd056e271828d01021ae4365811b1d7200542c9842f04620d640ad81eb21322ae43318305036a1a541a984b908863fb44524353837612d4444847b151106d684c8ab91d723b0c22d86dd152e06d4239888883d71b2c75c8525009625ac331415b8d961a943338ab90cc60e041bf88f3138601cc38b414d829a16b4445414d807a0fc425784fc8237129c146801509c61b2c1a986b90102046c2818e9111c9) (q (ReplayFast.packedGroup 6 0x30c02c82c503b605b412a904b01ea38e471880c106c6123422380c9041e3732064c10b16ea2dc41e98943019208cc11f894081eb034c0618059058a076c0b6904b04aa115455080f50216017c844896d15560adc2b28c9281eb034c0618059058a076c0b6904b050a1154550817901ea31820bcc65b0cae0d6c5bd40f5868e11544408aa104aa01540cf82b7015e111c0b9894305ba05e40648a0111460c4c16d83c50eda03d451d420f990a080c3dc87dd0d7e38da0b6c3e70a6205b4107826104be32642518dcc841f0f9c14f85310a1e086c22a820f150a25b443e8aab054e11dc8c4421b9c72321427d84271d2a1f2c25b82d119c1083e22a821b11022a1473c8479041d0b4634091350ef105b60b6827b84ea26fc4dc8467109e042c22a836282db143c12a82d102160d8c13d816d06090d8e64289d11c610b460fe82550a1e01540cf83691cf219b41eb8363068e0b4422a836e85a322045428a011476147c05a82d086c737341b1845511022a145008a3b08f20d8454b870115590da612a836904360dbe6428e31043224bc67043699b9a086c1b1cc851c62030424691631de2080a14fc05f0b0607d414f8261043632120edc037216a118402683f1020b42d4229827503b60412162c05901a6093c19b82c505060bee4df82fb08aa38ca1acc4fb0d421dda162c05f049e0d6485382c486b72aac2a58aa286b3093c14183579372213c23389be866f00dc23080eb05ee0c1c02685c685f724c44df822705850a36719821b88aa2204555847b150905b621382fb0519039630b880080b33b8c06980c300b2039401b853100d203ac085887d066e05b4228843506ae086c649435784c20d5a0b6c53110fa00dc0b6854f1ca238cc27d845514c22aac23e8a9686af114418284350437153c10d8566866f00dc1f5427b8572115454240e5806e0d240758ee301a340740fa857904ea26d44e489cb137e155c1f940599dc6093c06983370c521854283845b00b2034443e854f04f638ca068c06900b30cdc284862901a600dc06183571dd20d2408480591cde039481d80ad032203421abc337006e030c1a4810b0fe20faa1a9c45519090d2601b9028866f034c01b8604860b391410c8cea858b0a0c14f42b999221104610419383260cdc4fa40cf884e108c64840c381a6030c067841321b610ec85a81ad058a17ac6bb8c0b057238ca162ca6104de0c147748111058a21ba182c4ff09c229a20d6ca831816101471940cf81a6231406180d3060a354c18783e707f642d4025888b1d1e00f406784490e5212c40c18dcd076a0d4c0d6806105de422476e832909820b0c51d41ad80be0d240d6881310c5033e02584ff09c20d24030896f054e2914067837d0ee50d2602f8889223e0c9c1be83a107b50c3e025888b007a3a041558f1300c63b9c0fa83071cdd0c164458e8f007a20c486d8d5307f6012c182872902fe060c6e683b50692018407583530652255c51d829b044e0b0c4eb81ed1e5e0c3a1a9d1b11c650d262c1805f073e28cc527847b10c50c1602584ff09c20c14030896f054e29141be832987421862182c05f1112447c1be839e85df144c4af42bf816227da06cc46f1125030e2a980d301b2030c85a844b057e324c61f8c85184217ac201845501fa298444083e72112017c5508aab0aca25b215fc08b1aa5076e22d86170c520afc29940c381b200dc069819900960c146498c99163232142f5845503b60bbc13a8f5d006e0fc408282bf137e3e540f681f52082008c0308693018612fa177cc93006e0fac1fd83f10a1e0d220edcc3f09c2321422a8c930bd630841778c2f0652097c0ed8dcc865330fc6428455184203f464983eb07f60fc428783531eba041415f89bf110207b40fa830f12da0ca42a24353990a0d266298227192e0c666dd8760860b00dc1f8850f01a6022c6bb88f51af6098421382fb99c639a215fc0eb08c20bdc077866d03da272c23d884e820b26e454281ed222d036606980d909fe42d408284d5057e324c3e38c84857f42d408284d509fe229c2f58a97011609be22a88f4820b39142f582be81b313fc01b80d305f6036426a810504de324c64285eb08aa2a2454b80eb08b61184444861705ee11ec3368ab884df012c130808b1aee23d42f5845513862a5c075843703ce3cb2082c0d909aa13fc127826f020a324a137c24f01b2135427f808b1aee04162f5825a81b3012c27f8e45192235d42f5826f04c213844e180eb08c210dc06c9065020a0a2217dc4ff05f613541828261011625c2182cc93184217ac2208a8885f713fc7228d7519d217ac13784e101fa03ac444416d9cf615e4485415f871222fa069c30501a60c640b68e910a5226c421d816d05f60d4c7478e8b0262057c1a443538a5226c421d816d05f600ec6e688550f1e1ecc6f08335891a108c26a835285f700ec6e68c07066a123421184d50d1a0bec252416d8a523c041fd816d0122354a15cc85508aa1e4c3d782b886a71a3425242b982061384243416d936242d421d8c0717a20f9422a82b900fe04046e68111176205248f680fd177e05b441b42b997a2138427f8c09152e123421182b886330c142bd8318869338c46708d2b08460ac47e98598866b3a446044319860a0cd404888f51a8e2154112878f0f2e1ecc1058519196e05fc0be8ff71aea) (ReplayFast.packedGroup 6 0x30742208659058b28ec85a8a32832b267c58887d721de03cc0ca90971475086607c882c837b01140de80c387a61a842b580c2837b00dc16781bd1c06086470984112052385c07585d7041d086620f82c4837b00dc16c841105fe40a407581bd1b3e333c1338218837b135c246806d07ca11541fe8a5d0cbe06f466c815511b90b66246806d083e21b416c83fb10d61e8c3d982db199e07ec66c42db82aa210216cc86d09ae123481480eb041e38147048409103e197a0dbc04b2052019481d8e71113a0c040db867c859f107c7828411059e380c168c2c51c250b3e2468f0507f60f4c3eb81910316107c436886b0f421e6c18a8d171c12050c2c6880884073ccc41641ef803636fa0e5cd9d08960b3a077c1730395030e27d817b098e030a069c01b1b9236fc1018dbf01a6316c0448be281a7034c27d8dbf18b625fc0f7886d12fe137407742cb89ba26f20f7c2ff08220a242154169806e1fe4392844b02d2028c0f742c789f61e640b1819122b207140e383d70e850a86015919e81a7034c6df82039356316a069cc5b054201e44bf80d301122fec246868d09ae080c3dc87dd11823002069c97f01a60a8403c8045082200dc17f8f0520520a243ff842b038206f40db83710ce6205444e40d38542316c03c8089058e2fec2b685e901a60ffc1e342c7883e1fec2f4840901a6380c162c84b1c2d0a8603c8e0b18e2033c246868d02b225fc15082c502b2123420884d50432080c66887bb02161cdc86a85cf1b410a86638897f00f2382c06782a11c190b165fc802500ea1ccc3db84d509510a860ac848d1c02135420182030f621eec3c6873708523e6a14fc5d31199034e346815901a509ee0b1819121f222747c890d684a3122c141891482f3122c141818b205645fc12886c5139e132c0bc4251831640ac27d89c3098605e621b89be82331dd442a406b938626d423f846908ea213c4df8ea51371013638c83a50e1d006e00d804d023205e410d8961006e094413d84111e5241541f5850f087642d4035808f195213ec327406b9916390c6d78ce5084201aa13dc0c11e22023c6548ca109f6137422a85f7152d094617f808f1952322c650887f09f6137422a8ca7152e14d422d846120362ad20bcc01b12c2006c026811902f2085c2bd422b8bee06d210bc807012e083426e887f1bda123474781312102222c01b820503ea076e0258061065206f48aa4179809a006c0478c66823f18e40478c8b1942212c6534119809a047c00d40118022046208fc09517dd04663d1886a80d7128c01681e31065013e23e89c2809b006c0bc8217009a3d144b0404d803625840bc821702b6006c4b081790036085c2bd8961007a107c2f88e8f1d1616e401d888b09ba0a7c287853103fa07d40ed87a308620fec86d806b00ca26bc034811904f61144336804f009a278c0dd811f068618b415091190619076e44582551d1e04c401d8e8b083e17c43d98ed504a208ac22081db19810a7e747813109ba17c420f8e8107f610c43d187b3106210ec7b2822a84f7184430f4251883e17c485c822b907e376210bc1790036085c10dce9112c1085e00d8961003605e410b857b0be23c0429483fb106210ec04a8e8f09ba04c43fa8bea842f05e400d8217012e15ec106421792c217c401d80951d1e04c45f584d7091a104c86d87d10876300c1fe831a840b3a04418843b07f60c6a0edd163058e0bd20bcc01b12c2076c00d8179011e0002005cc8f09f6321a000c5f1050609dc0008411136a0ff462f4001883e17c40f890110f461e843ae878d18be312c6328f9b044e144c005800103c105e600d81db011e0bfc102808f09ba0bfc20f85f118be05e44258c6482f332ac64f84fb094605e2107c3fd1fc908160f8800d891a00320f8c3fd08123222006c41f0be240443d0878d18be3e6c0068c6883db32ac27d8c9e83b7006c0478095172105e633280ef850a270a069c86b1e3a1e72061c4fb02f60f4c1ac854d1b39006e6f280d322ea006c5f480c301de006c069832f1bae378c1158407082608120b6c0ad042103be069801b02da03bc0218413035a2fa4115896304a240742308a6102f209841a9417994ee258c19982d9042e3a343e6416d8036030c069816d0af617ac077416d8036034c1268949018605b4197893112a20a020b6c0d300362524126824f050624c207acdb105ae33a2077cc0b010e324a00dc0d3118a006a060d0b508b60394825405988c20bdc219401b806e030c069801b1d1e3a2c2dc8f4502ee222c6e680590182375c07788310232047c22a8aad0d1a3782077c53103ea378c201845514c225b41f382a7147606fc0dd883d08c5030685a8461106207b407740599b9a01640b688310232399c07a82c308aa38cc71880c11a56144c165416d9b9a143c32180f50586115471880c1059634aa07acdcd155a1a347228db119d2089c16b896d03e22802064c03721b61fc43024059a16a116c07288308037030c0698059058a076c0b6801b2096032407a84551c72321427d8261138611ac23689cb2112213a07acaa1137e166c130825f155a115c64c40c98186006c14284a31bd1006e06980c300b20b140ed816d019209ec07a8c8504c226fc1b1810b109e11cc4e583251d36006a07ac43b019e0f9422a8825154226fc2cb859b04c2106c64840c981a6))) (q (ReplayFast.packedGroup 6 0x3d143288e871f7607941678de71bae33146f185df0a6a284400fc2d71b25002e04c80e301863eec00f800b1b9231d44cf84fb0d3a241c26e81a68017126c7dd81bb0bca07b46448c8f00161a7426e840903df12dc4068a6883db17947dd84dd08aa07fc0f6853510961d8420a87950f261f143e185c90f82133a0f6cca509f61a740d341bb893632ac65181ed191a137422a869d0bee069e48884b6803f038c06180991f76007c07bcc7518f231cc2b98c6e803f03dc061809901c63eec0e58c5f0bca3eec01b82cf08aa069c29a82e91546007c4aa41a783fe115426e83fd0bca308c64d81bb0882069c85a8820839732ac6128ca3193e323426e840908aa11042fb848d10d60c6c39887a50582320c3cf83d30432466207bc09900b2042c06180e30b2610bc7dd81bb0bee03dc0e58c8709ba102420e848d08b21e8c3d487a10f661c7c7828f2d0f32088c1298c2d00de07bc1018f150a1e15d4232847310f1080e21d83e70d6907be4138aa31d9a170c38d41cb8bee14d422a8aa304a63cb207bc10b015e01545938cab164a2c8464f8c8d09ba1024246886b08aa1e843cd804b1e5a0c54129818b040603dc041813104263bbc0e141bb9946322464d85e509ba07c40e540e398c2030e04c8593018610bc071808f03763722071c0c301323eec04780e300da068420481ef1c06333c704848d08b23c7416d41ef8842212c66c8e1709ba1154220848d05b605543d887b506361e343cf83f50aa21212071c09900b2030c0478dc9084201b47dd81a1081207bc7018e0909ba123422c87a30f66038c7c185410876238c7b240e39c1211643d1872f0bba2d7c5ae810b015e108402a8d9f1e5a1e641298d1702860af418d80e300f2119c0b9883a83df0264061808f1f7601b40d08421037f212c6e341a19c36384c70280c789ba07ba061c099037e030c6e48b430375030e04c81bf054a0bd40cc80c719c238e427d869d018612dc13d8dcd087604ec6958f89013e143c29780bf1b55031e02582e10bbe0a9401b8fbb08aa100c6628de90a6a13ec34e81a121ae03cc09d84b7154623b4063859c85eb02647dd8b791ca206ee0618fa11f1214bc13f41b7a05206ec0db42e1854a3eec72b8e4f170233bc27d869d018612dc86b8dcd087604ec69b8f89013e143c29780bf1b690a963fc810b1f7e112c24c81750a56113406d82f90cae2e141ac82e0837f01b404c8fbb037e38447058e0d084a123426a82a519a2055422087671c010a967088fbb1c1a1d6c700805907ca11543b0878f0f261c743e184cd0b7a1714551821d13b906fe04c8fbb006e06fc1678de70096375c15282f51c890a9604c81bf1bae3eec6f3804b006e0b3c15282f58bbe0ba622a853515460b160758461126e018417b8590854b3944719830519d6115412e82a308820a946e683d305890b3e837853f0fe20fc20dfc099021601647dd8de71e5a1e64129893f037e391471885df0a6a115455141bf9f76042c796825304463c141fd8799033202bc02a842509aa06fc7198d2b16de2dcc5ba85df0286038c16782d91b563e0c297850d10f616bc3488e38859f1cd4399871f0f6e3d9421d84651e563c52071ca9711022a8c476853701c506fe26a842507ca11540df85df1a66050c167872d0f623d9421d8f831b2e0b66016825900e90b3e3cd9173221506fe54b88811546194c29e853516ee34cc0a188ed01c706cc0df80e280b342d47c1805884072a5c551888111da06cc0df853901c7248451d83950e92038a0f7c45507fa07fc0d341cb88aa07fc41281a787ca12340d388730f1e1efc1fa85bf09990686041828b043a2ad449284c5098617343fe8faa809b013429d4195879206c478b80828133026400d8dc482bb38644258e1c82b7335c3818d1e81af383c63b842100da381c1f28bff01ae347c70e81ff109642cc70c87b1082218dc7828cd681af0f94246842100da064470e815d03fe335c85987b105b5026600d809901ae07bc0ad8e8f030601e401e8729041a024c0ca874f02e22eea0cac20d1d1e060c03c817f007a1ca420f814d061e0fec0c685e91ba21e8c3d087510f3645c48c384a0831b1d64702417187fa47b20adc1ef0132035c00d8dc909b613fc106809317c6083420f888b1d1e092418783fb02b605c403c816b06fa0e1c38a86b710da44bc0d0882b1052063422a8d1682e305c42f48dd103421e8c3d9905708aa380a0b8ce131c0a335482b845501fa080a0adc249061e0fec106817d1fee01e43a590570f6e1e9c4368dd081af026400d80d71d22370206bc01b013236fc26b848d083e035c4a88e8f111601e409882550d1a12a43dc87b10fba1e3446088551c11035e5f18dbf091a254403c868d1d1e04c4445825501a6135c20f84a90f6e1e9c435815b10d9034e1fd842d0c4d01de0b8810b01ae01da04cc01b1b92034c0f78099032a30ec272841f18de267c1fe8659202206843d087a509fe1e6c3cf86a1230e30ac1bb90d1183a10ec4c341a1952e03ac07988890342248a0cac099135607ba04cc09903de107c00d8195172606f66378659045d065604c81ef01a6006c6e481cb00da02241e38bfb09ba0f941fe848d0cbe08c204cc01b1b92034c0f781bd008a02640618c72813307bc00d8dc901a606f402a83d3033e0d1c022899f01321cec3c482e9032a) (q (ReplayFast.packedGroup 6 0x2b673e8f971cfe39e4826406b93ce2942033c2410a521eac2c58f9705d6019a000c57b0001013e20f877f083241dc21840018016000405785ed00d600dc3658c6f133e00bc208804f18e901ae00580af0bda000401b86cb015a01ac6cf40ad81d2002c05785ed000200dc3658267005a13cc025812d08223ca482a83eb205201942878197088604241758223046e02b43408137038214b2056c04b0b3e1f6417681e1039a008c056917b0322446c44e412d8bda099c060826308aa36f2074c00b015e17b420f80010d96274c0968c4d18e631bc48787a30f663b5424586850bda107c01b80e90b3e168c63a850f0832104448b83ee825b02bc000800b0d96274c036812d1b46367c1fe83e5091a197c6d3412d801602bc2f680010d96274c13384fd04b503a61ff8218815f000400580e90002380401b800b0d9602bc2088e0d0163145433080c1047502be05880011c0231c42138da1005a099c01b8ee91dc60fac668850f0876078c6e6812d0ef21dac057412d816200046d08c71005a3b8c2878ee919a2109c01b83eb0876078c6e6817b1c02099c00586cb0e6a1cb43ee879b0b3e1684340841903ba25f426f8455099a1b3455540b18002002c05880e98baa3842058c0011b4231c47008e0b00161a1413380370d9609ec05880af08223834289859f0fb61f7c3db87370d063b3c68c8cd1021604b2057cb671686002c0eb80ae8163002c70584eb0d960c0c0e28e00815f1b2c70690870f9101ae22a802f0822365c027c515018224d2017c3eb216a083a000c02f0002023c017c00b0bde00dc365804f082214540178c531926262405782db07ce017c0f5402f809e104401b800b0d9614542f7824f0406002c2f7804f082200bc6f0806b00be043c058817b021600dc36580e907e2039475681f305c238cc675845514022a1405b88ec81d3002c2f7804f082200bc6f0806b00be043c058817b021600dc365851507ce03a405788fb19d604ec0c8817904a102c612785ef0d96373414483b712620a6c4d3914d131901ae0278411006e002c365802f1bc214542f7824f00d605ec0f580b10407365c3308283139507ae365851507e2039406cc45b051a19844498a8f08ce2aaa058c411006e1b2c28a85ef07ce112c0578e3319d6012c03090b505ca11544408a01016223b2057c6610a262b22035c24f0bde37341448687109e272c4e6848108f6270c25789b8809f093c00585ef009e07aa034ceeb0ef5013e017800b0bde00dc0358b17163232441f5804f00d203a40578c9308063212057c17b006e0fac221822b1dc501a601b83eb08863b8c034800a80d700dc10183eb01b2002c12780af009e1b2c175817b0bde065c12984af00d60a5e1bf866284a725e409b813b0382435a115c51b098e3d640eb869903820ce206cc203001600dc1f585ef08863b8c034c6cb00c601a422f8ea101b107760bd80370cae14547cb864705e20f342638283017903660ee847101b1013e12785ef1b9a0a2402783b70d0e273484f89a6840700bc00585ef0d960d240848e311dd6071627e846123dd02be017800b0bde02bc774803707d61b2c67090b519de065c115404f9b9a0a2434389cd139612bc02740af9e0a33a2017c24f001617bc21181c5005e0fec101402f838a02bc00586850936093c2f786cb04a60ae4275802f14f2296c8238a68805f002c3428423038a0a9407c824f04a6126c05782b909d6314c01782bf0bde09ec58c8b17006e321414b840303ae324a15fc0af0936124c61784ad013e3f5214bc3c502c20a0c3ab8296854b071400585ef049e126c13d84230d0a0afc152820388220ba42208202854b21bc4da82a514f1094e21185ef04063b3c21d873520c61f742878f68838b002c2f786cb058207140858cbb09d6094c208805f19d60b8633082da84a7126c00585ef0d961dea0e2c2c1001617bc127849b04f6071465d8349082233ac113866105c10716342849b049e17bc27581730d9613f455d81c51386038c1d1825285d3093c2f786cb18a6324c4c4822705c3144c2ba87cf1ed10b6e11382ef1cf22602160c49b001617bc36582bf021613ac0758ce109fa47ba15fc3fb06910a961c38385057e238213dc6cb1b9a1a1c109c289042501de6d28f451c2a1b2c41986b100ee1a2466b87ff05ae27e210cc5130431094e3658fc120ba1b0c331422b88aa478210cc5ed0d0a453c45e42138d622732101c1550d0a3b3c37d873308322bfa096c173014604b477584fd1f6a1aac55d41ed8daa273a0edc0d30812124468e413fa2463b8a077c4e90882124409f831a81c7042c07740c38bbe1dba005c0c30132002c7a280e31b8206ee7dd8dc71b7a06de20e81b59096370a0caccd919aa212c66740e38132030c0058f45006219447dd82cf01c637bc6ec85e500960ba46f540e39f7619440188e870e5605dc07181950376375426b848d0bca04c40db83fb036906ee2f281bb1bb610240d341bb8bca0ff40d3c441034d0656661841d10963322071cfbb0e5605dc09880e3032a3894716848d09ae0ff41154195832a377a0d3c4e90e6106566f983fd09d211042fb873081c710747dd803100f61cac0bb81310ca23a1c6738cf719ea123426b845507fa17dc1028ecd0a5616b435b804b036e076c80f81950e21030e6df809900161cac0bb8dcd0062) (ReplayFast.packedGroup 6 0x2b403b40af806e0b12056c08f10d61e843c680ad0ac6055c3b08c1e815b21ac3d187b3083a02b44258599183d02b62cc8c228153003400086070c1643bc02c83bf0152023c641807718f615cc63f40a9a1de0efc78283fb00b21e642e8808f00ee135c435848d0f421e340398f8308760c6c47b81450ad21d8461a40738ba21e6478283fb21de042c01b827f00e6227419e818b10d612343d0879b01520c5447b40a990d61e8c3d9848d09ae0c6c3ce843b0d020fc40fb80db03620d2a03bc5d1190e327c64d84dd08aa1d8429a81ff152a1e543868804801b37340068c6104ba0ada035c04b006e40a40328ee307d63df4737852b0c820842006c7990d1e3784630800121de0efc30380590f32042c305804b023a10940358f8321521434119843b088e113c03b862f001a3b9434886f9113a446c33f407797062dec3b38b7480d7123400086070c1600dc13f8073113a0cf40358f7710e901ae0c58dcd00d610ec1f884630b4e07dc38681b3025d01ce78b82f30ea901ae21284d51eca1ec43dd879b0e6e133c2e782c280d31a34274804e80cf125c68d403b8d722992017c2e7211e0b7c18f86130d9100368778233009642a4772889d075a0a4a005c70520fd0006000800b002a000400586cb1f7600347c188f90096065c85480a9097607a41ae84af0cc50036000800b0d963eec3198037015214540068197005e1aa409b831100a100be0cc86cb032e3eec01b85151f5237347dd8b7b1b2e113435c81e5123233aa006c0011f76002c3658633006e145471b8e4f0cc2115419b8aaa800300040068e0f0016381c01d8f4518ee10840ae803708220d7c017403b800200347078e0700161b2c70a84ef0076035c03383fd0b72254470c8d1f130a20ca01dc00b000200347078e1509de381c1fe80d70b72254468f883300ee26142088e18801b00ec01b800b0d9601a417f85151e8a00342fc8001011e065c84e8ad30d72329a034c03b1e8a00340008f1100763d14005800d0bf2000401b86cb011e115401784110a2a42740608aaa807700340008069042e00ea034c57b0077002c00685f900021b2c0478c8b07fa047c2088068801b002c7638001006e002c365800d05fe393428a8661032e2b4c35c8e52801b00040068f4516fe216c01b800b0d9600ec0bd806b08223ca426381d720aa0fac25782f3078a077409b8ead234d01ae0008e35006e002c36580b11c9900ee000800d1e8a32546d9825916fe216c01b800b0d9620cc14483b7134e077c02581e907420bdc1938f3d08c20bea006c00100161b2c723800d1d1e254441986b10d120edc5288ed100d500360008e47006e002c365800d00ce13ac7268661015a00ea006c001192a391c5bf885b006e002c3658db304b20034039841103ae0bcc1e280af0c8e19ac31e9062815f002c365812c80e7002c0008e4709d61b2c72682270cc200ec73e8f971cfe42ec7fd893b1086259c05a8cec8077002c36589b2801b1b2c41986890425000601b800b0d9600040068f451d1e16e401d8807111602b409886b104aa01cc03c86871b7e17b44e98ad113aa076c0274073800200347a2800b0d9600ec3588037100e02b42f784df00e61a1434380d11c4d01ce00586cb015d01ae2758aba801b01ac006803700161b2c00082ff0a2a3d7407485ed0096065c27990a9020a01cc34081370a5a0e8406c407385fe00dc36585150bda07140bd84f3032e01cc08d41c58d96065c70286611e9e3822039c17b09e617b420f80370d960bfc28a890f0f463b5403981798cc2370a039c905157212bc1f8850f0b3e46a40398c7882372b444be81370a5a2ab40e08473112904162f6841f006e1b2c03c81e90d0e04dc2d286ad096612bc33d897307d60fc450f83fb0a1e4542074c06b006e002c365800105fe145470685e70cc2065c56986b91c2101ae035841f00020bfc0478c5f18ca212c634406b8016003401b86cb00020bfc28a806b0d021a1c6e6817b097a012c0cb8137078a03660e081b900c22274119829280d701ac00585ef001a00dc365800105fe1454074819701b2262456986b9192d0366365819700960bfc01b851501b217bc130811b095e0fc428781050b3e1f6c3de8179038a0dfc0e08356838b1b2c0cb817b12e607b40bd83790f0a45ec09d866119d505e64e586f306fe07d415388e682370a5c4e140e98016000400682ff006e1b2c28a806b01b2134c0cb866306fe09d431540d982f617bc365897d155a046c55d8197026e2b540dc84cb124d01ae000800d05fe00dc00586cb0a2a17bc0358f5d0d5a19e433d86251b9a0edc12f80e901b2012c8bd90a903d2198c4d384b3095e1e140a088d881b31b2c4c48ab9149e12bc0e080d880d7002c6e683b70d9601aa074cdcd04be003401b800b0d96000417f85151eba134c07486ad0cf20a1431540e9801617bc074411b89a612f2068c66113650036005800d0d96000403380d10bda00dc05689d309fa2ae44148661034103466df800d80161b2c000806701a2023c0f8800d18c5019e208806681d3199408d40d1801603443428de081a3002c2f786cb01d20344208909904ea3bac27e89c320ba04b60cb89e481a3002c00080e90bde00dc365806704ea012c8148f0500ca3bac27e80eb138603440f383ef086a1912074c5ef0d963bac057c4fd1575)))) (q (q (ReplayFast.packedGroup 6 0xa67f18e8b0052430c7478131111609c412a8def1bb2331c6868dcf07ca100402382d701fe01bc04f805701721d1439e87dd08ba076446540939d22263a014c029004e32f202cc2d71089005e00f8089016a031c4c78017128e315c2c9805910aa1e5c10580930826328c77482290a323092049c8ad0bfa0054655401781b2011c200894701c6104c00b839b058e07fc1458093100614d4632401781c610040ff8c650bba0fe435c801718b2137405840178bba100429a9073051608843c987c31dd204d411486710a1e0fb400b8083031603a407f8c1681d3125c18a40e3915a17f400a8c6a81b3251c62880d9191208a42ee840d08263ba460f80ff09ba02c4647866101c60cb433340e392ca21c4076902e81b322b42fe8015191d031e0638c6881af215422a865481a3058c8ac8191031e46cc495905f0b0a070a063cc670bae107c1178c5e813b107c04e87dd0f521fcc74a409d82ea027205ac08918c502c634e85ff09f607ba057c17b04d63bec1e7919720be06a204ec44b0ff2090c25f40938ba2024c2ee91de8127005465240698756266c34f838c80af027c09e82d700ad019e2258752803f019c5f18067015e024c4458e8f041a095409881771d16430c03c80b10802007c04e815b0bae01a200fce8f21863a2c098809d083a06dc291801f106102c68618e8b199e1c0c68b40af878e022411880af016230aa057c3c70aa60224200899f20421e4c3d787990c6a307204eccd90e063482033c067015e2f9c44582710e1609547c2841d17de02745f840b180de031a04ec5d7013a1eb2057cbe717222fc403680c6813b1e8c76a913d17dd01de139869f0bfe1d8c1c7406780ee019a04dcfd3027101de04d80770bae1074117409b811201dc62f888b04e209547f185d71b22026c3ee87a9081621aa04dc5d70b1a10742d08265216d01de04480770092026c7c290c3083a34440ff806f0335026e024809b07ca107424681ff185201bc08c409b808e10047cd84550f261ebc3cc8635183501de0448c5f1f0a3772035c0411e2a0fac291841280cf263c0448c691d16430c6898703199501666468f851c81007e21d8340801b052c3c381068017012c307832900c1001e12e825f192900060038001082200dc02590ac800f002c000860b0946016400f800d0016000430586cb12a200dc2e88067059e03dc0e5804b015e01dc62f8951083a07c443587a10f1a07fc7cd80070fcd0166000860b001622bc005801f001a254407b800d0016254400f80670002182c02c81f107a6174487780e30fae0efc269818b00ee107421887a10f36465462f40678c0e000200fc00b0002182c2518067003e0004305800b0c0e003421085d1032a01ac1fd809d1c06055404d409d80da068403583fb006e0b3c21081950ba20b440aa809d07a604740c88161233222740e3805f032643e47a8870905260cec055854906123fb204ec421032a04ec04d40678002002c305801f001a10841e985d11e0a1e6407187d707f6134c0c584310f421e6c6de8315091a019a039cd0501de32fa00fc08f001b002c4a88c611b7e002c000860b094600340008607001614bc13c884c801b3784000800b0c160f4c01b800d129a342c15b8143084a1234085817301c61f5c269818b003e0b646c9401f8286109439687331cba1edc04e400d8f32253415b400b806e0004025801f001a000430584fb0016181c34e90d7016201cc6de8037009603040578f45016a31e463a899f0a6a137454a40c1a0de150c2ce83f1060e3dba05ac421037e370a039c0b1001a000430584fb0c0e012c0578f4500e63c6c0478867190614d480a8455152a0efc10e89690536276a039c0b1001a3d14039808f18bd01ce000800d1e8a181c30584fb0d3a435c05880730016023c60d8f5d009642a417180af016a31a461484dd08aa1d8409e849713fa2a6c3c78355024102d6058808f001a3d14632407389f61a7486b800b1e8a00dc0f28073016a023c6448c1f18a2137412b822705ae264c49c85a9077e0fc45028a07214e152c50540b59e8a13ec02580af011e09fc6258257059502c66df8dcd001a000430584fb0c0e1a7486b800b1e8a17446308dd702823314015825d1bc6379c29a8d0b0ec2125c3c787950e5e1d443e280751ed6105c0c588a10b9101ce0258037205201941f58e710212110c0b6400b89f6042c0ba800b093d003602580370002003400fc411215900360258037000217443038593015e003403c801f00e60b3c03583fb01623a1c0f281bb1c0620bc6699069015902c60588079083a069c0ca409b8882026a039ce8b00e602c670b8c731c06426c70940739e0a0fec3cc8e8b0ba222640398f830876026e26b87f480e73a2c0398078803f012c0008607015e182c2e8819f00aa2d945b08e0b1c1a1d6c7008e11091a135422a87610f1e1e543c987b30f8a1f0c26784cd03161af444e828b043a172454a84170b1e1c3404d8a390e7210f418b400d8096000430380af006e17440068e8f1d163a1c7c08131059e07942d4801f016202a46e740b1815237bc6638dd91bd614d46ca80ad85ae11544ff40a989ae1234102401f9b9a375c66284551bce378c29a801f13fd003602580010c0e02bc305800d015201ac1fd80ad011e320c63d8c7f0ae631f2056c037059e1b2c2e8808f0396) (q (ReplayFast.packedGroup 6 0x4465841458022342a09fc0111a6d04f60088d02825f0044698412d802234e2090c011177d047e0088d2a823b004468c411b80223832086c0111aed042e0088e50821300445f44107802236fa082c0111bc103de0088dd681df00446f140ed802237a2074c0111aa5038e0088de681b3004471b40d380223382068c011180d03260088daa818f004471940bd8022321205cc0111c6102d60088e008163004471c40af80223022054c011182102760088bf8812f00446d04095802236da049c0111a8d02360088d9280ff0044629407d802236d203cc01118e101ce0088c9280c703fc02b4053802200046b0404f8e1a182a014c4410219003622082d701fa0032008c07300c6014c00880730052013c01b807d04fa01e203ec0110002023203cc0110002083404b8e0900f231e41fe8ff523da3482029c07300c601f40088073000200a4027805300fe02368848c7880fb01cc008808d05fe181c000820d012e206c03e408d80e6014c031c011000226aa029c01100e60004027820d0052025c15d8c78805300440278037005201cc000820d012e0234029827d18b5014e029801100e60004106808d012e00a47dd804f00c63df47c18e871f7e0fec21d88e9183a13d407e899f0caa1d82031c053002201cc000820d012e01e404680291f76013c031817f0e4a07c48f68c2a80c700440398001041a025c03c80291f76013c0f280951d1e3fd4445830f07f6063402985350bba00a40088037009e01cc000820d00963eec04b80c109ea027403182d723da32b2031c1311f76024c50385a900c502768f68cfe812b00440278053005201cc000820d012e01e40f2808d1f7623a40f88c4d183a177429a84f505ae0524049860b0d3a09fc2db906f132a284c50383650e1a27c2049c13f14222824461862100c712c4825402980a600440278073000208340318e8f0306024c17f8607005201f6008800100f9024e0298073009e0aec031c011000208340468097006e31dc025841f0bae0ff427a84310f4a1e7c7dc88e908220fac031843b133e473a047cfa505ce1124825408983063a3a00fc01f0a0501f604c86cb09f22882039c05d0021013e027801100ba000410680971b81013e027801100ba000410680971b8d013e008805d000210741068053012e013c7dd81b4809f004402e8001041a025c039804f0492206a027c01100ba00040278073041a025c278888b0022017403c841d0002012c14086f5061e0fec21887a30f663b541de8dc480e7004402e8001041a023404b807280a7004402e8001041a025c6de404f80220174000820d006e025c046804f219e316a027c01100ba0004106808d012e013c029908100e7004402e8c5a80a7004402e8d8c809f004402e8001041a023404b81d5009e316c0be880f01920fec0148072809f004402e80010492004401b804b0822019402e8001050609dc82a84ff0afe10aa01dc01709f900a62ee875e803f1b2c04c40158e8219da008c015011e007c5c884dd002a086c00f8beb002a025c1068951003e12345f28e8f0262222c12a8011002a17c434680d3009d004600f8bef003e005401d8097041a014c743807d012602240148beb007a3a2c00a8bd917da2f945d583ff044e0042049c0150436014a044c01f0a462fac04480150bca2fc2044c0531d1e04c40544053803e00540478b908077007c5f34029802a17942fb8c12803f025400a401784e601a434f85ff07a2214a00ac01517c6005c01e801f1dfe263a00fc015003e370200bc017002a00a40448231078e08d463b8fd70a5e17ec6e485e1045e10540b24029802e0054014808904620f1c6268c77007615b47ab813501fe25da01dc015078e100400b852310aa1e443d285fb1b92059420a90f48053107c04481bc802f005400f88a8802b005c00f8beb002a3a44106803d0f061c2c3948be7009205c45e24015802e00541068587009208b200ac01717e2007c00b802917d62f9c5c88421002a014c8bd9159058e104c1fe83ab086e212c22a803b1829014e0ff8bed0bba014a00acbef115a17f400a8bf280a7108403683e507fa1374803849710962f0a014cbf117d6164c2eb80291eae2f9c029809d01263d5c2c685d7083e087c1fe82470a1e41bc057817b083e104c058813b11be14d45f640b190962eca057d1b7047216843f087d511b62e9204ec5d70b260274049d17b22b20644163841307fa0eac21b860314c229ec265891a80a7107c4258b9c8053175c0228beb17ce2e4405880290126058c8bd915903220e6c16383ab003202ac02983cf067646640e3874306620c8c17c82451eb208241f8881717c212bc05e82af04a5014e0c8805322b2029c163839b22f6164c8db8f91016a0c84294823d01a1024e2c685d7083e024c10f8529047a0ff40e78ef513620a2c05784d308621ea43e285cb0d722fca049c02907ca175c20f91b707fa024c5d290170ef102c62c981d504ce02c43cc816322f645640c8839b058e0eac00c80ab014e014c05a83cf067646640e3874306620be41918f5907e202f425782af026e2fca05ac3a702c60a1c19f8f910c263abc17383d5038603e486580dc816300a404ecbb904ce0f94049c58d083e1bfc5d540298b1a175c77483fb0139005e00b801f0052024c7c28dec8053024c4c7841f1fc600a46dc839d1b59) (ReplayFast.packedGroup 6 0x1e02e818300920342002c05d000a001c11a81e3021201b400a8155001d00560d381c50336034a003c017079e00540c88161000d0056002805d002a06540f481e505621cf43c688550179005600a81550286052200bc00500ba086400a819503d202f407f8405043e215200ac42500ba003e08481a9133203da002c005046a078c02e810901c601b40e7819b01ed001600283cf02e6005c0078014802f00140b983cf07ee07bc1398076802b09cc0b983cf00ba005c03480151dd613f40548183128a409200ac173079e123400b8eeb09fa071c0c5905b01ed00163cc81e300ba0424212821b03e203dc1a0885508761e3c7c1872f0009003e0c880078076071a002c1e3028a0af40464003820a00140038027000605c40df84ed001e0634220814b01fa0054014811d02d61cac08884ff107100a6211809f1d5100560b8814b0882108c0de858d00f201b405a83e51fd5003e01381bf037a001c007811d09fe3fdc0b3842302e213b42c681b7168601e41c1806d029e00fc40580972166099c0169026801f12440b8806f084606f405a81fb0f7e461a001c005000e015c031800302d61caa001c00501d2013c0028027008e03a401482350b1a022c0ca80bd0882052c1f285991fd61ed4001800f0029018e003802700ae03a427680630e56092444583870c0e006c27f86d10131018e074804f004e011c0748029046a13b4045819503ca02f4220806f092208ac09c4057800e154c1648027008e03a4057842309da04240d481450882026c158404f811607ba023c00701d205f4019c08b03c500a604581ec804f041c003802700521a2c0f14029800e22c42a940278116001c1a688b103cd001e0838033004e07c4003804709da0ed402780290062018a014c1f100fa02bc27686bf0fb61edc0148091032d013e0f681ef032a1afc7788028808f072c023818f0fb611043db8334800f00cc01381f10082013c27683b5000e015c031c72b0492222c303800b09fe018c52240af8122076a02bc0270066013c0f8805700fb02440c140578122076c12f805680c7030c46281fe800f07b40f7800700af16342ec831c809f07c40f381eb03960d9c211868d1fee23d467c83e522c900ce083802703e203a427683b50066015c0278f8100621cac743800b09fe092411982cf13de290c0d482d700fa0e5c064404f83e20ed40a884ed03de06240ca844101fa018c3f88fbb0a7e01cc05e85df0a6a013a031c835088a235202bc05701d100ce074805700c613fc07181f1076a13b43e980331f02002c7fb804b045a0aac12483fb015e177c52285a90b56182c8258a491d1203543b48f2d03f221d438940af82da47b40634063804e078a027c90111ae013c478405781220422023c1eb0d7e072a013c1070027022c0744005800a09044a881e2800b001408280e303e2011c000824500ae01e404e818d037e430c07f8441004e163408e806f0922004a02bc1f1039e108c34686bf0fb61edc02b81e9032e430c22081570241015e0f886bf0fb61edc3ec874100ae430c103819480af051415881a8808f000402b81f1008e02740df8025119a17442ea8098808f000411e4005800a3a1c0f18001008e090a02bc183010e06f2023c001021210940f881591f0610ec043834101690016120808d03e2000400281b5037602bc05c90c31d1608942028047025e018c0d040058002091408481f1000a430c07b81a9020e0514202804701fe089402b400580f2065405e822501fe110428c87270009091674581e2848706ec04380ae84830004083823d810e0422070c0e1053108de11b8098847707c41c8825f012d08de0e8823684730b5c506420788820cd20e8c5d10bde0262075c6870d1a06c204ec0010139029622d80eb0149028e13081e280b7031c11380c8807f028c020803f05ba443429081d100b6081a06fc0df09124282006c4ed0352003404642378bce046a11ac49b084a033c0f642339f4a0b9c326883080371744763801a845f055c117400b86fa002a118c403063104661f28118845f009c8044029884600a206dce7d01b5006e14a801a81773ae425b401388461a340ab84ab0f621ed438d8741002602ea116c52b089e3c52115c7ed0f61066e2c6819a843f11543c987af105904868e8812080ef01a426a807703c208443f784fd20e1001610c800503e1036e3f590bb01b5016607e8058843b02d4202809c802321543cb820b0a31001e0088006819f004406741ad802206b20afc01102bd03d600880f484370044347421980221bb20a0c0110281085e0088948842700444a5421180222622107c0110eb508360088f268413004444d420580224402101c011220907fe0088e5283ef004472741f1802237320f7c011192d07b60088c9483d700446bd41e980222e620f3c011187d07960088c2e83c7004463041e1802232620efc01119d507760088e4c83b7004460641d9802236ca0ebc0111c69073e0088de4839b004472a41cb802235e20e2c01119d906fe0088e0e837b004470841bb8022382a0dbc01116cd06d60088c908367004472341b18022392a0d4c0111989069e0088cee83430044674419780222ec20cac0111841064e0088cf0831f004465b418d802233420c1c011181d05de0088e5682e300446b0416d802234ca0aec0111af9056e0088b4e8293))) (q (ReplayFast.packedGroup 6 0x182045c6cb0c66182c498408980e2109406781b2810b054c3cc819280ff02a400b815d00030174000407b80063a44074400b80063a440748f8500ee002c048810680ef00f486781f080e7024400bc077011601cc00b4077802e002c0f88003113e078a02cc10704c2073a019c0090896000a00bc00b03e2000c0199033002d00ce0cf8553001607c40448002803f15f400f400b8212002c001808d00e60164019407380ba041a02cc05d001205fc7fa872b1d0e083425884b5029a02e402e86070132006c27b86d080af015c0f1400b8006067c084800900ba01640bf8ff50e5600c425884b500f6002c1a381d50012068c03984e10f0101ce19e908d11390166004844b00ba0024083834703aa068c13f808b0e420d1c0cf819500f20b5c02c83b5088a2642033c59303a1018603c80a303d90026004800280b7016c42489c108f626da02dc05b108e11cc4dd405b88ce11944284009806e412c1f584110012016c28a80611f060bdc02e800106060f8430586c70a060342030c2f700ba000418183e1006e1454287805d0c16000436385030cc602c40858dc9012a01dc0bb405b8d960024183803707d61044825805d009e3e0c28e805b03a603c444e405f84ae097403f405b80ba4212004c03707d6104402e805b00121b2c02780238d3a12da004c03707d6104428a805d0c16016c011846105e6000405d846302260e84033866309720574058810b025a04c4004405b80ba0004281805b00461b2c1798301006e0fac208805d0002012c0278f830616092c8f1405b80460bcc01b83eb0822412c02e81f100be01842308073009e016c1d980850d3a412c29582f3006e0fac208866d0e220ebc44e405b85e600dc1f584112096018402f805d009e14ac33683011f06092c34e8e7b011e0e8404d805b07c5023e01b83eb0822017c030807305e6412c02e804f03e2021604283a71139016e02d80b480e7018402f81f1006e0fac208904b05e601741d183b1075201cc02780858e0a0724066407381321a74295866d0e21018602e80010a05008e01b83eb08220174000807300461b2c1ef82130c1614543198a330a06017400086cb07be084c52784771489017e02e80010d96140a011c07303e200dc1f584112096066402e8001009602140118461033a3fd40b4843900be032c7c1869d0a3a14ac310808f097e049406685b5001615ac317867f0dee035403082a9016a083c0c680ad012d01860f8805d0002018404d826f015e02d206ac51100c228cc2328a4e819b16a4386834a8197017401b83eb0822013a02fc04b006e412c0cc84b709721a4c34d8123153e056c317402380e600dc1f58461004603540f8805d016a000447a83b5006e0fac208904b1f0614ac02d889d01963c2402f887d07c5032e02e8184815f022c05e402388c20214039803707d61044825850f00ba000401180cb015e07c4230841107f60174000804b076a47b422a811d1fea05a403c8203031a03f406691cd1cf60694107891e819b20dc259888506ca0d84424885703fa023a065c0cb09c211540d2891c819700dc1f584112096143c02e8001015f014c08680af009d008e01b83eb0822412c287805d0002008c029810d01aa02be7c181eb012601de2ef8076804700dc1f5841120960174000804b015e03547c1869d0c42008c04d8f091dae0f6a04dc1f1097e115451d8a3900c21bdc2c18a4112a616fc2aa81f680c328fc38883ab143601841aa80cd13d9008e825852b0a3a1a747c185a90e1a1c247c080231139018651e885f08f628ba011c1f1006e0174000804b00c212fc066834b1ff2032c093802280c300dc1f5904b0c4207c4208804b00ba01847d7809b035626841b589ec81ab104402e804e815f017400080d509c202ba06acf0907b60cac23140af946228dc2328467148e424c430408580e6017400083df0426057405884610a0613842854073815e01cc44f805d000202140f08dc901160572042c6a121a20672039c89f006e0fac208805d0d9614540398633010a05e401b83eb08220174000866101160432042c03707d6104436585152096021401b851500ba182c00088f5021a103c0f5408580ba1b2c305800109ee140c55c407380ba1b2c30580010422079c03c807309ee02142fa8ab9149e2a3c07987231556119c44940c38bea179c0df40af806e0fac208805d08c202bc0618463097212dc0c08e5b0d421aa475c848f01a3198c02740c38a2a1a8425b40af80ba000428186a1006e012c44e84bf030202bc03091cd052502e602e811d00a6046c00480b4815f017478b889c813702bc233846510a2219404d8890815f02bc2398a8d1376026c51a40af90ba211c43b809b8546083a042c0790776078203ec8950d9a224a03bc227046101a62c680e280c7178c88740498b1a012202bc25d020d013e3038098809317547a94047868a076201fc58d0ba6127201dc001030500b60f881cf04d2078a001c003020900a624b81188007000c0028f85005200b4861877d1fc60a740f8800d03fe01240eb402d80060014014802d033e061a016c003000a00a47c2805d0efa25440f88209039e108c3468145092206a4220809f09561ed43a0822f021100a6745802781ee01240714005800a000a00bc05d035e060a002c005000f1df40038015810a003e0f780490179) (q (ReplayFast.packedGroup 6 0x1d1c73980b305ee00a4230805c804f002c7c1805b007e009c01b803b07e21ae42d689ce804f00fc84c805b000a009c489808b11ce260445590ab037208440958052804b00140398058802340340058011004a01240f080511efa148c1f484af01510096291803707d90046032804b0016001429185890446021c01280110179018e0f88005076e018c0f7406d80d60012032c5771f120014005806500d70784034c08700fd01962bb85af0b66002c02884af1362011202ec0050d72178c548889708ce2aba02cc00500ba02440f5806302b900c60188efe806b00d402c406180be01ea02cc06100b1017e039800480b3017c03240559dc20162013c055004d019e814810880830104084406587260422030c10f0211017e11f8108809710440844037806e0422018c031021100d601a8108805f012c084401981ce00ba007c681001d0026004801880b7017c002401b80360012029c0010281012604380048083012c0324007800e001201fc6cb014500f600081de807300040d440298002069a012c00103290086000818e803f00040694005800201e400f806d00a60274040802100d20094044800500fa45ec8ac81630756029c21b8fb101fe023435c84df005202ac22a80d711de221c05b81150646280a002c01f00da008403490c309360012012c003003e01b40108069218600940c88081000201e48bd915902c60eac21b803903e219740a9808d09f6085201cc01f00da00840349159086e45ec1d585930102128c04680710baa1ae4557845500510086001801f092e00e4044802100a63f5c0408049003e01b404e802904421e5c1058053000201e404d85188043007c0368523005217ec0104039803e01b47488025092e01bc040809d0b1a109c08c8028803f000c00b8055033e023c0008079002e00f400f843b02661ca4034401f8002005c02a819f022200a441890db0016020400f857d00e9007e044800100f2005c07d819f013200fc2ea84e70092007c444403380aa023a00ec5d1015a07742e880b501310036012807303cd00060068003003a00040804021800204240408165011900760018033000200e404a80211dd201040ba80010826029400e402185a60b3481f401d9dd21fe42c0851b0b26112c020803302ea000425f8e951f2a02bc34c80430162037c00e80210142016c062811702bd00e6001844b000201ac019800102120184044403380723bfa006c00d0066023a003c00700cd007e003801e80af001c02b408b800e022a05ac007018501660038058809f001c02740b1800e08ea056c007046d00ee003803a813b001c04e40ab800e0872029c00700a502a6003836c8133001c04c40a3800e18ca04dc007042d0256003843e8123001c109408f800e154a046c0071b91022600381be810b001c3054081800e06f203ec007037501e6003818c80eb001c3034071800e1822036c00702e101a6003811c80bb001c1ef4049800e046a022c00704fd010e0038288805b001c1414029800e02d2013c007049900960038078801f1b3c03e4007804a000c01686a903e21a7475c80290bfa009c00780072032039c0a08043027e04f40a4812d05ae0252021c025000600b434e805d0212125c07b80e302ca03b2016c025005217f42534029804e023402e841300063ba4077805d021208a401480d90022069a014c1a900ba042407f813501ed009e070802581ee009400781cf084e01b402e810900d200a2012c00702890066021808e802b15bc2ad89031209003e0f18091004d00360bf8002800f02a404087990152003c0f88045000e01740068003073645ec8ac8163128e1d347c8801912b606b42098515016216d405182ad010a0d3a006c05d02120094006800f008a001c00a8089043207c401680750e661edc05580710092197407140498362042c14f8176802b02a40c88007008a180c1cd915905161d3421b8048801b003c0f880070016430c445826d1fd23fdc11986b10a020f0400a80eb141a03d400680e8802b07340ec81b3038a1a2411c400f8136005414e800e81370054040d0c303c501c60c98707034100560388045000e000c0b78015032202ec30180ad0172140c26f808103ee07ac330809b01b62ae205dc015032215c40014015800605bc0948437014e001c88386c52376011402e8015079e0e6c8cc828b022a0c8c84a8603009102e647f81ff0bb60772022c045000502ae0e691c70365011605490c303c602ac02280a907360a2c8ac8437000e45ec3628191009102ae02280a907360a448bd85232389012607b80e3039e03b435c806d0baa109c0248929155e1f8c26481fa808b02a486181e301520e6c8ac80190322058c15a81c3014e071c02e8799022a0be414a8045015645ec05780b187360abc1599159004200640c88163056a070c053805d0f3204541918201066203e4003917b0d8a43ec10280dc815f12bc33d8f5907e1005600a877c81531df40018015800e0174084850301520052056c00702ba06bc0bb40a39266028c54086d314f9028e36786df14fd001e0018fe9000d026e02e81090206003c088809b0145001e003819107b2000c0b184fb038d02a681990348147063c0d781a68137051c41c40978d52129a04ac0510d7212cc464402f903200ba048ce910005023e80782d480c3021c0f6405980b2) (ReplayFast.packedGroup 5 0xc002800100c200ca002ce91000a000404381e2800300dc000800b00ea003c00383f1216a0004005801d01321b2c28a86cb005e00ec00490450e9a020a004c6b90b762abc22a80c6800f001c0078001001600741f3800914aa039422d8075009e00343658514801b1b2c01d86c10d722b4c55784651521001e00780010016007401883eb07da01040338ea50b06001c0088055001900460fa802c801b26d44df846f1395001e00580748003003c018800b000a012c00083eb07da0d140208067088615fc17281f3000e011c0eb81ed04b2115400d8010800f012c0078345000a00c400382611165001e0078007088607cc02583450062002c00640118016003c04c803b0d72137c3658031152e26fc5578505095e07048d38042801b00b43f280f680170034005804903c50036008800d08aa03da006c0f7001e003404284fb006e004c01780010d3a435c060803b0016078c00a80351f061a9c21d84a303e200e4029802b01de14d43b08a95154a1e3c0a284810e7e3f1200ac00d010a00e4077869d09f6435c00581e30276001400085350ec22a9c475878f02f61cbc3a881f1003209744ff82a106aa0b5c20a913f0279004e85a8022802300dc291804b07d9003e00b80e8801b003c1a380770022003400980048023003c1a3807703c6004400280690022007c8a0800f02f61aa401083cd0cde0054845837322f604ec01c401f803e008604b800e803f007c00780110d5216bc73c813701d9007e007817b0022000435486c513361b1c1c582790b5e0bcc7564011801e128c02f80e8801f017c0078f7d0016004402285b4801f00a400f80510002009c0f880110a5e0f9c7d2800f000a043401081eb0126013416b85df0af2284429a88f4801f001427d8025007e0edc02d800f05ae016401e400f93f627cc50a8a1700ae070423d800e80b700fc6cb80598cc22764527405793e61bf450c404d809a0012028c02703e2001419280290a5e160c73c84fb009b043401081eb0126177c113861a805300442d740278022129a00fc011094e002c0f1805103e2002c077801100da16bc25b843b0002143c297851d07ce41bc85a80270c0204c4024801f00523edc01d81ea8053001447a80c921ae02fc04f811e803f007c7db8028804f11242af900b05e219b4026401180221a74005805100d9004634e8011004b0234005806a8023009434a869d0d8212cc25786a30002002c0f880571f060b9c0228027213e0a3c008803f06a1009e00281f1076e018c4d6898b116a269c2e0815300510096351869d05fa12cc2578001000a07c41db8f8305ce0094013801121ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24775 : (runProg 6 (evenMask 217) (s24775,get4 s24775 0) p24775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h44 h47 h71 h85 h98 h103 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u104 := (R u103 (R u101 (R u71 Z1988 71) 101) 103)
  have u99 := (R u103 (R u101 (R u71 Z1997 71) 101) 103)
  have u111 := (R u103 (R u101 (R u71 Z1999 71) 101) 103)
  have u119 := (R u103 (R u101 (R u71 Z2000 71) 101) 103)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24775 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z930,Z5628,Z930,Z930⟩,⟨Z1825,(R Z6827 u119 119),Z1825,Z1825⟩,⟨Z2903,(R (R Z7652 u99 99) u104 104),Z2903,Z2903⟩⟩,⟨⟨(R u103 (R u71 Z346 71) 103),Z5032,(R u103 (R u71 Z346 71) 103),(R u103 (R u71 Z346 71) 103)⟩,⟨(R Z1143 u85 85),Z5788,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u44 Z2242 44),Z6989,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3158⟩,⟨⟨(R u44 Z581 44),Z5183,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u91 Z1387 91),Z6038,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2485 u104 104) u111 111),(R Z7311 u99 99),(R (R Z2485 u104 104) u111 111),(R (R Z2485 u104 104) u111 111)⟩,Z3302⟩,⟨⟨Z716,Z5412,Z716,Z716⟩,⟨Z1542,(R (R Z6622 u104 104) u119 119),Z1542,Z1542⟩,⟨Z2687,Z7476,Z2687,Z2687⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4605,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,Z5661,Z985,Z985⟩,⟨(R u37 Z1909 37),(R Z6909 u104 104),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R u121 Z2938 121),(R Z7701 u99 99),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z434 65),Z5075,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u8 Z1211 8),Z5824,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2345,Z7031,Z2345,Z2345⟩,Z3200⟩,⟨⟨Z643,Z5288,Z643,Z643⟩,⟨(R u91 Z1422 91),(R Z6093 u119 119),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u98 Z2577 98),(R Z7341 u119 119),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3337⟩,⟨⟨(R u8 Z782 8),Z5456,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u91 Z1584 91),(R Z6729 u119 119),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2776,(R Z7504 u104 104),Z2776,Z2776⟩,Z3689⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4942,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1031,Z5731,Z1031,Z1031⟩,⟨(R u44 Z2130 44),Z6940,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u121 Z2976 121),(R (R Z7794 u99 99) u119 119),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z485,Z5121,Z485,Z485⟩,⟨(R Z1251 u72 72),Z5851,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u47 Z2388 47),(R (R Z7216 u21 21) u85 85),(R u47 Z2388 47),(R u47 Z2388 47)⟩,(R (R Z3258 u111 111) u119 119)⟩,⟨⟨Z679,Z5351,Z679,Z679⟩,⟨Z1496,(R Z6370 u104 104),Z1496,Z1496⟩,⟨(R Z2642 u119 119),(R Z7395 u119 119),(R Z2642 u119 119),(R Z2642 u119 119)⟩,Z3415⟩,⟨⟨Z822,Z5485,Z822,Z822⟩,⟨Z1631,Z6773,Z1631,Z1631⟩,⟨Z2815,(R (R Z7572 u21 21) u85 85),Z2815,Z2815⟩,Z3753⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5005,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1111,Z5764,Z1111,Z1111⟩,⟨(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z6963 u21 21) u85 85) u104 104),(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111)⟩,(R u44 Z3069 44)⟩,⟨⟨Z511,Z5153,Z511,Z511⟩,⟨Z1355,Z5962,Z1355,Z1355⟩,⟨(R u47 (R u44 Z2442 44) 47),(R (R Z7257 u99 99) u104 104),(R u47 (R u44 Z2442 44) 47),(R u47 (R u44 Z2442 44) 47)⟩,Z3276⟩,⟨⟨Z700,Z5377,Z700,Z700⟩,⟨Z1513,(R Z6461 u104 104),Z1513,Z1513⟩,⟨Z2660,(R Z7426 u104 104),Z2660,Z2660⟩,Z3493⟩,⟨⟨Z906,Z5571,Z906,Z906⟩,⟨Z1657,Z6805,Z1657,Z1657⟩,⟨Z2867,(R (R (R Z7606 u21 21) u85 85) u104 104),Z2867,Z2867⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3890,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z934,Z5634,Z934,Z934⟩,⟨(R u44 Z1835 44),(R Z6857 u104 104),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2909 u104 104) u119 119),(R (R Z7658 u99 99) u119 119),(R (R Z2909 u104 104) u119 119),(R (R Z2909 u104 104) u119 119)⟩⟩,⟨⟨(R u8 Z366 8),Z5038,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1147,Z5798,Z1147,Z1147⟩,⟨(R u44 Z2248 44),(R Z7005 u99 99),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3174⟩,⟨⟨Z596,Z5189,Z596,Z596⟩,⟨(R u91 Z1391 91),Z6046,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2523 121),(R (R (R Z7323 u21 21) u85 85) u99 99),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3307⟩,⟨⟨Z723,Z5417,Z723,Z723⟩,⟨Z1547,(R Z6696 u119 119),Z1547,Z1547⟩,⟨Z2695,(R Z7484 u119 119),Z2695,Z2695⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4657,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,Z5704,Z1005,Z1005⟩,⟨(R u8 Z2027 8),(R (R Z6919 u21 21) u85 85),(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨(R u121 Z2942 121),Z7720,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z447 65),Z5083,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u8 Z1221 8),Z5831,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2353,Z7035,Z2353,Z2353⟩,Z3204⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5309,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1426 91),Z6100,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u98 Z2583 98),(R Z7351 u119 119),(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3353⟩,⟨⟨(R u8 Z792 8),Z5461,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u91 Z1591 91),Z6750,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2792,Z7519,Z2792,Z2792⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4958,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1035,Z5736,Z1035,Z1035⟩,⟨(R u98 Z2160 98),Z6945,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2980 121),(R (R Z7806 u104 104) u119 119),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z495,Z5126,Z495,Z495⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5857,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u47 Z2395 47),(R (R Z7223 u21 21) u85 85),(R u47 Z2395 47),(R u47 Z2395 47)⟩,(R (R Z3263 u111 111) u119 119)⟩,⟨⟨Z683,Z5356,Z683,Z683⟩,⟨Z1501,(R (R (R Z6416 u21 21) u85 85) u99 99),Z1501,Z1501⟩,⟨Z2648,Z7408,Z2648,Z2648⟩,Z3432⟩,⟨⟨(R Z828 u72 72),Z5499,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1642,(R (R Z6780 u21 21) u85 85),Z1642,Z1642⟩,⟨(R Z2829 u39 39),(R (R Z7577 u21 21) u85 85),(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3763⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5014,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1115,Z5770,Z1115,Z1115⟩,⟨(R u44 Z2228 44),(R (R (R Z6969 u21 21) u85 85) u119 119),(R u44 Z2228 44),(R u44 Z2228 44)⟩,Z3100⟩,⟨⟨(R u91 Z546 91),Z5165,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1363 27),Z5971,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2446 44),(R Z7266 u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3280⟩,⟨⟨Z704,Z5390,Z704,Z704⟩,⟨Z1517,Z6510,Z1517,Z1517⟩,⟨Z2664,(R Z7432 u119 119),Z2664,Z2664⟩,Z3515⟩,⟨⟨Z913,Z5596,Z913,Z913⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R (R Z6810 u21 21) u85 85) u104 104),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2871,(R (R (R Z7611 u21 21) u85 85) u104 104),Z2871,Z2871⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4269,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z964 91),Z5643,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u98 Z1860 98),(R Z6862 u104 104),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u121 Z2930 121),(R (R Z7665 u104 104) u119 119),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u8 Z370 8),Z5048,(R u8 Z370 8),(R u8 Z370 8)⟩,⟨(R u71 Z1182 71),Z5813,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u37 Z2285 37),(R Z7010 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3186⟩,⟨⟨(R Z613 u108 108),Z5206,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1396 27),Z6056,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2548,(R (R Z7329 u21 21) u85 85),Z2548,Z2548⟩,Z3312⟩,⟨⟨(R u71 Z752 71),Z5432,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u27 Z1554 27),(R (R Z6718 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2714 37),(R (R (R Z7492 u21 21) u85 85) u99 99),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4910,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1016,Z5718,Z1016,Z1016⟩,⟨(R Z2032 u39 39),Z6926,(R Z2032 u39 39),(R Z2032 u39 39)⟩,⟨(R u57 Z2947 57),(R (R Z7770 u99 99) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z471,Z5089,Z471,Z471⟩,⟨Z1232,Z5839,Z1232,Z1232⟩,⟨Z2368,(R Z7180 u104 104),Z2368,Z2368⟩,Z3208⟩,⟨⟨Z671,Z5323,Z671,Z671⟩,⟨(R u91 Z1430 91),(R Z6262 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u98 Z2587 98),(R Z7371 u104 104),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3375⟩,⟨⟨Z806,Z5466,Z806,Z806⟩,⟨(R u91 Z1598 91),(R Z6756 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2801 u117 117),(R Z7540 u104 104),(R Z2801 u117 117),(R Z2801 u117 117)⟩,Z3742⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4963,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1040,Z5748,Z1040,Z1040⟩,⟨(R Z2166 u108 108),(R Z6950 u99 99),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7814 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z499,Z5136,Z499,Z499⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5869,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u47 (R Z2406 u39 39) 47),(R Z7230 u104 104),(R u47 (R Z2406 u39 39) 47),(R u47 (R Z2406 u39 39) 47)⟩,Z3268⟩,⟨⟨Z687,Z5364,Z687,Z687⟩,⟨Z1505,(R (R Z6426 u21 21) u85 85),Z1505,Z1505⟩,⟨Z2652,(R (R (R Z7414 u21 21) u85 85) u99 99),Z2652,Z2652⟩,Z3443⟩,⟨⟨(R u65 Z866 65),Z5506,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1647,(R Z6785 u104 104),Z1647,Z1647⟩,⟨Z2859,(R (R Z7584 u21 21) u85 85),Z2859,Z2859⟩,Z3795⟩⟩,⟨⟨⟨Z247,Z5018,Z247,Z247⟩,⟨Z1135,Z5776,Z1135,Z1135⟩,⟨(R u44 Z2232 44),(R Z6974 u104 104),(R u44 Z2232 44),(R u44 Z2232 44)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z555 91),Z5173,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1378 91),Z5984,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2450,(R Z7271 u104 104),Z2450,Z2450⟩,Z3284⟩,⟨⟨Z708,Z5400,Z708,Z708⟩,⟨Z1527,(R (R Z6570 u99 99) u104 104),Z1527,Z1527⟩,⟨Z2670,(R (R Z7453 u99 99) u104 104),Z2670,Z2670⟩,Z3569⟩,⟨⟨Z920,Z5603,Z920,Z920⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R (R Z6816 u21 21) u85 85) u119 119),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2875,(R (R Z7627 u21 21) u85 85),Z2875,Z2875⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4305,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z973 91),Z5649,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1885 37),Z6902,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2934 121),Z7682,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u8 (R Z374 u7 7) 8),Z5065,(R u8 (R Z374 u7 7) 8),(R u8 (R Z374 u7 7) 8)⟩,⟨Z1206,Z5820,Z1206,Z1206⟩,⟨(R u37 Z2294 37),(R Z7015 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3194⟩,⟨⟨(R Z617 u108 108),Z5266,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1400 27),(R Z6072 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2567 u34 34),(R Z7335 u104 104),(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3316⟩,⟨⟨(R u71 Z761 71),Z5441,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u27 Z1565 27),(R Z6723 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2764,(R (R Z7498 u21 21) u85 85),Z2764,Z2764⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4914,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1026,Z5727,Z1026,Z1026⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z6933 u21 21) u85 85),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u57 Z2956 57),(R (R Z7775 u99 99) u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z480,Z5100,Z480,Z480⟩,⟨Z1240,Z5847,Z1240,Z1240⟩,⟨(R (R Z2377 u102 102) u109 109),(R Z7206 u99 99),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,(R u47 Z3219 47)⟩,⟨⟨Z675,Z5345,Z675,Z675⟩,⟨Z1477,(R Z6316 u99 99),Z1477,Z1477⟩,⟨Z2604,(R Z7376 u104 104),Z2604,Z2604⟩,Z3394⟩,⟨⟨Z813,Z5477,Z813,Z813⟩,⟨Z1622,(R (R Z6766 u21 21) u85 85),Z1622,Z1622⟩,⟨(R Z2805 u102 102),(R Z7555 u119 119),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3747⟩⟩,⟨⟨⟨Z175,Z4984,Z175,Z175⟩,⟨Z1107,Z5752,Z1107,Z1107⟩,⟨(R u47 Z2188 47),Z6958,(R u47 Z2188 47),(R u47 Z2188 47)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7849 u119 119),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z507,Z5144,Z507,Z507⟩,⟨Z1329,Z5953,Z1329,Z1329⟩,⟨(R u47 Z2438 47),(R Z7236 u119 119),(R u47 Z2438 47),(R u47 Z2438 47)⟩,Z3272⟩,⟨⟨Z691,Z5370,Z691,Z691⟩,⟨Z1509,(R (R (R Z6444 u21 21) u85 85) u119 119),Z1509,Z1509⟩,⟨Z2656,(R (R Z7420 u21 21) u85 85),Z2656,Z2656⟩,Z3449⟩,⟨⟨Z887,Z5546,Z887,Z887⟩,⟨Z1652,(R (R Z6793 u21 21) u85 85),Z1652,Z1652⟩,⟨Z2863,(R (R (R Z7599 u21 21) u85 85) u99 99),Z2863,Z2863⟩,Z3813⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5025,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1139,Z5784,Z1139,Z1139⟩,⟨(R u44 Z2236 44),(R Z6980 u119 119),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z3132 121)⟩,⟨⟨Z565,Z5178,Z565,Z565⟩,⟨(R u91 Z1382 91),(R Z6000 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2455,(R (R Z7294 u21 21) u85 85),Z2455,Z2455⟩,Z3298⟩,⟨⟨Z712,Z5404,Z712,Z712⟩,⟨Z1535,(R Z6614 u104 104),Z1535,Z1535⟩,⟨Z2677,(R Z7465 u104 104),Z2677,Z2677⟩,Z3591⟩,⟨⟨Z925,Z5615,Z925,Z925⟩,⟨(R Z1788 u39 39),(R Z6821 u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2879,Z7637,Z2879,Z2879⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z931,Z5631,Z931,Z931⟩,⟨(R u44 Z1826 44),(R Z6830 u99 99),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2906 u104 104) u119 119),(R Z7654 u99 99),(R (R Z2906 u104 104) u119 119),(R (R Z2906 u104 104) u119 119)⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z5033,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R Z1144 u85 85),Z5789,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 Z2243 44),(R Z6990 u119 119),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3166⟩,⟨⟨(R u44 Z583 44),Z5184,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1388 91),Z6040,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R Z2486 u104 104) u108 108) u111 111),(R Z7312 u104 104),(R (R (R Z2486 u104 104) u108 108) u111 111),(R (R (R Z2486 u104 104) u108 108) u111 111)⟩,Z3303⟩,⟨⟨Z717,Z5414,Z717,Z717⟩,⟨Z1543,(R (R Z6624 u104 104) u119 119),Z1543,Z1543⟩,⟨Z2688,(R Z7477 u119 119),Z2688,Z2688⟩,Z3614⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4621,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z989,Z5691,Z989,Z989⟩,⟨(R u37 Z1913 37),Z6913,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u121 Z2939 121),(R Z7702 u99 99),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z437 65),Z5076,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u8 Z1215 8),Z5828,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2348,(R Z7032 u119 119),Z2348,Z2348⟩,Z3201⟩,⟨⟨Z645,Z5294,Z645,Z645⟩,⟨(R u91 Z1423 91),(R Z6094 u119 119),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u98 Z2579 98),(R Z7344 u99 99),(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3341⟩,⟨⟨Z783,Z5457,Z783,Z783⟩,⟨(R u91 Z1585 91),Z6730,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2777,Z7506,Z2777,Z2777⟩,Z3690⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4948,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1032,Z5733,Z1032,Z1032⟩,⟨(R u98 Z2148 98),Z6942,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2977 121),(R Z7795 u99 99),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z486,Z5123,Z486,Z486⟩,⟨(R Z1252 u72 72),Z5852,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u47 Z2389 47),(R (R (R Z7218 u21 21) u85 85) u99 99),(R u47 Z2389 47),(R u47 Z2389 47)⟩,(R Z3259 u119 119)⟩,⟨⟨Z680,Z5352,Z680,Z680⟩,⟨(R Z1498 u85 85),(R (R Z6402 u21 21) u85 85),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R Z2645 u99 99) u119 119),(R (R Z7398 u21 21) u85 85),(R (R Z2645 u99 99) u119 119),(R (R Z2645 u99 99) u119 119)⟩,Z3417⟩,⟨⟨(R Z824 u72 72),Z5490,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1632,Z6775,Z1632,Z1632⟩,⟨Z2817,(R (R Z7574 u21 21) u85 85),Z2817,Z2817⟩,Z3754⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5008,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1112,Z5765,Z1112,Z1112⟩,⟨(R u44 Z2224 44),(R (R Z6965 u21 21) u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u44 Z3072 44)⟩,⟨⟨(R u27 Z518 27),Z5155,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1356,Z5966,Z1356,Z1356⟩,⟨(R u47 Z2443 47),(R Z7261 u99 99),(R u47 Z2443 47),(R u47 Z2443 47)⟩,Z3277⟩,⟨⟨Z701,Z5378,Z701,Z701⟩,⟨Z1514,(R Z6462 u104 104),Z1514,Z1514⟩,⟨Z2661,Z7428,Z2661,Z2661⟩,Z3508⟩,⟨⟨Z908,Z5587,Z908,Z908⟩,⟨Z1658,(R (R Z6806 u21 21) u85 85),Z1658,Z1658⟩,⟨Z2868,(R (R (R Z7608 u21 21) u85 85) u104 104),Z2868,Z2868⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4163,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z935,Z5635,Z935,Z935⟩,⟨(R u44 Z1836 44),(R Z6859 u104 104),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2910 u104 104) u119 119),(R Z7661 u104 104),(R (R Z2910 u104 104) u119 119),(R (R Z2910 u104 104) u119 119)⟩⟩,⟨⟨(R u8 Z367 8),Z5039,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1148,Z5799,Z1148,Z1148⟩,⟨(R u44 Z2249 44),(R Z7006 u99 99),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3175⟩,⟨⟨Z602,Z5190,Z602,Z602⟩,⟨(R u91 Z1392 91),(R (R Z6050 u21 21) u85 85),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 Z2529 121),(R (R (R Z7324 u21 21) u85 85) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3308⟩,⟨⟨Z724,Z5420,Z724,Z724⟩,⟨Z1549,Z6714,Z1549,Z1549⟩,⟨Z2699,Z7485,Z2699,Z2699⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4659,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1008,Z5710,Z1008,Z1008⟩,⟨(R u8 Z2029 8),Z6920,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u121 Z2943 121),Z7727,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z450 65),Z5084,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1228,Z5832,Z1228,Z1228⟩,⟨Z2354,(R Z7036 u119 119),Z2354,Z2354⟩,Z3205⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5314,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1427 91),(R (R Z6182 u21 21) u85 85),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u98 Z2584 98),(R (R Z7362 u99 99) u104 104),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3359⟩,⟨⟨(R u8 Z794 8),Z5462,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1592 91),(R (R Z6751 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2794,(R (R Z7531 u99 99) u104 104),Z2794,Z2794⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4959,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1037,Z5737,Z1037,Z1037⟩,⟨(R u98 Z2161 98),(R (R Z6946 u21 21) u85 85),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 Z2981 121),(R Z7807 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z496,Z5127,Z496,Z496⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5863,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u47 Z2401 47),(R (R (R Z7225 u21 21) u85 85) u119 119),(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3264⟩,⟨⟨Z684,Z5360,Z684,Z684⟩,⟨Z1502,(R (R (R Z6417 u21 21) u85 85) u104 104),Z1502,Z1502⟩,⟨Z2649,(R Z7409 u119 119),Z2649,Z2649⟩,Z3433⟩,⟨⟨(R Z829 u72 72),Z5503,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1643,Z6781,Z1643,Z1643⟩,⟨(R Z2830 u39 39),(R (R (R Z7579 u21 21) u85 85) u99 99),(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3776⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5015,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1132,Z5773,Z1132,Z1132⟩,⟨(R u44 Z2229 44),(R (R Z6970 u21 21) u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u91 Z548 91),Z5167,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1365 27),Z5974,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u44 Z2447 44),(R Z7268 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3281⟩,⟨⟨Z705,Z5392,Z705,Z705⟩,⟨Z1518,Z6512,Z1518,Z1518⟩,⟨Z2665,(R Z7435 u99 99),Z2665,Z2665⟩,Z3536⟩,⟨⟨Z914,Z5599,Z914,Z914⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R Z6812 u21 21) u85 85),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2872,(R (R Z7619 u21 21) u85 85),Z2872,Z2872⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4271,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z967 91),Z5645,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),(R Z6879 u119 119),(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨(R u121 Z2931 121),Z7674,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u8 Z371 8),Z5051,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5817,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u47 (R u37 Z2287 37) 47),(R Z7012 u104 104),(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,Z3187⟩,⟨⟨(R Z614 u108 108),Z5217,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1397 27),(R Z6066 u99 99),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2554,(R (R (R Z7330 u21 21) u85 85) u119 119),Z2554,Z2554⟩,Z3313⟩,⟨⟨Z753,Z5436,Z753,Z753⟩,⟨(R u27 Z1558 27),Z6719,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2753,(R (R (R Z7493 u21 21) u85 85) u104 104),Z2753,Z2753⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4911,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1018,Z5721,Z1018,Z1018⟩,⟨(R u121 Z2093 121),Z6928,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2950 57),(R (R Z7772 u99 99) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z472,Z5090,Z472,Z472⟩,⟨Z1234,Z5842,Z1234,Z1234⟩,⟨Z2371,(R (R Z7189 u21 21) u85 85),Z2371,Z2371⟩,Z3209⟩,⟨⟨Z672,Z5326,Z672,Z672⟩,⟨(R Z1469 u21 21),(R Z6264 u104 104),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2589,(R Z7373 u104 104),Z2589,Z2589⟩,Z3376⟩,⟨⟨Z807,Z5468,Z807,Z807⟩,⟨Z1606,Z6760,Z1606,Z1606⟩,⟨(R (R Z2802 u102 102) u117 117),(R Z7543 u104 104),(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,Z3743⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4980,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,Z5749,Z1041,Z1041⟩,⟨Z2170,(R Z6951 u104 104),Z2170,Z2170⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7815 u104 104) u119 119),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z501,Z5138,Z501,Z501⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5870,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2435,Z7232,Z2435,Z2435⟩,Z3269⟩,⟨⟨Z688,Z5365,Z688,Z688⟩,⟨Z1506,(R (R Z6436 u21 21) u85 85),Z1506,Z1506⟩,⟨Z2653,(R (R (R Z7415 u21 21) u85 85) u104 104),Z2653,Z2653⟩,Z3445⟩,⟨⟨(R Z878 u85 85),Z5507,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1648,Z6787,Z1648,Z1648⟩,⟨Z2860,(R (R (R Z7586 u21 21) u85 85) u119 119),Z2860,Z2860⟩,Z3799⟩⟩,⟨⟨⟨(R u8 Z261 8),Z5021,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1136,Z5779,Z1136,Z1136⟩,⟨(R u44 Z2233 44),Z6976,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u91 Z557 91),Z5174,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1379 91),Z5986,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2452 44),Z7279,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3290⟩,⟨⟨Z709,Z5401,Z709,Z709⟩,⟨Z1528,(R (R Z6571 u99 99) u104 104),Z1528,Z1528⟩,⟨Z2672,(R Z7457 u99 99),Z2672,Z2672⟩,Z3572⟩,⟨⟨Z921,Z5604,Z921,Z921⟩,⟨Z1773,(R (R Z6817 u21 21) u85 85),Z1773,Z1773⟩,⟨Z2876,(R (R (R Z7628 u21 21) u85 85) u119 119),Z2876,Z2876⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4307,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z977 91),Z5655,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R u37 Z1888 37) u39 39),(R (R Z6904 u21 21) u85 85),(R (R u37 Z1888 37) u39 39),(R (R u37 Z1888 37) u39 39)⟩,⟨(R u121 Z2935 121),(R Z7683 u119 119),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u8 (R Z378 u7 7) 8),Z5066,(R u8 (R Z378 u7 7) 8),(R u8 (R Z378 u7 7) 8)⟩,⟨(R u8 Z1207 8),Z5821,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2329,Z7023,Z2329,Z2329⟩,Z3196⟩,⟨⟨Z621,Z5273,Z621,Z621⟩,⟨(R u27 Z1401 27),Z6086,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u98 Z2570 98),Z7337,(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3317⟩,⟨⟨(R u71 Z764 71),Z5443,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u27 Z1566 27),Z6725,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2771,(R (R (R Z7499 u21 21) u85 85) u119 119),Z2771,Z2771⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4917,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1027,Z5728,Z1027,Z1027⟩,⟨Z2117,Z6934,Z2117,Z2117⟩,⟨(R u121 Z2973 121),(R Z7783 u99 99),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z481,Z5115,Z481,Z481⟩,⟨Z1242,Z5848,Z1242,Z1242⟩,⟨(R Z2378 u109 109),(R Z7207 u104 104),(R Z2378 u109 109),(R Z2378 u109 109)⟩,(R u47 Z3221 47)⟩,⟨⟨Z676,Z5348,Z676,Z676⟩,⟨Z1483,Z6336,Z1483,Z1483⟩,⟨Z2606,Z7384,Z2606,Z2606⟩,Z3397⟩,⟨⟨Z815,Z5478,Z815,Z815⟩,⟨Z1626,Z6767,Z1626,Z1626⟩,⟨Z2807,(R (R Z7567 u21 21) u85 85),Z2807,Z2807⟩,Z3749⟩⟩,⟨⟨⟨Z181,Z4987,Z181,Z181⟩,⟨Z1108,Z5757,Z1108,Z1108⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R Z6959 u21 21) u85 85),(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z508,Z5146,Z508,Z508⟩,⟨Z1330,Z5954,Z1330,Z1330⟩,⟨(R u47 Z2439 47),(R Z7239 u99 99),(R u47 Z2439 47),(R u47 Z2439 47)⟩,Z3273⟩,⟨⟨Z695,Z5371,Z695,Z695⟩,⟨Z1510,(R (R Z6446 u21 21) u85 85),Z1510,Z1510⟩,⟨Z2657,(R (R (R Z7421 u21 21) u85 85) u119 119),Z2657,Z2657⟩,Z3456⟩,⟨⟨Z894,Z5559,Z894,Z894⟩,⟨Z1653,Z6795,Z1653,Z1653⟩,⟨Z2864,(R (R (R Z7601 u21 21) u85 85) u99 99),Z2864,Z2864⟩,Z3814⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5026,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1140,Z5785,Z1140,Z1140⟩,⟨(R u44 Z2239 44),(R Z6983 u99 99),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z3138 121)⟩,⟨⟨Z576,Z5179,Z576,Z576⟩,⟨(R u91 Z1383 91),Z6006,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2477,(R Z7298 u99 99),Z2477,Z2477⟩,Z3299⟩,⟨⟨Z713,Z5405,Z713,Z713⟩,⟨Z1539,(R Z6616 u104 104),Z1539,Z1539⟩,⟨Z2680,(R (R Z7466 u104 104) u119 119),Z2680,Z2680⟩,Z3593⟩,⟨⟨Z926,Z5621,Z926,Z926⟩,⟨Z1818,Z6823,Z1818,Z1818⟩,⟨Z2896,Z7639,Z2896,Z2896⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,Z5632,Z932,Z932⟩,⟨(R u44 Z1827 44),Z6836,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2907 u119 119),(R Z7656 u99 99),(R Z2907 u119 119),(R Z2907 u119 119)⟩⟩,⟨⟨(R u8 Z364 8),Z5034,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨(R Z1145 u85 85),Z5792,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2244 44),(R (R Z7001 u99 99) u104 104),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3172⟩,⟨⟨Z586,Z5187,Z586,Z586⟩,⟨(R u91 Z1389 91),Z6042,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z7320 u21 21) u85 85),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3304⟩,⟨⟨Z718,Z5415,Z718,Z718⟩,⟨Z1544,(R Z6628 u104 104),Z1544,Z1544⟩,⟨Z2692,Z7478,Z2692,Z2692⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4633,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1001,Z5692,Z1001,Z1001⟩,⟨(R u37 Z1914 37),(R Z6915 u119 119),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u121 Z2940 121),(R (R Z7703 u99 99) u119 119),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z441 65),Z5077,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u8 Z1217 8),Z5829,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2350,Z7033,Z2350,Z2350⟩,Z3202⟩,⟨⟨Z647,Z5303,Z647,Z647⟩,⟨(R u91 Z1424 91),(R Z6095 u119 119),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2580,Z7349,Z2580,Z2580⟩,Z3351⟩,⟨⟨(R u8 Z785 8),Z5459,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u91 Z1586 91),Z6748,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2779,Z7509,Z2779,Z2779⟩,Z3691⟩⟩,⟨⟨⟨Z88,Z4953,Z88,Z88⟩,⟨Z1033,Z5734,Z1033,Z1033⟩,⟨Z2150,Z6943,Z2150,Z2150⟩,⟨(R u121 Z2978 121),(R Z7804 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z488,Z5124,Z488,Z488⟩,⟨(R Z1253 u72 72),Z5853,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u47 Z2392 47),(R (R (R Z7219 u21 21) u85 85) u104 104),(R u47 Z2392 47),(R u47 Z2392 47)⟩,(R Z3260 u111 111)⟩,⟨⟨Z681,Z5354,Z681,Z681⟩,⟨(R Z1499 u85 85),(R (R Z6406 u21 21) u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2646 u99 99) u119 119),(R Z7402 u99 99),(R (R Z2646 u99 99) u119 119),(R (R Z2646 u99 99) u119 119)⟩,Z3418⟩,⟨⟨(R Z825 u72 72),Z5491,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1635,(R Z6777 u119 119),Z1635,Z1635⟩,⟨Z2821,(R (R Z7575 u21 21) u85 85),Z2821,Z2821⟩,Z3756⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5009,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1113,Z5767,Z1113,Z1113⟩,⟨(R u44 Z2226 44),(R (R Z6967 u21 21) u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3074⟩,⟨⟨(R u91 Z541 91),Z5158,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1357,Z5969,Z1357,Z1357⟩,⟨(R u47 Z2444 47),(R Z7262 u99 99),(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3278⟩,⟨⟨Z702,Z5379,Z702,Z702⟩,⟨Z1515,(R Z6463 u104 104),Z1515,Z1515⟩,⟨Z2662,Z7430,Z2662,Z2662⟩,Z3509⟩,⟨⟨Z909,Z5591,Z909,Z909⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6807 u21 21) u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2869,(R (R (R Z7609 u21 21) u85 85) u104 104),Z2869,Z2869⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4265,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z936,Z5636,Z936,Z936⟩,⟨Z1837,(R Z6860 u104 104),Z1837,Z1837⟩,⟨(R u57 Z2916 57),(R Z7663 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u8 Z368 8),Z5041,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R Z1173 u7 7),Z5808,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u47 (R u37 Z2278 37) 47),(R (R Z7007 u99 99) u119 119),(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,Z3178⟩,⟨⟨Z605,Z5191,Z605,Z605⟩,⟨(R u91 Z1393 91),(R (R Z6052 u21 21) u85 85),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z7326 u21 21) u85 85),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3310⟩,⟨⟨(R u47 Z728 47),Z5427,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨Z1550,Z6716,Z1550,Z1550⟩,⟨(R u37 Z2703 37),(R (R Z7489 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4906,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1011,Z5712,Z1011,Z1011⟩,⟨(R u8 Z2030 8),(R Z6923 u99 99),(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨(R u121 Z2944 121),(R Z7728 u119 119),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z455,Z5085,Z455,Z455⟩,⟨Z1229,Z5833,Z1229,Z1229⟩,⟨Z2355,Z7176,Z2355,Z2355⟩,Z3206⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5315,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1428 91),Z6210,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2585,(R Z7364 u99 99),Z2585,Z2585⟩,Z3372⟩,⟨⟨(R u8 Z795 8),Z5463,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u91 Z1596 91),Z6752,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2797,(R Z7533 u99 99),Z2797,Z2797⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4961,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1038,Z5743,Z1038,Z1038⟩,⟨Z2162,Z6947,Z2162,Z2162⟩,⟨(R u121 Z2982 121),(R Z7812 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z497,Z5132,Z497,Z497⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5864,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u47 (R Z2403 u39 39) 47),Z7227,(R u47 (R Z2403 u39 39) 47),(R u47 (R Z2403 u39 39) 47)⟩,Z3265⟩,⟨⟨Z685,Z5361,Z685,Z685⟩,⟨Z1503,(R (R (R Z6418 u21 21) u85 85) u104 104),Z1503,Z1503⟩,⟨Z2650,(R (R Z7411 u21 21) u85 85),Z2650,Z2650⟩,Z3437⟩,⟨⟨Z830,Z5504,Z830,Z830⟩,⟨Z1644,Z6782,Z1644,Z1644⟩,⟨(R Z2831 u39 39),(R (R (R Z7580 u21 21) u85 85) u104 104),(R Z2831 u39 39),(R Z2831 u39 39)⟩,Z3793⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5016,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1133,Z5774,Z1133,Z1133⟩,⟨(R u44 Z2230 44),Z6971,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u91 Z550 91),Z5168,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1372 27),(R (R Z5978 u21 21) u85 85),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u44 Z2448 44),(R Z7269 u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3282⟩,⟨⟨Z706,Z5393,Z706,Z706⟩,⟨Z1519,(R Z6526 u119 119),Z1519,Z1519⟩,⟨Z2666,Z7438,Z2666,Z2666⟩,Z3564⟩,⟨⟨Z916,Z5600,Z916,Z916⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R Z6814 u21 21) u85 85),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2873,(R (R Z7620 u21 21) u85 85),Z2873,Z2873⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4301,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z970 91),Z5647,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1875 37),Z6880,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u121 Z2932 121),Z7675,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u8 Z372 8),Z5052,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1201,Z5818,Z1201,Z1201⟩,⟨(R u47 (R u37 Z2290 37) 47),(R Z7013 u104 104),(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,Z3192⟩,⟨⟨(R Z615 u108 108),Z5218,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1398 27),(R Z6068 u99 99),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2559,Z7332,Z2559,Z2559⟩,Z3314⟩,⟨⟨(R u71 Z755 71),Z5438,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u27 Z1559 27),Z6720,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2754,(R (R Z7495 u21 21) u85 85),Z2754,Z2754⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4912,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1021,Z5722,Z1021,Z1021⟩,⟨(R u121 Z2100 121),(R Z6930 u119 119),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2953 57),(R (R Z7773 u99 99) u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z475,Z5091,Z475,Z475⟩,⟨Z1236,Z5843,Z1236,Z1236⟩,⟨Z2374,(R Z7193 u99 99),Z2374,Z2374⟩,Z3210⟩,⟨⟨Z673,Z5340,Z673,Z673⟩,⟨Z1470,(R (R Z6298 u21 21) u85 85),Z1470,Z1470⟩,⟨Z2600,(R Z7374 u104 104),Z2600,Z2600⟩,Z3378⟩,⟨⟨Z809,Z5469,Z809,Z809⟩,⟨Z1620,Z6764,Z1620,Z1620⟩,⟨(R (R Z2803 u102 102) u117 117),(R (R Z7544 u104 104) u119 119),(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,Z3745⟩⟩,⟨⟨⟨Z141,Z4981,Z141,Z141⟩,⟨Z1095,Z5750,Z1095,Z1095⟩,⟨(R u47 (R u44 Z2175 44) 47),Z6955,(R u47 (R u44 Z2175 44) 47),(R u47 (R u44 Z2175 44) 47)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7816 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z504,Z5139,Z504,Z504⟩,⟨Z1321,Z5871,Z1321,Z1321⟩,⟨(R u47 (R u44 Z2436 44) 47),Z7234,(R u47 (R u44 Z2436 44) 47),(R u47 (R u44 Z2436 44) 47)⟩,Z3270⟩,⟨⟨Z689,Z5366,Z689,Z689⟩,⟨Z1507,(R (R Z6438 u21 21) u85 85),Z1507,Z1507⟩,⟨Z2654,(R (R Z7417 u21 21) u85 85),Z2654,Z2654⟩,Z3446⟩,⟨⟨Z883,Z5508,Z883,Z883⟩,⟨Z1649,Z6790,Z1649,Z1649⟩,⟨Z2861,(R (R Z7587 u21 21) u85 85),Z2861,Z2861⟩,Z3810⟩⟩,⟨⟨⟨Z272,Z5022,Z272,Z272⟩,⟨Z1137,Z5780,Z1137,Z1137⟩,⟨(R u44 Z2234 44),Z6978,(R u44 Z2234 44),(R u44 Z2234 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z558 91),Z5175,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1380 91),(R Z5994 u99 99),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2453 44),(R Z7288 u119 119),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3292⟩,⟨⟨Z710,Z5402,Z710,Z710⟩,⟨Z1530,(R (R Z6572 u99 99) u104 104),Z1530,Z1530⟩,⟨Z2673,(R Z7462 u104 104),Z2673,Z2673⟩,Z3578⟩,⟨⟨Z922,Z5606,Z922,Z922⟩,⟨(R Z1786 u39 39),Z6818,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2877,(R (R (R Z7630 u21 21) u85 85) u119 119),Z2877,Z2877⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4561,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z980 91),Z5656,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1907 37),Z6905,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u121 Z2936 121),(R Z7685 u119 119),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z406,Z5072,Z406,Z406⟩,⟨Z1208,Z5822,Z1208,Z1208⟩,⟨Z2333,Z7024,Z2333,Z2333⟩,Z3198⟩,⟨⟨Z628,Z5285,Z628,Z628⟩,⟨(R u27 Z1403 27),Z6088,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u98 Z2573 98),Z7339,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3321⟩,⟨⟨(R Z773 u111 111),Z5450,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u27 Z1571 27),Z6727,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2774,Z7501,Z2774,Z2774⟩,Z3665⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4935,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1028,Z5729,Z1028,Z1028⟩,⟨(R u44 Z2118 44),(R Z6937 u99 99),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2974 121),(R Z7784 u99 99),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z482,Z5116,Z482,Z482⟩,⟨(R Z1248 u72 72),Z5849,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2379 u102 102) u109 109),Z7209,(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,(R u47 Z3225 47)⟩,⟨⟨Z677,Z5349,Z677,Z677⟩,⟨(R Z1494 u85 85),Z6340,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2613,Z7385,Z2613,Z2613⟩,Z3412⟩,⟨⟨Z816,Z5481,Z816,Z816⟩,⟨Z1629,Z6768,Z1629,Z1629⟩,⟨Z2808,(R (R (R Z7569 u21 21) u85 85) u99 99),Z2808,Z2808⟩,Z3750⟩⟩,⟨⟨⟨Z182,Z5003,Z182,Z182⟩,⟨Z1109,Z5761,Z1109,Z1109⟩,⟨(R (R Z2219 u108 108) u111 111),(R (R Z6960 u21 21) u85 85),(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z509,Z5149,Z509,Z509⟩,⟨Z1350,Z5955,Z1350,Z1350⟩,⟨(R u47 (R u44 Z2440 44) 47),Z7244,(R u47 (R u44 Z2440 44) 47),(R u47 (R u44 Z2440 44) 47)⟩,Z3274⟩,⟨⟨Z698,Z5372,Z698,Z698⟩,⟨Z1511,(R Z6457 u99 99),Z1511,Z1511⟩,⟨Z2658,Z7423,Z2658,Z2658⟩,Z3489⟩,⟨⟨Z898,Z5562,Z898,Z898⟩,⟨Z1654,(R Z6798 u104 104),Z1654,Z1654⟩,⟨Z2865,(R (R (R Z7602 u21 21) u85 85) u99 99),Z2865,Z2865⟩,Z3816⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5029,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1141,Z5786,Z1141,Z1141⟩,⟨(R u44 Z2240 44),Z6986,(R u44 Z2240 44),(R u44 Z2240 44)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u44 Z578 44),Z5180,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1384 91),Z6014,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u111 111),Z7303,(R (R (R Z2482 u104 104) u108 108) u111 111),(R (R (R Z2482 u104 104) u108 108) u111 111)⟩,Z3300⟩,⟨⟨Z714,Z5408,Z714,Z714⟩,⟨Z1540,(R Z6618 u104 104),Z1540,Z1540⟩,⟨Z2685,(R Z7467 u104 104),Z2685,Z2685⟩,Z3595⟩,⟨⟨Z927,Z5625,Z927,Z927⟩,⟨(R u44 Z1823 44),Z6825,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2898,Z7640,Z2898,Z2898⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z933,Z5633,Z933,Z933⟩,⟨Z1828,(R (R Z6848 u99 99) u104 104),Z1828,Z1828⟩,⟨(R (R Z2908 u104 104) u119 119),(R Z7657 u99 99),(R (R Z2908 u104 104) u119 119),(R (R Z2908 u104 104) u119 119)⟩⟩,⟨⟨(R u8 Z365 8),Z5035,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1146 u85 85),Z5793,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 Z2245 44),(R Z7003 u99 99),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3173⟩,⟨⟨Z593,Z5188,Z593,Z593⟩,⟨(R u91 Z1390 91),Z6044,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2516 121),(R (R Z7321 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3305⟩,⟨⟨Z720,Z5416,Z720,Z720⟩,⟨Z1546,Z6692,Z1546,Z1546⟩,⟨Z2693,Z7483,Z2693,Z2693⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4635,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1002,Z5703,Z1002,Z1002⟩,⟨(R u37 Z1915 37),Z6917,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u121 Z2941 121),Z7719,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z443 65),Z5082,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u8 Z1218 8),Z5830,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2351,(R Z7034 u119 119),Z2351,Z2351⟩,Z3203⟩,⟨⟨Z650,Z5308,Z650,Z650⟩,⟨(R u91 Z1425 91),(R Z6096 u119 119),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u98 Z2581 98),Z7350,(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3352⟩,⟨⟨(R u8 Z788 8),Z5460,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u91 Z1590 91),Z6749,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2790,(R Z7510 u119 119),Z2790,Z2790⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4957,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1034,Z5735,Z1034,Z1034⟩,⟨(R u98 Z2152 98),(R Z6944 u119 119),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 Z2979 121),(R Z7805 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z492,Z5125,Z492,Z492⟩,⟨Z1254,Z5854,Z1254,Z1254⟩,⟨(R u47 Z2394 47),(R (R Z7221 u21 21) u85 85),(R u47 Z2394 47),(R u47 Z2394 47)⟩,(R (R Z3262 u111 111) u119 119)⟩,⟨⟨Z682,Z5355,Z682,Z682⟩,⟨Z1500,(R (R (R Z6414 u21 21) u85 85) u99 99),Z1500,Z1500⟩,⟨Z2647,(R Z7403 u104 104),Z2647,Z2647⟩,Z3420⟩,⟨⟨(R Z827 u72 72),Z5493,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1640,Z6779,Z1640,Z1640⟩,⟨(R Z2827 u39 39),(R (R (R Z7576 u21 21) u85 85) u119 119),(R Z2827 u39 39),(R Z2827 u39 39)⟩,Z3757⟩⟩,⟨⟨⟨Z191,Z5010,Z191,Z191⟩,⟨Z1114,Z5769,Z1114,Z1114⟩,⟨(R u44 Z2227 44),(R (R Z6968 u21 21) u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u91 Z544 91),Z5161,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1358,Z5970,Z1358,Z1358⟩,⟨(R u47 Z2445 47),(R (R Z7263 u99 99) u119 119),(R u47 Z2445 47),(R u47 Z2445 47)⟩,Z3279⟩,⟨⟨Z703,Z5386,Z703,Z703⟩,⟨Z1516,(R Z6464 u104 104),Z1516,Z1516⟩,⟨Z2663,Z7431,Z2663,Z2663⟩,Z3510⟩,⟨⟨Z910,Z5594,Z910,Z910⟩,⟨(R u98 Z1752 98),(R (R (R Z6809 u21 21) u85 85) u99 99),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2870,(R (R (R (R Z7610 u21 21) u85 85) u104 104) u119 119),Z2870,Z2870⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4267,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u27 Z941 27),Z5637,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u44 Z1838 44),(R (R Z6861 u104 104) u119 119),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u57 Z2929 57),(R Z7664 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u8 Z369 8),Z5047,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u71 Z1180 71),Z5811,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u37 Z2281 37),(R Z7008 u99 99),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3181⟩,⟨⟨Z608,Z5192,Z608,Z608⟩,⟨(R u27 Z1395 27),Z6054,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2541,(R (R Z7328 u21 21) u85 85),Z2541,Z2541⟩,Z3311⟩,⟨⟨Z751,Z5431,Z751,Z751⟩,⟨Z1552,Z6717,Z1552,Z1552⟩,⟨(R u37 Z2712 37),(R (R Z7490 u21 21) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4908,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1014,Z5717,Z1014,Z1014⟩,⟨(R u8 Z2031 8),(R Z6924 u104 104),(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨(R u121 Z2945 121),(R Z7730 u119 119),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z459,Z5086,Z459,Z459⟩,⟨Z1231,Z5834,Z1231,Z1231⟩,⟨Z2367,(R Z7179 u99 99),Z2367,Z2367⟩,Z3207⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5316,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1429 91),Z6250,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u98 Z2586 98),(R Z7366 u99 99),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3373⟩,⟨⟨Z804,Z5465,Z804,Z804⟩,⟨(R u91 Z1597 91),Z6753,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2800 u102 102) u117 117),(R Z7536 u99 99),(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4962,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1039,Z5747,Z1039,Z1039⟩,⟨(R u98 Z2163 98),Z6948,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7813 u104 104) u119 119),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z498,Z5134,Z498,Z498⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5865,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u47 (R Z2404 u39 39) 47),(R Z7229 u99 99),(R u47 (R Z2404 u39 39) 47),(R u47 (R Z2404 u39 39) 47)⟩,Z3266⟩,⟨⟨Z686,Z5362,Z686,Z686⟩,⟨Z1504,(R (R (R Z6420 u21 21) u85 85) u104 104),Z1504,Z1504⟩,⟨Z2651,(R (R Z7412 u21 21) u85 85),Z2651,Z2651⟩,Z3441⟩,⟨⟨(R u65 Z859 65),Z5505,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1646,(R Z6784 u99 99),Z1646,Z1646⟩,⟨(R Z2832 u39 39),(R (R Z7582 u21 21) u85 85),(R Z2832 u39 39),(R Z2832 u39 39)⟩,Z3794⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5017,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1134,Z5775,Z1134,Z1134⟩,⟨(R u44 Z2231 44),(R Z6973 u99 99),(R u44 Z2231 44),(R u44 Z2231 44)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u91 Z554 91),Z5171,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1377 27),Z5982,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2449,(R (R Z7270 u104 104) u119 119),Z2449,Z2449⟩,Z3283⟩,⟨⟨Z707,Z5399,Z707,Z707⟩,⟨Z1520,(R (R Z6569 u99 99) u104 104),Z1520,Z1520⟩,⟨Z2667,Z7441,Z2667,Z2667⟩,Z3566⟩,⟨⟨Z918,Z5601,Z918,Z918⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z6815 u21 21) u85 85),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2874,(R (R (R Z7621 u21 21) u85 85) u119 119),Z2874,Z2874⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4303,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z971 91),Z5648,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1876 37),Z6901,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u121 Z2933 121),(R Z7676 u119 119),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u8 Z373 8),Z5053,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u8 Z1204 8),Z5819,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u47 (R u37 Z2291 37) 47),(R (R Z7014 u104 104) u119 119),(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,Z3193⟩,⟨⟨(R Z616 u108 108),Z5243,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1399 27),(R Z6070 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2564 u34 34),(R Z7334 u99 99),(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3315⟩,⟨⟨(R u71 Z758 71),Z5439,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u27 Z1560 27),(R Z6722 u99 99),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2760,(R (R Z7497 u21 21) u85 85),Z2760,Z2760⟩,Z3651⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4913,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1025,Z5725,Z1025,Z1025⟩,⟨(R u121 Z2106 121),Z6932,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2955 57),(R (R (R Z7774 u99 99) u104 104) u119 119),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z478,Z5098,Z478,Z478⟩,⟨Z1238,Z5844,Z1238,Z1238⟩,⟨(R (R Z2376 u102 102) u109 109),(R Z7194 u104 104),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,Z3211⟩,⟨⟨Z674,Z5341,Z674,Z674⟩,⟨Z1476,Z6302,Z1476,Z1476⟩,⟨Z2601,(R (R Z7375 u104 104) u119 119),Z2601,Z2601⟩,Z3380⟩,⟨⟨Z810,Z5473,Z810,Z810⟩,⟨Z1621,Z6765,Z1621,Z1621⟩,⟨(R (R Z2804 u102 102) u117 117),(R Z7545 u104 104),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3746⟩⟩,⟨⟨⟨Z165,Z4983,Z165,Z165⟩,⟨Z1106,Z5751,Z1106,Z1106⟩,⟨(R u44 Z2179 44),(R Z6957 u119 119),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7817 u104 104) u119 119),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z506,Z5143,Z506,Z506⟩,⟨Z1324,Z5872,Z1324,Z1324⟩,⟨(R u47 Z2437 47),Z7235,(R u47 Z2437 47),(R u47 Z2437 47)⟩,Z3271⟩,⟨⟨Z690,Z5369,Z690,Z690⟩,⟨Z1508,(R (R (R Z6442 u21 21) u85 85) u119 119),Z1508,Z1508⟩,⟨Z2655,(R (R Z7419 u21 21) u85 85),Z2655,Z2655⟩,Z3447⟩,⟨⟨Z885,Z5538,Z885,Z885⟩,⟨Z1651,(R Z6791 u119 119),Z1651,Z1651⟩,⟨Z2862,(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),Z2862,Z2862⟩,Z3811⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5024,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1138,Z5783,Z1138,Z1138⟩,⟨(R u44 Z2235 44),Z6979,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z3118 57)⟩,⟨⟨Z560,Z5177,Z560,Z560⟩,⟨(R u91 Z1381 91),(R Z5998 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2454 44),(R Z7292 u119 119),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3296⟩,⟨⟨Z711,Z5403,Z711,Z711⟩,⟨Z1533,(R Z6613 u104 104),Z1533,Z1533⟩,⟨Z2676,(R Z7464 u104 104),Z2676,Z2676⟩,Z3589⟩,⟨⟨Z924,Z5613,Z924,Z924⟩,⟨(R Z1787 u39 39),(R Z6820 u99 99),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2878,(R Z7634 u99 99),Z2878,Z2878⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4575,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z982 91),Z5659,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1908 37),(R Z6908 u99 99),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u121 Z2937 121),(R Z7699 u99 99),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z411 1),Z5073,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u8 Z1209 8),Z5823,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2339,(R Z7025 u119 119),Z2339,Z2339⟩,Z3199⟩,⟨⟨Z640,Z5287,Z640,Z640⟩,⟨(R u91 Z1421 91),Z6092,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2574,Z7340,Z2574,Z2574⟩,Z3326⟩,⟨⟨Z777,Z5452,Z777,Z777⟩,⟨(R u91 Z1580 91),Z6728,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2775,(R Z7503 u99 99),Z2775,Z2775⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4939,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1029,Z5730,Z1029,Z1029⟩,⟨(R u44 Z2129 44),(R Z6938 u104 104),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2975 121),(R Z7791 u99 99),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z484,Z5117,Z484,Z484⟩,⟨Z1249,Z5850,Z1249,Z1249⟩,⟨(R (R Z2380 u102 102) u109 109),(R (R Z7215 u21 21) u85 85),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,(R u47 Z3231 47)⟩,⟨⟨Z678,Z5350,Z678,Z678⟩,⟨(R Z1495 u85 85),(R (R Z6350 u21 21) u85 85),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2641 u99 99) u119 119),Z7392,(R (R Z2641 u99 99) u119 119),(R (R Z2641 u99 99) u119 119)⟩,Z3413⟩,⟨⟨Z819,Z5484,Z819,Z819⟩,⟨Z1630,(R Z6771 u104 104),Z1630,Z1630⟩,⟨Z2811,(R (R (R Z7570 u21 21) u85 85) u104 104),Z2811,Z2811⟩,Z3752⟩⟩,⟨⟨⟨Z187,Z5004,Z187,Z187⟩,⟨Z1110,Z5763,Z1110,Z1110⟩,⟨(R (R Z2220 u99 99) u108 108),(R (R (R Z6962 u21 21) u85 85) u99 99),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,Z3052⟩,⟨⟨Z510,Z5152,Z510,Z510⟩,⟨Z1354,Z5956,Z1354,Z1354⟩,⟨(R u47 (R u44 Z2441 44) 47),Z7245,(R u47 (R u44 Z2441 44) 47),(R u47 (R u44 Z2441 44) 47)⟩,Z3275⟩,⟨⟨Z699,Z5376,Z699,Z699⟩,⟨Z1512,(R Z6459 u99 99),Z1512,Z1512⟩,⟨Z2659,(R Z7425 u99 99),Z2659,Z2659⟩,Z3491⟩,⟨⟨Z904,Z5568,Z904,Z904⟩,⟨Z1656,Z6800,Z1656,Z1656⟩,⟨Z2866,(R (R (R (R Z7603 u21 21) u85 85) u99 99) u119 119),Z2866,Z2866⟩,Z3817⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z5031,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1142 u85 85),Z5787,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u44 Z2241 44),Z6988,(R u44 Z2241 44),(R u44 Z2241 44)⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨(R u44 Z580 44),Z5181,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u91 Z1385 91),Z6016,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R (R Z2483 u104 104) u108 108) u111 111),Z7308,(R (R (R Z2483 u104 104) u108 108) u111 111),(R (R (R Z2483 u104 104) u108 108) u111 111)⟩,Z3301⟩,⟨⟨Z715,Z5409,Z715,Z715⟩,⟨Z1541,(R Z6620 u104 104),Z1541,Z1541⟩,⟨Z2686,Z7475,Z2686,Z2686⟩,Z3596⟩,⟨⟨Z929,Z5627,Z929,Z929⟩,⟨Z1824,Z6826,Z1824,Z1824⟩,⟨Z2900,(R Z7641 u119 119),Z2900,Z2900⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24775 ok24775)
