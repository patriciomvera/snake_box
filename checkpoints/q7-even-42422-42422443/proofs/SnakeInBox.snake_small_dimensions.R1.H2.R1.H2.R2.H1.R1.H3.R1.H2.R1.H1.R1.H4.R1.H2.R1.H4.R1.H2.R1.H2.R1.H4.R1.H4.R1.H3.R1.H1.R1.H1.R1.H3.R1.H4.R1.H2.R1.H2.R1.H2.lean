import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s30252 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326257) (lf 57349) (lf 57349)) (node (lf 6912548903) (lf 1117015862554853472) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933595545776) (lf 16577839214) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 69826572574823)) (node (node (lf 87420906365063) (lf 3375481) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941189316623) (lf 7895990176750040891422) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609976631447) (lf 103363488743436) (lf 122609976631447) (lf 122609976631447)) (lf 8121131093)) (node (node (lf 84122774184073) (lf 1080971124227833896) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916265447573) (lf 9150666023434607001652) (lf 103916265447573) (lf 103916265447573)) (node (lf 69825364418591) (lf 1044923084815204378) (lf 69825364418591) (lf 69825364418591)) (lf 141304224768237)) (node (node (lf 87421577519247) (lf 1135032463510175844) (lf 87421577519247) (lf 87421577519247)) (node (lf 4094124085) (lf 806229005090111500) (lf 4094124085) (lf 4094124085)) (node (lf 1099008066820260004) (lf 140749300564016) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304359002305))) (node (node (node (lf 1409392645) (lf 3522875) (lf 1409392645) (lf 1409392645)) (node (lf 10920724719606218145828) (lf 8412426949922274918424) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 876635) (lf 990876589544407066) (lf 876635) (lf 876635)) (lf 9372026984762366017710)) (node (node (lf 97317584773257) (lf 3441023) (lf 97317584773257) (lf 97317584773257)) (node (lf 16040452239) (lf 8855301933377975222302) (lf 16040452239) (lf 16040452239)) (node (lf 712729) (lf 81373390077966) (lf 712729) (lf 712729)) (lf 16443416757)) (node (node (lf 102815008776339) (lf 954870335466537012) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515687) (lf 9298113881832055013440) (lf 1515687) (lf 1515687)) (node (lf 140202699514015) (lf 129752707727386) (lf 140202699514015) (lf 140202699514015)) (lf 9445872513900345131196)) (node (node (lf 4362346521) (lf 783713206245113886) (lf 4362346521) (lf 4362346521)) (node (lf 16980091061) (lf 1112492472388780058) (lf 16980091061) (lf 16980091061)) (node (lf 9076870068535266394278) (lf 1900742) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 141303419248833))) (node (node (node (lf 10134560903) (lf 3244363) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160329) (lf 8855247886883911794712) (lf 128105521160329) (lf 128105521160329)) (node (lf 129757137707148) (lf 17180983424) (lf 129757137707148) (lf 129757137707148)) (lf 132507192074417)) (node (node (lf 5704687637) (lf 131951059927051) (lf 5704687637) (lf 5704687637)) (node (lf 106114751783081) (lf 6862972514117985091624) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376087579) (lf 891797398547021844) (lf 6376087579) (lf 6376087579)) (lf 9445854497302812360888)) (node (node (lf 6241624091) (lf 1144021520219095098) (lf 6241624091) (lf 6241624091)) (node (lf 3825639449) (lf 8412724220483030745172) (lf 3825639449) (lf 3825639449)) (node (lf 70925010313249) (lf 8707709967489032486944) (lf 70925010313249) (lf 70925010313249)) (lf 140203773386943)) (node (node (lf 1008911880453079192) (lf 837765197866680366) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325103) (lf 16577232932) (lf 12819325103) (lf 12819325103)) (node (lf 1117020816129425576) (lf 15839592556) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3326221))) (node (node (node (lf 756683911430455428) (lf 3539303) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1941669) (lf 9150548914451132366872) (lf 1941669) (lf 1941669)) (node (lf 14430134419) (lf 8117261023746805940236) (lf 14430134419) (lf 14430134419)) (lf 2007267)) (node (node (lf 5838675991) (lf 1144021517937393688) (lf 5838675991) (lf 5838675991)) (node (lf 1466419) (lf 9150422825756193669166) (lf 1466419) (lf 1466419)) (node (lf 12839492374438441861204) (lf 1044938477575569428) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17114816699)) (node (node (lf 34636831121423) (lf 1135023667417153620) (lf 34636831121423) (lf 34636831121423)) (node (lf 16711622809) (lf 135800423866400) (lf 16711622809) (lf 16711622809)) (node (lf 1876069) (lf 8117414159328276348964) (lf 1876069) (lf 1876069)) (lf 70927023611969)) (node (node (lf 10773348927598900822020) (lf 1135009370343440442) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 96718788228421268288241696) (lf 16577790150) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 68727060930667) (lf 3440927)))) (node (node (node (node (lf 1106053) (lf 3473717) (lf 1106053) (lf 1106053)) (node (lf 11342766215) (lf 1117024658647875696) (lf 11342766215) (lf 11342766215)) (node (lf 9445602263833815416992) (lf 17181892736) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 110621361578709332567834670)) (node (node (lf 927837190414786694) (lf 3473785) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12819243183) (lf 6862999530218191224862) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568553951382) (lf 990900779068653580) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8389566517)) (node (node (lf 101715094446217) (lf 878300895061114926) (lf 101715094446217) (lf 101715094446217)) (node (lf 134702322458773) (lf 8412670162993851039802) (lf 134702322458773) (lf 134702322458773)) (node (lf 105785658228184424395685918) (lf 96767358402586) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 139105067180221)) (node (node (lf 122608365592731) (lf 1135033563021803622) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723839311925) (lf 16577036300) (lf 68723839311925) (lf 68723839311925)) (node (lf 13208400242012121219110) (lf 990900782289879100) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 141304358904033))) (node (node (node (lf 303109) (lf 3375425) (lf 303109) (lf 303109)) (node (lf 128104447402149) (lf 6641584554839210524696) (lf 128104447402149) (lf 128104447402149)) (node (lf 1794253) (lf 11006967844) (lf 1794253) (lf 1794253)) (lf 9372022478413690945710)) (node (node (lf 792721505079361672) (lf 107212585435160) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 35737416622121) (lf 9298122870339612098590) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510256153) (lf 96766553096206) (lf 6510256153) (lf 6510256153)) (lf 974951)) (node (node (lf 119859250970779) (lf 1080971125033140276) (lf 119859250970779) (lf 119859250970779)) (node (lf 1466535) (lf 9150593972437638709312) (lf 1466535) (lf 1466535)) (node (lf 9371954918371161129118) (lf 1044956070164529178) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9445872510601273245884)) (node (node (lf 88521357598865) (lf 1008893187614048286) (lf 88521357598865) (lf 88521357598865)) (node (lf 4362592287) (lf 1112510064575086618) (lf 4362592287) (lf 4362592287)) (node (lf 136904835916005) (lf 999920076843630684) (lf 136904835916005) (lf 136904835916005)) (lf 9482770506746634698944))) (node (node (node (lf 11208351879) (lf 3195229) (lf 11208351879) (lf 11208351879)) (node (lf 1532079) (lf 7896044216647034552344) (lf 1532079) (lf 1532079)) (node (lf 7449731087) (lf 5903624713299868942348) (lf 7449731087) (lf 7449731087)) (lf 141303419314353)) (node (node (lf 99516071190661) (lf 139651064135806) (lf 99516071190661) (lf 99516071190661)) (node (lf 132504104607919) (lf 8264979106917989695528) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832853147) (lf 9445426601454356086804) (lf 14832853147) (lf 14832853147)) (lf 2056315)) (node (node (lf 4093911053) (lf 1026927930309902400) (lf 4093911053) (lf 4093911053)) (node (lf 8120705081) (lf 9298185950421209350228) (lf 8120705081) (lf 8120705081)) (node (lf 141302345490593) (lf 1062958374448889888) (lf 141302345490593) (lf 141302345490593)) (lf 9445881518900173848766)) (node (node (lf 1335331) (lf 1135002773273673774) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 1112519961656279088) (lf 17114325167) (lf 17114325167)) (node (lf 7449976939) (lf 140753327095916) (lf 7449976939) (lf 7449976939)) (lf 3293455))) (node (node (node (lf 106507) (lf 3260781) (lf 106507) (lf 106507)) (node (lf 12685025445) (lf 9150593950447406153752) (lf 12685025445) (lf 12685025445)) (node (lf 6241820693) (lf 9445426597056309575692) (lf 6241820693) (lf 6241820693)) (lf 2023635)) (node (node (lf 10268893319) (lf 963877533244899358) (lf 10268893319) (lf 10268893319)) (node (lf 417811) (lf 8412553066105004310580) (lf 417811) (lf 417811)) (node (lf 139103053717709) (lf 122055723565076) (lf 139103053717709) (lf 139103053717709)) (lf 68727732019293)) (node (node (lf 86440483642843358226989070) (lf 1080981571400237142) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12819341499) (lf 98415687041036) (lf 12819341499) (lf 12819341499)) (node (lf 7315693605) (lf 122056797306916) (lf 7315693605) (lf 7315693605)) (lf 70926889525345)) (node (node (lf 125906229436579) (lf 1116998270368809024) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197744817) (lf 16577691740) (lf 141300197744817) (lf 141300197744817)) (lf 1639378441600868458) (lf 3227941)))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 1204359) (lf 1204359)) (node (lf 11745419399) (lf 1144050654458658936) (lf 11745419399) (lf 11745419399)) (node (lf 827477) (lf 108861047504908) (lf 827477) (lf 827477)) (lf 132507192090855)) (node (node (lf 88520417992845) (lf 3375485) (lf 88520417992845) (lf 88520417992845)) (node (lf 131403519221927) (lf 9150395795362336374814) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510272597) (lf 120955675049996) (lf 6510272597) (lf 6510272597)) (lf 16712114405)) (node (node (lf 828750302635278484) (lf 1008913530592428078) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9002839869819446395028) (lf 8265105217603160948794) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 140202833862863) (lf 103364428267546) (lf 140202833862863) (lf 140202833862863)) (lf 141304224719037)) (node (node (lf 8191210140627843104918) (lf 1144046259834699888) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557187765) (lf 16577052686) (lf 106115557187765) (lf 106115557187765)) (node (lf 128108608643271) (lf 129754989428796) (lf 128108608643271) (lf 128108608643271)) (lf 141304224751841))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 97318121808009) (lf 6862972505321892069400) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925327) (lf 1622152) (lf 1925327) (lf 1925327)) (lf 70926084202545)) (node (node (lf 14161191059) (lf 107214464483380) (lf 14161191059) (lf 14161191059)) (node (lf 1369129474381430824) (lf 9150593953745941037086) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 991329) (lf 122055320911886) (lf 991329) (lf 991329)) (lf 2023655)) (node (node (lf 2214813709) (lf 878307492936286266) (lf 2214813709) (lf 2214813709)) (node (lf 2023615) (lf 9150666030031676768320) (lf 2023615) (lf 2023615)) (node (lf 6510338141) (lf 90170691190816) (lf 6510338141) (lf 6510338141)) (lf 115457138711704186634616894)) (node (node (lf 123705863954577) (lf 1144001176435408926) (lf 123705863954577) (lf 123705863954577)) (node (lf 8523341883) (lf 10738393120) (lf 8523341883) (lf 8523341883)) (node (lf 136904835915945) (lf 15571058780) (lf 136904835915945) (lf 136904835915945)) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12550791331) (lf 9150422813661565763608) (lf 12550791331) (lf 12550791331)) (node (lf 16040845519) (lf 8117234002149041668108) (lf 16040845519) (lf 16040845519)) (lf 1153054011731804336)) (node (node (lf 810731505810817156) (lf 878307490654584856) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953460881) (lf 9150620980841263448104) (lf 12953460881) (lf 12953460881)) (node (lf 14698569883) (lf 8117288049742616723476) (lf 14698569883) (lf 14698569883)) (lf 8523833403)) (node (node (lf 6241296397) (lf 1135014321366990912) (lf 6241296397) (lf 6241296397)) (node (lf 12416622761) (lf 9298276029010826690656) (lf 12416622761) (lf 12416622761)) (node (lf 140752589668512) (lf 129753110380576) (lf 140752589668512) (lf 140752589668512)) (lf 70927023841393)) (node (node (lf 15235063971) (lf 1035926880006225972) (lf 15235063971) (lf 15235063971)) (node (lf 70922862583857) (lf 16577429564) (lf 70922862583857) (lf 70922862583857)) (lf 16846266603) (lf 3408153))) (node (node (node (lf 147335430619140) (lf 3211631) (lf 147335430619140) (lf 147335430619140)) (node (lf 15906349233) (lf 6420223629252828135454) (lf 15906349233) (lf 15906349233)) (node (lf 134705007206549) (lf 8117288045344570212364) (lf 134705007206549) (lf 134705007206549)) (lf 2056371)) (node (node (lf 10671546503) (lf 1116999920575774750) (lf 10671546503) (lf 10671546503)) (node (lf 1466515) (lf 8855301945472603127860) (lf 1466515) (lf 1466515)) (node (lf 1135030266232520908) (lf 140747421515796) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 70926889361469)) (node (node (lf 88521357615247) (lf 1026943873429831776) (lf 88521357615247) (lf 88521357615247)) (node (lf 138001394393243) (lf 135802303610940) (lf 138001394393243) (lf 138001394393243)) (node (lf 130307497681061) (lf 140748495257636) (lf 130307497681061) (lf 130307497681061)) (lf 70926621089857)) (node (node (lf 125906229469349) (lf 1026937272937513044) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557105825) (lf 1900595) (lf 106115557105825) (lf 106115557105825)) (lf 16980484331) (lf 3408169)))) (node (node (node (node (lf 1597587) (lf 3522871) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 6641539518842936737816) (lf 1384489) (lf 1384489)) (node (lf 1035941177349128326) (lf 9530572814) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 140203907735759)) (node (node (lf 97317584773263) (lf 3539325) (lf 97317584773263) (lf 97317584773263)) (node (lf 11745419407) (lf 8412553054010376405022) (lf 11745419407) (lf 11745419407)) (node (lf 794711) (lf 130851279847436) (lf 794711) (lf 794711)) (lf 16980549845)) (node (node (lf 1269787) (lf 1116999921649516590) (lf 1269787) (lf 1269787)) (node (lf 319511) (lf 9150593969139103825978) (lf 319511) (lf 319511)) (node (lf 122610245099679) (lf 990900780008177690) (lf 122610245099679) (lf 122610245099679)) (lf 139104664527069)) (node (node (lf 1318945) (lf 711652313672171544) (lf 1318945) (lf 1318945)) (node (lf 16980091067) (lf 9933086740) (lf 16980091067) (lf 16980091067)) (node (lf 131407143526599) (lf 8707854098070271393852) (lf 131407143526599) (lf 131407143526599)) (lf 141304224555201))) (node (node (node (lf 1105927) (lf 3293509) (lf 1105927) (lf 1105927)) (node (lf 128104447385737) (lf 7896017195049270280216) (lf 128104447385737) (lf 128104447385737)) (node (lf 1053962173398220994) (lf 14899282014) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 1657395039200722992)) (node (node (lf 1220629) (lf 117660831580246) (lf 1220629) (lf 1220629)) (node (lf 1369155863667154984) (lf 9150611968144450551838) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1794139) (lf 140747018862606) (lf 1794139) (lf 1794139)) (lf 141303956283625)) (node (node (lf 4093861909) (lf 1026927929907249210) (lf 4093861909) (lf 4093861909)) (node (lf 9076653869361316282518) (lf 9372062987713613070400) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510338081) (lf 891816091050278944) (lf 6510338081) (lf 6510338081)) (lf 141304358887647)) (node (node (lf 123708011454617) (lf 1008898685172187176) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575611) (lf 127554086658080) (lf 12953575611) (lf 12953575611)) (node (lf 136905372803241) (lf 15571075166) (lf 136905372803241) (lf 136905372803241)) (lf 3195149))) (node (node (node (lf 92919001325701) (lf 3359079) (lf 92919001325701) (lf 92919001325701)) (node (lf 1450125) (lf 8265096191712208519192) (lf 1450125) (lf 1450125)) (node (lf 14430150867) (lf 6493947545257412608012) (lf 14430150867) (lf 14430150867)) (lf 1007667)) (node (node (lf 954862087049461892) (lf 1026927927625547800) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 132504104607913) (lf 7822257252446690033710) (lf 132504104607913) (lf 132504104607913)) (node (lf 68725987057749) (lf 8117360107336654782484) (lf 68725987057749) (lf 68725987057749)) (lf 16980599003)) (node (node (lf 10478164998020239933452) (lf 1026937276360065108) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 12953526425) (lf 9298276037806919712880) (lf 12953526425) (lf 12953526425)) (node (lf 15504023779) (lf 8707854082677108604960) (lf 15504023779) (lf 15504023779)) (lf 70927023808609)) (node (node (lf 1351717) (lf 1008908580776837178) (lf 1351717) (lf 1351717)) (node (lf 70922862534705) (lf 1622135) (lf 70922862534705) (lf 70922862534705)) (lf 1958123) (lf 3440925))) (node (node (node (lf 1171471) (lf 3441009) (lf 1171471) (lf 1171471)) (node (lf 15906152589) (lf 8264898036627138740254) (lf 15906152589) (lf 15906152589)) (node (lf 1098999269653364884) (lf 96766418878476) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9224480056518695862450)) (node (node (lf 1253401) (lf 878304193193394216) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337380) (lf 9150593965840568942644) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825498701911) (lf 6936696432321592819738) (lf 69825498701911) (lf 69825498701911)) (lf 114852675792889672658288700)) (node (node (lf 122606352326807) (lf 1135030264486920288) (lf 122606352326807) (lf 122606352326807)) (node (lf 1548349) (lf 2023560) (lf 1548349) (lf 1548349)) (node (lf 134706081079461) (lf 122057602613296) (lf 134706081079461) (lf 134706081079461)) (lf 116061638510497148122693696)) (node (node (lf 125906229436549) (lf 1144030863249358932) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197695665) (lf 15839158380) (lf 141300197695665) (lf 141300197695665)) (lf 16175177933) (lf 3440943))))) (node (node (node (node (node (lf 155655) (lf 3375413) (lf 155655) (lf 155655)) (node (lf 6912598055) (lf 1135030261064368224) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933595545760) (lf 17180917811) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 62129856897071)) (node (node (lf 96217938927759) (lf 3408249) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026184060943) (lf 8264925058224903012382) (lf 61026184060943) (lf 61026184060943)) (node (lf 118211661586583) (lf 8117414146134136815628) (lf 118211661586583) (lf 118211661586583)) (lf 8121131061)) (node (node (lf 88520954929289) (lf 1116999921246863400) (lf 88520954929289) (lf 88520954929289)) (node (lf 101716973625493) (lf 9372026952319524274228) (lf 101716973625493) (lf 101716973625493)) (node (lf 105785658228184424664186958) (lf 8707583863400931000346) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224768221)) (node (node (lf 122606218076311) (lf 1144039662764933220) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723570860085) (lf 1112473779751305228) (lf 68723570860085) (lf 68723570860085)) (node (lf 1099008067021611172) (lf 8191345257408394657840) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 141304358969585))) (node (node (node (lf 2483134469) (lf 3277117) (lf 2483134469) (lf 2483134469)) (node (lf 1333096278779019300) (lf 8486213926217247342616) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1486246157188972554) (lf 127553684701210) (lf 1486246157188972554) (lf 1486246157188972554)) (lf 8855513644349823500462)) (node (node (lf 792713258540826760) (lf 3539327) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 131404458745999) (lf 9150539910550412492830) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120885273) (lf 84671925010446) (lf 8120885273) (lf 8120885273)) (lf 9298276040562678857908)) (node (node (lf 120409073901723) (lf 1008913530995081268) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515671) (lf 8265105220901695832128) (lf 1515671) (lf 1515671)) (node (lf 9371954918371161194702) (lf 130852219371546) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445872513900345000124)) (node (node (lf 6510092321) (lf 864777999537930270) (lf 6510092321) (lf 6510092321)) (node (lf 1135012671898730676) (lf 10335182874) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 9076843046387410583718) (lf 15839314028) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 9482770506747171700960))) (node (node (node (lf 11208302727) (lf 3260747) (lf 11208302727) (lf 11208302727)) (node (lf 6789194545579406164104) (lf 9150395792063801491480) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695823) (lf 129757942448236) (lf 1695823) (lf 1695823)) (lf 141303419363505)) (node (node (lf 83418980840614172431630340) (lf 131954482741360) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318524493969) (lf 6862999535715749363752) (lf 97318524493969) (lf 97318524493969)) (node (lf 14967087323) (lf 84672327663636) (lf 14967087323) (lf 14967087323)) (lf 1153058410315284664)) (node (node (lf 2214764557) (lf 954870336271843392) (lf 2214764557) (lf 2214764557)) (node (lf 8120639541) (lf 8855446078252865290324) (lf 8120639541) (lf 8120639541)) (node (lf 8657838113) (lf 13288865824) (lf 8657838113) (lf 8657838113)) (lf 9445881521099734106334)) (node (node (lf 1008911880453079184) (lf 864786795630952494) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12819325087) (lf 11811577904) (lf 12819325087) (lf 12819325087)) (node (lf 1117024664621465768) (lf 15973810286) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3162383))) (node (node (node (lf 756688309476966532) (lf 3178861) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1548429) (lf 9298122867041077215256) (lf 1548429) (lf 1548429)) (node (lf 8043744303020015894674) (lf 8191048000041778364428) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2007251)) (node (node (lf 5838725143) (lf 878300893987373086) (lf 5838725143) (lf 5838725143)) (node (lf 434227) (lf 8855464071760653877294) (lf 434227) (lf 434227)) (node (lf 139103053766869) (lf 13288767508) (lf 139103053766869) (lf 139103053766869)) (lf 16846119099)) (node (node (lf 52229017165839) (lf 1144030866671910996) (lf 52229017165839) (lf 52229017165839)) (node (lf 1531963) (lf 2023475) (lf 1531963) (lf 1531963)) (node (lf 7315693667) (lf 13288898596) (lf 7315693667) (lf 7315693667)) (lf 70926889590897)) (node (node (lf 10773348927599102173188) (lf 1144016569598197818) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 106115691421857) (lf 14764703795) (lf 106115691421857) (lf 106115691421857)) (lf 68726792478821) (lf 3490079)))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 1204357) (lf 1204357)) (node (lf 15503532199) (lf 1135039057157390448) (lf 15503532199) (lf 15503532199)) (node (lf 1630403) (lf 1112519964743286878) (lf 1630403) (lf 1630403)) (lf 110620845065368920025317422)) (node (node (lf 927837191354318991) (lf 3539321) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11879702671) (lf 7896017198347805163550) (lf 11879702671) (lf 11879702671)) (node (lf 1108003719927611542) (lf 999907978323410956) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 7852564533)) (node (node (lf 101715631349897) (lf 878304193596047406) (lf 101715631349897) (lf 101715631349897)) (node (lf 6936804533563976614036) (lf 8486457139288823463994) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 140202833862875) (lf 8117360110635189665818) (lf 140202833862875) (lf 140202833862875)) (lf 139105067049149)) (node (node (lf 122608365592719) (lf 1144040762276560998) (lf 122608365592719) (lf 122608365592719)) (node (lf 8389140541) (lf 1112510063635562508) (lf 8389140541) (lf 8389140541)) (node (lf 1612353544697692198) (lf 120958896275516) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 141304358904001))) (node (node (node (lf 9463472261) (lf 3408193) (lf 9463472261) (lf 9463472261)) (node (lf 97318121824393) (lf 6862945483724127797272) (lf 97318121824393) (lf 97318121824393)) (node (lf 1925325) (lf 11812274224) (lf 1925325) (lf 1925325)) (lf 1974385)) (node (node (lf 1204243) (lf 107212988088350) (lf 1204243) (lf 1204243)) (node (lf 62125695688745) (lf 8412724190796216795166) (lf 62125695688745) (lf 62125695688745)) (node (lf 991317) (lf 103363622961166) (lf 991317) (lf 991317)) (lf 974935)) (node (node (lf 119859250946194) (lf 1116999922052169780) (lf 119859250946194) (lf 119859250946194)) (node (lf 1466519) (lf 9298167925027583557696) (lf 1466519) (lf 1466519)) (node (lf 9371954918370892693662) (lf 8707854079378573721626) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 2089087)) (node (node (lf 106113677910169) (lf 1080950781652107294) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523358271) (lf 127553684004890) (lf 8523358271) (lf 8523358271)) (node (lf 128108608659625) (lf 129757942956140) (lf 128108608659625) (lf 128108608659625)) (lf 9482770504547611443392))) (node (node (node (lf 13355835527) (lf 3244381) (lf 13355835527) (lf 13355835527)) (node (lf 1925295) (lf 8264979098121896673304) (lf 1925295) (lf 1925295)) (node (lf 14966972615) (lf 6936642381429482881036) (lf 14966972615) (lf 14966972615)) (lf 1153054011731837160)) (node (node (lf 117108257235077) (lf 878288798956634136) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953460905) (lf 8486340035802906968104) (lf 12953460905) (lf 12953460905)) (node (lf 14967070931) (lf 6936696429023057936404) (lf 14967070931) (lf 14967070931)) (lf 8523849851)) (node (node (lf 6241394701) (lf 1035935129564659776) (lf 6241394701) (lf 6241394701)) (node (lf 8120639529) (lf 9150593984532266614870) (lf 8120639529) (lf 8120639529)) (node (lf 141302345474209) (lf 120957017227296) (lf 141302345474209) (lf 141302345474209)) (lf 9408965512754617893054)) (node (node (lf 2617548835) (lf 837768496401563700) (lf 2617548835) (lf 2617548835)) (node (lf 17114325151) (lf 12616958003) (lf 17114325151) (lf 17114325151)) (node (lf 8255299691) (lf 140753461313646) (lf 8255299691) (lf 8255299691)) (lf 3326223))) (node (node (node (lf 122891) (lf 3309933) (lf 122891) (lf 122891)) (node (lf 11879620749) (lf 9298167903037351002136) (lf 11879620749) (lf 11879620749)) (node (lf 696341) (lf 6936696424625011425292) (lf 696341) (lf 696341)) (lf 2023603)) (node (node (lf 14429659287) (lf 1008913529518686238) (lf 14429659287) (lf 14429659287)) (node (lf 1482931) (lf 9150422829054728552500) (lf 1482931) (lf 1482931)) (node (lf 9298167940976811344076) (lf 15570468884) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926889558109)) (node (node (lf 86441664369572614550798358) (lf 1117010368419266646) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 105016045559963) (lf 98416223911956) (lf 105016045559963) (lf 105016045559963)) (node (lf 13134604257418382426148) (lf 15570599972) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 70926889525313)) (node (node (lf 12148088997) (lf 1135012668878323776) (lf 12148088997) (lf 12148088997)) (node (lf 141300197744801) (lf 14898937907) (lf 141300197744801) (lf 141300197744801)) (lf 1639378441399517284) (lf 3309861)))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 1144052853481914492) (lf 15503581351) (lf 15503581351)) (node (lf 178127595274244) (lf 9396355084) (lf 178127595274244) (lf 178127595274244)) (lf 140203907735787)) (node (node (lf 97316511015053) (lf 3391869) (lf 97316511015053) (lf 97316511015053)) (node (lf 105015240155279) (lf 9297969747952281223198) (lf 105015240155279) (lf 105015240155279)) (node (lf 712789) (lf 122055186694156) (lf 712789) (lf 712789)) (lf 16712114389)) (node (node (lf 828746454143238280) (lf 1026927929101942830) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9002857884217955877012) (lf 9150548933142830039098) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123710025097375) (lf 8117414153830718210074) (lf 123710025097375) (lf 123710025097375)) (lf 141304224653533)) (node (node (lf 8191210140627843104910) (lf 1135043458626453624) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953559227) (lf 806229005626982420) (lf 12953559227) (lf 12953559227)) (node (lf 131407277777095) (lf 130854501072956) (lf 131407277777095) (lf 131407277777095)) (lf 141304224751809))) (node (node (node (lf 11074117765) (lf 3178821) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289445) (lf 9297942723055982067736) (lf 128104984289445) (lf 128104984289445)) (node (lf 1794243) (lf 120959567724636) (lf 1794243) (lf 1794243)) (lf 70926084186161)) (node (node (lf 10403111059) (lf 107214867136570) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678120) (lf 9298167906335885885470) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 794649) (lf 15570419726) (lf 794649) (lf 794649)) (lf 2023639)) (node (node (lf 4093911067) (lf 954870335869190202) (lf 4093911067) (lf 4093911067)) (node (lf 1368215) (lf 9298239982621621616704) (lf 1368215) (lf 1368215)) (node (lf 70925010329693) (lf 8117306070738196004896) (lf 70925010329693) (lf 70925010329693)) (lf 141304358985967)) (node (node (lf 123708011454623) (lf 783718703803252776) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228243487) (lf 16577200160) (lf 4228243487) (lf 4228243487)) (node (lf 136905372803301) (lf 129757136912476) (lf 136905372803301) (lf 136905372803301)) (lf 3547567))) (node (node (node (lf 84122371432583) (lf 3514795) (lf 84122371432583) (lf 84122371432583)) (node (lf 128655344124066) (lf 9297996766251510611992) (lf 128655344124066) (lf 128655344124066)) (node (lf 14966972559) (lf 1044916486805815308) (lf 14966972559) (lf 14966972559)) (lf 1153054011597586608)) (node (node (lf 954846693886673028) (lf 954870333587488792) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16174817457) (lf 6862999539014284247086) (lf 16174817457) (lf 16174817457)) (node (lf 16846119067) (lf 1044923084412551188) (lf 16846119067) (lf 16846119067)) (lf 8255266875)) (node (node (lf 6241624085) (lf 1144021520621748288) (lf 6241624085) (lf 6241624085)) (node (lf 12416622745) (lf 9372063005305799114848) (lf 12416622745) (lf 12416622745)) (node (lf 140752589652128) (lf 130852622024736) (lf 140752589652128) (lf 140752589652128)) (lf 70927023841377)) (node (node (lf 1368227) (lf 1135006071808557108) (lf 1368227) (lf 1368227)) (node (lf 35738221944865) (lf 1112510066856788028) (lf 35738221944865) (lf 35738221944865)) (lf 1941739) (lf 3490073))) (node (node (node (lf 9731940485) (lf 3285391) (lf 9731940485) (lf 9731940485)) (node (lf 15906250893) (lf 6862945487022662680606) (lf 15906250893) (lf 15906250893)) (node (lf 134155184283858) (lf 1044923083875680268) (lf 134155184283858) (lf 134155184283858)) (lf 1859795)) (node (node (lf 14429708439) (lf 1135014319085289502) (lf 14429708439) (lf 14429708439)) (node (lf 1482805) (lf 9371810779537410097204) (lf 1482805) (lf 1482805)) (node (lf 1135028616763703500) (lf 1044956069761875988) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 68727329366109)) (node (node (lf 105014166282395) (lf 1080987068958376032) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819325083) (lf 1114163) (lf 12819325083) (lf 12819325083)) (node (lf 134706081112293) (lf 103365904662576) (lf 134706081112293) (lf 134706081112293)) (lf 70926620958785)) (node (node (lf 12148056197) (lf 1080980468466057300) (lf 12148056197) (lf 12148056197)) (node (lf 141300197728433) (lf 1900723) (lf 141300197728433) (lf 141300197728433)) (lf 139104396091621) (lf 3424553)))) (node (node (node (node (lf 1597603) (lf 3359035) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 6862900447727854010392) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035945575395639430) (lf 9933226004) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 140203907735727)) (node (node (lf 88520417976457) (lf 3359103) (lf 88520417976457) (lf 88520417976457)) (node (lf 16040452263) (lf 8486340030305348829214) (lf 16040452263) (lf 16040452263)) (node (lf 8120967255) (lf 140746884644876) (lf 8120967255) (lf 8120967255)) (lf 16980549813)) (node (node (lf 3959676955) (lf 1135014320159031342) (lf 3959676955) (lf 3959676955)) (node (lf 93696104730989123072213014) (lf 9150611983537613340730) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202699612319) (lf 120956614574106) (lf 140202699612319) (lf 140202699612319)) (lf 139104664527037)) (node (node (lf 2214846489) (lf 864774701003046936) (lf 2214846489) (lf 2214846489)) (node (lf 12953559221) (lf 720660606197432346) (lf 12953559221) (lf 12953559221)) (node (lf 127008828350631) (lf 8781641074365243818044) (lf 127008828350631) (lf 127008828350631)) (lf 141303956250849))) (node (node (node (lf 1543626759) (lf 3342661) (lf 1543626759) (lf 1543626759)) (node (lf 101716705222793) (lf 8264952076524132401176) (lf 101716705222793) (lf 101716705222793)) (node (lf 15906611405) (lf 1900680) (lf 15906611405) (lf 15906611405)) (lf 132507192107241)) (node (node (lf 3556974613) (lf 123158389719136) (lf 3556974613) (lf 3556974613)) (node (lf 11879702697) (lf 9150620975343705309214) (lf 11879702697) (lf 11879702697)) (node (lf 6376104027) (lf 5903651739295679725588) (lf 6376104027) (lf 6376104027)) (lf 141303956283577)) (node (node (lf 6241345557) (lf 1080971125435793466) (lf 6241345557) (lf 6241345557)) (node (lf 1515577) (lf 9372081002112122585152) (lf 1515577) (lf 1515577)) (node (lf 70925010329633) (lf 103364830920736) (lf 70925010329633) (lf 70925010329633)) (lf 141304358887615)) (node (node (lf 123708011454609) (lf 1035920282936459304) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575599) (lf 11006271524) (lf 12953575599) (lf 12953575599)) (node (lf 1117024664621465828) (lf 129757271130206) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3244301))) (node (node (node (lf 92919001391241) (lf 3408231) (lf 92919001391241) (lf 92919001391241)) (node (lf 1941681) (lf 9150539907251877609496) (lf 1941681) (lf 1941681)) (node (lf 14698586323) (lf 6936669403027247153164) (lf 14698586323) (lf 14698586323)) (lf 111830139851395718072385586)) (node (node (lf 954862087250813060) (lf 1080971123154092056) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 132503030800529) (lf 8264979110216524578862) (lf 132503030800529) (lf 132503030800529)) (node (lf 6510321749) (lf 891816090244972564) (lf 6510321749) (lf 6510321749)) (lf 16980598971)) (node (node (lf 1302559) (lf 1035944475614822484) (lf 1302559) (lf 1302559)) (node (lf 16711688377) (lf 9372063014101892137072) (lf 16711688377) (lf 16711688377)) (node (lf 15369789603) (lf 8781641058972081029152) (lf 15369789603) (lf 15369789603)) (lf 70927023808577)) (node (node (lf 55528894308389) (lf 1035930178541109306) (lf 55528894308389) (lf 55528894308389)) (node (lf 70922862469153) (lf 2023622) (lf 70922862469153) (lf 70922862469153)) (lf 1925347) (lf 3490077))) (node (node (node (lf 9961593097067773902854) (lf 3482023) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 15906349197) (lf 8855193846986918133790) (lf 15906349197) (lf 15906349197)) (node (lf 134155184283796) (lf 8117360102938608271372) (lf 134155184283796) (lf 134155184283796)) (lf 2007157)) (node (node (lf 2214797333) (lf 878307491728326696) (lf 2214797333) (lf 2214797333)) (node (lf 93091568025198314593337364) (lf 9298167918430513791028) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332690001951) (lf 891800697484607514) (lf 53332690001951) (lf 53332690001951)) (lf 114852675792889672121417788)) (node (node (lf 105014166282383) (lf 1144037463741677664) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738222026805) (lf 120955406614579) (lf 35738222026805) (lf 35738222026805)) (node (lf 1099008067021611234) (lf 15570698288) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304359002361)) (node (node (lf 8412526037914533249156) (lf 1008923973939626070) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197695649) (lf 16577822828) (lf 141300197695649) (lf 141300197695649)) (lf 16980484325) (lf 3178801))))) (node (node (node (node (node (lf 286727) (lf 3391797) (lf 286727) (lf 286727)) (node (lf 11342766243) (lf 1144037460319125600) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933595480224) (lf 17181335680) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 69826572574767)) (node (node (lf 783713206245908614) (lf 3424633) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 91277957943850287122137102) (lf 8855220868584682405918) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609976533143) (lf 1044938477038698508) (lf 122609976533143) (lf 122609976533143)) (lf 8389566565)) (node (node (lf 88520954912905) (lf 1135014319756378152) (lf 88520954912905) (lf 88520954912905)) (node (lf 103915996881045) (lf 9298276004821570879540) (lf 103915996881045) (lf 103915996881045)) (node (lf 105784551419033653416149022) (lf 90170288537626) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224768189)) (node (node (lf 105014032031887) (lf 1080990367493259366) (lf 105014032031887) (lf 105014032031887)) (node (lf 8389107771) (lf 1112492471449255948) (lf 8389107771) (lf 8389107771)) (node (lf 1892455) (lf 8781641067768174051376) (lf 1892455) (lf 1892455)) (lf 141304358969569))) (node (node (node (lf 106501) (lf 3309885) (lf 106501) (lf 106501)) (node (lf 1333096279248805926) (lf 9150296712871999160344) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1695949) (lf 10738532384) (lf 1695949) (lf 1695949)) (lf 9372026984762365821102)) (node (node (lf 792721505079378060) (lf 3211649) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 8781505959783715618958) (lf 9298113863140357341214) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 794709) (lf 87970459942926) (lf 794709) (lf 794709)) (lf 991351)) (node (node (lf 102265185853586) (lf 1026927929504596020) (lf 102265185853586) (lf 102265185853586)) (node (lf 2023609) (lf 9150548936441364922432) (lf 2023609) (lf 2023609)) (node (lf 8265145767599913156766) (lf 140747824168986) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445872513899808129212)) (node (node (lf 53330676293657) (lf 954849992085504030) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592315) (lf 12013748250) (lf 4362592315) (lf 4362592315)) (node (lf 9076870067985174806694) (lf 15973531758) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9482770506747171700928))) (node (node (node (lf 13355786375) (lf 3293515) (lf 13355786375) (lf 13355786375)) (node (lf 8560118009301034123428) (lf 9297969744653746339864) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7449862223) (lf 78074720927756) (lf 7449862223) (lf 7449862223)) (lf 141303419347177)) (node (node (lf 99516071190675) (lf 136352529252472) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030849705) (lf 9150395800859894513704) (lf 132503030849705) (lf 132503030849705)) (node (lf 14832853203) (lf 8117261028144852451348) (lf 14832853203) (lf 14832853203)) (lf 1121531563521933496)) (node (node (lf 4093911061) (lf 963877535526600768) (lf 4093911061) (lf 4093911061)) (node (lf 4362543145) (lf 9150593983432754987092) (lf 4362543145) (lf 4362543145)) (node (lf 141302345490653) (lf 990900780410830880) (lf 141302345490653) (lf 141302345490653)) (lf 9445881521099734106302)) (node (node (lf 8265006124671624741008) (lf 1008901983707070510) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 17114325179) (lf 12013928496) (lf 17114325179) (lf 17114325179)) (node (lf 1117024664621449384) (lf 17181769856) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3211535))) (node (node (node (lf 756688309946753158) (lf 3195245) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1941693) (lf 8412724187497681911832) (lf 1941693) (lf 1941693)) (node (lf 1744981) (lf 1044919785340747788) (lf 1744981) (lf 1744981)) (lf 2007219)) (node (node (lf 10268893331) (lf 878307491057238046) (lf 10268893331) (lf 10268893331)) (node (lf 483379) (lf 7822257255745224917044) (lf 483379) (lf 483379)) (node (lf 123709890928845) (lf 990900779605524500) (lf 123709890928845) (lf 123709890928845)) (lf 9372081034554964132026)) (node (node (lf 52228882915343) (lf 1008923977362178134) (lf 52228882915343) (lf 52228882915343)) (node (lf 11585104751533025091634) (lf 135804450734131) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6778806309) (lf 1071965573972082724) (lf 6778806309) (lf 6778806309)) (lf 70926889590881)) (node (node (lf 99517145063587) (lf 1008911879311720512) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197744829) (lf 14765416540) (lf 141300197744829) (lf 141300197744829)) (lf 68727060930661) (lf 3211553)))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 1335429) (lf 1335429)) (node (lf 11745419427) (lf 1144046256412147824) (lf 11745419427) (lf 11745419427)) (node (lf 1728707) (lf 135805659840622) (lf 1728707) (lf 1728707)) (lf 110621361578709332567638062)) (node (node (lf 927837191354310790) (lf 3187075) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16040468655) (lf 8264952079822667284510) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568553853078) (lf 127556637523980) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 7852433461)) (node (node (lf 6789122479188201341064) (lf 878307492130979886) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9002857885867424759972) (lf 9150539925943575281722) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140202833862871) (lf 8191147086930162090010) (lf 140202833862871) (lf 140202833862871)) (lf 141304224719085)) (node (node (lf 7010483411371519295630) (lf 1117024662070427760) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8389107765) (lf 9529876494) (lf 8389107765) (lf 8389107765)) (node (lf 1612353545167495206) (lf 122058407919676) (lf 1612353545167495206) (lf 1612353545167495206)) (lf 141304358772929))) (node (node (node (lf 10000343173) (lf 3440961) (lf 10000343173) (lf 10000343173)) (node (lf 128104984289447) (lf 8264898033328603856920) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695939) (lf 108864268730428) (lf 1695939) (lf 1695939)) (lf 70926084202605)) (node (node (lf 10134659219) (lf 107213659177000) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446959) (lf 8486511167091189219358) (lf 62126769446959) (lf 62126769446959)) (node (lf 696345) (lf 13288718350) (lf 696345) (lf 696345)) (lf 2040055)) (node (node (lf 981886983952621714) (lf 1135014320561684532) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564839) (lf 9371954901322555981888) (lf 1564839) (lf 1564839)) (node (lf 9371950412022486253726) (lf 8781641055673546145818) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023726687)) (node (node (lf 123705863954585) (lf 1116979578671136798) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228341807) (lf 10737836064) (lf 4228341807) (lf 4228341807)) (node (lf 136905372803303) (lf 130857454583918) (lf 136905372803303) (lf 136905372803303)) (lf 9482761497348356702400))) (node (node (node (lf 13355901063) (lf 3277149) (lf 13355901063) (lf 13355901063)) (node (lf 1532067) (lf 8412553050711841521688) (lf 1532067) (lf 1532067)) (node (lf 16040714439) (lf 891794099475218444) (lf 16040714439) (lf 16040714439)) (lf 1085498367919587504)) (node (node (lf 117110136316053) (lf 878300893584719896) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879653521) (lf 9150422822457658785832) (lf 11879653521) (lf 11879653521)) (node (lf 16846151899) (lf 891800697081954324) (lf 16846151899) (lf 16846151899)) (lf 8389615723)) (node (node (lf 6241624097) (lf 1080971125838446656) (lf 6241624097) (lf 6241624097)) (node (lf 8120639513) (lf 9298185957018279116896) (lf 8120639513) (lf 8120639513)) (node (lf 123709958095008) (lf 122056528871456) (lf 123709958095008) (lf 123709958095008)) (lf 2105473)) (node (node (lf 11208532131) (lf 864790094165835828) (lf 11208532131) (lf 11208532131)) (node (lf 1581121) (lf 12617932860) (lf 1581121) (lf 1581121)) (lf 16040960235) (lf 3227925))) (node (node (node (lf 221195) (lf 3342701) (lf 221195) (lf 221195)) (node (lf 15906250917) (lf 9298194924635115274264) (lf 15906250917) (lf 15906250917)) (node (lf 6241820693) (lf 891800696545083404) (lf 6241820693) (lf 6241820693)) (lf 2056419)) (node (node (lf 10671546515) (lf 1026927928028200990) (lf 10671546515) (lf 10671546515)) (node (lf 1532083) (lf 9297996781644673400884) (lf 1532083) (lf 1532083)) (node (lf 1008927827197329612) (lf 129752305074196) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 70926889492573)) (node (node (lf 86441664369572614550765582) (lf 1135024766928781398) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 138001528627387) (lf 98416626565146) (lf 138001528627387) (lf 138001528627387)) (node (lf 130307766132963) (lf 129753378816036) (lf 130307766132963) (lf 130307766132963)) (lf 70926889394241)) (node (node (lf 11342749829) (lf 1144019868133081152) (lf 11342749829) (lf 11342749829)) (node (lf 106115557171361) (lf 14899634270) (lf 106115557171361) (lf 106115557171361)) (lf 1639378441600868452) (lf 3326245)))) (node (node (node (node (lf 1597575) (lf 3473719) (lf 1597575) (lf 1597575)) (node (lf 15503515783) (lf 6198817661073102192664) (lf 15503515783) (lf 15503515783)) (node (lf 1035945575865442498) (lf 127552745177100) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 140203907735783)) (node (node (lf 88520417992841) (lf 3416479) (lf 88520417992841) (lf 88520417992841)) (node (lf 131404458762415) (lf 7822257243650597011486) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120885333) (lf 15570403340) (lf 8120885333) (lf 8120885333)) (lf 16712114357)) (node (node (lf 828750302635278472) (lf 1035935128356700206) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 516153) (lf 8412724206189379584058) (lf 516153) (lf 516153)) (node (lf 140202833862815) (lf 1044938477978222618) (lf 140202833862815) (lf 140202833862815)) (lf 141304224653501)) (node (node (lf 8191210140627843072142) (lf 1144050657881211000) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12685107381) (lf 9932529684) (lf 12685107381) (lf 12685107381)) (node (lf 131407277777063) (lf 140750105870396) (lf 131407277777063) (lf 131407277777063)) (lf 141304224686305))) (node (node (node (lf 11074183301) (lf 3227973) (lf 11074183301) (lf 11074183301)) (node (lf 101716168319113) (lf 6862999526919656341528) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925315) (lf 15570878600) (lf 1925315) (lf 1925315)) (lf 1657395039200723052)) (node (node (lf 14161240211) (lf 107215269789760) (lf 14161240211) (lf 14161240211)) (node (lf 1369155862660497448) (lf 9371954882630858309662) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 8120967193) (lf 129751902421006) (lf 8120967193) (lf 8120967193)) (lf 2039929)) (node (node (lf 6241394715) (lf 963877535123947578) (lf 6241394715) (lf 6241394715)) (node (lf 2023591) (lf 9372026958916594040896) (lf 2023591) (lf 2023591)) (node (lf 53332690051105) (lf 891809493980413984) (lf 53332690051105) (lf 53332690051105)) (lf 141304358985951)) (node (node (lf 106113677861009) (lf 837761899331797032) (lf 106113677861009) (lf 106113677861009)) (node (lf 8523341871) (lf 990879885126164512) (lf 8523341871) (lf 8523341871)) (node (lf 132506789388457) (lf 130856648556636) (lf 132506789388457) (lf 132506789388457)) (lf 3383707))) (node (node (node (lf 92919001325703) (lf 3457381) (lf 92919001325703) (lf 92919001325703)) (node (lf 1450149) (lf 7822284261949826400280) (lf 1450149) (lf 1450149)) (node (lf 16040714383) (lf 9445399575458545303564) (lf 16040714383) (lf 16040714383)) (lf 1007733)) (node (node (lf 954862087250813074) (lf 963877532842246168) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16174686353) (lf 8264952088618760306734) (lf 16174686353) (lf 16174686353)) (node (lf 1810525) (lf 90169885884436) (lf 1810525) (lf 1810525)) (lf 17114833147)) (node (node (lf 6241624077) (lf 963886881576763476) (lf 6241624077) (lf 6241624077)) (node (lf 16711622837) (lf 9372081019704308629600) (lf 16711622837) (lf 16711622837)) (node (lf 6913040483) (lf 140748226822176) (lf 6913040483) (lf 6913040483)) (lf 70927023841345)) (node (node (lf 15235080355) (lf 864793392700719162) (lf 15235080355) (lf 15235080355)) (node (lf 70922862567473) (lf 1622067) (lf 70922862567473) (lf 70922862567473)) (lf 16040943843) (lf 3162395))) (node (node (node (lf 13758505101) (lf 3309935) (lf 13758505101) (lf 13758505101)) (node (lf 12684927117) (lf 7084306415907579953182) (lf 12684927117) (lf 12684927117)) (node (lf 120960574963860) (lf 8707583855704349605900) (lf 120960574963860) (lf 120960574963860)) (lf 1859763)) (node (node (lf 14429642887) (lf 1144021518340046878) (lf 14429642887) (lf 14429642887)) (node (lf 33538661720085) (lf 8855392017465150701620) (lf 33538661720085) (lf 33538661720085)) (node (lf 1135030266232471756) (lf 8707854076080038838292) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 68726792364093)) (node (node (lf 122606352326811) (lf 1117015865977405536) (lf 122606352326811) (lf 122606352326811)) (node (lf 16845856923) (lf 1466504) (lf 16845856923) (lf 16845856923)) (node (lf 130307766132901) (lf 13288996912) (lf 130307766132901) (lf 130307766132901)) (lf 70926084087873)) (node (node (lf 15369412773) (lf 1117009265485086804) (lf 15369412773) (lf 15369412773)) (node (lf 141300197728417) (lf 1900663) (lf 141300197728417) (lf 141300197728417)) (lf 16175177957) (lf 3457321)))) (node (node (node (node (lf 873787397950718084) (lf 3440955) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 31339370061861) (lf 7822131139562495524888) (lf 31339370061861) (lf 31339370061861)) (node (lf 8486466157489704943750) (lf 127553282048020) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 140203773452463)) (node (node (lf 97316510998665) (lf 3383707) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819226767) (lf 9150422816960100646942) (lf 12819226767) (lf 12819226767)) (node (lf 6510272537) (lf 8191345237617185357836) (lf 6510272537) (lf 6510272537)) (lf 16443547861)) (node (node (lf 6107160603) (lf 878304193998700596) (lf 6107160603) (lf 6107160603)) (node (lf 1515699) (lf 9150620990736868098106) (lf 1515699) (lf 1515699)) (node (lf 140202699579599) (lf 122056126218266) (lf 140202699579599) (lf 140202699579599)) (lf 139104664395965)) (node (node (lf 4362346527) (lf 954846693550620696) (lf 4362346527) (lf 4362346527)) (node (lf 139101174472885) (lf 738675004706947098) (lf 139101174472885) (lf 139101174472885)) (node (lf 131407143297191) (lf 14765572188) (lf 131407143297191) (lf 131407143297191)) (lf 141303956250817))) (node (node (node (lf 2617368583) (lf 3162443) (lf 2617368583) (lf 2617368583)) (node (lf 128105521225897) (lf 8412526029114077249560) (lf 128105521225897) (lf 128105521225897)) (node (lf 14832738445) (lf 15838806124) (lf 14832738445) (lf 14832738445)) (lf 141303419363565)) (node (node (lf 5704458261) (lf 125357412974692) (lf 5704458261) (lf 5704458261)) (node (lf 12953460911) (lf 9298275992726942973982) (lf 12953460911) (lf 12953460911)) (node (lf 6241869907) (lf 6051225691885624573972) (lf 6241869907) (lf 6241869907)) (lf 141303956185273)) (node (node (lf 4093861901) (lf 1116999922454822970) (lf 4093861901) (lf 4093861901)) (node (lf 4362543157) (lf 8265105231896812109908) (lf 4362543157) (lf 4362543157)) (node (lf 8657838173) (lf 8117414157129253093408) (lf 8657838173) (lf 8657838173)) (lf 141304358756543)) (node (node (lf 864779649745617040) (lf 1080956279210246184) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12953575583) (lf 12013830180) (lf 12953575583) (lf 12953575583)) (node (lf 9150666052579048063144) (lf 130856782774366) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3260685))) (node (node (node (lf 6198790635083801870468) (lf 3424615) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1548453) (lf 8265105198911463276568) (lf 1548453) (lf 1548453)) (node (lf 14295916691) (lf 891797398010150924) (lf 14295916691) (lf 14295916691)) (lf 2023669)) (node (node (lf 1237015) (lf 1116999920173121560) (lf 1237015) (lf 1237015)) (node (lf 132504104607889) (lf 8412553062806469427246) (lf 132504104607889) (lf 132504104607889)) (node (lf 8389402717) (lf 103364025614356) (lf 8389402717) (lf 8389402717)) (lf 17114816747)) (node (node (lf 18144022454287) (lf 1080980471888609364) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416524441) (lf 9372081028500401651824) (lf 12416524441) (lf 12416524441)) (node (lf 15504007331) (lf 96768029491236) (lf 15504007331) (lf 15504007331)) (lf 70927023743073)) (node (node (lf 10773132748219717271556) (lf 1080966174814896186) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 96716463925156082222497824) (lf 120959567364147) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 2056427) (lf 3522845))) (node (node (node (lf 9961593105863866925062) (lf 3391859) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1062952877964951692) (lf 9150341752166807830558) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1761367) (lf 8191147079233580695564) (lf 1761367) (lf 1761367)) (lf 8389599349)) (node (node (lf 10330428900450345598996) (lf 954870334661230632) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93091568007182266614972436) (lf 8855464075059188760628) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 69825498701855) (lf 87971265249306) (lf 69825498701855) (lf 69825498701855)) (lf 114852565098911132447113276)) (node (node (lf 122606352326799) (lf 1080989267981631588) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362575931) (lf 135804451094620) (lf 4362575931) (lf 4362575931)) (node (lf 1062977070778040484) (lf 129754184122416) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 141304359002353)) (node (node (lf 1368103) (lf 1144031962760986710) (lf 1368103) (lf 1368103)) (node (lf 141300197630113) (lf 15972810803) (lf 141300197630113) (lf 141300197630113)) (lf 9298240007368016167116) (lf 3211569))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3424565) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 11745435815) (lf 1117018061578109028) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933327044768) (lf 17180917879) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 69826438291503)) (node (node (lf 927828394321764486) (lf 3449251) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11879702695) (lf 9150368773764572102686) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568553951430) (lf 13288701964) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8389566549)) (node (node (lf 101715631349909) (lf 1144021519011135528) (lf 101715631349909) (lf 101715631349909)) (node (lf 134702859460757) (lf 8855301948771138011194) (lf 134702859460757) (lf 134702859460757)) (node (lf 105785658228184424664121374) (lf 8117306067439661121562) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 139105067180253)) (node (node (lf 122606218076303) (lf 1117019164512288870) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362575925) (lf 12013633548) (lf 4362575925) (lf 4362575925)) (node (lf 1612353545167495266) (lf 13289095228) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 141304358969537))) (node (node (node (lf 172037) (lf 3350935) (lf 172037) (lf 172037)) (node (lf 92919941079177) (lf 9297870665461944008728) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679555) (lf 108862658117668) (lf 1679555) (lf 1679555)) (lf 9372026984762097385646)) (node (node (lf 792721505079378056) (lf 3277185) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1450033) (lf 8265105202209998159902) (lf 1450033) (lf 1450033)) (node (lf 8120967253) (lf 90169483231246) (lf 8120967253) (lf 8120967253)) (lf 1040503)) (node (node (lf 119857371898002) (lf 1035935128759353396) (lf 119857371898002) (lf 119857371898002)) (node (lf 1564851) (lf 8855446067257749012544) (lf 1564851) (lf 1564851)) (node (lf 9371954918371161194654) (lf 8191345245313766752282) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9335178535360133824700)) (node (node (lf 10625756967207516225560) (lf 963857191340261406) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4362592303) (lf 990876586591281178) (lf 4362592303) (lf 4362592303)) (node (lf 132506789404901) (lf 17181491328) (lf 132506789404901) (lf 132506789404901)) (lf 9482770506747171569856))) (node (node (node (lf 10134610055) (lf 3342667) (lf 10134610055) (lf 10134610055)) (node (lf 1433763) (lf 7822257240352062128152) (lf 1433763) (lf 1433763)) (node (lf 6375989263) (lf 5682263784414951669772) (lf 6375989263) (lf 6375989263)) (lf 132507057856689)) (node (node (lf 117108257235091) (lf 138551552508028) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751783057) (lf 7822257249148155150376) (lf 106114751783057) (lf 106114751783057)) (node (lf 16846135515) (lf 8707556838504631844884) (lf 16846135515) (lf 16846135515)) (lf 1153058410315186360)) (node (node (lf 6241394709) (lf 1008913531800387648) (lf 6241394709) (lf 6241394709)) (node (lf 4362543129) (lf 9298167936022699835476) (lf 4362543129) (lf 4362543129)) (node (lf 123710025212065) (lf 127556637687840) (lf 123710025212065) (lf 123710025212065)) (lf 9445881521099733975230)) (node (node (lf 1008911880453030032) (lf 1080959577745129518) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12819226783) (lf 16577331248) (lf 12819226783) (lf 12819226783)) (node (lf 1925227) (lf 130857722298476) (lf 1925227) (lf 1925227)) (lf 3260687))) (node (node (node (lf 756688309946753156) (lf 3244397) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1941645) (lf 8855446045267516456984) (lf 1941645) (lf 1941645)) (node (lf 761941) (lf 8707556834106585333772) (lf 761941) (lf 761941)) (lf 2023651)) (node (node (lf 10671562903) (lf 954870333990141982) (lf 10671562903) (lf 10671562903)) (node (lf 417827) (lf 8264979113515059462196) (lf 417827) (lf 417827)) (node (lf 139103322218709) (lf 120956211920916) (lf 139103322218709) (lf 139103322218709)) (lf 2072701)) (node (node (lf 52228882882575) (lf 1026938375871692886) (lf 52228882882575) (lf 52228882882575)) (node (lf 94905178124558541550665754) (lf 16577790003) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852630117) (lf 120957285662756) (lf 7852630117) (lf 7852630117)) (lf 70926889590849)) (node (node (lf 12148056227) (lf 1080969473349779520) (lf 12148056227) (lf 12148056227)) (node (lf 106115691323553) (lf 14764925020) (lf 106115691323553) (lf 106115691323553)) (lf 1639371844329750628) (lf 3277089)))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 1135043455203901560) (lf 15503515811) (lf 15503515811)) (node (lf 1859779) (lf 720652915320291340) (lf 1859779) (lf 1859779)) (lf 110621361578709332299202606)) (node (node (lf 79724190736521) (lf 3219847) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318524477583) (lf 8412526032412612132894) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076798001593970114710) (lf 1062958373106712588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980582645)) (node (node (lf 720660063086346376) (lf 954870335063883822) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9002857885867424759956) (lf 9298113878533520130106) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123710025162911) (lf 891816090647625754) (lf 123710025162911) (lf 123710025162911)) (lf 141304224719069)) (node (node (lf 8191075032088930599054) (lf 1135039060579942512) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11658900736126696767540) (lf 12013649934) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 131407277777123) (lf 15570796604) (lf 131407277777123) (lf 131407277777123)) (lf 141304224751857))) (node (node (node (lf 11074084997) (lf 3522881) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402121) (lf 8486258962213521129496) (lf 128104447402121) (lf 128104447402121)) (node (lf 1794255) (lf 12617580604) (lf 1794255) (lf 1794255)) (lf 62129856946225)) (node (node (lf 10403094675) (lf 107214061830190) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446953) (lf 8855446048566051340318) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120868889) (lf 120955809267726) (lf 8120868889) (lf 8120868889)) (lf 2089207)) (node (node (lf 2214813717) (lf 1144021519816441908) (lf 2214813717) (lf 2214813717)) (node (lf 1564823) (lf 8855464081656258527296) (lf 1564823) (lf 1564823)) (node (lf 1843297) (lf 891802896910549024) (lf 1843297) (lf 1843297)) (lf 115457138711704186634747966)) (node (node (lf 106113677910161) (lf 1134993977180651550) (lf 106113677910161) (lf 106113677910161)) (node (lf 4228341791) (lf 12013797408) (lf 4228341791) (lf 4228341791)) (node (lf 132506789404841) (lf 122060555403356) (lf 132506789404841) (lf 132506789404841)) (lf 3162371))) (node (node (node (lf 13356032135) (lf 3162463) (lf 13356032135) (lf 13356032135)) (node (lf 1925307) (lf 8486340027006813945880) (lf 1925307) (lf 1925307)) (node (lf 13893165199) (lf 81373255860236) (lf 13893165199) (lf 13893165199)) (lf 1153054011731837104)) (node (node (lf 117110136283269) (lf 878304192119652376) (lf 117110136283269) (lf 117110136283269)) (node (lf 16174686377) (lf 8486511172588747358248) (lf 16174686377) (lf 16174686377)) (node (lf 14967070875) (lf 87970862596116) (lf 14967070875) (lf 14967070875)) (lf 8389615675)) (node (node (lf 4093812749) (lf 1116999922857476160) (lf 4093812749) (lf 4093812749)) (node (lf 12953526453) (lf 9372026976508780085344) (lf 12953526453) (lf 12953526453)) (node (lf 1153045214564941984) (lf 15570567200) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70927023841401)) (node (node (lf 1351843) (lf 1008905282241953844) (lf 1351843) (lf 1351843)) (node (lf 35738356162593) (lf 12617441340) (lf 35738356162593) (lf 35738356162593)) (lf 15906726115) (lf 3375385))) (node (node (node (lf 1155085) (lf 3162479) (lf 1155085) (lf 1155085)) (node (lf 12685025421) (lf 9150666008041444212760) (lf 12685025421) (lf 12685025421)) (node (lf 121510330785941) (lf 87970325725196) (lf 121510330785941) (lf 121510330785941)) (lf 2056403)) (node (node (lf 14429642899) (lf 1080971123556745246) (lf 14429642899) (lf 14429642899)) (node (lf 1466531) (lf 7822284277342989189172) (lf 1466531) (lf 1466531)) (node (lf 1135030266232520916) (lf 130851816718356) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 70926889492541)) (node (node (lf 88521357615255) (lf 1144031966183538774) (lf 88521357615255) (lf 88521357615255)) (node (lf 12685107355) (lf 103366106611772) (lf 12685107355) (lf 12685107355)) (node (lf 128108474425509) (lf 130852890460196) (lf 128108474425509) (lf 128108474425509)) (lf 70926621089889)) (node (node (lf 15369314469) (lf 1008922874427998292) (lf 15369314469) (lf 15369314469)) (node (lf 141300197728441) (lf 14899142750) (lf 141300197728441) (lf 141300197728441)) (lf 16175177963) (lf 3375401)))) (node (node (node (node (lf 1335443) (lf 3506487) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 6420178589958019465240) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 963883583311200390) (lf 1071933686255829004) (lf 963883583311200390) (lf 963883583311200390)) (lf 132507192058031)) (node (node (lf 97316511015049) (lf 3441021) (lf 97316511015049) (lf 97316511015049)) (node (lf 131403519221903) (lf 8264979101420431556638) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167513) (lf 129751768203276) (lf 5839167513) (lf 5839167513)) (lf 16980549861)) (node (node (lf 828750302635262088) (lf 1080971124630487086) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 516135) (lf 8486511182484352008250) (lf 516135) (lf 516135)) (node (lf 140202699612375) (lf 13288816666) (lf 140202699612375) (lf 140202699612375)) (lf 141304224522429)) (node (node (lf 8191210140077751713934) (lf 1144052856904466556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021045) (lf 12013699092) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108608413863) (lf 1044956072446230588) (lf 128108608413863) (lf 128108608413863)) (lf 141304224686273))) (node (node (node (lf 738671712145571973) (lf 3260741) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 128105521160357) (lf 7084360455804573614104) (lf 128105521160357) (lf 128105521160357)) (node (lf 1925339) (lf 14765064284) (lf 1925339) (lf 1925339)) (lf 13577380161132323242032)) (node (node (lf 7748434236364146507923) (lf 116561319952468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1369155863667154990) (lf 8855464062964560855070) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 991257) (lf 130851414065166) (lf 991257) (lf 991257)) (lf 13872528070710259515448)) (node (node (lf 1812111373) (lf 1008913531397734458) (lf 1812111373) (lf 1812111373)) (node (lf 2023575) (lf 9298276011418640646208) (lf 2023575) (lf 2023575)) (node (lf 8657838175) (lf 96767761055776) (lf 8657838175) (lf 8657838175)) (lf 141304358985919)) (node (node (lf 123705863905425) (lf 864783497096069160) (lf 123705863905425) (lf 123705863905425)) (node (lf 8523341855) (lf 1112511164489383968) (lf 8523341855) (lf 8523341855)) (node (lf 136904835899561) (lf 140752253354076) (lf 136904835899561) (lf 136904835899561)) (lf 3178765))) (node (node (node (lf 92918464454789) (lf 3539301) (lf 92918464454789) (lf 92918464454789)) (node (lf 1548465) (lf 7896161310237346398232) (lf 1548465) (lf 1548465)) (node (lf 1071978770998018190) (lf 5903651734897633214476) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1007715)) (node (node (lf 7822230218758660702340) (lf 1008913529116033048) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751733905) (lf 8486313017503677579310) (lf 106114751733905) (lf 106114751733905)) (node (lf 8389369947) (lf 96766955749396) (lf 8389369947) (lf 8389369947)) (lf 16980599019)) (node (node (lf 10478164998020239933460) (lf 1008922877850550356) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 12953526441) (lf 9150666049822886068324) (lf 12953526441) (lf 12953526441)) (node (lf 7181492323) (lf 1044956070567182368) (lf 7181492323) (lf 7181492323)) (lf 70927023808625)) (node (node (lf 1859747) (lf 954865385248292922) (lf 1859747) (lf 1859747)) (node (lf 70922862567457) (lf 1622195) (lf 70922862567457) (lf 70922862567457)) (lf 16846282987) (lf 3375389))) (node (node (node (lf 112159850864772) (lf 3342703) (lf 112159850864772) (lf 112159850864772)) (node (lf 15906349221) (lf 7822176178857304195102) (lf 15906349221) (lf 15906349221)) (node (lf 134154714497172) (lf 90169349013516) (lf 134154714497172) (lf 134154714497172)) (lf 1728691)) (node (node (lf 7895918115861830975622) (lf 878300894658461736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93089501971846011145191444) (lf 8486511179185817124916) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1826911) (lf 9445723839029763080212) (lf 1826911) (lf 1826911)) (lf 114852675792889672658419772)) (node (node (lf 88521357582479) (lf 1135030259721961483) (lf 88521357582479) (lf 88521357582479)) (node (lf 9224227824150620029082) (lf 1114231) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134705812644005) (lf 120958090969136) (lf 134705812644005) (lf 134705812644005)) (lf 116061638510497148659695712)) (node (node (lf 15369281669) (lf 1135023663994601556) (lf 15369281669) (lf 15369281669)) (node (lf 106115288670369) (lf 2023656) (lf 106115288670369) (lf 106115288670369)) (lf 16980517101) (lf 3522857)))) (node (node (node (node (lf 1089541) (lf 3506491) (lf 1089541) (lf 1089541)) (node (lf 10920724719606218145828) (lf 8264852997332330070040) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 876623) (lf 10335879194) (lf 876623) (lf 876623)) (lf 9372026984762366017742)) (node (node (lf 97317584773261) (lf 3408255) (lf 97317584773261) (lf 97317584773261)) (node (lf 16040583343) (lf 8265006123018195828766) (lf 16040583343) (lf 16040583343)) (node (lf 991319) (lf 9445723834631716569100) (lf 991319) (lf 991319)) (lf 16443547829)) (node (node (lf 85232590957989897410068490) (lf 878307492533633076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564857) (lf 9298276008120105762874) (lf 1564857) (lf 1564857)) (node (lf 140202699579551) (lf 15570518042) (lf 140202699579551) (lf 140202699579551)) (lf 139104127525053)) (node (node (lf 6509830175) (lf 756691608480841758) (lf 6509830175) (lf 6509830175)) (node (lf 16980123837) (lf 846775146571595802) (lf 16980123837) (lf 16980123837)) (node (lf 9076870068535266394310) (lf 14899789918) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 141303956119745))) (node (node (node (lf 9597689991) (lf 3195211) (lf 9597689991) (lf 9597689991)) (node (lf 128104984289417) (lf 8486313005409049673752) (lf 128104984289417) (lf 128104984289417)) (node (lf 15906480269) (lf 15973023854) (lf 15906480269) (lf 15906480269)) (lf 141303419363561)) (node (node (lf 46732801155093) (lf 126456924602470) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702673) (lf 6641611585233067819048) (lf 11879702673) (lf 11879702673)) (node (lf 6241869851) (lf 6936669407425293664276) (lf 6241869851) (lf 6241869851)) (lf 1153058410315284712)) (node (node (lf 6241345549) (lf 1135014320964337722) (lf 6241345549) (lf 6241345549)) (node (lf 3825639465) (lf 9150548947436481200212) (lf 3825639465) (lf 3825639465)) (node (lf 6510321697) (lf 1044938478380875808) (lf 6510321697) (lf 6510321697)) (lf 140204578824415)) (node (node (lf 1008894837821472912) (lf 1134999474738790440) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 17114341567) (lf 11006828580) (lf 17114341567) (lf 17114341567)) (node (lf 1080992019110461608) (lf 140752387571806) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3293453))) (node (node (node (lf 684626317392527492) (lf 3457383) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1351821) (lf 8412679151501408124952) (lf 1351821) (lf 1351821)) (node (lf 14698602707) (lf 84671790792716) (lf 14698602707) (lf 14698602707)) (lf 2056437)) (node (node (lf 2080579607) (lf 1135014318682636312) (lf 2080579607) (lf 2080579607)) (node (lf 8855301943827497287824) (lf 8486340039101441851438) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8389369941) (lf 8117414150532183326740) (lf 8389369941) (lf 8389369941)) (lf 17114816731)) (node (node (lf 52229017165851) (lf 1117009268907638868) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711622825) (lf 9372081032898448162936) (lf 16711622825) (lf 16711622825)) (node (lf 8634112179769926238370) (lf 103365099356196) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023743041)) (node (node (lf 10773348921001831055364) (lf 1116994971833925690) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 96718788228421268288241712) (lf 15570878515) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1941613) (lf 3359007))) (node (node (node (lf 9961593105864873598986) (lf 3252619) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1433647) (lf 7084333437505344225310) (lf 1433647) (lf 1433647)) (node (lf 122609976631495) (lf 891816089708101644) (lf 122609976631495) (lf 122609976631495)) (lf 8121131109)) (node (node (lf 88520954929301) (lf 1026927928699289640) (lf 88520954929301) (lf 88520954929301)) (node (lf 93091568025196665124454420) (lf 9150620987438333214772) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 69825364451359) (lf 8117288053041151606810) (lf 69825364451359) (lf 69825364451359)) (lf 114852675792886373586534460)) (node (node (lf 122608365609119) (lf 1117018065000661092) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723839311931) (lf 15570370611) (lf 68723839311931) (lf 68723839311931)) (node (lf 1099005867797004452) (lf 130853695766576) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 141304359002337)) (node (node (lf 3154452519) (lf 1080987065535823968) (lf 3154452519) (lf 3154452519)) (node (lf 7121298999747529801888) (lf 15973376110) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1957999) (lf 3309873))))))
set_option maxRecDepth 524288 in
private def p30252 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x352403b4c8f86b20ffa0f1c2f303c531366c38c4d191e110c0488ecb02e2345c0a081391dd336747128ce29d97024477480871b3a0044004814100ee345c6a4c429024d323e6c38c8f1899333601f810500bd323e2218c87186204f476b81711a2d31fe221817d1dae30c2626cd87189a31fc6a183d310cb05340a28133083e367c6d18cdb19c6367466685e9006202bc264815b10ca21a4095888f10e60d8c3f28823071e0bcc6a44c8b886e094a62ec4431dd931366c38c7f083e34e41e98c5d029205140a68c8b191e313464485e9015e1ca4264886510d2056c095888f10e60d8c3f28823071e0bcc6a4802d1821352606880f90a72069a69ccd4918da33ee0128eca98ff361c63f818719b7350c0998d16999b345c6718ed91b3931fe63f84431db630c263fcccd1a7231fc09881430296343c66d8d89030e3b62666cccd030e317467d813d18d933366668c6d18ba05142678e2f189933360a48155027a053c6a28cfb1db233323e0c8270f813be615085d904a6004c0444ef78c7e1ccc31247e790e61f9a62ec1490266317277ac5d91d733ae41294849911e2122779c5d90c493bc62ec8253003610e2777c0911ddb0a840454eeb90ba221c4504ee981223b3400480869dcf176421c4ee581160234771c03f01513b8626187390a8a14a276fc547087a130c29484ed09e21cfc76ec6990e413b6e01f808f010d3b6605787289daf00fc04a80869dab0d8c769c5d904a53b460578ecf899e049a766c43d012201da765c41f1d553b2635986af0a593b1e35986af0a453b160e7801c9d870ca433a85a09d8308d40314ebf81323af614b80889d770dbc0944eb9839e09f275bc1cf04a53ad639c85288e0b1c1438886789d67011420c4eb18856109431f85930c3d3aae75580709d5f0fac1fd83389d5b0bc4177801c9d57378c2f44ea99d32376a753c59308313a963d6861b0f4d3a8e15080888fff21443ff4ea19d4236dc2988dbe9d4314dc29e8dae9d3f3a7411783389d3b090408480629c1710ec7054e9b80c2017c1ae81109d3305dc0bd833890d708046e6452b90a221aa293c52b085e149a74bc6190c2610e274ac0ef0911203e35783c5101d1d1e35787469d270e6436d87209d231b2c35387510c0a1cba747c323063e065a746c54709e1211e42384229d170d540684e89877e1002729c0d90221226e729889a9d0f1f14742c88f10c937f63568dfc9c7f38fc17d4e8386c237f273bc5b91ced3a061df878b080d0d9e172811b06cd39fe17283669cfb0c8c18f818c9cf720a473cc89d113539de356835f0d8139d619784069cdb39b40384e7380c6028a738c0f31cdf11642454e6d8f82209c41d482f905e20c444c4807910e201a05fc0bf05f5206e44e881a9cd716bc734c20b0b451f463e882fa9ccf15b433c4e6583260bea731c6ad0b6e1b02730c6330c62371a71ec6ad1c791b1e17283af02361a941a680df0d8d397e1de84069cbb0f243114e4b8d2e392a72dc357077e0b642004e59819a13b2363c16b06361b1c3f0480d82a631823d9c7b310190bee17182fa9caf1abc36a87429cab0bac1ce834f0d360c3a729c89d1101393672682248feb21ec3fa4e518182136c08d8cc49c9f20b4442c88711090c4e17583129c9b1fd443d88889c9717cc3904193900a220a0c7c18f065e064a724c13b18ad32fe65f813f19bd391e34d87229c8b1ecc417485f90f6217a720c6ad0d22390419086c09c871ab434a83550d811f4640287d09c8315642d14e3f9056201644a8804901f1b843a347b58f6a203c18d47f3910e1fca42cc89d10b138f634786c09977052c65d4e3b85220ce23e9c13f026233423d8c7b10fa538e617686af0dc219e271bc6a90aaa162a186c2eb06190c4617583109c6b0eb4719c6cf06cb0b941b24e1d8daa1d126f6c0e502252d6e22c84768e531324093430b85d60c2a392c7290cbe1c925acc6b301d611642444583863637b4414457d8d5a3872204c6b1041e15742d041178afa19842c1410f822e0c8c087440588120c7c2024b3196622d643aa8b5a9c6305d4717c0af024d38b63c683bf0e8d38ae08a817f06710fe61fc83e9067138a64338e2790fe20d2712c43d0ff300c403b4285850a0c6c3fc86c7910e204a20cc40b083111ee356835f0d8d11d623a866308f5388e32f866f08e5296e1af86c494b3296452d8a61092229a2710c0cd08ed387e1b086c69c3b0d843624a599c36297424a8a589c37126c2538a569c331a4435f4e178046385603882b51c271ee444787fc9c23021c044806100be03cc1e3835d1bbd383e14686229c1b21cc4264e0b8ba610e2704c5cd0871381e0eb86789c0b041406847eb90a21faa265c4cb0cf1380e141807c9c03133c21c4dff840a09126f0c0231bc201c603480709bfb1a3c361407d80d601f26fdc28b011137e6009800d1bef08fc0304df580c2017c1ae82449be70d64203487d912a21f26f8c62f0bcd37be18d88031bdb22744074deb846201826f4c01b0026164c20c4de7847201823e1c88d0f85379608183388fab22343ea4de390d621443df4de183be1eec3f4c87f0fd1377e358820b067137761e286e106ed376e22a808c9bb31abc30e8dd7842616926eac20b0b41374e2aa856a847b03ac244422d847a08b419c4dd1809a10726e7c33d06f60f7a6e6c5550b11) (q (ReplayFast.packedGroup 6 0x102c7b24dcd90b6213c37c4d39888602640438cfb8096361a453c02d1d3d22760738e2a912b00fc70846c783361b1a151c4550545224e2eb8ef6911f00b474e488d88a234e2443c45119f521ae354886a8fa704dc3e9487b8d423882439c4b51c3521be3548dcc8b171aa42c5458d8d5216322c3c6a90b0d162635485888d6f1a9435b47318d4e1cc2397c6a70e5d047e036811e80ff01ac03f42ff85c60bfa17bc2e305ed0be617182f885fb0b8c17e407b80d601ea42ac3a51b9d214e22a8ef290631134753482788a23b82410c83110411fde41887f68fbb20c43ee47af910e1eba3f6c8270fd91f2e41387ca907b223c41e47db90a61f6a428c87b10a9213e44a88928fbf22743ef482590a22092422c873114d20564468814800f22340034843911a21ba420c88d109d108e4218422907f2104211483d907e108a40bc8450845205641e84228637205c18d4813902a0c6a3d7c8130635001e3d780069d071ab47414e91876a3a42734c6b11cd139ae3588e6a9d2b118474a4e1d8d5e3872731c35f1cc539062d48e409cb71e2c72d4e2d8d5e38b270fc6ad1c3d38663568e1894b71ab452d441d8816107220ac40b082937462058dd08e871abc3a1474b8d5e1d2a3a2c6af0e89118e20684628d8b1ab436246c18d5a1b0235fc6ad0d7d1d263578748816f0bc405b46c38d5a1b0a187c2eb061d168e35885a29baf1ac46eb45a58d6216922cfc6b10b3d37563588dd48b431ac42d0441b8816106a20bc40b082d157e207855e9bd311346f4423d8d6608f2243c6b3090d123e359848e89131acc244448d8d661232335c66b1d8520d66b988351edb09646404f61813221fe025844f1bf520d66c88d871ae62f445e68c2f008a02847b08cdd004204dc6888f6d1abe11ac2b48413106a363c43f823f1bf2219c03285e70216040c2e48d93051a3b4c1b983390b3a085a7b7c017049a04aa7b6c0a1008a3dae0178dea9ed30ce4083830301a13d9e22684389e9b131c7a64f65805e3b127b1c17302de0ce27b0c0a1008a3d7e0828f5d805a017a7adc3750cf13d66212842f09d921d642888749eaf1cb43064ebd88aa3af27aac3f71df3010477c4f4387ce0a5416f4eff8136313277cc0430671317671485e6989b10f443ec02b00ed019e11f806580ca00240334811989a361a32dc31b0cb621f44084c4d80663d0c411862b0886313477f8bd718ba05c477c4c5d9e86208c77f8c5c9ea708dc19c4eff9dfe313277ccddd1df13d461ff834f06b203427a7c35101a13c2e0c08338989b3d0c4118f0b18993d3626286789bbb37747794f4584820ce278acf4502923c527a2cc6f027a33f240cc31b106220627a1c0331e8a00cc31584431e861ce47794f4b9e9605040a68cfc9e97352c0998d1a9d6b176c75a4f498b8a170c2ac85a49e8f1ae43d64f459b4618cc6d34f439b4618bc6d24cf999f231ac62d8135190533e667c81310296344a67ccd3d027e33e23dcc88f0f713d0620684389e7f0bb46ee4d27928e254c3ac894e909b21344398836993b186c7784c639a4e32740a08c629a4f04f40aa8d269e7b05c476c4f3b8dbe1d1a79cc6f50bd13cde18f81129e6b384c15b4f33853a0ce2798c03f005a0172151c73b05461892797c6b3008e1232794c3bd1e520652788c3591e2204321bbc2ed07860dda62bcc57029204cc0a68c609e5b0a846ed4c579e5a05540a08c569e5b31c409e8cfe9e570bb41bb4f2986460ffa245c6b309153c9e33c8f05081e10e2792c3d3056d3c8e09f81511a223b4466e4edf9dc23b7a790c6bd0f552176443885c9003209c4004f1f86a607ea78ec27d05423c6e2ec8eb69e3300c405780d88567017413f821905653c5e008812c9e0f0a842ec8f068fc7214c3f14f158266317a789c0e71d3500ce0198d869e230cbc1ff4e718d6639c2787c6b301e6122a3e6c87f0f993aa60e781fa98ff103c2ed8438806700cc3738c7f1b463aa43778f0f1b3e208c2238cad1e17110c1508f0a9e1f369c786c545087a130c2784f0b98623c2601f808f01113bce1508ef29cdf1acc7374f058bae175433c4c7f806631fc754cda30dea367263fc033189a31fc78288231b46367c2238cad0dde369c2a58f09086e3aa2784c6e709e13c1e129801301193c163738e8d89863a3263fcc4d006610ac63f88231b46367c37784471b4e32b42a58ea98dde369c5eb8bdb0dce110c6d0863f05421894311873b0b2a3c0c19180471d513c0e75783390d7a1eb263fc429189a00cc2218da3190e1bbc6d38c7f195a11246d28d3902ea3c0609e8d169dff02546184efb86060ce2626cc870292350a432c6250c7e3682411cda5088a367a019cd8710ca208c626841f1b4632b42f4844710ce367c43f88351df600cc6ce8eff0ff23bf277fcd9d08523bfc0a08d169dff36740ba8127015e3bf60a98ce2806710f42a384c309da01dc232801f0066104c2b48d629df72194411809b18613bb600c84389d97133c0944eb583ae094a69cc5491d6933ee3a0852899b71ce431248659b4633ec64348239a723b2c6a18d39189a0f4c0a2814d195a11241538443083e2f6c6d18bd7014e336c4328da519c636742f4802b015e133c21e8869025621cc1b18823071e0bcc06c85d906ea11c423784391dd3103c33c4d399a7205246434ecb9a8605140a68ee89a93) (ReplayFast.packedGroup 6 0x32ac6c3804b1f193e5e2238f971b193e4e22284491b1a05f46554ef38522110c08c8d8b1f263bca7c7c62b0c6636546c78739111a164c21b861e906b164c2df42918232362c41a815119ba0a445e68bd1185e04fc01681051a2205cc0b780af1b1e01c40118d5f04723c7402180629e470a3416f4835906a0a447c78f22906b364c41a8d910c5e35cc6c782910232362c5e68bd1027e05446888cdd02e605bc1168c2f01423e92791ccab02e23e7468842919f5204646c58bcd17a20a440a88c2f19ba00b4082813f1a2238bc057843709a2134c06980d10d4219e46c780710046357c2b7c1d10add0a466c881191b1620d45e68bd10f7a383414884210bc204fc0a88f231a2233746c68e2f015e10cc26884d3024a0dcc617802d020a034c06884650d42138433c852f0a66075c0e08d95003a0fec77c42918f6e04646c58069102a12e425f8d111c5e0a427d4c8351b22364c3178d731b1e04646c58151185e33747d3c0a1047e3e9608280649f4701146c34fa188ce104a7cfc0a1047e0b7a7c1c585083120d641a8cab0232362c7c181711f293e7608c813f1b153e6e01f8f99812a3d7a7aacf551b2920d608c8d8b106a111c6c68f931f2f05d47cac13f1a213e4e2238f231b1920d641a8f831f1e1f2a7c8c1cd00393e3e0ad87b70f8601ec01c8d871f1b20c46c74f839f061f2a7c5c82111453e2623384e09f073e0c08c8d8b02a2337409f8d111c5e02bc09286e309a20dcc219806f179a2f44617802d020a034c06886a10cf2075c00e827d06063be27c3c4cf1119160e03f807d056a0adc01e803b07520d142c183e09f0b11b42094f838f76389c3df852b0232362c6c882551abe008c2b485ed09be104a7b9c7390f513da60818e9c9eab12e425d888d1b1920d608c8d8b1b2201a46c985c9106a056c7aa8d73050601fc3e28e85107a135c2f44f55979a2f4409f81511a2233740b9816f185e02840828e9e9e3b00d47b44ee190ea182a708c04500c120d66c88d930b9204646c5806917962f3c41a8d7305063844038800100fa3c8c3e28d8d1c3712ec41e4e11850617243df87b71ee614ac3ff88750f8617a415a82b71dee182c03e807f0dda1ba410083a9068a1cc401d87af114120d608c8d8b179a2f4409f81511a2233740578c2f0142041401681bd01a603441f383f70d4220d4118830c9bbb00bc118805c8523054466e412187ce3d5208cc11908860a440908cab02fa36342228d931b0e012c61780951d450a460908cab0232110c77041218232110c2248d931b0e30bc0228e108233364409082910a9636543198d731b1e04640d681b100ce30ba148c7cb023204843158d9100de2f343db87c31c36364c7c18cab08aa05c41488ddd1e390a4670d8d93052230ba7c1c15b0c56363c03f827f1b0e3e062ec8f7d889a3de62c98622852318ac05082910356019c6c7429181422f345e881c701ce04140858cdd1e063a741484f0382e6388609b8d109c3718ac316862f1b2a35cc6c783fd179a2f4461780a1047e071c16f80e702160f1c1438338823304643e54835814206f47aa805c8aef03fc0838338823304843158d910f6e1f0c42081190a96365431686331b1e364c6b98e1b0a8e36342978bcd17a215dc6888729001600440598c2f014208fc02e8f43021606e4148c33905220b7a2bbc1650982141423e8d87089a164c20e803900f504660908d91106a18bc6c981191ef232aa08cc1211b2220d43178d930c6636544138d8d1b1e0a9c3db862b00de2f345e881191a221ca42648129002e02cc05a85d906ea0dcc617827d047215bc33c870f0d7215dc78185950b7915be2b7858f0abd046615387d50f8604640b2807f04fe3bd270dccab052f026414b8455011520d66c88121106a35cc5e68bd11c3634443948011002e02cc61780a1037e070c08583e706723a7414882170b2a363a70dcd73185e02840df8105026e337241acd731b2618b46ca83fd1c42070a090c06f179a2f4441a81211956386c0b88d11026e33746178095020a3cc47be8e990482363a7bec2a7044e09f270dc1211956386c6174f7988aa3b821ecc44f00960232090c7cb07b2056c41a82a700de1edc3e1807f04fe0a0c6c38c2f1b26176477a8f7900de0a9c0908ef49ef3113479f86290b26363a1eccf710f960f646c688351b221edc7b987d51b263df47bc4f7f815e034a7bccd8d17a23de27becd931b1a0a9c0378bd104fe3bd408c8d110e52004474a8d871ef7113420b4f7980fa01fc01c8d8702ca113468887291d2a105a08cc3630232130403d8003023d3dde2ca821687b30f647b8c7c51d4f1ee43e5c02500e10f666c888350f96364c4138d950a8e30bc27b819917962f3c753807d00fe000401e803b00e21efc3ff82b7079a0ea41ec81c1063604143f18cdd026e05aa753c5470986364441a87cb1b26114429482a700de09fc77a8f3f0e5200446c38e119d4e363a3e5c4c30a8e0a0c7b885290e563bdc43888770f721f2c038800100f904860908e109eeb08e40314f738f6e1f0c3df887500d217241418ef700fe13fc40a4f718896361a77bc5c90506183208cc15b0232059479f8d8d0a8e130c22885289de732ac770ced7185d3b0e02588309d3f019474ec22b04760ce2715c44f0096021a710c0a1185d386e76b844f1b0d384613e8dcf808a))) (q (q (ReplayFast.packedGroup 6 0x122a7f0cc811b1604640a58d3a9bf7025c6fd41e9815e04aa024c1e90039011e023804906713c2e0c28f0a9e07320408c8d3b1e06052c6c54fdf80be018c11f80a49fbb042477c4fdb802607ea7ecc7b50fde08927d8c6250b4e18a2241c01d099202bc095872907863d8c20584829e07361c61780451902046469d814319ba01e478181311a22132405787291ec604ac1e18d87081630bc0168bcd17a20074241ce0b1f6e075c2258679032a11bc241846281b7102c06d4f039b0e102c08c8d3b190201e45e68bd11b2200947818005007230bc09881431a22337426480af005a38bc095801d07863ec46af856900e21efc3dd87eb1c4e078420982f308ca03627d8cf97039a04247d84f97805e017c031823101493c0e0128f9719ba3c0c6178d8f008a20c46c984491f9f3f0c03d4fb182020ce27d1c04f06713e5e08c81431a753e56223816300f53d8e21d871908e213ca781c1191a76056c0ae8ed91a2138061a981149b1b176470041199b1a046421f8fb09c4314cc2704d8d985e36340828cdd19023f6c6178d8d020a33740858d8f1c4208bc7814e219b0e30bc6c6810519ba04646c78c81179a2f447108045087613247b18729035a05cc0ba84ed05662d647c9c59708353d8e264843b020a002c05a8061036e13b4278871908ed36366178d8f179a2f446c68cab012a0194120822f1d323e5a6c6cc2f1f4632046178d8f1f9e08e41208f63005a36346c58fc1015e3e526c6cc2f1ec600b464081191b1e019c6b980251f9e08e403887b70f861efc3f5824104322f345e8843b1b0e102c7c9847108de0c342e780d1015e02b46888d8d082e10e426184889b1b11342258d931b1a0a0c7e94f93823210ec6af80d505e60c340ee8719000a3e4c2794f63990230bc6c78fcf045e090466e8fdb1e072f345e88f031fb234447b187289e0732045e68bd11fb2344426480b306720dcc78181289faf075c2af4fcf985e3f3c0168fd69f9f30bc7d18c2f1b1e019c6b98c8119ba018c7e78fdb82a2362a7d9c6951f653f3e007800b1902046401280710f6e1f0c6c38fd91a221324394815b02ea36342238e0b00fe11347e74fd9826e32027ebcfa300c5019e05080669a7300bc69c4fd586ae09127e9c44702ca01fa0f2c0af01a2079400e4fd181a21a840694fcf8506364a7e6c17d08a63b5a7e5c0951f9300fc751c4551d453f1e2a584f09d7f115475f4fc5815e373a7e1c7c50f7201c22e7c5d10b9e19e27e0c0d101a63efe350830c9f7b05d409341e388ca10440f180d49f771f044234fb99e9a19e42e884388ce7168433984889f6f134c1ba812a9ef31734226863b1ef13e4e26184c91b1a34442238f929f670d5436140db8b9a3d9a06ac0db001603527d4c4d10cf13d0621d85fd0e0f1c643838f4d1e8219e27c9c16500f53e3e74e805c9f1b10ec7c2c7130bf93d563a587a89de70f14370874a9ccf15cc7334eef90be204a6f2c27f056933ee043804706712f2e22c84888567042c6f24119823232047c682b3088633ec08c8c810522362c159841f1b2211242238d931b0e36345e581751a22096412f8d731abe00a42b4813b19ba1fe40188ef31dde219a779cfa91b2a363c758c7391d612f2e15984471b1a361c2248d93023232041488d8b0886107c6c882591ae63e3c12f8d5f005215a45e585e719ba219c0188eef9c4e3edc6174d398472017267dccab1a723e4c6c982a119f6022269ccd3905652f2e0138bca9a7334e471588111ae5178639c8522856704646408d910bc232ac15985c91b2611541508f09185d0ace1488d8b1b22046464085e119560acc0be8d8d02e23444260806d107e389c12f8d5f179f00a42b48fa0852304641488c8086ef1b8c1bb45e1823232047c685e093e30ce4446c0ed01e200722f0cef31b2204646408c2f0056097c6af80290ad23edc41c85e10fd6001401c81df043201822f0c2b302b620cc3e1807a8b0711dc27942b3823232042c18fb3084a0acc7778caa85673ecc2158429084a36447798583023232045e68bd100d609646b9888d19ba00c47178d11097e01d412f8d5f005215a44f88815185e04140de81bf079a14bc2338413107220dc29587ff1c1a3ee42708d950bc20fec3c683eb0f423be4159862493e320cc7d0488d823232042c182591ae63ecc2148d911de602e4013846d0276344409380b5179e3d5412f84211abe15a47c28839106e14ac7068fb91b2a22346c689f10a6213824f8c4d50bc23eec23a89f09f77045c31f89f30d3a11e27dcc6ed0c6617b27aac02700d6364477985830232320412c825f1ae6357c2b48f85107220cc29588151f523d527dbcf8508263374232810501a63ed6008805e9f6704646408fb1985e3ebe015809b00ed3eb62c984149c0311447004fab808a00727d4c6ed0c6617a27d2c35306193b7e2288ede9f3b109403b45838b0632ac08c8c8101223e5e7158d868b0736446c981191902160c31782591ae5160e5e785829edb3be402e4bcf82323e3464045839b263db46c88ef30b92046464081990b063444617802b1a9202bc66e802704be357c2b48bcb8bce38a47c245839b2635cc141806b0b922f2c5e784bf107a20543e287fd10c617a437685829f1b026c6174f6d82323db2779c1191902362c148ceff185d046608c8d8b05223bcc7c98d931f2e) (ReplayFast.packedGroup 6 0x33741468b0109c61c5c53381c70f2621ca580c437085e187c26184c91d1e13bc3d1869320963d32574c3c707863b4a530c63f0986132407a8e8f14c20fd438b84ef0f4e29be34986c4913f1b2c81486f9109e227a530c6430c7a299c0e3879d094312845378a5d09622982537c4b709662d2a250c499093e12845344a6780e609f401780a294b30cc41e38b3e948300b401880a2852316646e840f583820fd452c84ef01ea11c434e81bf148218fc2648d1f168a0a42520ca5909de03d434e81bf0d421a4c23886650cba070426484c707ea40bc1fe83eb07f6131426187a320ae18747698ef5002e004c0e98eff067203dc243859314822ba46214a41983a299c52084b71601299e05d8a6f0962299a574cd1f183a2ba42f2905f0176294c08d8a26a0bf2bb408d8a9295d3417c574811b151d417e05d8a4d0236288282bca5909de03d434e869308e207041fa90498b7641220dfc437085218f42fe40f594b2070426484c707ea40bc1fe83eb07f606fc07a863d04ce09848288b3f0536415a7fdc6831ff541764428878991b206c4484a2f896a28ba41dc41310761f040388c8ca0af028c31e9051085210dc2fe84ef098a415c2b68f4d05e211dc0168fc0a0af028c262824508ee15fc01686752089414621b842f209b1ac4357861e81eb29640e083f507fa06fc26284c3086e10a4219842f209a03d431f878b0c520a6c82c90571f5e00b413e81cf20ba00746e780d100820bac828505d80220bc40568eaf091210745f0505787fa0fec1fa842f0146097c0188fc100220bc4056841920a32f847575047809a106207ac1c1209a413c52c84ef07d60fec0df84c5086e10bc3d186230d5e0a6c07a904720a2415c2af8f4d05e20bac23b905b806a034282bc1c1209e0fec1f587a30d5e41440fb81f503de415c19c9059015a034282cc4ef098a11da82bc5c317e541463d186af03820fd41fe83eb07f606fc217827d1dfe01cc20a905120ab10cc19580511d594146121833920aa3f048285055815a41462e18ecd0992308a07ad04f0f461abc1fa83fd098a130c21b843320aa123c19580f501de3d340eb855f003a07dc8285055898a130c2179053891203d420c505180e609f2827c437085e1e1c3ce861ea09b07041fd8a590992131c1fa902f0d622cfc59e904d1e9a1b142c98bd6a09b1ac459f8b3d2097163c36250498992347c766c119168b04e46754b3f9da63ad41778f4c967b187430b87a294b3070421b842f09c61c3c3c987810f2e187c766887394b221cc59e849d092e2d1259ecb3f09522d2a439c4af10e6128c59e50478866005c009800d01ee0832822cef900c53b3635884c5098612241958f4d0b32121a14bc4c7099210a4219842f05420a5c78383771dea3b4c0068ecc9e0f07048178f06a08718bc2f444f5808a105a277c4ef085213d2820c0f101ce017a81fcef900c10fde082802d07ce0fc41fb8fc11df202b47c7503d887e1fe281dc109060203427c7c0a11f1d01ee3df87c900e2000403d4f9d80563e747845039815e40de1b7812a8b43084c2d04e2d8daa143471646d98a1a38b4337823c841b0074756820d06711b5e36b86d9087140d60d4808303290ed61da872ea06701144185031887a13b252dc7ab0f521a3c52d502f87723caa816c68709be1be2815c04b089e0222814c6cb0e5d38763be83c90c363872813c75507560f82812c65f0cc61434244832f0e8d408e30a8748a0430ea41f0501f9d2e1d1280ec65d0cd211da3e7c7df0f9d406e261845108713afe0118070852f0a2c2ec84551d7e0a5c21c801302e240661bb8ed29f6f13b427a84b90dce378e40a88630bd1364e3fa88089b233fcc7174d8f899213b26c5c43709d9361e35b8e4f07bd35ce2a285e09abf13240954d3b82ea06fa2f0c4510bc1108e2118e0d09c1344635685bc99bb1c4c2a584f1086e17f2655c52b0bcd1fb63f6886c9903378c0384c2f897e20f25e8c17d052d2f36010807082332f445e681191a763204617802b1b0e102c0228cab084a10a421e8d8b028e04d466e8d111c5e02bc7db801d0256074c0eb825106e63c2420b80f306720654084847f1fa219e2655cc2f1b0e0114640802b023234ec03b825f013a023c1338d5f1ae632ac6c88d8f1062364c224862f050637ec431886d0f86200403f9017833a0ada80ac2b500fe404e3e187fa8ab7102c2ad8559003a106c20c844b1d293b060848ec0a023165c19c500f88961062806c01100c5400e26781949dc31a7c80148179dc2205a805c5c9201237ea2eec4cd0bb940262958816a00f20644455005805215a4209500383ea0c32800c28300fd3ffe11c81fa912b113c0228419112a105a701c4491c053ff621e80769ff70d0c35b4ff989e213b434c86d70cf13fde37083c5878a1d127fac4c9032a3fce1e1812a9fd3213c37b45dd8bba10e27f0c08f11293c4e12c80a69e073c4c02f4dfb8ad237c2640cfe11e0632ac6c3844f081632040ec8dfb1fd21324705827c9fe3062c7724fc581e612326f8c5c91be137ee7818cab185e00fc6fd4f45845e3d12640cc2f1abe361c6408fc51fd1320666e81191a76050c6404fef8986382a7f6c44510293fae1ed8d949fd3320408c8d3b026234427f3c353061d3f9620889489fc711bc2e74f3385323cca6f5c02f007e025c6f5446188c2)) (q (ReplayFast.packedGroup 6 0x15e42b8867897270fd41f8865096df0d0c17e4b6d85ca0ebc40c4b6b840238da1b8c39f0e4903fe269837101fd2da62e6843b20363cec21c4b4b9c4e3e8259fc0f309112cf673690049603133c23f80b508c52bbe0488ae982fa38aa530c01701662966574819494ab013c7c94a37809a3e8a429c05b06ba043230eceff18791666754827c89c7364c17e42a3854602f405d8aee882b102c7b342a3946e030452a42478096113c20b41f7889a3eb20f6c359080506fe075848a820f0cbc18f811481ff3bb409540e980123f6a072c2d10809033e00b81fa819714541e58748818f122c807848880e71a941a680df0f5d015606580c7003900de3878f46803f10dc42980370e1e015400f863f0ade2d2a00fc01f006e1c5c38780e500aa033c03940e58992130c1bb8a5903ee0a840df407380e6070a067c03710a6007c21b842f0f021e5c828862514c230ea039c4c5099230ec082810300a602dc41d4055806e1c5c387807300aa1c4c13e4073899210dc217828d0c8607dc79f862480ab00dc3878717003e097c7d280371dfe1c3c2718853003e1314261842f00aa03fc0838031047a03640088073168a1ac4828841d0c7e2f82039c0cf03d9015677f80370e2e007c26384c900aa3cac1978f3680ab00dc77f870f10a601543588f4d0b1e30ea02ac4c30992007c01b870f03ee0a8414f81bf048e015412f87131dfe214c21b842f01d23d347eb81170c7e187c3c081c300e603945a2835d0b8506fe073819681d30cdc1928112806f007c262842909de00dc0df81b50ff211dc214803709de007c0df81b500ee015426484c701d2097c131861d001a3b4c2cc8eff0536090c34e82a3187506fe02a80371dfe1eb402cc63f187500de07484ef10a6015400f8437037e0fd43d687a71d4a18f431f86af0e76185420a80371e9a3f5c12e8116806f1314264843308e20974126803702060acc77c80b7042e016400e4037806e0394089441587461a840fb41bf81d213bc02a859910a6007c26384c90c3a2c041f584150c7a09840df90510d3a2cfc0eb829b14c22d140728577006d105600f80550b321324263861d16020fac2778853098a3bd414d8b3d082a41442bb84770d3a412220ac63f00aa1324263861d0b323bd459e801f16020fac27788531dea0a6c20a8105203a0aca20ac42f09862d6420a8ef5053613245b48be10aed2da67668c2281d3007c02a83590f5a18fc0858c3a81cb10cc07480e500392d2e8288f4c96031eb4752863d1de9214e332801f098a13244298b011dfe11dc2d48b4b170e04dc5cb4b4b97022e7c0a78b9296032db45b5813716d2098c09c8b6e90a704145ba42a38c7e171202ac01f098a13242618433085e1ab41b08b0103ae015408280ff0d8a08f431f885309de032c063801d16960a8c7d68050854710dc15082a3167e0bb419c4b4b886e10bc2ca829b0c45214e31f86ad086e10bc3c9877b10a6189430f829b051a0a7c5a28593032e415452081c2968b0a6c14f83388b531c5c27740559602131402a871716890156580801f06c21b1435681d70866015477f81131bda0cac07380e91e9a00742c7904f00e6070a02ac3610d8a1ab402a863f086e10bc2d4861f0ef641625a2c47709dd01561878437168a3d3417882ed065607dc089828d00aa09f40dfc713037d2d162c78fd696031c3c34984ee94c30a6c14f82b280ab20ec02a8290907710cc7b2461d9e7e40bc3d3459987fa190c3d642978ada3d320ebc2ef03ae3d32148c1cf005e07ea0fbc0cf167d007e26384c9085e007c15080cf03ee0a5c7838713037e0ddc5338b3e83ef007c26284c908660fd438b825d04c6071c0e084ef012a02040bb81f70d4211c41d180b7006e093400e41f78542033c59f82ed03db3d3461d8437085e18fc2c7862281eb166420e40cf886e10bc02bc6b10d5e18a200fc01f0986132407a8e8f03ee015c148870f14ce13bc06781bf0d421a4c0e383a31d4a1eb41668ef51da618fc12f8dfe80af130c26480f5003e07dc7478429001a07b45748ed3032e0a6c146832b066e09141218faf00ae071c1fa827d0e2606fc2b68a671e9907de747843306ee0f0c1c9824d04ba095c0cb81c7066603c4076824300ae007200fc0f50992130c219801f03ee0f0c126888d032d07de00f80f505221c3c0fb84ee85231324261843314b2065c19b80f101da2cfc123801c83ef03d400f84e3019e132426186930f4e1cec0cb80f30941033e26484c3085210cc0d783f507d60ff403b8197066e03c4076801d039e091c13e8b3f14ce06fa00fc00d01ea132400f8257051a406200fc0f5098613240068ae9032e03cc00f83f50e2e071c27784c51482033c23b401f803e298407a84c309920034574819701e60cdc195843706ee3b4c30e8fd71e9a1c3c27780cf8d26128200fc0f5098613240068ae9032e0cdc1958e8f086e10bc0fb8a671e9a156400f863f0ada188c1468249019e09f403981c7209e170a067c3f50e2e0e8c27780cf0621007e26180f5099200345748197066e0cac5338f4d085e03cc148856116021c4c13384ef08ca007c41d4b0183ee045a530c4c301ea13240068ae9032e0cdc1958437085e29840fb8a671e9a156430f863d0c7e045a533c70f0d3a13ba530c0f5098613240068ae9032e03cc19b832b086e10a42178a610c4a) (ReplayFast.packedGroup 6 0x42aa836c15f09821412151cc25088a1724317826302320f4c0a6906d01e61224331845f08b2098c61b843d09da41fc279825f0aa2043c1898c1b0f320a8a836c08d04fe41b2855c4450b9230a460f8dfb1eae218a854c0af20b5429e26481289e3f097408c4ee59e12113c02584190b2e105c76d8c971dca12147f88241111e313c843846b004e31dc209802f039e158478f80629fe30ce47998ff09dcb3b0c2278edb1932172463c862f009610642cb8585214a324c63b84451bf6218c421860b04fe3b947ab8c5f1e16223c8438c4e9eaf01b47ab4cfb899e33ea0c5c5690bcd061e0c3818b016e37b419c50a58096113c20b84431b9d3c26784844f1b413c2661d8c951db700fc047802b1e123b6a5d3c04b0832105c44a8ba7005e31da837c43d214941b615b860b10861fea833c60b1086218a82cc46b183540ee26481e899ff11ac6774cbb8292053c66747d3807e00bc75641f98fa607e40a1815119fd07e63e98cbb198901260fc80489e6305240aa8d4a9e2f061c78b8dda9a7b1ac4359804b0839332e0b8812885270a4c0aa815119950a4e69e814f19a10a3e22c8472847702648158293051e2ba4227804b0476106420b80650d6208f433b82b29bbf0414798466b8d62107211dc09720560a4c715844f1d7a00fc11f823b0832105c33580f31bbd40d675688949f7310ec7dc4fd7887617f421b84ea9eaf130440a4df7807e025c0168df697470bc4176812a800f001c1328f5717463f5a7f0c5d30bf93d5e1328f569faf2eb47d1c14902313e1e2649038974704647c3813d17453e1e79e814f17293d9611a805c9eaf2f8c77bc15502313a5634e847689a7134c7d44e6382e63e4478e4d1188a605f40454cfb815e04b266ec69f0619308e32f866d0afd2f7e74c8cfa97bb1acc079833897731ac46884bb588761c7c7464b8d888a3d5a003c00717192eae07381108ccf0284611455b8cce156a5d3c02b1fc1079601a81e4973b0abc8374a6194c2063a5cdc43b19b92dfe3178ef683270d0c0c94b7b8a923d925b7c76320d92d9e016903a803f152c00f4b65878e40d25b1c0911f452d861d5905894271a0c5b740f5889a03d24f6c54b0b51229e0ba8f86873b0e7483345db8bb63f5a2b7c0eb1cdd120e2ea856e88871acc74a42e98d22398a003c265000d0b9e50889ed0ece284a170c28705120aca003c2e1000e2dfa170c00702322f7c0228149213a2eac5b388a71771001e5b98b6302324274012806b00f20ba417382e304c201c43df87b70fd6001c01c814917aa110c016888f05c204140318fc1043202bc0ee8b9c85c3102c1708b61173602bc2414b63823242745b1802500d60ba41738b65174e01c43db8007029200e45da8bdd16f6229e205807905c2229c22150a589921052851c3c32143039c0ca509d827a0462753c44b08163fba5fec4c909e12f0e0d6872888872e54221825b1785110e5b18be308164274221844b089a2fac5fe8ea705061f1403f8fd302b62e8c75d909f829e046284ecb6317c6382c26481371745426e1ed82b6a1330eec15250978e3e3da274fc62f0c152d8e84b8b7300f20b8409f8b6317462f542058045114e052c5d648a7805a38c40828c4300c605cc0b7802d015e007410288a71d3e065284bc1511729425623290929d3f00b40578f5f020a028403180d106a207941224c23805a3d7c0828e9f0242308a849c02d020a3dfa72ece5d0c3d42460b983e70385423e017805e9bab15642d58dd4a11b151c276508b8f223a0a7b4c4c909e53a7e74f805f1ed2018274fc04300820acc74f50899c4e421e23590049c2f0a0c70b436186c21b0a7cec03f005601dc7ce84251f423b6a842c44b08713c267d08f08a107049c2178086902f111440b5081818a007277dcf911df53ba62068ee8a0ff10f401880af09923c6406984f320fb1a6c1a9825f06191afe34986be9c1f17643208e0ea0d314543a34e31899e38c21bbc43d1b1d048e09183769fdb11642434f8b89763fb275ec03f012e3af2313c3b10da20d947c5872e8c43189c2188620832741a40c98ffaa0f702bc0924f918816013c7c850798d9e1be283bc6850d9e179437b4cf98d160bea62bcc5719f13f9e35080cd1fcd41d6101860310dd41ce33f907186961ada0cbc0f3032d38ce40d8e328fa302ec3e880fca0df0d1434187711b0d41b633e86b6a0d71a2417d447b8b7211ea834c68305f1419e1a790658d360c32831c79306b637f2830c6cf1cfd417e1e48748a0b31d5482bc6cb0e613e3e0bc817f1f1d415637c884f11052cf60128b3ca09f151c0e0504b8e2e13c281bc695206d41261aa830ea06f0d54362501986aa1a541865013874213ca41fce27107d403e205840d037d3eb645d801c9f4b1dec6fe4e8986b61e1c7444fa382e2352403b8011084a021a7d0c3c700be01848208f030212081c19c4f9380c241047a24f678d2615f27b2c73d02fe14a27a3ce1f08f6019279bc07f20260ada3bcc3d50de21de2783c2b5068a0ada782c4c9206d1c7638e86789d77132475d4eed86de0492766d01305693b0633c8f05081e406a752c4350c513a3e1ae82429c6f0ccc1214dff86a60c2a6f6c02f1d8137461df84530e91310e0578e2f09a21ca4204cfd108e6034a009c01308121062611c17303793076059816f024d2e7e1a8830a8ae3)))) (q (q (q (ReplayFast.packedGroup 6 0xadc821860b0c120f3437384450e561d5461c8c410a921ea42d687a6815b1584577803518622dd45bc840b0096113c20b80ad08863b12056caef1862012c2058c3b030205f401a81cf01592bbe0488aef030202547cd8da31c5605c486e4aef8302024401f802500e21efc3dd852b1c4e2bbc2098df108d63e6485a8ceb206633fa577c02500e21edc04a8fcd0ad206146b48d63213638ac0b89034830b02547e6803f005e3d9484790e702062fdc5f98e991b4106060c08c3d0122060401280710f7e14ac0c28df1210630fa0c2c181210615a40c08c29012200940c080710f7e1ffc0c2806f015230c461f902b0c5e097413f82a39e4a04620c2cc2503030244012806f007e06040c28de505462fe45fd8d6d1d7e1edc3dd88411c4e104c874846508d6368c6e08dc719da113c20c8417111e165c57783d9046a3cca151c02500e21efc3dd852b1c4e37c4209846b054633bc85a8ec319d50a8e01280710f76389c15180250826119c0a48131023243647618db11f0e347a86ccd171f0e367284dcd6b2066358a151c02500e21eec713841308ce1efc2958df1007e426c6d282a3180236d42278419111e165c69e90f89bcb354487790d8830b06148748091030243b40c28de520db050c6764de5830a024403781811ada43b475f8dc70f6e21046e08bfb17f200fc4478da3089e106420b859708fa2bbc1ec8f33090a36ec29c8445029641b46d98d3d1a412bbe23e8bfb17f203cc7858ff11a4236ec29c844520d90616048818121da15a40c2814319a906160488181005a009403887bf0ffe14ac3db8de70ad200fc037888f1ac6113c7618419082e35bc2cb862f030a0404079806307b208646f24185889e2f045de803f1e663fc40c383d915de061481a50ed9aa215a469841818122009401790f121ea43b486c80710f7e1eec2958e271be2104c5ff8c011b4a11942338cff1b6a060487cc1311a45436601290d8a1db00fc2b090ed1a9e08e487c82911a8608e40178dcf018a018a87cc09104ba32ee65d8118a1ef050c67550f5812200946a890f500e22fec5fc802f004a1eec713841308ca11ac2338da319da36cc0c081311a4143d6048803f1aa2370411c8561005e050c676829100c6368c0628dcea1e704c468f50f1a1da43be6a790331a8543b604890eb84ba3e8a874cda31d863702873c03f012a02da78bc4cf1e2d439623290b9a17217aa871cd3d1a11332e2648ccaa1c333ac09b8d1ea1bf02340b88137183d437667690db826e348286ccd5321af32046f8509b977a37ec5ff50359ade435c6824fc98c5e370a0e8c40f03a2007206bc2eb01ad379e2b48d6a974f18cc84d4aef9b7a37ec6b4489b977a2f047a2489591361cba40bc34f067120462d7864c816f00bc6f34091816e2e9c0488b631f92204461e8c31187e012c2278aef083240ac2e4858504fe30e460f88170c5e30aa408c0b7174e024401f802b206a35d405b8ba716c6345c048802b112a3bfc7e4826304be204244acbf9112a368a7e4cfc9210730c4025883118753f2605b8fc9174d205e03684c1102d20460368d9d1b4a358c40884bf20152e9e05b8c97210632645d38c5f02e2304c643844f1dad2e9e2e48b871826321c01f8fcd012a3e642278ba71926313c84390d51065420e6098c87192a00fc4184b63a1062d8a86bc5c921ab11147ab50d3816211ca443c5470986221a868c263023105f6229817d011940d62059034a19f3abc0e150838012002c048817121054336245852ca1970acc7a2805c9f9302447e450c9889e1064715859702f605dc790cf4505660192181c5490e723abc79040ad853a0a6400e80ad067208a41818ea890a315dc069456b90a215aa863c1710e51431612483a2a1873f9c187869b09dd3a66205844f205638ac0bd8e99041a084c221841ca11f00fc04a908e9ecb00bc0858f64a1830eec2004ccd805e025466650bf9c5217aa85ec5c91f1542ee1ea8d54a1731b9c27750b78d3a11ca85ac46b19c542ce37a8de2a163053408c50af877e1d22760c7030e1e3b02856c59d083942ae2e485e8823f217c44440ab802e02ac08f4efb82123bea852c389032541fe059801ca0270bac17781fa846b00b408080ad01a5089e11a822706710e3e1ea86ef071d404607383389df70c0c82d4ed5820202b407b4d3d9e163b620c3c88f202210620c0ced9015e03640c081851df502de05b818716f1092e2278d3c830f02dc35886b3007e106c5ed40b7816e30c40c380b7049620e42958ed504be30f46158ec31d593b6e221801c9dab02dc61d4ead985237ec61f42a39ad637ec6e14187982602de0c380b717ae0a8a0c3c0b7190d047e76a811e816f00fc205844f016e3b6c0158eac816f113c01f8419082e092c41c852b192e31e45c38c951d86165c64c8dfb18ee42946e7848508fe3fc40c3888f07b202dc1248eca8497092c5c38b75007e00ac7cecead0fdb102c5eb424b84961fb46184de38b9218bc6f14f539e3210f4264901320fd3c2607380b30e511fb612587ec9dcb003476947ed990e0a8e0478f9c845308a47a941df805215a46fd87ed03bd092e7848ee51826012c1518c3d089e105c20c859104be092c6148bcf186d092e23f844f081610f4261843904963fe428783d8854730f46158c39089e012c20c8585082e3b0c61f82a304be) (ReplayFast.packedGroup 6 0x336a86ac47709d53ffe2e6843b2035035e08280d685df0bbc17585751ffd430e04b80909a23174c6884ee38e961e8a045c4551bb63b8c04549d5847215ea4e6c9cd13aa0e0c4f550b980563eaa144c2ef05da0a22801c32706560bb4178812520062e8a06dc43b01b53eae17782f108163eaa854c40b05de0bc40168faa9c7f0dec71f8854a11f13245d1508d84ce0242841c0d306a60362823c5731f713b6e0988d1882fb0c8419684028027012c227840b02fa004c76d43f98c92121423f85910b2e0fe2574c0971826095c7d143f987f2151401b86790e6a2ba281ac69f0cf114d66db85351b7d3fc660d814318250a5e2b982969faf10bc2794fbb86a6430a7cfc7131fad3db621d8f6c9707114c7f7487f8696088211dc0eb0919025e12c823b012e21fc6434b8197062e0419c4c8588ce3142639cc85026631ca7ccc1371a253e2e337865f08ed32fe65f813d02aa33127bbc5d10e893db638f8bfc8e3b143c244423b812e08ec43f8da08e171c2c38e423b84ae08ea2a0c5411b5d37de0a58ce6847737dc65d809904b608ec6d140b188de02c40694d99a00604aa6a0cd41029205546ac4d419a82052c6cc4f6b88ca3d627a3c36f02593d0e261908c9e3b057c6514ec3886e13ca090c10502420fda75ec1d304a537f605780d09bf304047b646698cd211ca240c4810a4937ae01680611fba01926efcfb30d861a440fd4cbd877e18925abc3c303292ba638187a881af0bc406b48698cca1b0a40bc6b10d5a170a146cdfd0d861a4c279428b85d6205a144c28d1da50436073810c81330a2404c828b2056368414480990516377c01f808502e23e646f5806900ce21a457481ab09aa3e7c5ab862b0b923e2c43185e702a215a409f8cbc9bbf0a2404c828b205630c2688c2ed05de094a655c155027a346a339c1770ce50a2e14582888bd71bbc2f54b5785122d5c6188ebd013208fc6ef8e9896af08ec7618c3e95d32ba46188fcd1b3d2ba604c8ae9047630e2434c289013200fc11d823f1bbe01840058ce31b3a04dc8638d168eef02641458d108c970cb42d246418b923eea2acc5e71c52104a14ac5590bd90a261448c3b014236840228f5f04ae3c72144c2890c82192c050903300ce37e411f8f430206042c5eb8bdb06723be414a8f768c970a240c08c308513095412b8289187e370c7d38f648513009414482570232423c65585c90bbe1ddc3258117208e30ec2f38f4710ce2d5c71384ab08251dde847828921061ddc3168c411f4e21160a78cf08eef172414480690bce218c43388691c4e21147b590050892053c09e8815097240d43778ff11f4e08fc66184ab094a338c3bb8e110e5a002c7de8ce8a11f15a46f3908398523e9c0a78cd4a08f18b46e2503598823e9c6784ff1a0b2307c25584a51c621ddc3968c389ed730648438fa7194132ae0508071187e31043df85c90c5a32aa6eec045083504860908ddc9ecb0464791c14f19dd3c7608c814f19d5398e35786209c77005c00680d89c1f0acc0334ded8dde282a62ec0af1e39190e2338ce48bd718b485542e18cde11da16fc4c9183a00d42648e2f015e398a144c5eb05120b7c321862b01420b840828da1008a3dac6f38d6b1b8633ac2e48c5d210d0b8605082cf00c90b7e70781051bda0ff47078105020602846668bf319d60b7c74e81372122347a16fcbf307fa333405082e105bd383e6d080a1008a3d7c67f8ded8a96379667581511b6133fe05083fd038d08c6050802f046201840228cac999b1ab435787aa990305d41b78eca8bd70a2461d4559804a320214acf431c750a261fe85df0c92095414a80a1047e3e7c67f8ded0ad2156403281051bca152c01b8289030a1ab479188390a56383c2e485eb0dce13bc23b867719993c8e08282870566421c5cb4de58ad23a642e484491e46135c6f28ce69e4740142338eada10e339a74ccdb502a233ba707cbff180233326f6c3fd0142192411f8f9f17822ef417080649bcb053c69ec257023133fe14a83fd0c923e7c5c88b8f01420ff4144828704ae0acc08c81c702aa152c6574ccd850e0aca2acc3fd0142192411f8f22852b095460c829500d230a4666854b0ab230dc4198bce999b30a40128e6d200a30a414a8c3f0b9211246668c370ad2009423280710f7e14ac85c4ccd8ad22f3c26bc069107220cc295881509ae17aa2acc5490a9630fc61c90bd186d0a565bc8b751862192422685930ab2411c14a822c8ab319242ac4aef884a1492304c105038d156622685931062170c823804f0d7a0ce414ac2950e7618820c2c5c50b8615642c04181889a164c707417d8096105a056c305215102460568d7d015a024401281811aba05f466b8e6d210d05f604880ad03023574615803f004a3e646bd8d37111e01c43dd8e2702fa40120c0c0ad0122060466b8c2b030a050c69b4181815a30ac666802f007e37b46bd823900c604040568d7b1aea3b0c6bf85c9089e10642cb8d37178e2f14048802500de01c43db81811af2052c86a90e31aed06062278bc7178a3fc20becd7b1aea113c20c8597178e2f142338d771a7a04c468440ad95de30f45778091015a420c0128c811d5902b6577908301222bbc01280ad21ae30fa056c09115de060401280ad187e17243178c311876306c025844f0832161403890df0f7e09fc29587ff10ea)) (q (ReplayFast.packedGroup 6 0x318e1a98431089606fc3318eb70619284621284290a5127e683d89f90232318c81e87251d4227641c28a0293f3269c11e86630cde1c8c4fc89d913de26a4501811b09be0e1468949f993fa13f450884a713f127f64d289fb894e26b24d3c9fb13fa26c427c89a698c7318c08c4c5b9fce362c1a984ef17033adc83249fd89f613f44fe428b97a608b40898fe706a60ffc14581b903561974186830f20f6073c12f82531b162e025e9c22d02263f9c1a983bb07fe06e40d583bb05161974187907b061a4304130825f170213bc6c58f590f2e413404882a497530eec108828a9743013c22690ac971721742c44b858eca36525c0cb81170a2e845e94b8582aa04f45d44b81866a0cc45c58b8102822e12406c80d18b632fc0a88f9898b7203462d43f7808a3682116c2d304590f9e2158ec2845b044c7f383531b321a6c34a869f04aa37fc116903b07ce13bc0dc8c650b8a08fc08a43e99e2a04621f3c2d11c4908b61688d990d3e09546ff86950cba0bac1f483e707ee30ec11685c487d309546ff8d990cba044c1a982eb1a020fa463981149a03096468c81ec98e73a746f549fb940a27ec28089a898cb34046398c649a033ea468a81491a013ea609e81311a7d365e35686af0f45355e2ba85c49a5334a469f8d15026a365a694cd291a0205046ab4d9986a609541864d29829a04cc694446388c61b9433c4d498d5e0efc1454b7d96fa063268cc3bd07ce41ec62b4cdd86a60442406ccdd101a311c0a08c50901b04e44064cdd829e32fa616c74f1b292df66cc81248457006c12941138772044c6ff8353061a1974145865f03a62df481780c501920e7466e822b07fe10040da81ab020a35247178429086e09f42fe864518692df61a982eb081628dc840422b87720d4c089830d0cba0a2c32f902f1bfe406466e82eb16fa38c408a822b05a237aa610c4df09ba255a5bec28b03a6031406482eb16fa06ac1fb8e2f086642047e1821505a616f461a4b7d86a60bac08a8ef9012e42040ca84331c5d2dc626f84dd13dd044e1a983b9022609541ff411396e2044c082825f18252dc65b88fe7037206ac0899135020a0ee40e7815518422df41454c21827a055406280c91f2230b418482eb03ea3082616d081086638bc68c4c21866a085461686e31c5e3082616d02f1c5e176c7d44b718226041406280c907722dc41458f91185944d676c84ef0db640ba87dc0c501923f9c8408fad116e403c24888b8a07f27dc26d8a0282270d4c187865d05d60ee40da81f303d640fc089404980923372840c0c921013f0e10491349c6f081c041910090a70d74429805b1c6d3d3e08290fa99f701947da8f4f19f506260228417090a06240c34f95804a3f0c7ca513782c6400237fc1eb0dfd44d6102801c8cff19fc35b4cf9870202ec67c51338dba1d0a898c2070549382622a8e089b1710ac6c54f2f9c563cbc043512f901e0f2c0c781951e7603b4095512d8d063fec7f4cfe9110544ae1ad86c4a253197c3368580a24f039c892c515032118e631c86b6a24716c473451218bfe375a71fc3490d0638fa88fc1db1ad54476196831f04853b5e0b88ed6a2373b6481d910ba2162d5a22ec45d08b604aa31cd05d0c7132366468e7e8dff0d4483246fb8df6195437f511985d60d4419c511783d64062732c1bb07fd393e3418e651ff52d761ef8e4f1ff52cc659b8b3116ba2cd288ac32106660452047c08f10f9444e0228062a1bb052c0a18cde966f1cac59b4b2b8eb62caa7e3c43b1f8d2dfe2248b7ea063151c8184ed586b643726c8c0af1b2114461d8851085df00bc17740d7805a035a443c17f110d2f2e0208ed496df0d2c5b74b6581ce2d92230c0f3179503be077846083c700a40f14ff9886e3fe2888c6dd087141be2ec906ea063130c818510f888e01ac40a4cfb80ca3ed47e081eb01a1061e0228186831306241b98cfaa08f011405b456d8ada411a049c093012140262e490091be12d2e0148dfb0ad22d2c43350438b92410a886c7bb1c4e2f3a800c4492001442e02680b3082e03cc3944bcb8a1e2f2a7dac00b1f6906f608281bca2133ecc06851078c360f243a2510580160044030464388d6190a881c4bb088e01ac8054c8588d6321287fcb5d16622d7e5ae8b5e966f2cdc5988b5d21fd2cde3ab875f0ea22cda880c3c705492d7e3b58b5e96bb1dc43ad8b5ca1ff1d5c3a78b3296bb1d9c5ae4b2b8e9e1d6459550fd865619dc2444ecd9d9a01f287dc02d18853f1e3898fc6a1eb114431486230e72194a878c09101454216267840b2109375602284191baa0182876c7ff056d3ce62e4862f1e7143a60878998a1cf05d43944f738a923dca871c553080a27922aec20f0aba168a86fc2fb02ae1f6c40550dd8f3a16cc3604a138176284a86cc35b0d221e7c36150a58ece429277dc2f91b26088a70cc5b31c313b1623a80af1df619a486b8e23005e3be476280cd02020ce411381cd03f6007434e8ee89d8b11d4057866921ae388c7e88ee91d8919a632e8668a1af19dc3328472974304fc5d04c5b9906312c09d8c5a93d71d3c4f54e7185423de22f0c4c30bc239c44134fdb81120f1c04349bd805e3f6c03145118da20d92285c5110a1610e24dbc6930d8526ce4de89b7055a26ca702c3bf07721b92025c04b089e1062178c02d05d60bc47024cdb88a2) (ReplayFast.packedGroup 6 0xbbc5f2847908da099420081190e460f543788b2085df21f45e28bf310ce2e3c86182ef177a191419386710e8a2ffc4df8c05064e0c741758265080204641ea82f5123e2bcc5c1872d17d9219e43e8bc517fe26fc194832700f20a946888867177a00bc7d58bd690cf2fe46fd908910cd26fe5cb8b7521522f5a4dac2ed05d60fd41d149a7a1722f5a4d0c75b118921f643e8bf285130a245e2487d90fa2dd24cfc9d306f6278243ed03317ad219628f83cb01e61d1c337848e8fd30ecc06f87b48fbb2c6408d8ab08827009473684128e4f103421384f108f11a1e3728ee88a4f0cb412244cb899e07a20c2c185022d0d4e32885750c9d0b261dd82c9080d0d2e5b7834b1c990cd66a28edb191108ee1df874684130efc3c3840683f307e41048c6118a204bc638422d8dbe132a014c39b005108466f38dc0841308247248c488413051c09a8c46822b06d408a42058152430c05241d1877a0eec21f41139bee333a064c0c9027e04ec62a40c9993e04dc67b40c583721e842034029845a0d4c014832d07fe06e40da80c5019207ac6ff40c9840a082487d40c586a608b4014832d07fe06ac0da81b90802044c7f382eb03a21a6c8328e550f02073406480c520f6084408c83350a4e269c11d900f009e0072293cd0d028204f46c18e2518f90cd608c907b14221fe47a189f913fa21f2108c32d07fe04140d581cd08021e5c3c98781036a06e419a82110d0e007451b821504761f742938a1109163d0c33787271aae30ea3eec5c31b7108ee27b823b134d1a1e46188af055622b2108c32d066a08447d6820d116e188625388c483a30d4c1168029065a0ffc0d581b5037210040898fe709de1a1c34a90191d121e74187907b0fba18840e88b710fd107460e68335042207423f4c7e9070a344c08d89a1133e0aac4d547e9936a277415589c08c430d4c1168029065a0ffc0e681b91fce13bc0da8335022604641c281d1175208543108b7113c627744e086051b091f761a9822d00520cb41ff8113035606e47f384ef036a27843ee903f0fd11f761a9822d00520cb41ff86870d2a0c3c80c81cd08021e740da87dd137d1fa643e811b135d1f7606280c906a608b4014832d07fe06d419a88c7141600741558ba913911a1e3f4868706a608b4014832d07fe06d408989df06a608b4014832d07fe06d40dc8113094e2762343c7e906a608b4014832d07fe06e4200874d035606d44eb84df0d0e0e143678865112e224444c888510361f744f7830f0d3e0d9c4fb84a714f241cc55549f7845a0d4c014832d07fe06ac0da89ac86cf0ebc1b349ef833202e40ab811b13f626a24ebc353045a00a419683ff036a06e450187e9045a0d4c014832d07fe06d4631487d9a1641ec0928129170a002c21480768fd30d4c1168029065a0ffc0da8fe713ee0d4c1168029065a0ffc0dc8fe709de06d44f78353045a00a419684010e9a0ffc0d581131fce13743f48aa3161a0ebc08d83850d9e39fc689882120f62264187867b10c91fa626e8353045a00a419684010e9a0ffc0d581131fce19f43f481b50e9a137433e90711106213c4eb8865870a41e23f4ca77158e0ebc08d83850d9e323483c4463885a3a9221fc03f01090ed630283b4822b016c08a428b869607fc11140518122029a024c01704a500a614583bd17a6044c014907b025237fc21b8eb680530d4c7f38113045a2f4c01481b9080a1e843cc80510f3e0a2c02481079e960462024c3531dc23f9c21e8545009213cc08384c510fa08f4029805b0b8a105c6d043eb9a3e0786099811880a3315c1f38eb91dc23e32024c4251fad00a614583bd17a6044c7f3835307d6316483d802918ae13bc6c58b808053044c14583bd18b241ec062822d07d610146a48fe706a641f42778051081638040228049210200a41338463023205340a08d02805313bc014856903c2373c21f41e1882207845a386f50231078626e8b0f154a067e0cf81c9823633f2014c0290392136c26e8b4883932d0426f8b4c805313bc0e482f303ce406421f87a3005218ac0f087e910ce179c2e48865206634a2432cd2d1ab604cc6cd4463823235640998d2a887f34cc68381331ac101461f5811305160ef462c907d045a10145e98d4900a20d4c198811520f63f9c277843f00a634a431f87a32032079c0e8443f8ff21094215886480a341f4089828b077a316483d822d07d610146a48051087e3f9c2778c5a887f0d4c770825f087d074618480c501920bac84081d1086610d48078462887f0d4c18690190cc619843d181bf0b4a193421f805b0b8110fe29389a71b3d01467f3907d09de044c14583bd18b241ec1f58d49045a0d4c6328427087e284404880a700a22dc484081e7061a198c24789a71b51319627784050ff2029c0488c5b84f2316c80c87a298b719146944c5999ba0fae14583bd17a6044c1f58c59024a04a400b8c8a98b33eec6ff825f10192dc65b8903e985b04640a9814119852e1608c8cd9029e31ea4fec13d18f527e608c815502823162266c38517090fae0898d4917a60a2c1de81b507d6316c7d9907b1fce27e4293900f142213344fe8c2d18ca391c33786d70896122a632c9f718c7129c5074c2d985a0e144eb84a713bd30b626e8d951a261d9408d89de899b149c7d989d9140228146318529099a391c50183851859))) (q (q (ReplayFast.packedGroup 6 0x12dc2588a4a823f0efc3c582dd0fc612cc3a28615220e1d1c006839f07260de4645840706760d5c08f831b1912142c251893486371a9418d8ac315122bb45698ae701be19f40ff83b3099a1d9432c90070d6d0c6e34182e30d4a02ec17d880306362b2c5398ac104061fa218dc68301760bec40182e30d4a0c6c54d8adf03fe1fa218dc68301760bec40182e30d4a1ad418d82010fd212d456d411f8c2a17fc51a88cf14a628c45278a2b03fe142c52584cd0eca195c7fd811f0b11142e309850b00ea022c05247e3836a37ca259c00d07260b741df878b096606ec3f188cf0aa615444f0873f0c9d1f8e25185530aa2143439f893513c2193a259c00d07260e7c16e83bf0f16322c25983790d9212d451a8a530d061d9426e86f9112e1b1e4428ffa8cdb1fa440144cd896a28d452986830eca137482a86b6896712dc525438181be2c82006c2dd077e1e2c72d84010642003433686df0dba0e0407281b5035e323474484b30c9e19442fa85c089671b7c30d861914423bc21c0c61520461694205844b045b10e42fc864e801b0b741df878b1916396c07281b5035e32340dd8e89145e0b741df878b1916396c07281b5035e3234883874514421d1c200833b03763a24006822d1c960e0452884b316310e061c084b714690e0625b8a4b147a294a18dca9d152e12d450d422d8bfe08b418d8a89153a2a6450d886b03b6216c4028a128637080435485ff06362c6c5758a5115c221ac17180df07010c6e18d8ae7096a28d218dc2010d5217fc171831b01be12d458a8adb10d60e061d98eee8637080435485ff149a28c4467886b07663a5c43085171032038c524422d94562b2425a8acc801b0b741df878b1916396c07281b5035e32348838745144218542ff874709ee100419d81bb1d121abc1778381099a28a42fa800d1dd23a5c2ed822c801b1d1c64691070e8a28842fb8e8d033217fc1c086131d96094c00685f5040217fc27b80170036034474b85170d8e1f8c18d4a2985ba1e2c1df8c8b1d12396c07281bb036a100419d91070e8a1d1c27b81af191a17fc1c084cd144228a251ec765071a365218dc31b147928a610086130bfe3b2c22884f7077e1e2c200833b03323a2464586af05de094c75a8ef51de2005c0068edf0a2e08b406886c70fc60c6c51c8a3b0936290a18dc3af05ca1aa418d47e3875e0b9435487e30637037c18d47e3875e0b943548a2901c60c6e18d87e3023605aa514ca5d14be1a747288a568d8f0804354886b10c22db406f80e30d8e28e2510c0750bf23bd2363c86b10b6201451f44cd95ae28a45628abf04061b1a1c0c38114fa29e425a8a1487032aec2668a21144a2a1c55c80bb075a392c1c08abd151e41aa510c68314422aac50f8a830702392c05d83ad15660bec547ce33100528861c08d950eca12d45108e4b144d13365488a8d151e392c2668a92957721ac42d8805147e286454884b5151928fe34581db07020be2517c7450c2a1d1c27b9107163a28bc55d8a23096a2ab2517ca3f159e28bc5684a3f947e2b5e1c08118947f2b5c57f8a3f03fe1b1a58eca4f163a12d458b4c8d8dc2203c79f91070e8a3b3c267800b0022006474b80751bb639ca645c34f07361002644c50d0475084e30f82130c49312e0a3814d189531f62ae85a3081e007263dc5cd0c76187a639c46f08e23c9a380c6450e0217f2632c1632029318e431884316fd316e2b68e0898b3158462ac4670825311e10389d697db27f41f34bd38a96412a5aacfc70c8a2d525dec137029e046413280211a4201c43dd8e27210e09746824ba9836e018a501ca0314021d9c4f24b9b8c2a1e9a5aac2971735211e232884696a7172440a46e396a62d543b38b2c8b0719bc32f86e30b052e16191831f03292e0606082fa8adb1314217856c96e30ee41dd8ed296df0d3c1ab81fa96930ee41dd8252968f0d0c727471b84921b92386c7010e1a3ba2384c7090e363ba25a0c4bb0dda388259fc69b061d1b5e36b8edc8a33146459f487f83fe0aac43f4b3b8406181c4374b21875e39fc0b58b0f8fc6207a586c3bd0329140e3968b8d0c1e10842c2850308fa3772579c4bb088a108a563cdf110c621b43e187c11c0600040384aa589923b646c8819495471b3c1b34a7786ae081c1214a37a08206524fec4371ec63f8a4fdc44705061cb4307404f809e167420c49f989760e2c27049f79f42021a4f8c19d204127be1ad86c093c70efc79d49e188763ffc7bb850a93bf0f1c4f849d7878e40424e9c68907120be24e4c69306c1214e42981d903252706175802907360ccc19b8dff0aee323a271c69520910c4634a8355062111663498b5a84471a2c0ed84e30445031e22c80c6937f00ac4d3c23f1c2121f621085311f11211e2b084128ceb139c23943298b921124423428996ea2f1412c86750cca2f1412d82550b022fe414485ff05de0ca45c38bbd17e615a411f84130b7e1694854846b172d0a261448bfe90cf269c5c347f7966e43fc59d42ef85de1fdc12c8b868fef0bbc3fb825517791fde177825b17f234f401187f70b920bbc3158eab17e61bbc3248c048fef21f45ff472384023bea145c67d05161d3c3fb888b20e119de14184491d9919c6017901285df0bbc5ba446d87aa0ada177c9bf01722f143388665064e0c7433b8bf310ce2e3c8618645180a) (ReplayFast.packedGroup 6 0x145c36f87450c2a020488384f7073e10a474684cf0376066404182dd0fc60de46458169013605ac17f8481143e289c26e842301921d945128ce7018226dc50e44818236108c2408a5d09ba298a240c11b0846038c33686cf14d6330c5de853d18d10bfe51c8a1901c61a0a0b5c16b05fe12cc5de84810236317a259ccc30236120624e8a8a85ff2a3457d811b01be1b4a0b5c2e501760d040b582ff075a12045538ab3155a1aac07084cd040637ba240c3ad017612745548a8f09990bfe541849d150105ae1a080bb075e046c06f816b0f9e03f20b4c00d01160fb408f878b0dbe0204883804705ba098c051411f8a160b743c5800d01160efc645837907260e7c0418081023e0bfc1f681690146011e3c583bf0d5e0bbc02386191ba10bfe13d84b30c9d05a616e83bf0f16322c006837907260e7c04180810116047c0b48b9305fe194a211ccc5177a31820b4c08b077e00340b482dd0f16322c1bc8393073e020c040811f03761f8c1df878b19160de41c9839f03320fb4290842282b3055c5de815888470e4c1f6839f077e1e2c36184230bde17e431d84f1215e1d1471188730a3a10e2211c6af05de193c309861920663ad421184810cde1cfc750848709de2f2c7c544818d5e1d1c24086788a431abc331867b0cbe1d1c3a284f70bfe185430c90330a4a3b9424580dd0a421ad436e84b50d0728643418a448dbb2c143418a908d6b0bbc23d90448a4314841a087d08a431ad436e83ad0a42080c1a1833f0e46046c336816b0cae2e2c3f04723944a11ec50a46dd942e1a0c51946d38d9e2c8235aca6d14461a0e367866d82362c82290c3ad05ca1aa410188190f5e218440e85890cae0d92023c047011912ce03a8e9688473af419c42ff8bf23a5a11dc1db0e4505a6006808b07da06ec040808305ba0efc3c587e3073e0e4c1bc8c8b096602e406a8169143e2a34559850b099a1b3c5418803075a206c73f89b7096e1f720b4c2dd077e1e2c3f18c8b001a12cc06a84650172022c0dd819901060e7c1bc83af023608ec5358afb12ee037c17f87d90fc220740ab816902d60d9c22384bb0da6108a17fc341100e0bec67c8683169a38645a8423b8106046c16e83bf0f161f8c645800d0966035405c808b03760de4551881d100e08ec51d868920d60bfc1a1866d14d108ee40380830d9e0ebc16e83bf0f16322c00680b906f2022c1f681bb03320b9406f8b2109ee08ec81190af0cbe186c2668af715aa080c03986c315f113361a0906a8967133404184b302360b741df878b191600341bc8393073e0204045811f025206ec0cc87e314d61b3c551881f0fb61b742fc8521177a33240ab86ed198d148603a81590a421ad236ec78b077e3a5c80f90af0dba13dc21c8b210a3a038c52e46b580ea17e4633466d8d263b5473b8a6503b628b2266c0830966046c16e83bf0f16322c006837907260e7c040808b023e04a40dd819901be13343368e97215e1d1427b86c9164119b603a85f9088114863768c68899b046c0cc84d519862ef405d815915f61f5c40d8aa289670b741df878b191600341bc839f0106020404581bb0fc6287c5468ab3068202ec83588031036142c71a8a828703137c662411f825206ec16e83bf0f161f8c00c800f084e0344278811f215e1d1432f86c90e4e0e0446b88eb12f2255c05e811b184233121c0c4f7084e13c4007801901a204a40cc8381096612a446544b389b6394408d88cd017a33121c0c8e711a6046c1c0411f884e10b464e40bf818202f4466408b801a098c16e878b0102003405284cd0c36022a040c00d07261e2c1df82dd035e101c19180bf01022df458680190a363a5c03a80a4810302fc30d81af077e0b743c5840706ae0c8c3f1800d073e0e4c6458081023e1d1c28d85151e2e12cc03a80a91dca018a259ce9709e2006400780d103f209ec049422d8d16076c77d411f8c361b7c39f866c817f06bc1df82dd0f16101c1ad87e3001a0e7c64590af0e8a032c08f851b0a3e197c00c800f01a21c9c43940838f160efc16e80bf035e101c190822d0c36020c152422d845a02fc0d783bf05ba1e2c20383230fc600341c984b30dbe1484857866d832204ac00b8ed28a430b741df878b017e08b43f1800d0726145439f811f126e12d446744b38e8e145428f84b31496126c52444b3894612d4588422d877e0b743c580bf035e101c1ad87e3001a0e4c528822d0e8e145428f8b19093a2c4a116c00d077e0b743c580bf035e101c1ad83930fc624f41ab83230dbe047c39f8e97032a064403a8081025602a40058062823f1b7436f82dd0f1642bc290822c817f00341cf839306f20b741df878b1916047c25980bf15d62a7458f83410336037c05d906b101619663d880fc8a1700343c582dd0c361336132864e817f12cc16e83bf0f1600341c98c8b06b63a040dd84cd0a1619ec32f86930d22441c3a285ff0cb202fc57384a915c902fe16e835b1d0206ec006839306f202fc336880310b221bc1018adb09522b62336c34101760bea05fc34105c61aa45848add017e080c33646598d262a5c2548a948a171e2c1ad86c2899b0d6c3c583bf0d86197c34987450c2a2c5c2548b0a89671e2c006839305ba0efc3f1811f14a20d6c74081bb149612943618693148d0c6e1ad89b6823f0b741df878b0fc600341c9811f0376)) (q (ReplayFast.packedGroup 6 0x11860078019221108ee3ee823b0d521a2c50b8a2314d60f343ce80b907161d9c207840d09aa11c471c893d05ca0e941e280cd11ba0d1c0d08047023623c451084610c3625ac25980e104061ebc40e8e34878b02e41c5800f003224ac068833d20d6200c40d8aa311e20d761e581ad224d08ee354868b1446285c1e6879d0ece10342398e230d424094883892b12d612cc171833d20d60e9c10188030f6a038c47883cb20d103f634587670866109c205823b0ad603f42798a9112bd03f6345876708ea03f41e2892a81fb1a2c50b8a2314d60f343ce838b0ece103c206840b05c60cf4835880301fa28542b7896b08ee1aac32f869d220e25fc25983a7150e1f84735835d0fba2a2410187b481fb0e2c19e906b10161ec43458767142e288c20681a108ee40944b580e101f915ae11d8a8b151a3ecc53c847507161a2c3b58a930b5a16e42d98a950dda1bac26f892112b623f44ac833d20d615540ed856b10112a5666f826318a12a4e205895d1523137c6724a8f882225c24bec97d08222572546ca8b047629e41c5868b19e6338462986ed04f63702545c23b14f211d42058a8b1842137c09f896314d63302545ca790816339211dc23b1f661a2c3b383c50d6a11ac4af46b5881a1a8423c43c58866109c20686b484770e2c3458767079a10cc213840f081a102c11d84d509e213cc53c879d144624ac53582e3067a1a2405d8a150ade25ac23b86ab0cbe1a74883897f09660e9c54387e11cd60d743ee820315121ed440c88031122218443985690dfa21bc36785ff078a24f2544c0dd01c604440d688f0950f0e9c355833d05c6076c0ff82a910e6200c40287b51056037407183dd11e206641e5912484770e2c345876b150e11d411d8a808183248c0608956847702fc1b08e1f0cf61a4423d85ad08d6256449088fd12b60cf411d4a878ece24ac0608a8388ea257a05fc0bf124202ec4694a8192ba03044944a7d81b227240684a798866109c20684f314ef1a4c23b419f803210cc095893f12f2067c479476d8eda263c3ba89788edb1dac3b6897294e70c4413a84e294a7294c6934a6d881e103479f83071c7129ae2198019025628b40934a2394461d9c3ad89968d6b1ad42794a69836e22d2532c6af0daa0bbc7744a638d32297e20684728e43258c060892e872f1a6c36d83970e41297620786910b6615ea3c5ca570f1625ca52bc7750ee62632529ca5312f61d6c4ba4a538ee61d844ca4a518b6a045a527c9710ee625fa526c9591497124c4b34a4989562582523c3c90c3644c2522c4ab1285290e255894e919f103420588ce81971a7c2c04087802a10b404380890c36032a520c40f0d22160251fc0d108ed28f64c689910e9e263a51dc759131928e621986930e4d28d6345800f0032034406c81b913921f5a519c435085a0eec65e4a31884e003c1688076945f0e4c1294a2d8a2a203a4bbc40f081625da515c9051302447c4964a29945228ac4bd874f12f128ae3ac8765132d28a64c989950ea625d230bc40f0816185c6eb4a17942e264c3b98978944f12544b24a2592ba19d634c8674944726543aa899294431a2c50b87670eaa032c4ca4a1f8d1625444a7874f0eca254c0658946943b10d421385b90b6e17f250dc39f0801274e50d89d31209286e48083571299286624a8942942f1d9c3b68974942b23743b388d0942710d400d90c1080227861dc825293a71d8c48149778c2a167a49ac40f0816252c73488fa919f143424348cb8d5e1b547744873867a274a259c4b312191f863f0890490d71a442bf46c1886a109c71e86c10d2217f23eec7dd13111f8647d876712051f764c3876712951f3e3e78991131a1d6c4a647d9886a10cc1ad8e0508051e763ce898f131a1d9c4a647d78fae25d44bc876312e51f5e3eb898f0ede264a3ebc7690eca26323e7c7cf0ebe1dc44ca47d18fa21d7c3b589968fa326443aa898e8f9f254c3ab894e8f3b1e744a88763129d1e763b8876b13251e2e3b8897485830d5c16041bf881a102c46284b5093622a40df88b88e8b003c00a8fde8e7f10cc216900f0a591c8e10585a48e3b22fc30088c88dff247c1c189308dbf3f944a146dd884e003c03b46d391620dec45946b58d4211da345c40b1b4d1a0e4ab895f0cc7103420584b50936234c0df89548c4318847d64409801e103400c8105081119660128fce83e724c41c2895083cf079c0f9801c8c330c8c73a461398be313c09d8c9081b7132406d45f98a8e18222f7c0d521a60342240c489210a122a149c293090205240a6814518a114f62358ce68093012409543698c5e19dc14180011c290a7e14f85d904a60da413e452186ba311a28ec35705b23a0228bc3bb058e0bde0da8c8e843f0cfc10f8d9305ed142e1e6862b055e26ca149c293090231240a98c708967246c3b389188903120486e8c4b190512061498c6a88b7010483f431988b611ca075c0eb01ce14b217ec3410d16076c17e822310160c6432c42c187760b0420343a1858229da17fc79d1ced0b2e3b582af07bd05ae079871c82d338cc440415787421bfa08fc02d19f503261ab82cb07fd020e1d383de81030d3c1cd83fe808f41840ab87db103d003604183bf001a022c1f6811f0f161b7c0409107008e10dc16e87e30726322c520804901a1020e1df800d01160fb408f878b13c6) (ReplayFast.packedGroup 6 0x3da0b6c3dd12922724208894281ef247c3458769129a234407b84a9128503de1ee8949081a1a4c23c8e7701720bf447d40df817a03f4023876b01c2254c467894514d2250c24b88d0817b011c219842706b605b43b581bb09e608ac06f88690179037e07088c8817b0f8c1bc80190ed606e40dd81b306b61ab400a88cf01ee0ce40fe839311663ecc00c800f01a610cc09380df11c62334490811b017a0e0206fc2e50032003c069842700ee10cc09380bf070a137c46988e712aa0d0406f84cd075e0d9a1c2c423023622aa1b3c6ab1bdd08ae00c800f0372034c21381bb00ee10cc0d98127101905b602380e102da0c9c1df83b911fa0f8c4a08695125e0e0c08c416d808e0d6c434816d008e0d6c200800f003208ac6458a7d008e28e41c983dd02da038421a801b04a60994375861b0c9d0af6206869308f108ae0b6804706b610043458433084e0e4c64584f1146a28e41b383c9070a08ac00c8433025625cc49482bd12750e16356800f002a06bc7c9436786b61a2c4f786c10d220d9c3b48a81184233ca1b3c973018225c461085e519e90af64ae8e5111dd08ae3b480c11842339a0b6c435057a08ac34580e105a605641f8843300323cfc7de880e82b326443b4897a808f1a2c023876501c203f41c28953128e0564407850d128a128c53488d082b31a2c023876501fa0e144a38159036222d20acc385008e0664039c019086604b407e88e512621b3c0f983670236207440f88070fb6056426a84df128601cc46887e1123e11d41a180b920d501ce1d782e501c203f44a9868b0f3a037c0b68072870b1a2c023876501c2006c007801500320e1451487d7001a3eb21c2c199086600640d981bb0372049c45588c911520e141d888b2870b037c1df868b0ec6230c17286cf070a0ebc1b3866d103a13dc03990af2046186c45f847b840622ba1d8c3931e7d0e461dc834f0722100205dc4d508f1011e07080fd129e26541df8047191603f44a7868b13120ec43eb404781fa253c4958689008e0fc4518838d131224ac070899501fa253c0cc868b0fae28d40d981b914d623c446e8f3f101a0d0405d893d09aa046c86f404792560e3407e894f12560ec423d804711ba16ce05d84cc808f25d407e894f01c226541df81990866109c007801906b206d40d5840111e2049c278807709ba0e4c49e83af0236108c05c804688f703f44a780e1132a0efc401881b08f623741ac81ab080223c45518393127911ee07c80fd129e0ec44ba8433084e003c00c84f101a212a454140e181fa1a2c395847b145216cc51e87530e9e253c48980e1076306ec46240e18d161d3c4c480e107261012070c68b0e9e24ac36586a7086a10cc00d8019127a0ec44c4812b01c2240c1ab82c904a5038630c83830d120b8c205833f130e24640ff80e1080e0ef447883670236207467e88070f5e066c5c080e311ba257c2b7896a81c30b8c18f835911ba02ec83588030fd203843da4987867e0e0c17183bb0c2e0b244c383590402237405d906b1006206c3da836701c30384478896b0a1e0642489c47b01fa1a2c3a9874f129e1cac2d98a3d145210d400d834f12260b244bb825293130b744624977869e0ee41c8840292270d3c345874f033206cc0dc88f111ba037c489893d07720e44169840092271b2c206840b070a19b427b8501090e25aa47ec43508660cc41dc86868fc3103443d476d881636823a9c75312c211ec3b689928fa306ec203475388f612ac4c945b38eae1d444c9447b8d161f4423d85b30ed61d4c47e90d90fc123f6345847b0b661dac3a887d121b225f23a9c9610ea225722d9c5b30ea21d4c4b945b3931e1d744bc447b87ba11ec4c087d106b610444db896088f70f7423d876b12b216cc8078a4a8b670f743b585b288f71a2c3a987d106b6104423d89b712ad11ee3e8835b0e56006c007840b0ed63ecc49089130372387c164847b1bbe16b4231890f11fa256c30381db1ac9244e3b5835b1242202e00d800f002a102c23d8ddf11fa018c0ed8c268fa303f434589510ea21dac4a6894307ba3f9207ec68b01fa1cac3aa8a230fa21dac1ee880992c21f8620889808edb102c25b87e111bd03f63b680fd132612dc24f88df201e25b23f0c56f0fbf127c4b647b1896e237a3b6c0fd132e1a2c207840d08161ec417486911c820f744828e3913121db44c78345055e080449f86a9119e0d8417283a512da237c0708fd88f6303f44c0876b082225823b5c00f081a00644e48693136e0d5451f47678b5a25da375c9830822258a2d9c959095a23622b5c8b7082222f2230c8b7082222f41eec5f514b90f262058c30878b244c208890e847723b420888e682db05b430a861b0fba080c259416d83fa1a2c3ce840f081616943ee8203040212cc3f083c920be0b1427b82a500f205b4587836481fb1a2c3b383cd001e00641c580fd017211843ce8a17144629ac1e280d111ba3f440698a6d034224f41d283dd11e20f2c28a902304750f76206811b008e135423943c58d16118450b8a2314d60f343ce80b907161d9c205835d11e206742b583a9019a15bc49583c512d60b8c19e906b127a1aac0718803100a1b8440787b50fbe20ac88384f702da0f7414084b28ad7067405c838b001e006406c895f14da137c49e83a50236011a230c00f003211844e48fb301b1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x108e4b284a912a90ec621183b112ca12d44b5442391ae237424d88d487c710cc206842d0816121c24580f30a510f76206840b01e6123a1dcc4f108e50d1e1a68347129d0ece344867d12550ec6251849d12e90d9e24b849111ad01ce1b38073081e102c73582ef0e5610d40078015085a22fc61d805f07620ecc2908629115e181c6e143b38e56103420588ab0e7e08f445c85011b3d0ec62058be0875f081c84c41a58036003c00a801903490d9e46480470f121e0c11241a5916a3eb40d288a886bb253c1b2893c8113264c258897880e716e404480730f42089600d800f002a0064152408986ba03f4322874d0b72005421688b5044a022412488c7068205a21b2c6cf074a0dfc1b24169918a22cc1a486b7074a0dfc0b44225916a0d7407e863f0c8a1d342da85b9081e102c73582bb0036003c00a8019118e22fc46288bd06820d2435b888110b2206c11288af167623243c482a5837e3eb2112c207044a0a941e088c906ce22ca1d6c20722010e162b48d7c870310342058f0e86cf0dfc288435d8b7207ac45a88c71162076485288c481fb03f4023895081c3011c070899685bf07bc16f42bb80c20aec11f83c8859f230c023874d081e102c45e85bb0bca16942ff863685770184205840f1cd20b3c15d88bf118610d421688af0c46180c6e140618792003c00a80608683103c33d86850cfa16044bf433b81ce2c3217fc4fb12dd088e19f822285fb180c4c542f187120dfc48e42e5868a0e941bf82ca85c723dc1c488fa85bf103c435412185e2048216cc3bf11f90b4e25386628593174438042c58d1a2e02062c359018906ce1e681b283371d7c0cd420986b60822142c2c31c6d08ae22f8518809f113402740478dce011a112c2c5148d0486050812083ff08e444d41f388563fe20e4c8171e9106ce59b90fe833718ac5af41598a8a178205ed08f05bd022e1788666810f103c205912280e7231c023c0730d1602f40438a29077e1f5c0238433084e003c00c82d30116322c740840509e21b741ac839301a204ac0fc412d83360722043c0bd00e6011c070868b081e003c00a840b010e04b41df81590366101c1ab835900c607cc48c8dd90b8630d20f9c0bd00e61a2c070812d077e011c203834f12560d6446e80fd06ae274c19d840506f2263415581ff044a1fc440285b28367056403982d1017a23120acc0730d16038405e8087025a1d8c0ac86d9093e25a20acc68b0ec612dc46d412d932a1d8c4c84087817a01cc02380e108661034216840b010e0d5c16c851d0c32101c4ca83bd219a123c0f94087817a01cc0238159001e005404383590259021e0d98989086a006c2028087145d06ce25b808b1151021e74083210c364264045808682b303840ac80bd132a0bbc039804703660d6411582d3080d08ae47e869d0956258a0acc0bd01c205644ca86eb081612dc470856f03e7127c4b741b3896e23820acc073008e02f4006815906b2231425b88a882b3003c00a812d88163a0416e8061186102f63b5807306b61ab402380e1017a1f642018327077e3ba434886ea817b02f43b5807301c204b486c86ea825b011c039835b04121dac096827104d229042b5412d808e01cc07bc35b05a2082205ec0f714721a2c05e804700e603840ac835b077e100c07b89c90736003c08dc01901a103de34580bd008e01cc1ad80e102b208241df840304e203dc1348a4081ef1a2c4be876901c72a3c4ab40bd80e60d6c05e80e307ba0bbc3568073008e038421a84330dd624bc34989770d0d038e0398047077e3a0412b8402817b01cc1ad804707ba038405e846501c502f6039835b008e0f7407080bd1392038e07b86ea817b01cc1ad804701c2038c05e80f711c1038e1ee835b0d26202c4ac40bd80e60d6c02382c907ba0bbc35680e113de0bfc77485ad0fb20de407180bd130603de1698e8081c7241c74082dd115902f61a0822d03fe080448a407381c203f4345840f081a254c039891f017a038c4a38769129a0f743b3816d1292252c46883410822250c3498e391cee24c447d8383040208b2071c0bd01fa03844a988cf128a1dac2498942817b03f4206840b017a038c243894481c703f424f894e81bb059467e40bd81fa1a2c4a78765128e01cc48f834305c603844a9850d0a2a251447280dd12620e0c05e40dd81c603f44a786a50d161e740708953081e10343708e391fee441c2ff861509661f741d982031026217c437849512921a744a140bd81fa03844a9868b129e1d944a38515003210cc1b1812d01fa2394039840b0746046c687407381c203f44a9868b081e10347d9894f0eca251c05e8e3901ee251406e851511ca01cc0cd88d10fc2286206ec0fd081a103c0708953017a38e449882e5008e3ecc4a7867d0d161d944a381f30d5e0bac77486c914d61a943ce81b311ca287c1e5835d031e17fc30d86150322234403c84b30fba03741a683ad040620642a782851132135415386fd0bbe02420d9c40d081e038407e8953017a38e40238fb3129e1a2c3b289470866109c0ad8073033623443f084f30a9d03de206840f01c203f44a980bd1c723ecc4a7868b0eca251c205850d10ca08f447280730336234206fc40b1b120cd413d8275225102f607e86a10d3e1b7a023c0fd0d1610cc2138199008e02f406f89470ed225340b684f11f66) (ReplayFast.packedGroup 6 0x103c20682eb0cf21acc19286ad167e0ec421984271cb1146649d8941076a242a266c4cd12510d9e1f18a6306cd0676007842700ee067226dc0cb11791336497840f08160ed439789090bfe18046eb8926896b22cc4618249055a22ba253c3ab074a2502248c40f0be61602169c78b128e253c3b7894c854b124445d41a585a61a0c80784a7144d067603082a5033a1a6434782d2833b12d40df82a5034a071c5d78061086610b446588bb119212a40ce8ec7176d12a6207840d0e0a12a433c44b591761a2c0df82a5038e0694030800f003214743b9852101a612d43b081bf099a2ebc03085191196167c4b1872109b5167e21a8427081e103421682eb09c619e407f81f88a431a2c0308699092114760df88b489b7136c6684519837e018452b8a6514a5133635686af14a512460df88b500c21dd43b088c307bb299446442a580c2006c007801500323eb48078a631172124445b41bf899a01840df88b70d320f74007801b002a006452f84e71f5a0a9428c831f14250a9600d8019001e005415280608a33133403081bf116e1a641ee868b08020c741ad88cb118a1d6446444cd873e0182251c32506620ffa1eec427001e01dc0df8061086a10cc207801b081a00542168019054e128c3cb87810f320ff41f98289116e3eb446488c30d32067425486790d62413476383dc895310cc00c86db0e0604ac62b44a3854e018414484a30d32232c46484cd00c21a2c3ac84a8899b133445d45118a221d743ab89748a2328ec4b944df80c213662068674899b01842068675094512ce2068a24894706fc45b449d8d32232a24ac7570ede25ea0b4c40f081605a42cf41bf80c2103c00d800f081a005400c84a30d16127435786d5077e12547d681bf118612cc3b78679096b1a3c46241bf80c21b54357840f081a0bbc33c868f037d1256030849d1c5a22e41df84a30daa1abc207840d096619e43478495118912ce03084af863a0a241538a1a893b128c34580611192127446187570953418c462449d88ca118424e44a380c2006c007801500321e643c9862087bb1c74605419d87ba0672152c7990f260a9224ec4ab11890bf624e82fd1321127630286071309126e6bd8fc91b81125e48887a112190f7627b84f907ba22e2065c1f5019511e621a842708473b842fe40bb808e1d3421a8427081a177c2fe857301761bea1d0c4350866109c207840d085a006409580ff0726117c33c434d931e24a41c4894c85c70b8c4824341930224941c4894883d724142f2890083b722b445881db1179067627e88aa82d310d40078015085a0064205821318fa187a039c8ad11860abc45a406180c201cc46381eb033a05a215dc0470e9a0aec2f2897f0326249215dc929032626320cec1ef069905a60b481eb0bbe11e20b4c1eb0bbe231c039840f02d219942c0834c82d305a40ce83a10dba231c02383f5040e0aec1ab8245077607ac2ef8073086a10cc213840f001e00542168019068216042d5869d0cba017c7c989f71e8a040484c861f0f1a13ac7a381f88683231c039834d03d505a60f588c700e605a4112834c82d3108c46381eb0bbe0d040b4442384920672065c40f019507ae0398435084e07ac2fe849708460d447704423833a09244638073086a109c0f585fd044a0ecc2118168892f09940f54365881e1034175903483d7125c1bc842303d6231c023874d033a01cc12488c3116a22cc36783651042226483b86f7117a08941a0449783d611e615d8427001e01dc13e42f185e21bfa0b4c0470e9a05a445a4423833a081c15d81eb06ae09141d083bb118e011c3a6800f002a108c50e88c500be2704458847906f20e4c89686cf116511e61dd80150dba10cc00c83ff1ebe09240958fc71019108e36e80470e9a09f41bc839b072622c445986890d9e1bdc8968891118a206c3c38511119107ae0f788c7008e0674039840f0816108c0f580871bb21e9222fc6ad0d5e1e920f5c1d9116a22f445f86851ba6215c3d9887303d622c2211c43500e6109c2fe819d040e0aec21180912131108e0ce88c7040e01cc207840b08be108c2d1445f808e10d400d800f002a10b400c861f0f0e1e34152442384720f221a6c8bd0bca230a16fc97f11b2128c4b342cf8da206e644a8ffa833b01cc2168435033a189410582bb118e232445788c3117e011c3a88e91114221744429075117a08943d287a3118a19f435b8ffb069a22c445482eb0d3e06e416c8080844b16dc16f419d918e011c0ce878d0f0e0892105c40f08161c8a0cec8c700e60aec21a842d116a22bc46182ad0846067422f88af11860ab41d380470e9a10d4207842d0816231433e834908f2188c10585a30b561adc82e82ce88f30d2433e80470e9a3bcc459837f1b0d067615d88b500e6230c1568bc5008e1abc207840d0e721cd433c84790a2a06744554423857622bc45a807311860ab45e288c7008e1abc207840d0816108c39c87350cf211e42a48d3488f322d403988c3055a011c15d8433084e006c007801500321eb47d680870d2622fc27588b70c0613646c24423915e22d403988c3055a011c21682bb086a108c3d6845f810e188c45f86031afd108e023840d08161e1424388c5093e22e2039c073118d0b4e34182d3095e12a44ba42d391ae0b4c46e4367884623541b388d28847108c1b3849d12ad)) (q (ReplayFast.packedGroup 6 0x76405c884f1c8a06fc05d80bf0b02020c34e895c837f0de408b85df04f61bec0a88c94817f3fec441884f168e02e40c981d905e60184207840b0176160434e890f1bb2170c1618203017d02ee207840d0bbe15cc05d81bf1c721b3c49942f9881e25444a1869d1ff6064c5a3888303b202e44278581017615fa162c0c1025a290c00682c509562632162c073001a030409681ed0f3a0be4255833d06f212b446e82fb105a201c16242fb80c2020c1ef8919075223c428a8b6485f3018415382ad055e12ac48c8903040e07bc17c805b1d1d0be625688dc840706dc4294083855a020a0f6c073018204b4207840d03da264c4a8811906f624fc71c869d149107b609681ed129e0e2408c41f1881a42da0f6c2f3081e103408c838905e238e434e8a44825b01841df878d0376011c4c9812d03da1ec2096c78d008e01840dd83bf05a20e4c3f1861914d624fc46f812d224a23ca060c089001a1f5c039820312ea0be47fd8883100a0d0c34482f306f20bec05c81f101810be61c68118840710cc213840b09e213746ce41f188660e9a039c073008e080c3c683a5001a01cc02382030d5e0d94399839b069e1a7c207800f002a102c186847903e215ec0e483330052136a101c073008e0034357820305f2247c207840b06ca1a7c39981f51dc215fc18bc32106a2072217cc07304060b2e1c581188407003403980470e9a0de410189290766247c49583490d6e222c72282f911ee0abc165831706950be6023874d06921adc441884f081e103417c86cf123a38e434e84ab12410be61bc80470e9a103c0df85df03de160434e902d124106fe33e83491fd21ada039c00d125a01cc0df820384ca032a0dfc69f081e06fc0fa8ee10afe0d442e141bf8d5e0d9407e8733081e102c2d283211dc101ce1a7807306f23b82039c39b02310036030800d05de018420580730f1203f470e88cb093a0ed433d869b054a1b7c1a481bf095624844ac890f05aa17dc32785ff0c2a256c101886f10b6201417c85691b4506fe34d81bf08220e1c49041bf870e06fa039c4b308f60e2c039435d83de2942039c4b305de11ec1ee868b0efa18ac03983b309be0d24276892306ba30841c084b511063fea25ac433100a213c43982fb0dee15a405c8971074f1a74393438186921b3c49b86b7168e222c0a38e4507c209241d3891086bb0d2425a89f111d60e041ae44ed88f612cc03984b109bf10cc21382ef07ba1a2c3be84f1076618ac20589751256068c26e833d096a0f841d38919218a362225ac33d105a20ac403884f058a21cc37c86fb0d9a0ec68028e2903150e9649184b112550d1e07184a50d05037e4998411127101ce06f84b305de11ec1ee868b0efa10cc21384f1096a25d41d8893d00e625fc0d184dd074a257c342907909be226446e8e45068e0f8225ac2ef08f60f74345877d096a10cc21384f109be069206fc4b305de11ec1ee868b0efa1abc2198427081a0d9439a86e109e2037c25a823d09620d7226fc0cd0d690d7624f896481bf0064219812b12ea24f40d184dd074a037c46e834706b9037e030840d081608f44b580df1b5206a427d88f086bb0f84414881b06b912d625b84b489b7018c61844b58962235a259c2ef08f60f74345877d011111ee4a384b1129d1186030800f002a192432285b50122029c0ca80e700c50f7650b88cb093a1a5c527841112ae1dcc4af43b58d2e232a1d8c6af081e10343708e3906ca1a8415242ed80c20b5c02d81b5191e029c054827b01210b3e14482a7080d061612f81848373018416e81bb033b0e7c2024061837206742308060854b01cc4af406180c2067626f819c80e710444bf40618ad61474039868b134206e4030869707b908ce20888d8837f1a5c34d8924837301cc34581bf00c222d446181b90ee223140edc68f11960c747d241b980e61a2c0df88b511861d7c4644073833a018421a840f081a10b43a687950f221dfc28e80730b0a187c0ed834903720bac34d82a51186232438e83ab059e0f7c1bc82330e1a19e4364872f1142221433f84da84670c945e48c0d20ca08cc0fa85bc859f20a473c882d110a14741d581db069201cc030819d0f2a1d3435b86550d021cbc30084b2854b06e4030819d0f2a06fc1d841b9833a01843bf88c903b601cc2c2851d033a01843bf87950e9a0eac15284b50da2230c458871d03710a960ed874d054a22c416786c711410b3e28e83ab03b601cc2c2819d00c21dfc3ca874d11861c74459872f1ff6195c44088590b12092423d42a58a3a0eac0ed874d11620d241bd8b5c83b706740308791118901ce0ce80610f2223140398061033a1e544614073917e1ac415280730a3a0674030877f0e9a103c20688c9116222b41d58ffb173a222436987f505da1b6c1248679115e1a5c0ed887e80e70a9403986b1033a01843bf8795086a103c206842d0416189414487050a3a0924369811880e714740ce80610efe1e543a681bf00e6082c25a88c9116217fc1d282ce8763055c03942a5833a01843bf851d0d621a6c207840d05d619e436d84a70d921d3420582a5110239e446483b50e5e448445742a580c21ac434d840f081a0bac33c87030a3a0d243a686b70d02388c45b419d837e22d40ce80610866109c2768699054a1a2c38b83b111620e1c08c43b180c20674381870f0e2e) (ReplayFast.packedGroup 6 0xd4c0418fb1064a09748604083801a1a2c52980e100c210cc207840d085a020c3858523080a06bc0d280de8237102c61a4073881601cc61840838d16020c05dc511132a12544c8408380c210cc207840d085a102c17782dd0e1610140d78529091e0c8c197840080e71db403980830d320034030840d01761ac42e0805b0236136435885c10472018402d8325001e00645298a63203a1a2c38b8fc081771fb403980830d320034207840d0cf202ec0b48a530d161c0c531416981061db4030816900b606d42e2879705ba06720b4c07301061a64206811b88ee020c3b6800f002a018c11c839d023502ee03984d90105024e16987ab0d15020e3b680bb001a03840398061086610b420580830f461e9c16e8645012205a4049856f03f7148c0f6c33b037f06946cf41b9867e08b20d2c1a512f60bfc47a41a5834a23ac27c88e8834b13f428089648343260c4b3850111d9024e0fd800d01c2020c3d380610f460b7405d863f0c8a02440b4843500360ebc4f0809282d303841fa81188127003407080830f4e01843d182dd00e610cc213800f003213c404080d108e9020e00680e100e6018421a842702d2024c3d081b90bfa171404882050406098c041409380e60034070816901761d34030840f08161e94322863f0c92024404987e1040602fc2e086170b4a0ccc0fe8321022202e40d081a512fe253c49589190ad20aa410f41a581c21d345a3892f125a24944848569051506864818b4711ed024e006807303f603843d2862b0c8a18fc32481690126086411c81690122003c2068019081602fc65681a10a8a11d47e884728343102c6cf8fed10460b7c2b48d5d1ade34bc1418c6481770034070807300c210cc206842d08160de40d081bf0f4a02ec0fd82db012606943b686450c7e08e41208091050a3efc898832f078239bc86682f11b3e265c4b6850111e50696030800d01c206fc3d281a1017607ec16d840f081639ac10c81a500e6118c0f68dc31af6351c1e9893512a6181c48641ed80c20b6c049852f06f2102c3228239048202447df8341017e32b42b48d5d1ade0a0c0f6891a83f7003c00a840b09b502ee00680e1037e1e940d2852f00e6018400d800f08161f842b783411b4230c4322863f0c92430c02d80bf195a07ec2e085690c2e357405d81ed050635ba0f6c497071224220dfc1a503420de400680e100c210d4213840b0f4217f40dc80910106029c02d81be83730b440304083801a0184207800f002a102c04880a700c60d5c1ff832d077628cc04185a51b86126c17e8916834b003407081a10f4601843d382dd01260de403984350036069428b89e105ed0696219842709e203843d180610f4e0b74177800f002a0064031835707fe0b647e884748127018461d80a9014e191404941a1801a03840398433084e05a42788089881602220b4c40b0a96022623a8409186101ce03082a500e60d1c0db84b7046501ce00686eb00e60224070812d0e9a2024152876d0c8a02440b486df0f4206920b4c67d086600641a483ab0d6e22044458e791c8a2d8427b838b13e20f8411d81a1031e08cc851812a825b0b5403040df8816367a044c2a500e60224345879503490226039800d0dd60a943a6875b0eb21b7c0dc80e280e7003437582a5086a10b44be875700e61b7c1a483ab011217fc31281ed0cfe220473c872f0da2092406f4089801a1bac152897d010605a4255840b12b618046d64073854a01cc00686eb12fa1d5c34587990349020e2e2820b0b7501ce152897d086a109c20585fd101201cc2dd82ba80e70a94404867d001a1bac365897d0eae1a2c3d187a500c205a42e2835705ae082c2ff8a331cca0de425589590bca1bdc44b8891110a39e433f831520510036006807301060224152812d101225f42058435084e17f415dcdab0bca07b62558958825b04b40398089054a00344be80830d5e103c206840b0b8a16ec6ec820b0bfe07b43a6878d0e661b7c1a483c5055a0a2433c867b0c7108ce11988d2840706dc02d80a683db018407e81ed077e0b5c3e8412d80e60d1c044c073086a003421380830bfa02fc0968083001a1f5c345820300e61eb41df82ed011225fc25b88d881130224039800d01061abc09687d70d161fb4207840d04061db42dd820b0e6619e435085690bca0aec1c689288113020c0968088840701cc006840b037f17146d0412d810601cc0068061025a03f41df81ed037e1f420f6c0fd008e006c0078357069e2dbc2e28a2a837f01cc0068061081606fc61a82cd0b8906fe039800d0816368411f85c483273d142e2412d801a01cc0418435084e17f4030840f0816368461885c50b7608e4117805b0b4a1ce47f680bf05be03062b4909a817f102c6d140bb8fbe264a041c0bf010602fc3bf868b017601cc006897d0ee20a9205fc0730fda12741a340bb817602fa041c083093902fe03982a5129e12741df8781095d02ee039800d0fda12744be86df0f021a2c3b780e300c206ec3c08073001a1abc207840d0816154c6d08c310e16171411f840480e701cc3f683b48107139c86b4073881e103403982f3018204b40f682c50106257c34e8e390745020e16281ed06f2003403980c1025a1e742068b47010602e474a89608107003403980c1025a1e740f68379058a0be41a1840f1ff6064c5a388831116))) (q (q (ReplayFast.packedGroup 6 0x37c219800f085a00642a280eb1c46394a06fc40b186200342a68a7902022d5c2198019024e0fa2066d00f086610b4205852303da1ea2043c0bb001a01cc049840b00c230c486180bf0d721af43568433084e103c007840d002a10b400c820500de219c33c80cb0dc204646ba808709e20f8c2918e231b3e03640d28f2917561ea42dc8062810f10d4216879b0f3e0d3431780cd055e0f4c1718d53010e187a066c951071a247a065c00d086a10cc213801902561b943c284f1020d02ee03080bb04c60812064c5231b3e063c0d240bb86f2003403980930816018461890c3195a02fc35c86ad081e103421682a7013a192411f83f305121d141d18679201e0afc13483a11c720db44498a410b7e169419981fd031a1cfc6cf81a10ad207ac69781b902c6238a049c00d00c2038407b80fc80e7102c0398c30810705b407187610dd501ce00686ad05d6103c206809300e61c147d94073812601cc0308083040a430c006869506aa103436186c5017e1d341f986490e8a08fc43d800d0d5a0bac207840d0d2a19e41bc86c904d2290440486df12fa17941ca88ff12722564172882f2059024e03980832186003434a8355002a0c342718f970202033401480930196202416586de8127003434a83550d861ab417584a8810701cc00686ad05d6103c20686950cf210d42198427001e005421680830e1203fc1cd839504ee03f437283110f0a1e0c39a873709e217f4112806310f604040c8840b033e308419a40838d5a0bac207840d0d2a19e41aa8427001e005488b8ee100c61b0c164857c80e70034039827904f64062039c00f084e003453986ad05d6103c20686950cf210d42198015003201cc03180d3222e055c1cd839501fa1b943c283b880e7109c065800d14e61a541aa84330202033401486c3017e403c36f8073101213cc040897d0f36038c61081a31a9502062f28a4c80e7003435682eb081e103434a867908660064382870300371b6c0958106801b024c1e4801b010601cc04085f3081e1a5c2bd85b50f2a0034030800f002a102c03181a907c61cfc0df4093803601cc09680810be61a5c0b484908103006c03985f506ba01cc040801b0bea032c041800d00c2003c00a801908161db4618809100c6403c04987a701be06dc05d80e7019215140f880d902fa190c4af40c98036020c0398433003211847f9818e817710cc213840f085a14b42a684f30d3a097c2c04093a01e0184219842d08161e840da81fa8103006c04186490ed9006e0418073081e103400d86970bf616042bd81ef102e02ec15382890cf21c0c711808300e6006c34b840f0bf615ec0068081012602ec064840b0b0207bc2e1842d086a018415f86250b4a0c840fe8333102e103415382890cf21b6c36481d901961d340078015091630c403181110172046c08a89430926251208dc90311f223ec71f88f6822b129c1a282210fde1fcc73c882d0a32215426640c980c2102c0db8067186102ee0068081012601cc207801b0d2e17ec2c081ef030a037a040c073081e006c34b85fb0b0207bc2bd8081001a018421a800f002a10b420582d1012202ec0e486250a2e061473940bb80c20b44007801508160cb417b84da80370204041800d00c210d400d87a50f4606ec05d8b49019102ee0308081001a020c3d287a305a2046c05d81bb00e610d42198427001e0054216840b0b86045403181c90c4a28cc7328323040613cc619846702fa257a101c06105a2399418e81bb094610d4219840f081a1a7438d867882370c841968e64822b018421a840f085a102c28b8c8f0c4a192a05dc061001a020c3d282d10f4606ec0408073023602ec1ab80c903de149a05dc0610f4a0b443d181bb086a006c007801500c6145c4f08c8e8103020c039800d00c210d4219840f003202ec3d287a303760f941f9821f03de02041c987ed02561b9408a820b0afd04560078061037607bc1f983e5010208b41c98019086604ac1f7840d1cce0cdc08a80d1203a080a116c393003210cc095840f0416160210fc073045a1fb410f422d881e197440b857f04ee15ea10fc083001a02ec3d283f307ca1e8c03081bb00e610d4219840f081a0064040839302561b9433c820b8d3a080e007801901b210cc21384f304c607e20bec40d081612ac24f848b12a902ee0418073081e1a5c38a858104d20034041839f012601cc34b840f0e2a15ec2c0871500c2003c00a840b011a06dc7ba8c30811b018413a8204810701cc0068061081e0054216868b01c21a5c04187cf017606ec0ce817d05ae0b041ab87d1080a0cc41de8709011a029c4ea858082fb0034041807301c21a5c207817d0bf615ea0bec68b017601843e781bb01c210d4216840b073e10141638fb102fa07220cec31d064e0b3a041c073001a038434b868b00c2103c2f984910af616d4041872506e2294c13a82d501bf01840078015040a2ea4878408380e600340708697081e17cc2bd85b50106037c030800f002a102c0db84da81bf01cc00680e10d2e17cc24880df02d3018412f820481bf00340708083003201cc2f986970922103c2bd85b501be392c36d8d5f081609ac618806101420fa206fc0e105de0184207800f081a0054385827516f2018c0db82690409020e039800d01c21a5c20785f30af61244177868b00c210d42168a5305ba) (ReplayFast.packedGroup 6 0x40cc6a742cf809e37d2166c02d041d0b2605582671a86321c162c2651f450afe6a1814b1b3902ae13380aa836305546bb40ab836240cc02282bf05920b141658d6b176a036c819844d008a2fcc6598bf71b8a347c6dc84470a6e13040b28ebf21c21edc01681050f861f5442080b11fa6141413f847d015603d47e8812a859740cc64a42c983620afc06d9033192a0464163c13d1a3d0afe16381b1206632548198bf31b620544675813f057e347a163c119036240cc64a81551b610b1638f8bb501b6076c31e854b07ea299c3d487ad0afe15f439d80f5032e070215fc02d020a310c6fe9093015e3f440b9816f060219a41478ba1067106c615f8cad04ca321c0718d9f02323c0422384f70992307424682c3005a04147178dfd02b6406432c84a1007206c402f42c382320b060a78ce2857f321c15ecd9d05770554157c2650231078e06981e304320692152d0951a2d0a867188ca2853b05f41224169887613240b44293805e04148498c4302e63b12145c02d1bf10086011802119a90a160a08c5e819710ec18986a10e3213ca039c0cb08760994039427984ce324a06ec16301b909a65de813d198508ee21d85fd108e13aa119ce311a1108b67a28dea844b02bc7e042218a66326a10fc53113f1085609f8cc2841f02bc00e420d8232068c85d8d3684170c1482d4209820a02b2101c02f015e073c00e41fd8876425a0fdc74d0aa1076e21d863d03b5033e00580ce83df152c32281ee8103020463e41f5814207d20fccb671df107d609085f883e332045de41918322065205fc29d02f602fa0f7c7131b2e2d520f6cc1d18b907ae220811483cf09747f38ea883cb0cdc198818d1d91032e22a85cd0c76413406541db8b9a3e120ebc4c3023507262ec80fe8347068c6c083d7023106fe2f88bec835b11448288ec6834b002c80641a387a63faa036c06d185d06861b5907a81ef114407b400d801a079a0cfc00d08b5067600686d6832300344464185801a277a0bec00d1f8505b6006908082d300347044157801a2e0a096c00d0fa504ae0068fb880ab003402a4127801a3fba091c00d16d1046e0068ee6822b00346c640ff801a406a07ec00d041903de00685dc81d700340f240e7801a382a072c00d08710076006801c80e700342e6803f08aa38241508f2d02463b4c2ae86230c5218f41e5851b00e5032e006863b0b9a10ec70480cb0ada19842c781d70abd038e0068ffe81c319147c640df8d62398a066c4c31ae5032e00685cd08aa10ec62d8f408193025405f8299219502fe04a843e817702ec53a8a7f05562a8205dc0bb14e20ab453d40bb85520abc54240938992023600680af0062049c6c881951ede2232044c0891652126459240898962127c59140878eaa1d6c50740838b5a18a2040c00d041e085400e4073801a3cec888874680c3379c62a404797361eb200dcf33035a10fa00cc39504a500561fa87ac801b003400c400f873e0392006c047081630c4006800f002a006c031835f0d1e1ab43f68ee901061b0a00dc01b001a0184219840d085a102c84581a9020614a424581be808f00340ed80198816368400c804701fa0f2400d800d0866109c007801500e6018c11c901906222f4c2044073801a011c07e86ad00321a54207840d05d619e400d8061079210cc213842d081604140d481b710f6403c188852500e6367c05f81a50f0607d4404808112f9006600d8061008e03f41e4809b001a10cc207840d085a00642058087020a06a40db8da1201e29e409386b90a4a367c0d28e3907462032043c40b1b42003c00a83c900c6003400c80d114f20af42db8a1d0b7202fc404897d046617942568958808f006c0308433084e003c00c840b037606d4278804707ea021c0688c3100c206ec2198019035e049c21384f101362032043c01b07ea01840da800d06b6003c00c8695061e022406940478866006400d8061035e049c0dd81b5001a011c07088f31f6625e4219842709e20034207800f081a0064068892d1472021c4b08e391ca224fa043c00d0d1e1a4440440838f221c0c1b340738aea0b2200dc00d0d5a10cc207840d0032102c039868f00361dec3c88bd70cf21c3436d812b086610b42058c3107c6430c064401b8d16006c04182ef051206745fc8baf0c660f6c4a6408380361a2c00680730d1e018400780151196021c04680bb012639dc16a805100c627248458082811b2904134808c81271a2c00680bb0ed6024a05dd0630019021e03080e5003210cc039800d0d5a1a3c207840d0cf21b6c09588cb00361a2c0078015010e0d843b58093148202ec174806281770184028826b07d1024e36f897d0ebe1baa043c073003600343478061001e005473b82d500a23a0c031401b803610cc5d78ba3174a04cc098811904f62e1a00dc00d00e61a3c35684350866109c207840d085a006433c87090e0e006a039c00d010e01cc07080fd077e0d6c1048271080501ce04384350866109c2058da10c8a17f42b0807309e611942098c8704ce021a039c40b1b4200340438c31001e005450e80630d721af403986ad081e103400c847301b20444195867904ce024a043c40b010e3682049c435084e10b40fc80ff0525021e0398093001a1ab4030840f081a102c35e86b91862430c05d8087054e027432482890e8a19e40658e39019a)) (q (ReplayFast.packedGroup 6 0x2fbc649802500e21efc3db87ff10ea1f0c18782018c5e17241418449158e0da47018b7f20023c1c305820116d600ec1db8eee854730e41768d79012232c46a68dbb058a36f414182a304be35a2151c62f1bf621b4400826305450bb66bc8091196235346dd8c9305da0c3e1898dbc85db009403887bf0ffe14ac31782831bf63c941874055812236ec6d782ed00aa30e46d7809b058a32c46de8d79050618bc4e3826302323ce44368249100227741be82b680ab30e41898dbd1af236ec3178daf05da00ac18b8d690472367c02291131a9a36bc2a684670a7e2d0c23a81cf00a90c5e5a58dba85db02446588dbb1af22fac5f78c93004a01c43df87b70f8214ac3ff88750f860c4c6de862f21560a0c7018ac705da2dfc80086e90de63c1c01d803d0ac612f41db865a86270b1461c430f9e3e35a2162d0331b3d09e6226801f0235082e082820a83f7099c0d1c1a31926032c1628d4c8347099c0d141d1828a33ba0d1c25b061e10ec0e8853b01961d3403983130e5a0cb41328119080a068c13c81fb18f109e63a6863104f107ee3a681a3080a13240fd8073062d0cb6065832584ca0fa2189c0730626326218bcb2d2266395c11d431380e604c4691874d1f4615447b6430f83a214ec065874d00e6153c1328119061e06ec0a68db50c6235da187c27303a2099408c814d02923242169c14d1b690746065874d00e6354c39681d10876096c69b863104ca0464202820d04f32cd43a48ef322660b4a0e8c0731aa61cb43a682e30a9e074469b8631062e099410641d184e6352c15d8c6e837710140d18b268197032c0dd81d104f22d8c79e8c9319d20bc6132909e84f309e468e8265213907460dd80cb03a22d8c6d782bb192507460dd8d1d04f204fc6d741bb83a20bc4318874d00e6099408c826103761d2477990af0e86395c18f830e837704641ea86310e5a2cd450681bb0a6e2d3a169ce57063e108c169430f8cbe0c3416942f184b60c3c12d80cb05e235d422782650232039c264813d1a110bc613282f104b60c3e1338c7885e30464037825b0361076611580e682f702543a4905f02f610fa0e8c0cb00e609940e88267193107460398c3f0232053c7cd8cee835f074420040cb80e6096c0658dbd196235e4141863104ca04641ea832104f1066e77f8c388197099c3a683130e5a0c94318819b05e20cb4622826502320f540ec827f04ca04642e98073027a328c26480cb00923fdc50681af16690766318826502320cbc62240cb899204640ec80731db2429c65080cb061d0cbe75f8e1308d90cb6189832503360bc431884450e5a1d34141816704ca04641ea8f3702320764039815b02ca317c2648ed9214e032c627830f9fee0c3a178c631065a0a0c132811907aa0c841308c7683370c94189832f04ca04640b48caf02aa31120b4c6310e5a1d340b38c9102d212ec0a986f10ef2313c452884909c2066c23290931825059e1418631088a1cb40038ebf1c2e1efc3db821d04361ffc43a87c3056e0bc4306900107a21aa42ab858b02ce3bba197c2650232098463b81551acd0cb61308ca6864b0c4c12d832504ca0ca608c8c79178e32a4144844500e61f2c3db85d30f8604f468484c901ce115c6158045065a056c03f827f00920dd419490931ec611bc70382cc86530ca408c432d82323b64194c14f19ad0c9612d8c79057635da189c07319320984180826502320c4c09e8d230992039c22b80451b860c940168105111e0892192c11900e63c8a180c07306020aba190cf350f950c5e5a790af164d0c5608283f71eb90c4e0398c3e861f0bd4581430182aa36d2155c9b30602142c155430193ce0aa44e342ff887610dc26384c50ae217f217ec355062d06ae0d5833a85f7111428142f980d62d4a179c07321e90bc631889fa85db01ac19442e582a2338a155c2ab13850b4e1ea82d285c70b9417185411a990bae06e8f1d19490ba655a8ab30e9e2ac2173c44d008a0a1402782b300c50b9629a8d5485c714ec2998d4a85bf2824506874f14150b662218f7a8397072c08c42d3960e2bc41c18b32836306c463c42c98f96326a043c2e7010e27ac4f4428f8dc62cac5a8875516510a16359866a832f2f740cb851f042508f64e6899f06fe0e244e54221847a3dea0edc19b023101ce13080728397072c6488153189d072e0aa814f19cd066e6558285192105a664882211925048e39c85490f5502ae34c828e81472cdc3fb8b3103361d8c59c407384ce028c0398c288147028c0398c30814701cc6098265024618ec22685cd0b26397463d807301462dd405540a38232048c31d85931ef201cc2ef816903b6028c61581cb043230dc62c883483973afc3df87ff04fe17fc14d82b505620f5431a887910ba072c4dd824306a209244e8837b13b5072e2c68587039615546f041db8302048a0b4ce71024701cc61d40ab8b9a18ec826843b01ca048c14b81da80e7099c16982c901560b640b48073206643ca16ed0331af50b6616982c905b201ca16dc14b1acd0b6681982d7829636c2169c2cb00e50b26039903301563f2c6a7407381562f5c03980ab190e36747e5814b1a8502ae13380aa81b740cc65940ab85920b4c06d80ab20660b568798c9485a70b248198db105a602ac13d90b085a70b248198db101560b24819814b192902ae16480ab05a3) (ReplayFast.packedGroup 6 0x2d40598011214e0c2c015809101261324847843d1a86058c05d871706d60e4c7b4845f08ee1ae434e8192817709241b9824f01ca115c06f8f4501760bdc031430b8122009c08b8de71b420cdc185906f09350c2e0498263170a04641858f2915fa0e1c59743378e52004422183371ef6126a19bcde7156e058c6a740278082009a155c7b90f96321a020c091040a0102088c3c705550106020825d07d101060208da1008a1324017811105363c0a088c4c91c5e1ca40598e9a8083423c264823902222e1419b8bab1a7200440208ff4866f2e146c8819505170cdc1454111847213247178729214e00440598d3902220d6413cc2490555009e102809104f2009c0c782eb135618bc1a59033193243e46a9434b990e345c0988d42804f081404884c9004e011414d827d05aa3c140058f02853700b47178d91146d009e10280911ac6009c23284c905360b545c28bab04fa1c5c1b78f0507ce0124005801114c20eb402e42d59d7609f214dce2f1b2208d40ca427984f209f46a78c951f0e43da13cc2d51a9d009e2b48413190d007e0138c41004e024460c8061004e015400f825f087a111c035854b185230c413c8c3f0c5e17247db84650761007e02a80610696009c8788c13004a01c43db87c30f7e21d43ff84470a962de45bb8b7516e6080461f8c31003e3e0413f829b1fa601fc60f815b183a433a1a5cc3b004f02440308eff004e326c6018c0719720094038832d8f7e1edc3ff88750f8608040f6cdcb1b8a00de8198da6804f0d2c030854b1dfe0cb4017823903da0d3c8198e112226326408281b50c5e17246278037004e11ac1ab8fbb0b3215842ac434f9dfe321a0f6c239005e152c77f834f0c5e07b4889810504ba0d520f6c25d023208e4017813d17ae2f6c6d28d170906007c1848ce308d6104c2b081ed1d510c260178105016207a46fe83091eb50d3e11c802f0a963bfc048834f1c22444c08281b5006e0d541abc9ed16b211dc27a84c5084a2f4a1aac02f0472444c7dd8dcf0b32110c2b084f51ed6104a1a7ccad04ba009403887b70f861efc43a87ff047200bc2a58119027a0d342b0867117aa2f6468b82011d5213246d281ed977217142df84e30b2a07b2196c34b00c23bfc0488055069e40cc1aa8c4518ee32640358447201637ec43187c310860cb21aac0611dfe02441a5834f20660094038827d06a71eec71387bf10ea152c4f6871707ea11943d490050e5635bc5bf8ca6869f018477f8c87004a01c43dd8e27069e009403887bb1c4e046409e8d631a2e401484384652126338a1a7c9ed08ca40146b1434d852a104c373846509dd0d2e1a5809119650d2e6d08061068e3bfc64a82d9804a01c43db87c30f7e21d43ff804517e22fd41008dcf05b2370a1a3ceff1bce3254209820988ca27b413e406180c236cc03082091aa20d1c1a4c14d21a10d1e6a8814b192d08260308209187a098c08c8da3008a05046908faf08523dbc166815319d908260308347192e082461e434780c230f40308091196a325c6b68ebf0f6e04fc69087c31b460d046e3900102b6049477b4341a0663702152c7251415018603082a5186d01861a0825f00c10d160488c18868301848688055054a04a461443138136041408f42f98b9211ac1d842bf897642cc17c42a580c2015415282bf04be0d0c0488caf088e0c4c6a581631ace15a41318340868718bc6d890331b690d066a5811907a632bc79b82831b6a40cc08b8ab71e522cba189c09b1b6201148198f5f1b6a339c23a862f08d627ca15fc2a50122018402a82bf0626434219fc27502310c4e1898335829a3292189c4bb00d6111c0a690b305a30b446a942bf84be026c86884bb008a0afc8198f5f05f218bc22288c121650be60a98cee857f04a46b542a59b3a018402a825f1ac6098c151c1190253119c802884d066901a63d683bf0f4501860308c8700c2367403082bf0f9601840a887bb1c4e01a40948d6319c6401409f82a482530544671813f0526345a034cc3100c301a402a812901220184819820318ee311464891031931080e04887cb0f7e1edc3dd852b1c4e0cfc25d82030546111c17c8312867f359c6fd8db4840712ec151844705f204fc6b78d2302a2401484a8cee80c3325409480611b6104a6034804500aa00bc0949033047202dc8898091040a04140db84750406324464c8c850a6218bc5a142038f961efc3db88750f863a641628445065a0be2094c069192a01146d8833b027e080c68f406980d2304c01280710f7630dc7138bcf185101a60348c3704ba42c461240699876110402a8091182601a401280710f6e30dc25d90bd025200d45bc8b75183230fc09f910f009e11342c98483183e171c72e811b015e15dc7e884d28253054460d412586de04a4092842f088613d2196cb7f09fe40020f6cd9103d908260aa8151027e046467682091a410bd677983a285cb110c19680d8840f359c17a8ce68033321c1728d9c802b152c38b8014802f09f4069801701aa0d44122820700310cee0a88cea866b12ec29886f509c10cc60a290d0865b2d64068431781f6306a171c2e313fd010e02180411d5d0c4e6a9830f829636d2151c069194e32dc1518ebe85db359c6578e171b690b166508151195d0a8e22286408337026c82340559b720154151819b012232c46dd8d7917d6)))) (q (q (q (ReplayFast.packedGroup 6 0x49609e814f1a2e38c467140d781ae3bda091c151027e03ee1508ca081af04fc6408d1681931f2c059c7bf0f6e1ffc43a87c31b4a2f545ec820080c30184042c3411b4501860428019016640cc00c8549035a2fcc6d88827110e0d1c0bc802f00c102ce7e68da1114e1ce42a481ad08a22f5c6ce8827019a221c0bc85d904260c0c0cb408580321ce42a480b3206602141fa81231ee6296c81b87110afa370423384130ac226f46f3408589aa021400c40b3914e04fc68b4085914e076a034c2830c5e1f143e48e850ffe410c1c582b680ab32046924019803a099c0348019003a2e1c64d8b8916aa0594082802d19222e246439113045e015462f8141055d01a600c8c9480b700fc04a824b21910156082802d1e9e37f40b9816f2231006602a8069003200747cd805b19e2021409b8d24810b3014604803f012a332c8638171001602cc04283c10191016e04a805b025a07ba02dc54b08761c4c5fe807300b609a408c401980d201547cd803f012a0064125844f1c56012c1238fdb02ee165c87e8f2080d30154034801d087601cc04a8da10096091c227902b1c5616841158c7e80d301547cd8de480ab007403980551b02372c6df8cb9050609846b88ebf0f6e369c3e190011fa6056c6928f4f024a33c40a78d9480ab01545e28bc700d235dc5aa8d7a80d335ec6ba804502a2335c0168105111e0ab41328119044a0504684405580aa01a42e9854b0e26365c7c685610476104c14b846508d6035c5cb4069860201a413082c5020a00b407d8cad04ca0894022888e80d30984034416584ca072a034c06901f709940ed40698576359c75f82650f6e1f0c800815b1e9e072a02ac07300aa370c6598db90506152c21d871317fa347c7b88fd280ab32cc0398dc31b62015419d829304ee076a02acdb1067635ac082802d1d7e1edc3e1813f2002056c6218d1e804f01a4771401d803a007c6be401d803e009c02a81651b0235d46bb8c2b1a6e007407d8d08803b02441448c4d003a35ea0b2c01f004e01541a48d3680ab015400f802718564344088ceff1aee04a46ae8d75033635ea05bc459082d009e00f8027185631e410280b71a6e02440988d0901da04360a18cd681db132414d40b79a6e31e40a58d76804f007c615801f004e360402a8c79016e27b400a86931aea02ec4f68465082615a427a8d5d0886082c5ad40bb884a10bc5e940b7812232a46bb846709761f2c20987b70f7a443c70685e310f902d6358841a804f007c02a80270122081463c8ca91a6e3e5401c8c2b1af602dc13e4027803e360405a8c2b023231e409e8d090f961eec71387bf0a56152c6ba8d7b206635fc2e480bb1aba00bc8238027055902ee1c290e5200902d600f81b1023102b63ff88750f860802030c22705cd016e2a5871707ea005430487a906220bd200ec263008a00ac77f84c91ede00740cf8443016a13d452a8ddd08621ac42c8805b214e094c5c2818480b740cc1ba83731de619e47a286b90e1e444c17b87a4804f0114082854b1f76423c01781a900b606d439490a7019e333405a8a670ab63d6a00fc06100aa007c056802704c602ec69081e11aa102ee0488027012633b41988d50804f024465a8d51192e009c8758d6c804f325c75f87b7187a368c3e19137004d02b600f806100aa372430e8091196a325c0568d21017635b409e8f1e817705942238ebf0f6e1f0c7ab807f2002171c6d1827f1b8e3df46e040ad987a325c0488cb5015a056c01280710f6e368c3e19001004d02b676c8729016a02b408c89ed14ee0052056ced9029e33b2028cc97012232d46b68ebf0f6e1f0c16a815b200201066d180278682371a00fc027068a007c013806100aa010412f801f004e03b402a8061003e009c0488c250992010402880bb021a3fc46c890a1015904360488b8500a2309408c8f2907a6073c0888317021a266a088c4c9006a36440c840bb984a058c76c831721d101060488051017601040c782eb184a3894131811907a6268c7888317133101067fe800b1abe1ca45c280410666090c1318f2904f102ee05d80ed984a307c0988c1281770244028827d1d7601040768f0480830654586911d0221009e013825f004e018400f8040804f01540488061003e009c65c8d551ae202ec64d826302320b440998d2485a33554030809319e207b60a28118817715a456381ec804f02ec048802719460b4407d8ca485a3024465281311889009e04880bb194a009c0498331194102ee013825f01750ab611c9112832733ac8198cee8177009c21e802b00ee009c05d809105d6064c0c790d1055a18bc16882f920660c2e0998d2285f304cc68f42ad888e0be41e981331e6e341414185691a460ab455b42f9888e01ac6988cfd0ad213048048ab71aa60ab681981168327350c68b80fb84c6078205dc0270056111c04884c901260c2c05d82ad206603ec31782f91aa503ee01580910126132407d8192855b00ac04880930992350c156862f05f3098c08c8f6f03a2067c52c42ad9a8600ac04880930992111c07dc26302b604641e98f6f1e6e067c52c828303a102ee18580270122024c22390a7017640cc12482f90c5e354c6b78cef02c614e484380fb106620dc3e187e700fe0ab40d342f98326058c5428283066233ba0c9cd31199e0be46a940df8b920ec205dc0270e52) (ReplayFast.packedGroup 6 0x31120bcc0010032032c0428bb502320f5477f81790c620a0c1908c8682f301cc6d240858032000406580850147099406b408584ce00660428263003235f40008179010a00646be80011dfe35dc37680a2810b00640cd808500da059666b846b02ca31e20cdc01918f200640828d7d032f00b40b98d7b1aba0ab46ba4085803235f400081190dde02140bcc62d00ab01546bd408598f200946bd8eab0b9201566bf8041a06635d200cc01904c6006477f80411b6601540778cec80ab000402a802b01361fe421481051dfe00041318db30e9a046439283d50de22ccc0a080851a41030e233853c8147026c3a682a4810b37f41c881e8808300641318019013600043198eff0e9a04643928dec8033000400c804100ab021473040418032325c000805519da0104001c11908d6430c65a80250f96104c3df87b70f761ffc3e187cd1b4637048198dc70506400470182b502b6000c01e82190372030c07c8bbd034a3bb2020d0c3196a0f5419082830081015600c802d020a325c024d0c3196a368c6e082ad2066444c6b68dc70432385a00cc0a300aa00640bc8001218632841628cad04ba11ac8618b91171e18cc6538569210e0ec441c8833177a107c21085c70b9214ac42084c919020dbc75d8049196e17b460e8cb102b62d1481985370a0e0fb408b8755165d05e600c80a300aa0464861812d829e328200cc0a300aa006412e90c3020a05cc65340198146041401690c31966006401440a38002028c0968179189e04742358633076232542e48c99030b40cc6434179825a00040168105014618cc12e8c77192a321c88990330432326433b800503bd04b605181850f9604b40cb817882ef1edc3e187bf10ea1ffc0bb41938f6e1f0c3df88750ffe2e545cc82010325065e3e587bb1c4e1efc2958dfb210e064a096c12d03231f2c3dd8e27216a40120c2c0a3020a05cc3e581798f6e1f0c3df88750ffe09740bbcbbb177e426c1008d6e82e71f2c3dd8e270f7e1fac016900508ca078a0b8cbe717c61f2c6d887bf0f6e1ffc43a87c3040236d40b7d0331b3904ee12e8d6e825b09746b140a3800218cc08c86ef014632540968c93190e0114819844b083232642c284490506172483390aa825b18cc64a8c8720663264855872d18c5028e08c812d0146000408c83d50c660c8414182c3029e064a051c001017200b408280a3026f1bbc1ea8633004a0c8414a87cb1d5609fc14085690f7e171c3ff88250572088c1c7813d06c63adc68240a38e9a38c481d8dfd101e3ecc1cb8391014504b60e5827d0526076a02ac091188900a68618cac80330ab413e4001803200040148d810a923bfc6bb809b00aa335c09683f5026e04ec684412d80aa046407dceff1aee054c66b40558a92026c08281c707ea0c4a014c00104ce000400c802904c601546788eff1b6e03be0a9811880ab3bfc6db8e311a4a098c0a0811880530004131801900023bfc04d802b02320c4c23a802919ce36cc2358db100aa0d0c0cd8e11040e2e7c57a40559dfe3672014ceff062611d402a8c2d008a112c14290b90a92026c0158faf099e05d44538b011a7630740e18a1100523abc39a87810f0e375435186790b36176a02ac3130a9230b400acfaf099e05d40778ece8003000400c8015193601542618fc680ab035c38a854907ea1ea439e87ad17122e1c02a8171190d015607d80d6802b000400c8055176a130c08c8fc700290156000801901ae04b46db813f00a904b606b87150a920fd43d4873d0f5a26d46cb812d19022ef40b78171889600b408281c102f2061c81b80d50d2617ba096cc81025905be10a8ce6825b345c09f8d9c82473a9c6d34001803200046c08c79025a35dc091811913da119412e8d5d02cb0e142094123827a053c091412d82a204fc091c23319ad01b612e8d5c80170b746ba400180323f340008c97188a326c2a48069193218bc2e48283190e112c03684c316f6002c4f684650762047612e8c768017130c2258fcd188a112414185c90c5e046408e8c4f0272317c0ba90e7183a14a4005872b16fe21c474285c90c5e42ac6fd85e7192a1b9c63b81ff0ac213bc0f382ac823b3f346228e3118be048c1e6806b056e3cdc3fe811d1079048e082904f02b6048c03f406d993217242a48c9101ae0fd407d8fcd188a326422481051c62070462f815b00fe01b43e241238f8a3cdc742838b0bd103ee640861281af076c71881ca816f172431780451e72218c4218f830c1501a61658c86800300647e680011b92301c6018cb9065a0b2200ac13d029e34947188cf0800300640008061023200540f88cec802b0fd46d1844b17f62fe42a48105038205e40bf801480c304f40a78d211c6233b200ac1871b81000603080191f9a035c0918001195e32dc31785c9002a27b423283b104ba329a00acfcd01f60462000c01900c2035c0918045089600040348369043232045de807d19ce27b405b801480fb00b4082911280d30114225828517fe36d426189ed002a2dec34984171b8612140c38b5a8003046409e814f025a18bc2e48283089201a403e800100e23aac3df838b21d904b66918e3119dd048e7e6812d024504de0ba81c2825b055408c8151027e32046618d23005a04141b482192225035e06b812502323f346ce825d06a61f2a07dc13d029e03ea077c0ef15dd)) (q (ReplayFast.packedGroup 6 0x1c43df852b000204640aa8d770c5618fc2a58d7f0b92179c2b083851aba00bc11c8ea91aea0ab403e8fba800f35ec001c00304ba001c000800300520984024864f0a9608e401780191b9e0ab403e81031f76006c2d380ce803300640234049805200640038eff030900a600380b70033006400182610121006e0228eb31bba031c7ac40198006001c00c80290036036c00c401b8032000c003801b00530974000802f0146098482382ad036e08e403e8eff0c5604647dd82910ac20d541a68060803700640018001206602b412e903300e6370408c9033058e40cc45382d8803332b400c800304c201243e5401980060984014800304ba000c1308da30006046400080071b4218fc24182ef00320b042648bdb0611006608c8269017204dc6d34003800e00041778003012a00fc7e68ea3017e0064125902b00b6113c14c80ad0c9a039c5ef82b30a961c4c26383fb0035006600c8047869e001a00dc74b0f4e0d7c0324019800602fc04a800700020bbc00c824b2056016c2278299015a3b5c5ef854b07f618248704019803209940018019008e0004177800717b63f346cf8095009601440858103003501467cd8119000e02547da90c704d1012e0008645012a012c08581af0206042c04a803f1d463f34322817b1f3602fc17785f708762ff402886ad181214dc14740518ba610ec19c8f331d7a160c795404b9f9a02540008065048216e40d781c51f8a1282023c0630005006686180038096001c000804700060064028408580ca44145e140199dfe191464d8c4519320a0c3158c871d4e0994649811908da1fec42088430031014677f8c9918ee0004315864f192e082406f40038002011c003804b000601447538265023203040968ea70c8a18ac06081190f961efc3ff8f65050611b44224051995a011c003804b00060abc0008047000e012c00186450c56358c0288123065e0a0c6d2405188ae039c09e84c91a2d000e000864f0c561f2c3df852b0156000c0288cb5196e329c2e4818a80071f2c3158379017627b475984650b5e021403e800280a301143e580010c9e152c177811900a2112c2618ec700c2105c5bd8177090a061c06440518002030402880c902ed014677f8ced00a2436a064c7bb1c4e421c0c940c1808a00b4082888f00fa3f042d784431bb902ae05587ca808f012c00380010c5602b43268047016f3bfc64a40478e26152c21d8bfd1b420114870802d020a011a025c001000e3bfc039862b009640cc056854b1b82379c1a68c948097001c0398da31dfe321c02581911ac5012e08281731ac500de02d804a8067005c03840159fa20c640694007800e423400382670182005401980010e9a05bc3274033800e098c00a80c1000e0c4c08c80010e9a193c8198efc802b005412f8006802b03040008015006e193a00ac0c1000e0004315863f016e030c0648001000e030404d802b002a011470885af083210947d740158002001c06080b70c7e18ac13181190066368c37a80d70a9200546568d1700d612fc6f18da481af32b46cf806b057d03266d98db501be359a060c00704be001c000864d013600ac6d08045059d02de1318312800f0004003874d015a02dc0488f9b0182313c6488153055d0306177805b057902de0648261016e00040608006819302dc6228007019231dc13280731932046406b81691925032600080c18e9a02b40c2864e816f02dc13080b700e60004003862b018236d46578d6705da0a0c6ce816704320cbc6d7807d023232045de8ce681830aec05bc001000e1d34056864f2066367400080070e9a02b432790331b460004003874d015a193c05b9033195a0544671829304ba04dc08c40b78002001c3a680ad0c9e40cc6ce8001000e1d34056864f206618ac6d186ed01820a52056c65300e6194200bc7bf015a1eda003c00105de005c003809100b619146d34007802e001c64d80010c8a325c31f8c87000218ac6488467193217241d88c77188a0a0c224806b1e3e42cc05b84bb0896324a003c00704c203246d98171195d032600380b382aa3c7a055ccad009302cc6d140078002005c055862b0332012432280071b6e301c65c8dcb1ae211241418e1708ce1f2c209821d04361efc3db87bd0aca1ffc43a87c31c1a0adc701900100760ea440c87af11462184416858b2042182c307821f0b961cc2024c0010c5605e402480c30f960214001c00319d902163dd8e27200a05dc6534049824a0004315802d020a032488988111d66119c024844b0109032665680c9009105e60aa81259b6636d46578d67019715a456340aba06618fc6d34017802e018e04a8fcd009702440398da12056091c0258e2b053219ca00bcc95002e018a051c2610c99018e0008de50c5604140168da1008a011e3e587bf0ffe018c10c82b519660a0c6e1401780e6370400b8cb3067605c200bc0171b42000403986530c560a4c082844d008a00bc7bd8eb300c608643e587bf0ffe0ae41e681db060a17bc17280d50e221a4c2a48046802f01cc6d08017018608442094017820a00b42268045000201cc329804f1ef6018c75982451faa18441af8351002e1524172401780e6011c0558016810b080c20985691ad1006629b82fa8003006404280010196099c2258127014502166ba80010032032c0428bb502323bfc7e68179024a) (ReplayFast.packedGroup 6 0xa2002c01b0156019c6988bb1175a352c6378023011634dc05282831d7e1efc3db87ff0fd61f0c7019001184a001401e803b1a8600b470882191c2e0ac40ee863107520cf43d7882d02aa0f82045c25b00ce006c6378d4b1a6235448868ebe80cf006c05d80670116000406e82bb186d042e0008c2a81bb008c06e40fb97c62f9c6bb80331b65037661580b596ee2dcc0198c3c8117019c055808b04b6011c031802d0142269a045cda11f4e30c2033c067003602ac05d80cf18262e1c5c4844900d600b404580b5192612ec1388c970b92119c06dc83f2009022e5c4808b03b502ee05580bb000230a205dcc29022e036a055c0ab0036333c6a5815118dd02ae00d80ab0176000460d800102a230da05dc0ab021602ac0a8801b015602ec065c271213d02ee04c8db28157012c033c0011825012e02580ce80a3096c64b404b84ae03bc627401b8036135405580fb009634c40288d3701961f2c6a887b71a863a9c3e18d4d2002056c76c80dc80a32ebc5d984d50156350c6128045005a08fc44791130202019c19c805104b63542028cbaf1766112403585c90ad23afc3df87b70a5620542f384b90c5a355405d8d4d1eae364467e404b81f61354055804b000230ac5ba8c2916ee2de45b98025006630c461e8ea716aa30e40b38c40809703ec00d84d501560a9c14481210c8e012c7d38c4100a230c2090cfa700c5045e7d38c2881f7353c00d80fb000230ea07dcc3b01b7028418a40219c861afc06a401b81b6006c26a80ab0042306c5bb8b73185600cc1788c3c81b7006c26a80ab184a096c031401b81f61354055801b00420304000828317622eb466780331aa21f2c23584130f7e350c2b085d31d4e1ffc13280e101b607ec6aa401b89aa02ac00d8ccf0217096c04c8cec8037096c08582a7051203ec26a80ab00363544088c46b1679006e00d80498132368a00dc0450092006c5de410b99aa03ec26a80ab02160a9c1448bc11a6209c408c8d63003604e4682410b9a6202646b640fb987603ec0008d4e81f703ec13284d50156011c6a740fb84b61354055804719a6053c69f404781323702015c09f019e00ac0cc80471e263892023c331183500ae0238259005611240cc85ff04c6046407d810b1c4a099c6be8bfb17f20a0c1e981331a4213247b78ed9012602bc6c8820f02b6005c77c80531e6e034431582fc8217098c08c8267028a33b207dc2630232096421e819901f6423c0888bc70216024c00b8d7482231724224828307a618bc7928f370ffa056c0b18e85214e062c1278d63210a35a2085c14519ad03ee131811901f604cc68440fb8b92112414183d30c5e3c9479b87fd02ba3a140c58d0481bf058c68e404784be32cc61d826704b217fc32681171ad6126c6bd8dc11b42037c1418de7006e01142358ae302b6057467580471a3d035e0ae8d16819f324404f80d71826033c64a8199014a411c64340cf982631dc0cc8c79014a311407d80cf200200dc3e38c970fce321c0228ea71eba324c07c8539034e0f4c15740fb98ee313c63c846b0206325c13281ec81af304c04f80d71929033e0ad815d019d035e06b8257005a08fc5c38b89190e0114889888f00ce040419c80fb06e640ea07dc19907d1035e62781451a79033e76c8c5e813f033c05580d71a96367404f8001186d027e04f89bf186d035e64880ab819e035c6378d43184a03ec6528d370506112408880ab1a9a024c67e8fd30f8a3a1407f8dfb021502ae022888f1a6e2ebc5d9843d0bfe130c22580c709ea3acc2e381bf08fe16142c88d5103e618bc2a2850d0c163554327828d10e221dc7428801215602ac15b411181f634dc667825f08d634c4081810b84ce3542081c62f01bd03fe12f8d3081f703ec04e8c2481f726fc61240db823234dc315864508da355206bc0db04ce3bfc61e8c191dfe035c77f8259185618bc141844900d6172421e83b11bf6119443190311f6e210c61c854b171a310206dc0cf18262e245c38001190e006c62f8fa7189e04e469e40d784be30a2067cdb11a9e3254064ceff1875031e22584c301c903060008d36817f0484304406783a6019a05dc44b08320fe420b40b79d8231cc2754085887a2ff2033c597050e085a00dc067020608fc0508085003642442cb8e0e816b02841f881bd020a05fc7c7801103f102ae37381b2814705ac0f9409b823613142c9844d20a607da03ec3d3064101b626480af006a36447c890831efe3c2419c404388ca010a031c099187901862748ec080bf1fe4214808c80b710f474690310a8e130c2288ec7033a056421e80ff0baa113481885471d1a07cc0ce847f0199014675381a28097191c2a58b5507fa3332024c6b30169011e018907b04a2083a021c0d32106445444e404186de02bc83d8b671e1500de6fd8e87200100be056854f05c500763178f39050621b44008f2480331d3431f801c802f112c0c440079f661282001c017179900060038fcd012a00041778037000635d2003c019000e099c13180031afa2f1c04d802b00020bbc08c81111af200bc327854901f6041402f8043038d00be0018040803300641328019000601b40018c791afa059408281968053135c80240198006006408c8c791aea05546bb80731afe3a9c1948d788033000c63c80030002001c00c80410c9d006601280031afa))) (q (q (ReplayFast.packedGroup 6 0x1e40c7804b000a000c4d485510e9a007c00dc74d00f2012c0c789a90f361e543d08789135a26bc4d189b10cfa0f4c1e7889e8017006c0058c1a8037006c005c005054e01e42358023001611d403e400b801610f40118005054e01e40538c3b186220c400480768047008c0159033028e3672015c023028e36c2011c0232066002c21e81c90016001415380190aa200ac0978d16805702141bb86991d26117423b4023801610f40e480791b4211340228417025e110c68f8d5f22161ca2005cff10016006e0158cea8017050c0344005800a002c0018d7e80170014615800b000b0014011801b006600d60018c3e8067027462640058046001401a402384b200140118c12802f114400b4023800a01a200dc003003635fc011801b0015008e615801b800a000c0198db50036008a019c051000a00cc01ac003193100ce0028069004730dc0288c150006305c0c08c10802f03dc2648c731b1d001600180051b8e368c6e09033187900160028003002e095402a4017800a09546154005802e0014011803321e640cc0988d168067000c87c40238262307a00bc003002e008c84d8b3d016a11ac015d03319c5008e67781111add005e6149059167900160a5800300f2001400b814b0116006a00ecf870231006e0b78db0802f00141448c011ade36d459e8ed90992370c6d284651b2208d400b8194800b0a2461f80af187630c46148b79186e11344188b3d1db2446c00480428007006c03c8003013e01bc0028261003601e4001809f004600ec69b8bb1175a00cc6a840038006099c001825f0076008c00d801d1a6e333c6a88d3108d2040a001c01b00f20014130801b003a008c01d8ccf18de34dc5d88bad0006354200ec02b04ce00ec00d802b003a3544233810301fd00ae00d8079000a098400d8079000a007401d844900d600ac67e84bf027e31d4859825d18d500ae0e78035015e097410780390056303c6e78c6c80571354224806b1c061f143e48e850ffe21d40aa8d410246172470d401d8036008c01d8d368037006c133801b04ca01e400e90b104ca006a00ecfa3019d006e03c801b00de043400e8db30692006e00e807900561354067906d003601e401584d5019e04c400e8d211db2056c7b89000805700740a88c96803b006c03c807b00de007426a802b04ea046431785c9050611241e98f251e6e1ff43fd816302c23a143e188430bd217ac6f88e0302422dfc2b1803d20ae3bac2c5401d80f6006c00e80370186040c12f8d66806f007403d801b004600ec03c8be501be2fa412f8d67006e05740b18d9d1b62059c68d401d80360074868807a80fb029c0878317133901ee00d862f0b920a0c224807901f6135406780250f962b1c1b4807d1d5601ec3df856702422dfc3ff8b6b0d962e9c6e640fb804601e408b80cf004a03ea08bc01b08ce00740818117023100ce0128032822f052c08e401b803601bc03c810d0036008c1a48d76821b135408b401b804600ec1028c79021a008c2248c2b1afa006c6bb803b0bfe00b40928d751af6411c2258eb31c2237546ae85b1070a104c2558a06824b00b45e38bc500f204c468480af1f0e40ec76c8373170a35ec8508ef91a723f0200dc01b1af635748238d7480f721dc43a8801202e01ea08bc25f0055037e0538e25186d01fe09a814b18bd012e0ae80de8053150c29f8db68047095408b804b185230dc011825b1879008e01180288097045c014804b00fe052c12d8db280ff045c0148125027211240b2801b0052012c75f87bb1c4e0a9c144811717d240146ce84a5028201fc0b3c0171b5d05960148ebf0f76389c224801b1d5905460a58db2828304c468d41138286044a09cc02905b6012a092c11700520b5c025407f8096058c01484490b923afc2b487bf0f6e104c29587c31082124c03f85e70c0a142208bc0290096045c04580290076095c65d40b59b8233ac6f380b4822f00a4037803b04ae0fa205ac46b0825022e7c38fa2809700a40378079016900a612a803b0052012c23383491a6209cc6a8826f0b92046437a811680a3053409c404b8052049403c802b0282022c6ce402980f200140678c7708ce012c0288029026a12e462f814d20720462025c0790095050603c802b186d049612c8c94816b0954002403b8076066403c812500de02d2092c1250002304c133803a824b00ec0cc807904e602d61308004807702d40928c3d00f20664037809f007630e4298846700d6172457986f521a1049600082590169045e2b490bf200902d608b82a7000202d4609406780c6304a01dc06704ce01e40cc806700de027c233803b024a30f40818c29067e01e40cc806700de027c01d844900d642cc25c84bf183e05d4717815318350496033803b1856049409cc26f0231049603c819900ce01bc04f803b024a04de60d8e310282307a092c0790332019c0378153013d048e14185c90c5e2dfc2f48f07056e409c73d8b608243172474f4067833201e403380050076048413080b5804a02d2090c19900f2001401d811704da30aa08bc19900f2019c01d8063185500ee0cc80790076037612c800081b706640dd40bf814202fa00cc073003102ee195828a8043387c010401f854e007a055c4f703f5022e04e89be80cf304c01dc00504aa0002014c44900d6172406d40238892006e23385c90ad2) (ReplayFast.packedGroup 6 0x4647b6851321420e54068400d800632640a18cee801713240738004800f01cc002c007000600146da800d216100160058007000a0a9c00180170232005400d8031061613240578d911ea1006e0018007002e006a00ac003000e005400bc2630006001c64c814319de3e1c87c400b8006001c005811905a6000c0038dc7000a002c08c83d3054e005c00f864f1b96150c73086ef01b62ccc2738145026633bc7a98d22803f002c08c8003000e0c2c00b843d000a002c08c83d30006001c5ff8c01054e01e4264801f20763b646c8809300623d4c71280af049e09340c18545041e11bc053848100a63be47458088803f000c003800b0037074408c40178006001c00580158232003e0a48c988017001c00282a7000601e4006800b0c9e372c1ed8e61002a279a006c003000e36d41318003000e052c64c400b8e2e002c786800d000e000c6e38c990b52119459e813a8017002c26a874d0006001c00282a700f236f400f8539002a006a006c00b09aa001415380790a5e151400a802280173e1c001800719de000c0a182631931001e003800d0016003c61b8c13027e307a005c021000a0a9c03c800d014e001c005802f02320f4c015805f0ff2133c21581e9002e00a4871402f801602bc0108005054e01e400680a7000e02e41bc802f0062017c76887f9099610ac1cc83950726005c78c80d10052154c4e489cf00a22d1c500402f801a001c015cc370296304a010c00d1875005613180a4801b00540068007001d0056006800700fe0504648400f84c6041a006c00b00f20034007801500ea045200ad003099e114400a40178c7e092466d4015805a01dc2158d9103d2098c7b78249023e0b3402b8fdc801f003400381ea801b001c0058005054e01e4006800f002e369c1ed8da100f2005c007805f0a9a02bc016808d085e10dc2688015090e042402982cd0042397c8978b650112020c31240178032003c02f80af005a02342178437002a014c1668081002e0086126907a802f2d94850873b0c51003e0468045015e00b4268822100290036003854d001602bc00282a700f202940068029001e40cc6d383db13ca101430c8b67161a0684203400f854e00bc056801f0c663702006c007088200141538079014a002c3a68019003e36e46d082ef0a9a01e429c816313522e1402282cd089a0a14057802d054e046c41d81d3053a00544dc81ab13ae00da003c0071862001c61e8005000e002c1538079014e003400780171882150c1ed84c308a218cc010802b1352268c4d5811b09ca02b44d28de9095a2dc406289988057057460f4021800a001c00582a700f2029c006800f002e31042a183db1cfa397c4f2803b0a1e07da00bc079098611440f28545019a209c242847f031a0c9c1e3803d00b2336a007c0071862002c03c9003207600342288005054e001c0538e25001e31041ed85431f0e176408a840513ca092413e84e500ae01b2007c4c308a2151476380171d6230ea006c005054e01e400380a709aa003401185390a8636e400c8dbe801b002c03c80071db22a9407880f31ef630c2003c007087a00340e4843d0016389400280790126012c0c780210aa2369c1ed8543153e003c27784f113c60c6c1744021854e00646d0400d800e10f422681d700f2002c003802b2066389400282a70096063c0068551015a008400f83db0a862a7c5588aaf001e1d8c559400d8016001c002874d003e00b401980b100f242e4022802b206610f401c82e508861224006832304c63f0201cc44d050a107407a8611082a3d3423880d5060e0faa019c045089a10f40808eb31ef6184424484c5082900ae21e81150125001e0198da300f200140158033000e00e415380a50086369c034863307b61f2c3df87ff057208640324039819a209c0798038808701e401580070066002c00280f9020200e406b80430a86369a021cda707b6069c15587e480730a9c2a28159104e16a40c683c707863bd2003c033005600141538079014a002c01680af1db2400c0c18da3008614bc2a1803901a603440ac8e6f000d00e676c84c31b2202bc01c8da6808740ec76c80af005a0a9c02180d301a205647d98391072e369c028c087145a280a021ced90306130c6c880af054e042401c840700762f6c116403b854e02b46e283db0c66279a01cc10909861144016854502b2033476385a909de03645ee8ef90e1e05b40e6830c806700ac002800b206637041538079014a00cc2288045050a40cc01c85431b8a033424280431eb900ce2288045050a00b4019803b00b9010e2978079019a209c23f818d064e0f1c1de83c3007a336c25284b1008640dc7b3878f0b5208f408c40438e721e9c03089f4807b130c228842b0bae02da01cc045054e01e405280391eb900ee26180af1db23644068817d0306446201cd033008a0a9c03c80a5000604040198f7b007202b470f8dc507b618cc4f389ff080a0e7c36c82de807301e43a68545104e1ce40c68a05077a0f0c4f289d907a6189a01bc9c505522792019c1090202114402282852066130c01680af1db2364416690a9067203f42ce8ba103aa0bcc23f80a28057002c0158005054e01e405284d501da008c29c8d9e805700141538079014a13540058045206600ac01185391b7100ae76c903b154a2e141e18333020202ec07582448047)) (q (ReplayFast.packedGroup 6 0x353c00e8267001a0024000862b0c8a00643e587bf0ffe0764015827f056e099400a400d803e000c0088c870017007400c802101cd000613280050002002c00b8001800213dc0fd80130a960032009c267002631ba000c0010156099c00d8c9b170e07bc637401b8046046421d8bfd0035000605584f700e6008c21d8dc5004a000432f8579004e3e7c35d8a6e800301cc000843b005200b48958026805b19bc26390d48053365c039800108761eb43d486c5063a0c7c17f874b05c213aa012c0731fc2308c01386910d8a0c7c1ad8f54802f005c6a640238e26005c0fd800c804308ac018401f800a31ba008c01f0021006e00082688027000465d400b8006002a007c00119c5002601080108003002400080051a85002601782670032001c000802f003a005c07390fd045600240128028801301cc00d800f001200b4238846f13fa004a000c0010021004e0098022802b005410640319e5e008a017c023002a0242015c3d9004500a67158022804b0054054401f812a008a00ec44f0045003e00780228033091c011401782ae008a00ac023012e004600880170029004600c80170022019a00cc0051849005e1328119000a30940088c130032008c0a78c1b1e7a04f460f40118022096461540158122008a008c02304ce0042001c0150002000a00ac453002a006c3bb81270121005600a8fcd003100565e880e30121003662080051aaa000600680008017002c61c800d812e0032002c015001a001400e8118802b001408c8003002a09bc5744015802a02440014015855e001600280078032006c00f800c800b00140068015001a00fc0048199004a00b4238846f1f3a430c21d81491712173c78a8017000d004e21d803f1f3a113c1258eb3018e04ac2c88012804b05140a48c4e800b000c0028091000609645744005800a132400180e7089e30c2002c25b06f230c460f800302ae30e40af8c3b0006113c07381571872174c6158b7916ea066414b80e1048e31042a8840504560012011c00d000500260068009003f01cc86140038006306200bc44f190d002600690c304ca003404b8001002e007c637811900120514627401f801a007c0048097000232ea004c00d2186025c0008017064a000c006803f005a0b3405790830012430c2648e3b03fa3d8c0e7830c8043005c0068097018231e47d1801f801a007613290c2802f003413390c2802b10f4047400d802a000400e8017000632bc0068c44802f000c00a8001003a31146528fa30006007462280150002329400b81311945005e0018015000200746228f870006005c652401d84c6000c00a8001003a32bc12f801f1946099c65a8ca7087a3294654802101263d4c08a8465020632da010c00303da328200fd0d1000600540008133194900768688003002a000419a40178286328200ac00304b2311400a814b000609646228015195e050c09881491942007465140158006329400a8231194d00560018ca5002e007c65a8271000632e400f8cb50232000c1398c45002a00840fd8647196500860018b9103ea04b200fc0030132096462240178006329400f8eff002e311200fc003003e328465780ef0006005465a826f0132311200fc0031722007c65780210a9200246588073196a04a469e4021820a33fa00fc54b017d006e00180088033000c60c8015012209640338ae91849005600180730011004615380908013002412c8010801300246228caf0022005465a80990019005e04c825b1969005612d8011801232bc2338011195232dc00a8ca504ce32d40818ca7029a0cfa00ac001183100460048caf188a3064000800d82963292004c00904b20024574800d012e3092006c0971ec230c2004c009001a42340088d4b02263242008cc9117d22f9400a8c37007e0b3479880110231005664881411a950036004800d012100460e98040801f092c5ed400d84ca0244858800d04ce31ba006cf310231002604882650122002400082671825002608c800102aa30da002c53b07b62a7a001c00f00060024002800d19de00040508fa7062900360018009001a0014000827301963262006c00d001e0004002400d84b20032007c0090069003600480050006371c64c8099000230fa004c0730012004461e4009800a003c153800116ea0034004801500b6046461b8153026d00561318008801f0014004825902150036004800d002a005c0078c36802f0374002401598760046002800104b20022007cc3908ce003c00c8c411682212c713825f200a30a2007c26b04de0a8c614400d8012001477f800d186210f4226809a801b002406480048017000461c4009800a002c0068001187a2dd45bc8c3b001e30c400a8c29167a119402788311bd20044004829f10a10056002800b001a000461e800f002a02cc61b401596f202f412e909d183d003e00280011876009403887bb1c4e2de45ba8c1b08d6421c2098c3118521584418844d0b2601342ec800f046e08a45a28f1b0c521d0400c880e801f16fc2e080e90c7e3eca006c00b000a018c002804720660122005c0691825001600180051aa600148778c24800f13240724005800a002c0038003001a09ec00181e11a45003687c8c98801700141338007006a002c0038003061e3262005c0070006003c003800500f2002c00684c91b2200b476c903b015e) (ReplayFast.packedGroup 0 0x7005e000400880030016099c00682f1001d00060028d43000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30252 : (runProg 6 (evenMask 217) (s30252,get4 s30252 0) p30252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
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
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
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
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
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
  intro h8 h14 h34 h36 h38 h44 h85 h86 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u34 Z1820 34) 36) 44)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s30252 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3551,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z945 27),(R Z4886 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1654,(R (R Z6624 u40 40) u104 104),Z1654,Z1654⟩,Z2811⟩,⟨⟨Z331,Z3858,Z331,Z331⟩,⟨Z1154,Z5227,Z1154,Z1154⟩,⟨Z2209,(R (R Z6984 u40 40) u104 104),Z2209,Z2209⟩,(R u57 Z2949 57)⟩,⟨⟨Z593,Z4300,Z593,Z593⟩,⟨Z1345,Z5647,Z1345,Z1345⟩,⟨Z2401,(R Z7303 u52 52),Z2401,Z2401⟩,Z3186⟩,⟨⟨Z761,Z4688,Z761,Z761⟩,⟨(R u14 Z1506 14),Z6038,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2592 u98 98),(R (R Z7666 u40 40) u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1011 u52 52),Z4931,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1885 37),(R Z6773 u4 4),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2854⟩,⟨⟨Z396,Z3883,Z396,Z396⟩,⟨(R u85 Z1190 85),Z5264,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R Z7045 u40 40) u104 104),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,(R u121 Z2982 121)⟩,⟨⟨Z656,Z4436,Z656,Z656⟩,⟨(R u91 Z1380 91),Z5723,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2428,(R (R Z7374 u40 40) u104 104),Z2428,Z2428⟩,Z3206⟩,⟨⟨(R u14 Z789 14),(R Z4770 u8 8),(R u14 Z789 14),(R u14 Z789 14)⟩,⟨(R u86 Z1544 86),Z6252,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2642,(R (R (R (R Z7772 u35 35) u40 40) u52 52) u104 104),Z2642,Z2642⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3665,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1035,Z4987,Z1035,Z1035⟩,⟨(R (R Z1957 u98 98) u104 104),(R (R (R Z6862 u4 4) u40 40) u104 104),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,Z2892⟩,⟨⟨(R u14 Z478 14),(R Z4033 u8 8),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1232,Z5328,Z1232,Z1232⟩,⟨(R u37 Z2291 37),(R Z7179 u35 35),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3100⟩,⟨⟨(R u14 Z681 14),Z4512,(R u14 Z681 14),(R u14 Z681 14)⟩,⟨(R u27 Z1397 27),Z5796,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2451,Z7441,Z2451,Z2451⟩,Z3257⟩,⟨⟨(R Z826 u78 78),(R Z4814 u8 8),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u91 Z1590 91),(R (R Z6372 u40 40) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2697 u100 100),(R (R (R Z7812 u40 40) u52 52) u104 104),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3380⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3792,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u86 (R u85 Z1128 85) 86),Z5033,(R u86 (R u85 Z1128 85) 86),(R u86 (R u85 Z1128 85) 86)⟩,⟨(R u121 Z2106 121),Z6926,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u27 Z522 27),Z4120,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1254,Z5529,Z1254,Z1254⟩,⟨(R Z2350 u38 38),(R Z7244 u52 52),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3144 121)⟩,⟨⟨Z732,Z4616,Z732,Z732⟩,⟨(R u91 Z1430 91),Z5894,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2541,Z7516,Z2541,Z2541⟩,Z3274⟩,⟨⟨(R Z908 u22 22),(R Z4847 u8 8),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1629,(R (R Z6588 u35 35) u52 52),Z1629,Z1629⟩,Z2755,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3568,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z970 91),(R Z4898 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1658,(R (R Z6628 u40 40) u104 104),Z1658,Z1658⟩,Z2828⟩,⟨⟨(R Z349 u69 69),Z3862,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1176 85),Z5235,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2219 u108 108),(R Z7003 u35 35),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z605,Z4372,Z605,Z605⟩,⟨Z1353,Z5674,Z1353,Z1353⟩,⟨Z2407,(R (R Z7335 u40 40) u104 104),Z2407,Z2407⟩,Z3193⟩,⟨⟨Z766,Z4704,Z766,Z766⟩,⟨Z1513,(R (R Z6072 u40 40) u104 104),Z1513,Z1513⟩,⟨(R Z2616 u52 52),(R Z7699 u35 35),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3298⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3614,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1019,Z4939,Z1019,Z1019⟩,⟨(R u101 Z1891 101),(R (R (R Z6798 u4 4) u40 40) u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2858⟩,⟨⟨(R Z405 u104 104),(R Z3976 u8 8),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1206,Z5290,Z1206,Z1206⟩,⟨(R u44 Z2236 44),(R (R Z7110 u40 40) u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z4456,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨(R u91 Z1384 91),Z5735,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2432,(R Z7384 u52 52),Z2432,Z2432⟩,Z3210⟩,⟨⟨Z808,(R Z4777 u8 8),Z808,Z808⟩,⟨(R u27 Z1559 27),Z6272,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2675,(R Z7782 u35 35),Z2675,Z2675⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3743,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 (R u85 Z1070 85) 86),Z4994,(R u86 (R u85 Z1070 85) 86),(R u86 (R u85 Z1070 85) 86)⟩,⟨(R u37 Z1974 37),Z6902,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2903⟩,⟨⟨Z499,(R Z4048 u8 8),Z499,Z499⟩,⟨Z1236,Z5356,Z1236,Z1236⟩,⟨(R u101 Z2311 101),Z7187,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3105⟩,⟨⟨(R u14 Z685 14),Z4532,(R u14 Z685 14),(R u14 Z685 14)⟩,⟨(R u27 Z1401 27),Z5805,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2471,(R Z7458 u35 35),Z2471,Z2471⟩,Z3262⟩,⟨⟨Z830,(R Z4824 u8 8),Z830,Z830⟩,⟨(R u91 Z1597 91),Z6488,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z2703 37),(R (R Z7816 u40 40) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3388⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3814,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u86 Z1132 86),Z5039,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u44 Z2130 44),Z6931,(R u44 Z2130 44),(R u44 Z2130 44)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u91 Z546 91),Z4224,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5592,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2372,(R (R Z7267 u40 40) u104 104),Z2372,Z2372⟩,Z3166⟩,⟨⟨Z745,Z4636,Z745,Z745⟩,⟨(R u85 Z1475 85),(R Z5954 u4 4),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u34 Z2560 34),(R (R Z7541 u40 40) u104 104),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3278⟩,⟨⟨Z918,(R Z4856 u8 8),Z918,Z918⟩,⟨Z1641,(R (R Z6608 u40 40) u104 104),Z1641,Z1641⟩,(R (R Z2777 u22 22) u38 38),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z979 91),(R Z4902 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u36 (R u34 Z1726 34) 36),(R (R Z6722 u4 4) u35 35),(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,Z2833⟩,⟨⟨Z381,Z3873,Z381,Z381⟩,⟨Z1181,Z5244,Z1181,Z1181⟩,⟨(R u44 Z2224 44),(R (R Z7010 u40 40) u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z614 u108 108),Z4396,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1357,Z5680,Z1357,Z1357⟩,⟨Z2416,(R (R Z7345 u40 40) u104 104),Z2416,Z2416⟩,Z3197⟩,⟨⟨Z773,Z4720,Z773,Z773⟩,⟨Z1527,(R (R Z6140 u40 40) u104 104),Z1527,Z1527⟩,⟨Z2623,(R (R Z7709 u40 40) u104 104),Z2623,Z2623⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1027,Z4967,Z1027,Z1027⟩,⟨(R u101 Z1896 101),(R (R (R (R Z6848 u4 4) u35 35) u40 40) u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2868⟩,⟨⟨(R u65 Z441 65),(R Z4000 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1222 u8 8) u22 22),Z5295,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u44 (R u36 Z2240 36) 44),(R (R Z7147 u40 40) u104 104),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u14 Z673 14),Z4472,(R u14 Z673 14),(R u14 Z673 14)⟩,⟨(R u91 Z1389 91),Z5747,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2436 44),(R (R Z7403 u40 40) u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3234⟩,⟨⟨Z812,(R Z4783 u8 8),Z812,Z812⟩,⟨(R u27 Z1566 27),(R (R Z6319 u40 40) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2682,(R (R (R Z7804 u40 40) u52 52) u104 104),Z2682,Z2682⟩,Z3337⟩⟩,⟨⟨⟨Z139,Z3756,Z139,Z139⟩,⟨(R u85 Z1079 85),Z4999,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1998 101),Z6911,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R Z2910 u104 104)⟩,⟨⟨(R Z506 u78 78),Z4080,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u86 Z1241 86),Z5409,(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R u101 Z2320 101),Z7196,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u14 Z689 14),Z4548,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u91 Z1422 91),Z5850,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z7465 u40 40) u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3266⟩,⟨⟨(R u65 Z866 65),(R Z4833 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1615,(R (R Z6504 u40 40) u104 104),Z1615,Z1615⟩,(R u101 Z2734 101),Z3433⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z3820,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R u86 Z1136 86),Z5194,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z2162,Z6940,Z2162,Z2162⟩,(R u121 Z2941 121)⟩,⟨⟨(R u91 Z555 91),Z4244,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5604,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2379 u78 78),(R (R Z7271 u40 40) u104 104),(R Z2379 u78 78),(R Z2379 u78 78)⟩,Z3174⟩,⟨⟨Z752,Z4652,Z752,Z752⟩,⟨Z1483,(R Z5988 u4 4),Z1483,Z1483⟩,⟨Z2574,(R (R Z7545 u40 40) u104 104),Z2574,Z2574⟩,Z3282⟩,⟨⟨Z924,(R Z4870 u8 8),Z924,Z924⟩,⟨Z1646,(R (R (R Z6613 u40 40) u52 52) u104 104),Z1646,Z1646⟩,(R u86 Z2788 86),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3579,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,Z4924,Z989,Z989⟩,⟨(R Z1814 u100 100),(R (R (R Z6740 u4 4) u40 40) u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2840⟩,⟨⟨Z387,Z3879,Z387,Z387⟩,⟨(R u85 Z1186 85),Z5252,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 (R u36 Z2228 36) 44),(R (R Z7014 u40 40) u104 104),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,(R u121 Z2978 121)⟩,⟨⟨Z618,Z4412,Z618,Z618⟩,⟨(R u27 Z1374 27),Z5690,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2421,(R Z7364 u35 35),Z2421,Z2421⟩,Z3201⟩,⟨⟨Z777,(R Z4734 u8 8),Z777,Z777⟩,⟨(R u86 Z1535 86),(R (R Z6203 u40 40) u104 104),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2632,Z7720,Z2632,Z2632⟩,Z3306⟩⟩,⟨⟨⟨Z88,Z3639,Z88,Z88⟩,⟨Z1031,Z4983,Z1031,Z1031⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R (R Z6858 u4 4) u40 40) u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R (R Z2884 u40 40) u52 52)⟩,⟨⟨Z459,(R Z4020 u8 8),Z459,Z459⟩,⟨(R (R Z1227 u8 8) u22 22),Z5300,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2276,(R (R Z7151 u40 40) u104 104),Z2276,Z2276⟩,Z3089⟩,⟨⟨(R u14 Z677 14),Z4492,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u91 Z1393 91),Z5751,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2442 44),(R Z7435 u35 35),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3245⟩,⟨⟨Z822,(R Z4792 u8 8),Z822,Z822⟩,⟨(R u91 Z1580 91),(R Z6333 u52 52),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2691,(R (R (R Z7808 u40 40) u52 52) u104 104),Z2691,Z2691⟩,Z3373⟩⟩,⟨⟨⟨Z181,Z3784,Z181,Z181⟩,⟨(R u86 (R u85 Z1124 85) 86),Z5022,(R u86 (R u85 Z1124 85) 86),(R u86 (R u85 Z1124 85) 86)⟩,⟨(R u121 Z2093 121),Z6920,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2925 57)⟩,⟨⟨(R Z510 u78 78),Z4100,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1245,Z5523,Z1245,Z1245⟩,⟨Z2341,Z7232,Z2341,Z2341⟩,(R u121 Z3137 121)⟩,⟨⟨(R u14 Z695 14),Z4600,(R u14 Z695 14),(R u14 Z695 14)⟩,⟨(R u91 Z1426 91),Z5869,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2516 121),Z7476,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3270⟩,⟨⟨Z883,(R Z4842 u8 8),Z883,Z883⟩,⟨Z1624,(R (R (R Z6571 u35 35) u40 40) u104 104),Z1624,Z1624⟩,(R u101 (R u85 Z2742 85) 101),Z3454⟩⟩,⟨⟨⟨Z300,Z3828,Z300,Z300⟩,⟨(R u86 Z1140 86),Z5201,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R Z2168 u98 98),(R (R Z6974 u40 40) u104 104),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u121 Z2945 121)⟩,⟨⟨Z565,Z4268,Z565,Z565⟩,⟨Z1329,Z5635,Z1329,Z1329⟩,⟨Z2388,Z7296,Z2388,Z2388⟩,Z3181⟩,⟨⟨Z757,Z4668,Z757,Z757⟩,⟨Z1500,(R (R (R Z6000 u4 4) u40 40) u104 104),Z1500,Z1500⟩,⟨Z2585,(R (R Z7662 u40 40) u104 104),Z2585,Z2585⟩,Z3288⟩,⟨⟨Z929,(R Z4875 u8 8),Z929,Z929⟩,⟨Z1650,(R (R Z6618 u40 40) u104 104),Z1650,Z1650⟩,(R u86 Z2795 86),Z3539⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3563,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z954 27),(R Z4887 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1655,(R (R Z6625 u40 40) u104 104),Z1655,Z1655⟩,Z2813⟩,⟨⟨Z334,Z3859,Z334,Z334⟩,⟨Z1158,Z5228,Z1158,Z1158⟩,⟨Z2211,Z6986,Z2211,Z2211⟩,(R u57 Z2950 57)⟩,⟨⟨Z596,Z4304,Z596,Z596⟩,⟨Z1347,Z5649,Z1347,Z1347⟩,⟨Z2403,Z7304,Z2403,Z2403⟩,Z3187⟩,⟨⟨Z763,Z4692,Z763,Z763⟩,⟨Z1507,Z6040,Z1507,Z1507⟩,⟨(R Z2593 u98 98),Z7673,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3295⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3602,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1013 u4 4) u52 52),Z4932,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R Z6775 u4 4) u52 52),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,Z2855⟩,⟨⟨(R Z402 u104 104),Z3886,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1194,Z5282,Z1194,Z1194⟩,⟨(R u44 Z2233 44),(R (R Z7060 u40 40) u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z2998⟩,⟨⟨Z660,Z4444,Z660,Z660⟩,⟨(R u91 Z1381 91),Z5725,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2429,(R (R Z7375 u40 40) u104 104),Z2429,Z2429⟩,Z3207⟩,⟨⟨(R u14 Z793 14),(R Z4773 u8 8),(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R Z1549 u78 78),(R (R Z6261 u40 40) u104 104),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2644,(R (R (R Z7773 u35 35) u40 40) u104 104),Z2644,Z2644⟩,Z3311⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3666,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1036,Z4988,Z1036,Z1036⟩,⟨Z1958,(R (R Z6878 u4 4) u52 52),Z1958,Z1958⟩,Z2894⟩,⟨⟨Z483,(R Z4036 u8 8),Z483,Z483⟩,⟨Z1233,Z5340,Z1233,Z1233⟩,⟨(R u101 Z2304 101),(R (R Z7180 u40 40) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u14 Z682 14),Z4520,(R u14 Z682 14),(R u14 Z682 14)⟩,⟨(R u27 Z1398 27),Z5798,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2454 44),(R (R (R Z7453 u35 35) u40 40) u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3258⟩,⟨⟨(R Z827 u78 78),(R Z4815 u8 8),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u91 Z1591 91),(R (R Z6461 u40 40) u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2698 u100 100),(R (R (R Z7813 u40 40) u52 52) u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3382⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3810,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u86 (R u85 Z1129 85) 86),Z5034,(R u86 (R u85 Z1129 85) 86),(R u86 (R u85 Z1129 85) 86)⟩,⟨Z2112,Z6927,Z2112,Z2112⟩,(R u121 Z2933 121)⟩,⟨⟨(R u27 Z531 27),Z4204,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5573,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2361,(R (R (R Z7257 u35 35) u40 40) u104 104),Z2361,Z2361⟩,(R u121 Z3150 121)⟩,⟨⟨Z733,Z4620,Z733,Z733⟩,⟨Z1447,(R (R Z5922 u40 40) u104 104),Z1447,Z1447⟩,⟨(R u34 Z2547 34),(R (R (R Z7531 u35 35) u40 40) u104 104),(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3275⟩,⟨⟨(R Z909 u22 22),(R Z4848 u8 8),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1635,(R (R Z6605 u40 40) u104 104),Z1635,Z1635⟩,Z2758,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z971 91),(R Z4899 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6684,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2829⟩,⟨⟨(R Z350 u69 69),Z3864,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1177 85),Z5239,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2220 u108 108),(R Z7004 u35 35),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 Z2955 57)⟩,⟨⟨Z608,Z4376,Z608,Z608⟩,⟨Z1354,Z5675,Z1354,Z1354⟩,⟨Z2411,Z7337,Z2411,Z2411⟩,Z3194⟩,⟨⟨Z770,Z4708,Z770,Z770⟩,⟨(R u14 Z1516 14),Z6080,(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨(R (R Z2618 u35 35) u52 52),(R (R Z7706 u40 40) u104 104),(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1021,Z4940,Z1021,Z1021⟩,⟨(R u101 Z1892 101),(R (R (R Z6821 u4 4) u40 40) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2859⟩,⟨⟨Z406,(R Z3984 u8 8),Z406,Z406⟩,⟨Z1208,Z5292,Z1208,Z1208⟩,⟨(R u44 (R u36 Z2237 36) 44),(R (R Z7120 u40 40) u104 104),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4460,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨(R u91 Z1385 91),Z5736,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2433,Z7385,Z2433,Z2433⟩,Z3211⟩,⟨⟨Z809,(R Z4780 u8 8),Z809,Z809⟩,⟨(R u27 Z1560 27),(R Z6277 u52 52),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2677,(R (R Z7791 u35 35) u52 52),Z2677,Z2677⟩,Z3315⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3745,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 (R u85 Z1072 85) 86),Z4995,(R u86 (R u85 Z1072 85) 86),(R u86 (R u85 Z1072 85) 86)⟩,⟨(R u101 Z1995 101),Z6906,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R Z2906 u104 104)⟩,⟨⟨Z500,Z4056,Z500,Z500⟩,⟨(R u86 Z1238 86),Z5358,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u101 Z2313 101),Z7191,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u14 Z686 14),Z4536,(R u14 Z686 14),(R u14 Z686 14)⟩,⟨(R u27 Z1403 27),Z5820,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2477,(R (R Z7462 u40 40) u104 104),Z2477,Z2477⟩,Z3263⟩,⟨⟨(R u1 Z833 1),(R Z4826 u8 8),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1598 91),(R (R Z6501 u40 40) u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2714 37),(R (R Z7817 u40 40) u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3390⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3816,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u86 Z1133 86),Z5040,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u44 (R u34 Z2132 34) 44),Z6935,(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u91 Z548 91),Z4228,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5595,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2376,(R (R (R Z7268 u40 40) u52 52) u104 104),Z2376,Z2376⟩,Z3170⟩,⟨⟨Z747,Z4640,Z747,Z747⟩,⟨Z1476,(R Z5962 u4 4),Z1476,Z1476⟩,⟨(R Z2563 u52 52),(R (R (R Z7542 u40 40) u52 52) u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3279⟩,⟨⟨(R u86 Z920 86),(R Z4857 u8 8),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1642,(R (R Z6609 u40 40) u104 104),Z1642,Z1642⟩,(R (R Z2778 u22 22) u38 38),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z980 91),(R Z4903 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R (R Z6723 u4 4) u40 40) u104 104),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,Z2834⟩,⟨⟨Z382,Z3874,Z382,Z382⟩,⟨Z1182,Z5245,Z1182,Z1182⟩,⟨(R u44 (R u36 Z2225 36) 44),(R (R Z7011 u40 40) u104 104),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z615 u108 108),Z4400,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1358,Z5684,Z1358,Z1358⟩,⟨Z2417,Z7347,Z2417,Z2417⟩,Z3198⟩,⟨⟨Z774,Z4724,Z774,Z774⟩,⟨(R u86 Z1528 86),Z6170,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2626,(R (R Z7710 u40 40) u104 104),Z2626,Z2626⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1028,Z4977,Z1028,Z1028⟩,⟨(R u101 Z1898 101),(R (R Z6850 u4 4) u35 35),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2874⟩,⟨⟨(R u65 Z443 65),(R Z4004 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1223 u22 22),Z5296,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u44 (R u36 Z2241 36) 44),(R (R (R Z7148 u40 40) u52 52) u104 104),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u14 Z674 14),Z4480,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R u91 Z1390 91),Z5748,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2438,Z7405,Z2438,Z2438⟩,Z3239⟩,⟨⟨Z813,(R Z4785 u8 8),Z813,Z813⟩,⟨(R u27 Z1570 27),(R (R Z6320 u40 40) u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2684,(R (R Z7805 u40 40) u104 104),Z2684,Z2684⟩,Z3339⟩⟩,⟨⟨⟨Z172,Z3763,Z172,Z172⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5000,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1999 101),(R Z6913 u52 52),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R Z2911 u104 104)⟩,⟨⟨(R Z507 u78 78),Z4088,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u86 Z1242 86),Z5509,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u101 Z2322 101),(R Z7198 u52 52),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z3123 57)⟩,⟨⟨(R u14 Z690 14),Z4552,(R u14 Z690 14),(R u14 Z690 14)⟩,⟨(R u91 Z1423 91),Z5851,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z7466 u40 40) u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3267⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4836 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1620,Z6512,Z1620,Z1620⟩,(R u101 (R u85 Z2736 85) 101),Z3437⟩⟩,⟨⟨⟨(R u86 Z285 86),Z3823,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u86 Z1137 86),Z5196,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6942 u52 52),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z557 91),Z4248,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1307,Z5607,Z1307,Z1307⟩,⟨(R Z2380 u78 78),(R Z7279 u52 52),(R Z2380 u78 78),(R Z2380 u78 78)⟩,Z3175⟩,⟨⟨Z753,Z4660,Z753,Z753⟩,⟨(R u85 Z1487 85),(R (R (R Z5997 u4 4) u40 40) u104 104),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2578,(R (R Z7635 u40 40) u104 104),Z2578,Z2578⟩,Z3283⟩,⟨⟨(R u86 Z926 86),(R Z4872 u8 8),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1647,(R (R (R Z6614 u40 40) u52 52) u104 104),Z1647,Z1647⟩,Z2790,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3589,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z990,Z4925,Z990,Z990⟩,⟨(R Z1815 u100 100),(R (R (R Z6756 u4 4) u40 40) u104 104),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2841⟩,⟨⟨Z390,Z3880,Z390,Z390⟩,⟨(R u85 Z1187 85),Z5253,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u44 Z2229 44),(R (R Z7015 u40 40) u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u14 Z621 14),Z4416,(R u14 Z621 14),(R u14 Z621 14)⟩,⟨(R u27 Z1377 27),Z5695,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2424,(R (R Z7371 u40 40) u104 104),Z2424,Z2424⟩,Z3202⟩,⟨⟨(R u14 Z778 14),(R Z4740 u8 8),(R u14 Z778 14),(R u14 Z778 14)⟩,⟨(R u86 Z1537 86),Z6233,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2636,Z7721,Z2636,Z2636⟩,Z3307⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3641,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1032,Z4984,Z1032,Z1032⟩,⟨(R u101 Z1939 101),(R (R (R (R Z6859 u4 4) u40 40) u52 52) u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2886⟩,⟨⟨(R u14 Z471 14),(R Z4024 u8 8),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u86 Z1228 86),Z5304,(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨(R u37 Z2278 37),Z7173,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3091⟩,⟨⟨(R u14 Z678 14),Z4500,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1394,Z5752,Z1394,Z1394⟩,⟨Z2445,(R (R Z7436 u40 40) u104 104),Z2445,Z2445⟩,Z3246⟩,⟨⟨Z823,(R Z4794 u8 8),Z823,Z823⟩,⟨(R u91 Z1584 91),(R (R Z6369 u40 40) u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2694 u100 100),(R (R Z7809 u40 40) u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3375⟩⟩,⟨⟨⟨Z184,Z3786,Z184,Z184⟩,⟨(R u86 (R u85 Z1125 85) 86),Z5026,(R u86 (R u85 Z1125 85) 86),(R u86 (R u85 Z1125 85) 86)⟩,⟨(R u121 Z2096 121),Z6921,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z511 u78 78),Z4108,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1246,Z5525,Z1246,Z1246⟩,⟨(R u14 Z2342 14),(R Z7239 u35 35),(R u14 Z2342 14),(R u14 Z2342 14)⟩,(R u121 Z3138 121)⟩,⟨⟨Z724,Z4604,Z724,Z724⟩,⟨(R u91 Z1427 91),Z5870,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2523 121),Z7477,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3271⟩,⟨⟨Z898,(R Z4844 u8 8),Z898,Z898⟩,⟨Z1626,(R (R (R Z6572 u35 35) u40 40) u104 104),Z1626,Z1626⟩,(R u101 (R u85 Z2745 85) 101),Z3456⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3830,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u86 Z1141 86),Z5204,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R (R Z2169 u98 98) u108 108),Z6976,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,Z2946⟩,⟨⟨(R u44 Z578 44),Z4272,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1330,Z5636,Z1330,Z1330⟩,⟨Z2389,(R Z7298 u35 35),Z2389,Z2389⟩,Z3182⟩,⟨⟨Z758,Z4672,Z758,Z758⟩,⟨Z1501,(R Z6005 u4 4),Z1501,Z1501⟩,⟨(R Z2588 u98 98),(R (R (R Z7663 u40 40) u52 52) u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3291⟩,⟨⟨Z933,(R Z4876 u8 8),Z933,Z933⟩,⟨Z1651,(R (R Z6620 u40 40) u104 104),Z1651,Z1651⟩,(R u86 Z2797 86),Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3564,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z964 91),(R Z4888 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1656,(R (R Z6626 u40 40) u104 104),Z1656,Z1656⟩,Z2815⟩,⟨⟨(R Z347 u69 69),Z3860,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1173,Z5231,Z1173,Z1173⟩,⟨Z2214,(R Z6988 u52 52),Z2214,Z2214⟩,(R u57 Z2951 57)⟩,⟨⟨Z602,Z4308,Z602,Z602⟩,⟨Z1350,Z5650,Z1350,Z1350⟩,⟨Z2404,(R (R Z7312 u40 40) u104 104),Z2404,Z2404⟩,Z3188⟩,⟨⟨Z764,Z4696,Z764,Z764⟩,⟨(R u14 Z1510 14),Z6060,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2594,Z7676,Z2594,Z2594⟩,Z3296⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3603,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R (R Z1014 u4 4) u52 52),Z4934,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u101 Z1889 101),(R (R (R Z6785 u4 4) u40 40) u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2856⟩,⟨⟨(R Z403 u104 104),Z3888,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1199,Z5283,Z1199,Z1199⟩,⟨(R u44 (R u36 Z2234 36) 44),(R (R Z7074 u40 40) u104 104),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z4448,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨(R u91 Z1382 91),Z5729,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2430,(R (R Z7376 u40 40) u104 104),Z2430,Z2430⟩,Z3208⟩,⟨⟨Z796,(R Z4775 u8 8),Z796,Z796⟩,⟨(R u27 Z1554 27),(R (R Z6262 u40 40) u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2646,(R (R (R Z7774 u35 35) u40 40) u104 104),Z2646,Z2646⟩,Z3312⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3668,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1037,Z4989,Z1037,Z1037⟩,⟨(R u37 Z1972 37),(R (R Z6893 u40 40) u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2896⟩,⟨⟨Z488,(R Z4040 u8 8),Z488,Z488⟩,⟨Z1234,Z5349,Z1234,Z1234⟩,⟨(R u101 Z2307 101),Z7182,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u14 Z683 14),Z4524,(R u14 Z683 14),(R u14 Z683 14)⟩,⟨(R u27 Z1399 27),Z5799,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2464,(R Z7455 u35 35),Z2464,Z2464⟩,Z3259⟩,⟨⟨Z828,(R Z4819 u8 8),Z828,Z828⟩,⟨(R u91 Z1592 91),(R (R Z6462 u40 40) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2699 u100 100),(R (R (R Z7814 u40 40) u52 52) u104 104),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3384⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3811,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u86 (R u85 Z1130 85) 86),Z5036,(R u86 (R u85 Z1130 85) 86),(R u86 (R u85 Z1130 85) 86)⟩,⟨Z2117,(R Z6928 u52 52),Z2117,Z2117⟩,(R u121 Z2934 121)⟩,⟨⟨(R u91 Z541 91),Z4212,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5589,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2366,(R Z7259 u35 35),Z2366,Z2366⟩,Z3155⟩,⟨⟨Z739,Z4624,Z739,Z739⟩,⟨(R Z1469 u21 21),Z5930,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u34 Z2551 34),(R Z7537 u35 35),(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3276⟩,⟨⟨Z911,(R Z4852 u8 8),Z911,Z911⟩,⟨Z1636,(R (R Z6606 u40 40) u104 104),Z1636,Z1636⟩,Z2764,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z973 91),(R Z4900 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6696 u52 52),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2830⟩,⟨⟨(R Z352 u69 69),Z3866,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1178 85),Z5240,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2221 u108 108),(R (R Z7005 u35 35) u52 52),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 Z2956 57)⟩,⟨⟨Z612,Z4380,Z612,Z612⟩,⟨Z1355,Z5677,Z1355,Z1355⟩,⟨Z2414,Z7338,Z2414,Z2414⟩,Z3195⟩,⟨⟨Z771,Z4712,Z771,Z771⟩,⟨(R u14 Z1519 14),(R (R Z6137 u40 40) u104 104),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R (R Z2619 u35 35) u52 52),(R (R Z7707 u40 40) u104 104),(R (R Z2619 u35 35) u52 52),(R (R Z2619 u35 35) u52 52)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1022,Z4945,Z1022,Z1022⟩,⟨(R u101 Z1894 101),(R (R Z6830 u4 4) u35 35),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2861⟩,⟨⟨(R u65 Z434 65),(R Z3988 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1210,Z5293,Z1210,Z1210⟩,⟨(R u44 (R u36 Z2238 36) 44),(R (R (R Z7137 u35 35) u40 40) u104 104),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z670 u69 69),Z4464,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1387 91),Z5737,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2434,Z7386,Z2434,Z2434⟩,Z3219⟩,⟨⟨Z810,(R Z4781 u8 8),Z810,Z810⟩,⟨(R u27 Z1564 27),(R (R Z6317 u40 40) u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2678,(R (R Z7792 u35 35) u52 52),Z2678,Z2678⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3746,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 (R u85 Z1073 85) 86),Z4996,(R u86 (R u85 Z1073 85) 86),(R u86 (R u85 Z1073 85) 86)⟩,⟨(R u101 Z1996 101),(R Z6908 u35 35),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R Z2908 u104 104)⟩,⟨⟨Z501,Z4072,Z501,Z501⟩,⟨(R u86 Z1239 86),Z5360,(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨(R u101 Z2316 101),(R Z7193 u35 35),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u14 Z687 14),Z4540,(R u14 Z687 14),(R u14 Z687 14)⟩,⟨(R u27 Z1404 27),Z5841,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z7463 u40 40) u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3264⟩,⟨⟨(R u65 Z859 65),(R Z4827 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1606,(R (R Z6502 u40 40) u104 104),Z1606,Z1606⟩,(R u101 Z2729 101),Z3415⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3817,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u86 Z1134 86),Z5049,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u34 Z2135 34),(R Z6937 u35 35),(R u34 Z2135 34),(R u34 Z2135 34)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z550 91),Z4232,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5596,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2377 u78 78),(R (R Z7269 u40 40) u104 104),(R Z2377 u78 78),(R Z2377 u78 78)⟩,Z3172⟩,⟨⟨Z749,Z4644,Z749,Z749⟩,⟨Z1477,(R Z5966 u4 4),Z1477,Z1477⟩,⟨Z2568,(R (R Z7543 u40 40) u104 104),Z2568,Z2568⟩,Z3280⟩,⟨⟨(R u86 Z921 86),(R Z4858 u8 8),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1644,(R (R Z6610 u40 40) u104 104),Z1644,Z1644⟩,(R (R Z2779 u22 22) u38 38),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3577,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z982 91),Z4921,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1812 u100 100),(R (R Z6727 u4 4) u52 52),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2837⟩,⟨⟨Z384,Z3875,Z384,Z384⟩,⟨Z1183,Z5249,Z1183,Z1183⟩,⟨(R u44 Z2226 44),(R (R (R Z7012 u40 40) u52 52) u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z616 u108 108),Z4404,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1363 27),Z5687,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2418,(R Z7349 u52 52),Z2418,Z2418⟩,Z3199⟩,⟨⟨Z775,Z4728,Z775,Z775⟩,⟨(R u86 Z1531 86),(R (R Z6201 u40 40) u104 104),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2627,(R (R Z7711 u40 40) u104 104),Z2627,Z2627⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1029,Z4979,Z1029,Z1029⟩,⟨(R u101 Z1899 101),(R (R (R Z6852 u4 4) u35 35) u52 52),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R (R Z2880 u40 40) u52 52)⟩,⟨⟨(R u65 Z450 65),(R Z4008 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1224 u8 8) u22 22),Z5297,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u44 Z2242 44),(R (R Z7149 u40 40) u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3052⟩,⟨⟨(R u14 Z675 14),Z4484,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u91 Z1391 91),Z5749,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2439,(R Z7425 u35 35),Z2439,Z2439⟩,Z3240⟩,⟨⟨Z820,(R Z4787 u8 8),Z820,Z820⟩,⟨(R u27 Z1571 27),Z6325,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2686,(R (R Z7806 u40 40) u104 104),Z2686,Z2686⟩,Z3341⟩⟩,⟨⟨⟨Z175,Z3780,Z175,Z175⟩,⟨(R u86 (R u85 Z1122 85) 86),Z5003,(R u86 (R u85 Z1122 85) 86),(R u86 (R u85 Z1122 85) 86)⟩,⟨(R u101 Z2000 101),Z6916,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2915 57)⟩,⟨⟨(R Z508 u78 78),Z4092,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u86 Z1243 86),Z5514,(R u86 Z1243 86),(R u86 Z1243 86)⟩,⟨Z2329,(R (R Z7207 u40 40) u104 104),Z2329,Z2329⟩,(R u121 Z3132 121)⟩,⟨⟨(R u14 Z691 14),Z4592,(R u14 Z691 14),(R u14 Z691 14)⟩,⟨(R u91 Z1424 91),Z5852,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u57 Z2490 57),(R (R Z7467 u40 40) u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3268⟩,⟨⟨(R u65 Z872 65),(R Z4838 u8 8),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1621,(R (R (R Z6569 u35 35) u40 40) u104 104),Z1621,Z1621⟩,(R u101 Z2738 101),Z3441⟩⟩,⟨⟨⟨(R u86 Z289 86),Z3824,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u86 Z1138 86),Z5197,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6943,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u91 Z558 91),Z4252,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1324,Z5621,Z1324,Z1324⟩,⟨(R Z2381 u78 78),Z7280,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3178⟩,⟨⟨Z754,Z4664,Z754,Z754⟩,⟨(R u85 Z1493 85),(R (R (R Z5998 u4 4) u40 40) u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2580,(R (R (R Z7652 u35 35) u40 40) u104 104),Z2580,Z2580⟩,Z3284⟩,⟨⟨(R u86 Z927 86),(R Z4873 u8 8),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1648,(R (R (R Z6615 u40 40) u52 52) u104 104),Z1648,Z1648⟩,(R u86 Z2792 86),Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3593,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1000,Z4928,Z1000,Z1000⟩,⟨Z1817,(R (R Z6760 u4 4) u52 52),Z1817,Z1817⟩,Z2850⟩,⟨⟨Z391,Z3881,Z391,Z391⟩,⟨(R u85 Z1188 85),Z5255,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 Z2230 44),Z7022,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u14 Z622 14),Z4424,(R u14 Z622 14),(R u14 Z622 14)⟩,⟨(R u91 Z1378 91),Z5699,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2425,(R (R Z7372 u40 40) u104 104),Z2425,Z2425⟩,Z3203⟩,⟨⟨(R u14 Z780 14),(R Z4742 u8 8),(R u14 Z780 14),(R u14 Z780 14)⟩,⟨Z1539,Z6237,Z1539,Z1539⟩,⟨Z2639,(R (R (R Z7770 u35 35) u40 40) u104 104),Z2639,Z2639⟩,Z3308⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3661,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1033,Z4985,Z1033,Z1033⟩,⟨(R u101 Z1940 101),(R (R (R Z6860 u4 4) u40 40) u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2887⟩,⟨⟨(R u14 Z472 14),(R Z4028 u8 8),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u86 Z1229 86),Z5310,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R u37 Z2281 37),Z7174,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3096⟩,⟨⟨(R u14 Z679 14),Z4504,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨(R u27 Z1395 27),Z5789,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2447 44),Z7438,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3247⟩,⟨⟨(R Z824 u78 78),(R Z4795 u8 8),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u91 Z1585 91),(R (R Z6370 u40 40) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2695,(R (R Z7810 u40 40) u104 104),Z2695,Z2695⟩,Z3376⟩⟩,⟨⟨⟨Z188,Z3787,Z188,Z188⟩,⟨(R u86 (R u85 Z1126 85) 86),Z5029,(R u86 (R u85 Z1126 85) 86),(R u86 (R u85 Z1126 85) 86)⟩,⟨(R u121 Z2100 121),(R Z6923 u35 35),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2930 121)⟩,⟨⟨Z512,Z4112,Z512,Z512⟩,⟨Z1247,Z5526,Z1247,Z1247⟩,⟨(R u14 Z2345 14),(R (R Z7240 u40 40) u104 104),(R u14 Z2345 14),(R u14 Z2345 14)⟩,(R u121 Z3142 121)⟩,⟨⟨Z726,Z4608,Z726,Z726⟩,⟨(R u91 Z1428 91),Z5871,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2529 121),(R (R Z7504 u40 40) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3272⟩,⟨⟨(R Z904 u22 22),(R Z4845 u8 8),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1627,(R Z6577 u35 35),Z1627,Z1627⟩,(R u101 (R u85 Z2746 85) 101),Z3458⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3835,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u86 Z1147 86),Z5205,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z2170,Z6977,Z2170,Z2170⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z586 u4 4),Z4280,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1331,Z5639,Z1331,Z1331⟩,⟨Z2392,(R (R Z7299 u40 40) u104 104),Z2392,Z2392⟩,Z3183⟩,⟨⟨Z759,Z4680,Z759,Z759⟩,⟨(R u14 Z1503 14),(R Z6008 u4 4),(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R Z2590 u98 98),(R (R Z7664 u40 40) u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3292⟩,⟨⟨Z936,(R Z4882 u8 8),Z936,Z936⟩,⟨Z1652,(R (R Z6621 u40 40) u104 104),Z1652,Z1652⟩,Z2800,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3566,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u91 Z967 91),(R Z4891 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1657,(R (R Z6627 u40 40) u104 104),Z1657,Z1657⟩,Z2824⟩,⟨⟨(R Z348 u69 69),Z3861,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1175 85),Z5232,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2217 u108 108),(R (R (R Z7001 u35 35) u40 40) u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z2952 57)⟩,⟨⟨Z603,Z4312,Z603,Z603⟩,⟨Z1352,Z5659,Z1352,Z1352⟩,⟨Z2406,Z7314,Z2406,Z2406⟩,Z3192⟩,⟨⟨Z765,Z4700,Z765,Z765⟩,⟨(R u14 Z1512 14),(R (R Z6070 u40 40) u104 104),(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R (R Z2615 u35 35) u52 52),(R (R (R Z7697 u35 35) u40 40) u104 104),(R (R Z2615 u35 35) u52 52),(R (R Z2615 u35 35) u52 52)⟩,Z3297⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3613,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1018,Z4935,Z1018,Z1018⟩,⟨(R u101 Z1890 101),(R (R Z6797 u4 4) u35 35),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2857⟩,⟨⟨(R Z404 u104 104),Z3890,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1201,Z5285,Z1201,Z1201⟩,⟨(R u44 Z2235 44),(R (R Z7087 u40 40) u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z4452,(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨(R u91 Z1383 91),Z5734,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2431,Z7383,Z2431,Z2431⟩,Z3209⟩,⟨⟨(R Z802 u8 8),(R Z4776 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1558 27),Z6269,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2674,(R (R (R Z7775 u35 35) u40 40) u104 104),Z2674,Z2674⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3670,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u86 (R u85 Z1069 85) 86),Z4993,(R u86 (R u85 Z1069 85) 86),(R u86 (R u85 Z1069 85) 86)⟩,⟨(R u37 Z1973 37),Z6901,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2898⟩,⟨⟨Z489,(R Z4044 u8 8),Z489,Z489⟩,⟨Z1235,Z5354,Z1235,Z1235⟩,⟨(R u101 Z2310 101),Z7185,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u14 Z684 14),Z4528,(R u14 Z684 14),(R u14 Z684 14)⟩,⟨(R u27 Z1400 27),Z5800,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2465,(R (R Z7457 u35 35) u52 52),Z2465,Z2465⟩,Z3260⟩,⟨⟨(R Z829 u78 78),(R Z4822 u8 8),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u91 Z1596 91),(R (R Z6464 u40 40) u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2700,(R (R Z7815 u40 40) u104 104),Z2700,Z2700⟩,Z3386⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3813,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u86 (R u85 Z1131 85) 86),Z5038,(R u86 (R u85 Z1131 85) 86),(R u86 (R u85 Z1131 85) 86)⟩,⟨(R u44 (R u34 Z2128 34) 44),Z6929,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u91 Z544 91),Z4220,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5591,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2367,(R (R Z7266 u40 40) u104 104),Z2367,Z2367⟩,Z3158⟩,⟨⟨Z742,Z4628,Z742,Z742⟩,⟨Z1470,(R Z5938 u52 52),Z1470,Z1470⟩,⟨(R u34 Z2558 34),(R (R Z7540 u40 40) u104 104),(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3277⟩,⟨⟨(R u86 Z914 86),(R Z4855 u8 8),(R u86 Z914 86),(R u86 Z914 86)⟩,⟨Z1640,(R (R Z6607 u40 40) u104 104),Z1640,Z1640⟩,(R (R Z2776 u22 22) u38 38),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z977 91),(R Z4901 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6716 u4 4),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2831⟩,⟨⟨Z380,Z3868,Z380,Z380⟩,⟨Z1180,Z5241,Z1180,Z1180⟩,⟨Z2222,(R Z7006 u35 35),Z2222,Z2222⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z613 u108 108),Z4388,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1356,Z5678,Z1356,Z1356⟩,⟨Z2415,(R Z7344 u35 35),Z2415,Z2415⟩,Z3196⟩,⟨⟨Z772,Z4716,Z772,Z772⟩,⟨(R Z1522 u22 22),(R (R Z6138 u40 40) u104 104),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2621,(R (R (R Z7708 u40 40) u52 52) u104 104),Z2621,Z2621⟩,Z3301⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,Z4947,Z1025,Z1025⟩,⟨(R u101 Z1895 101),(R (R (R Z6831 u4 4) u40 40) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2863⟩,⟨⟨(R u65 Z437 65),(R Z3996 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1219,Z5294,Z1219,Z1219⟩,⟨(R u44 Z2239 44),(R (R Z7146 u40 40) u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u14 Z672 14),Z4468,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u91 Z1388 91),Z5739,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2435,(R Z7402 u35 35),Z2435,Z2435⟩,Z3233⟩,⟨⟨Z811,(R Z4782 u8 8),Z811,Z811⟩,⟨(R u27 Z1565 27),(R (R Z6318 u40 40) u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2680,(R (R Z7803 u40 40) u104 104),Z2680,Z2680⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3750,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 (R u85 Z1077 85) 86),Z4997,(R u86 (R u85 Z1077 85) 86),(R u86 (R u85 Z1077 85) 86)⟩,⟨(R u101 Z1997 101),(R (R Z6909 u40 40) u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R Z2909 u104 104)⟩,⟨⟨Z505,Z4076,Z505,Z505⟩,⟨(R u86 Z1240 86),Z5398,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u101 Z2317 101),(R (R Z7194 u40 40) u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u14 Z688 14),Z4544,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u91 Z1421 91),Z5849,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2485 u104 104),(R (R (R Z7464 u40 40) u52 52) u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3265⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4831 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1614,(R (R Z6503 u40 40) u104 104),Z1614,Z1614⟩,(R u101 Z2732 101),Z3432⟩⟩,⟨⟨⟨Z247,Z3818,Z247,Z247⟩,⟨(R u86 Z1135 86),Z5051,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z2150,(R (R Z6938 u40 40) u104 104),Z2150,Z2150⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z554 91),Z4240,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5599,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2378 u78 78),(R (R Z7270 u40 40) u104 104),(R Z2378 u78 78),(R Z2378 u78 78)⟩,Z3173⟩,⟨⟨Z751,Z4648,Z751,Z751⟩,⟨(R u85 Z1481 85),(R Z5986 u4 4),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2571,(R (R Z7544 u40 40) u104 104),Z2571,Z2571⟩,Z3281⟩,⟨⟨(R u86 Z922 86),(R Z4869 u8 8),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1645,(R (R Z6611 u40 40) u104 104),Z1645,Z1645⟩,(R u86 Z2783 86),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3578,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,Z4923,Z985,Z985⟩,⟨(R Z1813 u100 100),(R Z6729 u4 4),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2839⟩,⟨⟨Z385,Z3876,Z385,Z385⟩,⟨Z1184,Z5251,Z1184,Z1184⟩,⟨(R u44 Z2227 44),(R (R Z7013 u40 40) u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z617 u108 108),Z4408,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1371 27),Z5688,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2420,(R (R (R Z7362 u35 35) u40 40) u104 104),Z2420,Z2420⟩,Z3200⟩,⟨⟨Z776,Z4732,Z776,Z776⟩,⟨Z1533,(R (R Z6202 u40 40) u104 104),Z1533,Z1533⟩,⟨Z2630,(R Z7719 u52 52),Z2630,Z2630⟩,Z3305⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3637,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1030,Z4980,Z1030,Z1030⟩,⟨(R u101 Z1901 101),(R (R (R Z6857 u4 4) u40 40) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2881 u52 52)⟩,⟨⟨Z455,(R Z4016 u8 8),Z455,Z455⟩,⟨(R (R Z1225 u8 8) u22 22),Z5299,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u44 (R u36 Z2243 36) 44),(R (R Z7150 u40 40) u104 104),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u14 Z676 14),Z4488,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u91 Z1392 91),Z5750,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2441 44),(R (R Z7426 u40 40) u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3241⟩,⟨⟨Z821,(R Z4788 u8 8),Z821,Z821⟩,⟨(R u27 Z1572 27),Z6332,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2688,(R (R Z7807 u40 40) u104 104),Z2688,Z2688⟩,Z3372⟩⟩,⟨⟨⟨Z179,Z3783,Z179,Z179⟩,⟨(R u86 (R u85 Z1123 85) 86),Z5021,(R u86 (R u85 Z1123 85) 86),(R u86 (R u85 Z1123 85) 86)⟩,⟨(R Z2009 u104 104),Z6917,(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u57 Z2923 57)⟩,⟨⟨Z509,Z4096,Z509,Z509⟩,⟨Z1244,Z5516,Z1244,Z1244⟩,⟨(R u14 Z2339 14),(R (R Z7230 u40 40) u104 104),(R u14 Z2339 14),(R u14 Z2339 14)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u14 Z694 14),Z4596,(R u14 Z694 14),(R u14 Z694 14)⟩,⟨(R u91 Z1425 91),Z5857,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u57 Z2499 57),(R Z7475 u52 52),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3269⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4840 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1622,(R (R (R Z6570 u35 35) u40 40) u104 104),Z1622,Z1622⟩,(R u101 Z2740 101),Z3451⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z3825,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R u86 Z1139 86),Z5199,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z6951 u40 40) u104 104),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R u121 Z2944 121)⟩,⟨⟨Z560,Z4264,Z560,Z560⟩,⟨Z1328,Z5633,Z1328,Z1328⟩,⟨Z2382,Z7282,Z2382,Z2382⟩,Z3180⟩,⟨⟨Z755,Z4665,Z755,Z755⟩,⟨Z1496,(R (R (R Z5999 u4 4) u40 40) u104 104),Z1496,Z1496⟩,⟨Z2582,(R (R Z7661 u40 40) u104 104),Z2582,Z2582⟩,Z3285⟩,⟨⟨(R u86 Z928 86),(R Z4874 u8 8),(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1649,(R (R (R Z6616 u40 40) u52 52) u104 104),Z1649,Z1649⟩,(R u86 Z2794 86),Z3515⟩⟩⟩,⟨⟨⟨⟨Z35,Z3595,Z35,Z35⟩,⟨(R Z1010 u4 4),Z4930,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u37 Z1880 37),(R (R (R Z6771 u4 4) u40 40) u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2853⟩,⟨⟨Z393,Z3882,Z393,Z393⟩,⟨(R u85 Z1189 85),Z5261,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 (R u36 Z2231 36) 44),Z7026,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,(R u121 Z2981 121)⟩,⟨⟨Z644,Z4428,Z644,Z644⟩,⟨(R u91 Z1379 91),Z5705,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2427,(R (R (R Z7373 u40 40) u52 52) u104 104),Z2427,Z2427⟩,Z3204⟩,⟨⟨(R u14 Z781 14),(R Z4768 u8 8),(R u14 Z781 14),(R u14 Z781 14)⟩,⟨(R u86 Z1541 86),Z6250,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2641,(R (R (R Z7771 u35 35) u40 40) u104 104),Z2641,Z2641⟩,Z3309⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3663,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1034,Z4986,Z1034,Z1034⟩,⟨(R u101 Z1941 101),(R (R (R Z6861 u4 4) u40 40) u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2890⟩,⟨⟨Z475,(R Z4032 u8 8),Z475,Z475⟩,⟨(R u86 Z1230 86),Z5327,(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨(R u37 Z2285 37),Z7177,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u14 Z680 14),Z4508,(R u14 Z680 14),(R u14 Z680 14)⟩,⟨(R u27 Z1396 27),Z5793,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2448 44),(R Z7440 u52 52),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3251⟩,⟨⟨(R Z825 u78 78),(R Z4797 u8 8),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u91 Z1586 91),(R (R Z6371 u40 40) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2696 u100 100),(R (R Z7811 u40 40) u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3378⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3789,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u86 (R u85 Z1127 85) 86),Z5030,(R u86 (R u85 Z1127 85) 86),(R u86 (R u85 Z1127 85) 86)⟩,⟨(R u121 Z2102 121),(R (R Z6924 u40 40) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u27 Z518 27),Z4116,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1252,Z5527,Z1252,Z1252⟩,⟨(R u14 Z2348 14),Z7242,(R u14 Z2348 14),(R u14 Z2348 14)⟩,(R u121 Z3143 121)⟩,⟨⟨Z728,Z4612,Z728,Z728⟩,⟨(R u91 Z1429 91),Z5872,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2537,(R (R Z7514 u40 40) u104 104),Z2537,Z2537⟩,Z3273⟩,⟨⟨(R Z906 u22 22),(R Z4846 u8 8),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1628,(R (R Z6585 u35 35) u52 52),Z1628,Z1628⟩,Z2753,Z3460⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3854,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1148,Z5224,Z1148,Z1148⟩,⟨Z2207,(R Z6983 u35 35),Z2207,Z2207⟩,(R u57 Z2948 57)⟩,⟨⟨Z592,Z4292,Z592,Z592⟩,⟨Z1332,Z5644,Z1332,Z1332⟩,⟨Z2398,Z7301,Z2398,Z2398⟩,Z3184⟩,⟨⟨Z760,Z4684,Z760,Z760⟩,⟨Z1504,(R (R Z6013 u4 4) u52 52),Z1504,Z1504⟩,⟨(R Z2591 u98 98),(R (R Z7665 u40 40) u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3293⟩,⟨⟨(R u27 Z941 27),(R Z4885 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1653,(R (R Z6622 u40 40) u104 104),Z1653,Z1653⟩,Z2806,Z3550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30252 ok30252)
