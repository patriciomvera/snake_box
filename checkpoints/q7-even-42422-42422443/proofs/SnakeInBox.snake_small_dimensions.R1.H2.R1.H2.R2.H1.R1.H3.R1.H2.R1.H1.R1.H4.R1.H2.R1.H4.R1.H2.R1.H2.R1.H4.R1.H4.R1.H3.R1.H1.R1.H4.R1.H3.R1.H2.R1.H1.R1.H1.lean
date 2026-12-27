import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s27349 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 57349) (lf 57349)) (node (lf 128104447402149) (lf 900815587817930796) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695823) (lf 8707655914397899292686) (lf 1695823) (lf 1695823)) (lf 7315742819)) (node (node (lf 927837191354310790) (lf 3424627) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 434227) (lf 1466448) (lf 434227) (lf 434227)) (node (lf 15101239449) (lf 1071978764487606352) (lf 15101239449) (lf 15101239449)) (lf 62129856716849)) (node (node (lf 102815008792731) (lf 109964249595948) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980123835) (lf 122055186694156) (lf 16980123835) (lf 16980123835)) (lf 122610245099679) (lf 1693419988264484920)) (node (node (lf 8191210140627843072142) (lf 1135033563021803622) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 97926681115943859833552900) (lf 108863462883376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 9003074085041038983332) (lf 141304224751857))) (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (node (lf 128655344124066) (lf 1117024657037197356) (lf 128655344124066) (lf 128655344124066)) (node (lf 16040714383) (lf 882790194729222170) (lf 16040714383) (lf 16040714383)) (lf 68726792478765)) (node (node (lf 14161191059) (lf 3539325) (lf 14161191059) (lf 14161191059)) (node (lf 466967) (lf 1112496869495832588) (lf 466967) (lf 466967)) (lf 6376087635) (lf 1153054011731837160)) (node (node (lf 18143888187405) (lf 1116999921649516590) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523358271) (lf 129751902421006) (lf 8523358271) (lf 8523358271)) (lf 15101321437) (lf 16980598971)) (node (node (lf 8265006124671624773784) (lf 9150341751067296202780) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 7896134315035445444742) (lf 13288210502) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9076843046387410583718) (lf 3514795))) (node (node (node (lf 13221601413) (lf 3277149) (lf 13221601413) (lf 13221601413)) (node (lf 131403519221903) (lf 9150611991234194735176) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327672045637) (lf 7231916400593078714404) (lf 64327672045637) (lf 64327672045637)) (lf 1080994218402152652)) (node (node (lf 7822230218758660702340) (lf 107212853051420) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543157) (lf 98417297195044) (lf 4362543157) (lf 4362543157)) (lf 53332555816989) (lf 1859795)) (node (node (lf 121506840682645) (lf 1144021520219095098) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581121) (lf 96767358402586) (lf 1581121) (lf 1581121)) (lf 15504007331) (lf 141304224719069)) (node (node (lf 55528894341157) (lf 6862999535715749363752) (lf 55528894341157) (lf 55528894341157)) (node (lf 876623) (lf 130856648556636) (lf 876623) (lf 876623)) (lf 66527500738633) (lf 3277077))) (node (node (node (lf 1155085) (lf 3228009) (lf 1155085) (lf 1155085)) (node (lf 4362477613) (lf 12013649934) (lf 4362477613) (lf 4362477613)) (node (lf 134705007206597) (lf 990888681219424304) (lf 134705007206597) (lf 134705007206597)) (lf 140203907735727)) (node (node (lf 1261038683667218452) (lf 864783491928686632) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12416524441) (lf 127555362160720) (lf 12416524441) (lf 12416524441)) (lf 9298167940976811344076) (lf 16980549845)) (node (node (lf 105014166282395) (lf 1135017070347386952) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115288670369) (lf 122056528871456) (lf 106115288670369) (lf 106115288670369)) (lf 125909316706469) (lf 141304358756543)) (node (node (lf 6912598055) (lf 8486403086197690269736) (lf 6912598055) (lf 6912598055)) (node (lf 5436448837) (lf 6493947545257412608012) (lf 5436448837) (lf 5436448837)) (lf 136904835915977) (lf 3326245)))) (node (node (node (node (lf 90119) (lf 3522881) (lf 90119) (lf 90119)) (node (lf 128105521160357) (lf 900825483422728236) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436465167) (lf 1044913185855504398) (lf 5436465167) (lf 5436465167)) (lf 16040960235)) (node (node (lf 3288604687) (lf 3375481) (lf 3288604687) (lf 3288604687)) (node (lf 1466531) (lf 16577708126) (lf 1466531) (lf 1466531)) (lf 15101141145) (lf 13577312605488510992432)) (node (node (lf 837756402579759250) (lf 125357412614188) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953493661) (lf 17181016076) (lf 12953493661) (lf 12953493661)) (lf 8265145767599913156766) (lf 141303956185273)) (node (node (lf 4362346527) (lf 1144046259834699888) (lf 4362346527) (lf 4362346527)) (node (lf 8412670172896167502018) (lf 127555160834096) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 61029808365639) (lf 141303956250817))) (node (node (node (lf 1597587) (lf 3293515) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 8412616113201252728878) (lf 59926403915789) (lf 59926403915789)) (node (lf 7584096337) (lf 8191345245313766752282) (lf 7584096337) (lf 7584096337)) (lf 68726792429613)) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515699) (lf 98416223453204) (lf 1515699) (lf 1515699)) (lf 14967087323) (lf 1153054011597586608)) (node (node (lf 88521223397525) (lf 878307492533633076) (lf 88521223397525) (lf 88521223397525)) (node (lf 8523341871) (lf 87970862596116) (lf 8523341871) (lf 8523341871)) (lf 15101321377) (lf 16846250171)) (node (node (lf 1335331) (lf 1026906483658686492) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 129755660517446) (lf 44535120453701) (lf 44535120453701)) (lf 62129454243941) (lf 3195149))) (node (node (node (lf 1105927) (lf 3277151) (lf 1105927) (lf 1105927)) (node (lf 16040583343) (lf 9150666034429723279432) (lf 16040583343) (lf 16040583343)) (node (lf 14832804051) (lf 1044925280483409956) (lf 14832804051) (lf 14832804051)) (lf 1957999)) (node (node (lf 5838675991) (lf 1080971123422527516) (lf 5838675991) (lf 5838675991)) (node (lf 4362543145) (lf 1112496871911751728) (lf 4362543145) (lf 4362543145)) (lf 68725987057749) (lf 8389599349)) (node (node (lf 10537312397) (lf 1035935129564659776) (lf 10537312397) (lf 10537312397)) (node (lf 11806208975238511067168) (lf 120956614574106) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 59930430971973) (lf 17249050845)) (node (node (lf 125905424130211) (lf 9297969753449839362088) (lf 125905424130211) (lf 125905424130211)) (node (lf 1695949) (lf 130856782774366) (lf 1695949) (lf 1695949)) (lf 66528037642281) (lf 3424537))) (node (node (node (lf 112160656171140) (lf 3244397) (lf 112160656171140) (lf 112160656171140)) (node (lf 7583703081) (lf 16577151002) (lf 7583703081) (lf 7583703081)) (node (lf 14967038163) (lf 1071953475720052784) (lf 14967038163) (lf 14967038163)) (lf 9372026984762366017742)) (node (node (lf 10268893333) (lf 1008913530189774888) (lf 10268893333) (lf 10268893333)) (node (lf 11585104751532957909018) (lf 1071984266676387944) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 9298154428528259072156) (lf 16443416757)) (node (node (lf 105014166282383) (lf 1135024766928781398) (lf 105014166282383) (lf 105014166282383)) (node (lf 565315) (lf 17181179936) (lf 565315) (lf 565315)) (lf 134705812644037) (lf 9445881521099734106302)) (node (node (lf 15503515811) (lf 8855446054063609479208) (lf 15503515811) (lf 15503515811)) (node (lf 6241755205) (lf 7305703363693911605260) (lf 6241755205) (lf 6241755205)) (lf 136904835899561) (lf 3457327)))) (node (node (node (node (lf 286739) (lf 3227973) (lf 286739) (lf 286739)) (node (lf 1044931881915957412) (lf 1035937872303685676) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7449862223) (lf 720657309608706068) (lf 7449862223) (lf 7449862223)) (lf 16040943843)) (node (node (lf 5436088333) (lf 3473785) (lf 5436088333) (lf 5436088333)) (node (lf 11363716797751741530132) (lf 16577822828) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 1117010369560772760) (lf 132507192107185)) (node (node (lf 981886983952621714) (lf 138551552344108) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 138551351525556) (lf 90169483231246) (lf 138551351525556) (lf 138551351525556)) (lf 9371950412022486253726) (lf 2056315)) (node (node (lf 6509830169) (lf 702645107706527768) (lf 6509830169) (lf 6509830169)) (node (lf 8412670172895966150788) (lf 108864805060676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407277777095) (lf 9482770506747171569856))) (node (node (node (lf 1409392645) (lf 3244369) (lf 1409392645) (lf 1409392645)) (node (lf 11879702695) (lf 8265042170506912530496) (lf 11879702695) (lf 11879702695)) (node (lf 14430150867) (lf 882793493264105504) (lf 14430150867) (lf 14430150867)) (lf 110016824881924623630434348)) (node (node (lf 83418980732527781374738436) (lf 878300893584719896) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2023609) (lf 135800021450778) (lf 2023609) (lf 2023609)) (lf 14967070931) (lf 2056437)) (node (node (lf 86322065875085) (lf 1035935128759353396) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575583) (lf 108861583835156) (lf 12953575583) (lf 12953575583)) (lf 141302345474209) (lf 68727329366109)) (node (node (lf 15235063971) (lf 8855446047466539712540) (lf 15235063971) (lf 15235063971)) (node (lf 13490512069) (lf 14898937936) (lf 13490512069) (lf 13490512069)) (lf 62129454243913) (lf 3326221))) (node (node (node (lf 10134610055) (lf 3490145) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959783715618958) (lf 9150666050922397696102) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510330785941) (lf 7305793455477668479024) (lf 121510330785941) (lf 121510330785941)) (lf 69826572574767)) (node (node (lf 10671546515) (lf 878297595452440606) (lf 10671546515) (lf 10671546515)) (node (lf 8120639529) (lf 1062947930162167856) (lf 8120639529) (lf 8120639529)) (lf 105181121531399715726983244) (lf 8389566565)) (node (node (lf 8117288054694580748428) (lf 1116999922857476160) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691323553) (lf 130852219371546) (lf 106115691323553) (lf 106115691323553)) (lf 64328745918501) (lf 9445872513900345131228)) (node (node (lf 1026919682362613922) (lf 9150422822457658785832) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1695939) (lf 17181769832) (lf 1695939) (lf 1695939)) (lf 108807456308923179341512744) (lf 3195163))) (node (node (node (lf 1171471) (lf 3211631) (lf 1171471) (lf 1171471)) (node (lf 132503030849705) (lf 12013928496) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430036119) (lf 1071964470836330564) (lf 14430036119) (lf 14430036119)) (lf 9372026984762097385646)) (node (node (lf 12416393365) (lf 1116985074618007563) (lf 12416393365) (lf 12416393365)) (node (lf 16845889723) (lf 84671790792716) (lf 16845889723) (lf 16845889723)) (lf 53332690001951) (lf 2040055)) (node (node (lf 105014032031887) (lf 1135030264486920288) (lf 105014032031887) (lf 105014032031887)) (node (lf 1614019) (lf 11006509092) (lf 1614019) (lf 1614019)) (lf 134706081079461) (lf 141304359002361)) (node (node (lf 1384489) (lf 8855473075661373751336) (lf 1384489) (lf 1384489)) (node (lf 6241755149) (lf 891789697402585100) (lf 6241755149) (lf 6241755149)) (lf 136904835670185) (lf 3473717)))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 1106053) (lf 1106053)) (node (lf 12483674274) (lf 1080987063388209196) (lf 12483674274) (lf 12483674274)) (node (lf 16040714439) (lf 882786896194338836) (lf 16040714439) (lf 16040714439)) (lf 2056427)) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (node (lf 12148056213) (lf 2097399) (lf 12148056213) (lf 12148056213)) (lf 6376104027) (lf 141303419347177)) (node (node (lf 51129505521691) (lf 900827139535339566) (lf 51129505521691) (lf 51129505521691)) (node (lf 138551351476380) (lf 9530114062) (lf 138551351476380) (lf 138551351476380)) (lf 53332689952801) (lf 8523833403)) (node (node (lf 123705863954585) (lf 756690502258327580) (lf 123705863954585) (lf 123705863954585)) (node (lf 98530627489893313900199942) (lf 127556503011396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 131407143526567) (lf 3162371))) (node (node (node (lf 4630683653) (lf 3539291) (lf 4630683653) (lf 4630683653)) (node (lf 97318524477583) (lf 8855446071655795523656) (lf 97318524477583) (lf 97318524477583)) (node (lf 8043744303020015894674) (lf 140748226428960) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 139104396091621)) (node (node (lf 117110136316053) (lf 1035935126880305176) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564839) (lf 806241101328810020) (lf 1564839) (lf 1564839)) (lf 16846119067) (lf 2023603)) (node (node (lf 121506572230797) (lf 1144021519816441908) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325179) (lf 130851816718356) (lf 17114325179) (lf 17114325179)) (lf 106993846205060452603936802) (lf 17249050875)) (node (node (lf 55528894275619) (lf 9298185920734395400222) (lf 55528894275619) (lf 55528894275619)) (node (lf 127556839325892) (lf 2097232) (lf 127556839325892) (lf 127556839325892)) (lf 57731273269289) (lf 3260687))) (node (node (node (lf 13356032135) (lf 3391845) (lf 13356032135) (lf 13356032135)) (node (lf 3288719401) (lf 12013633548) (lf 3288719401) (lf 3288719401)) (node (lf 14832803989) (lf 8781532981377116962864) (lf 14832803989) (lf 14832803989)) (lf 110620845065368920025317422)) (node (node (lf 7895918115861830975622) (lf 878297596123529256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 107764152664132) (lf 12416622745) (lf 12416622745)) (lf 105181121517887267174711324) (lf 16980582645)) (node (node (lf 52228882915343) (lf 1026930679290298440) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526433) (lf 107762877497376) (lf 12953526433) (lf 12953526433)) (lf 128108474425541) (lf 141304358985967)) (node (node (lf 1026919682362613892) (lf 9150449844055423057960) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1925315) (lf 7231763265011608305676) (lf 1925315) (lf 1925315)) (lf 128108608659657) (lf 3326235))) (node (node (node (lf 95668115988614) (lf 3457393) (lf 95668115988614) (lf 95668115988614)) (node (lf 131954281685166) (lf 16577495108) (lf 131954281685166) (lf 131954281685166)) (node (lf 16711868629) (lf 140750776565830) (lf 16711868629) (lf 16711868629)) (lf 62129856946257)) (node (node (lf 85232590831888008332066826) (lf 1144021519011135528) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325083) (lf 107761535320076) (lf 12819325083) (lf 12819325083)) (lf 105784551419033653416149022) (lf 2039929)) (node (node (lf 7010483411371519295630) (lf 1135032463510175844) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1613893) (lf 129753378816036) (lf 1613893) (lf 1613893)) (lf 9003074085041039229092) (lf 141304358969537)) (node (node (lf 10920940896786378440740) (lf 9298275998224501112872) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 13758931085) (lf 6493992582353198022670) (lf 13758931085) (lf 13758931085)) (lf 9150666052579047833768) (lf 3391803))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 90117) (lf 90117)) (node (lf 128104984289447) (lf 1080959575597105196) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436465223) (lf 882783597659455502) (lf 5436465223) (lf 5436465223)) (lf 8255283307)) (node (node (lf 2214715405) (lf 3506547) (lf 2214715405) (lf 2214715405)) (node (lf 483379) (lf 974928) (lf 483379) (lf 483379)) (node (lf 16711852233) (lf 140752387293264) (lf 16711852233) (lf 16711852233)) (lf 62129722695761)) (node (node (lf 120409073885339) (lf 116561319460908) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550840477) (lf 127552744914956) (lf 12550840477) (lf 12550840477)) (lf 140202699612319) (lf 17249018101)) (node (node (lf 8191210140077751713934) (lf 1144040762276560998) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125907840344261) (lf 11811815472) (lf 125907840344261) (lf 125907840344261)) (lf 1892455) (lf 141304224751841))) (node (node (node (lf 1335431) (lf 3195211) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 8265006131814288850990) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978770998018190) (lf 999883785980477466) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 68727060930661)) (node (node (lf 10403111059) (lf 3359103) (lf 10403111059) (lf 10403111059)) (node (lf 516135) (lf 98415686582284) (lf 516135) (lf 516135)) (lf 8255168603) (lf 1085498367919587504)) (node (node (lf 51129505521685) (lf 1135014320159031342) (lf 51129505521685) (lf 51129505521685)) (node (lf 4228341807) (lf 130851414065166) (lf 4228341807) (lf 4228341807)) (lf 141302345490653) (lf 17114816747)) (node (node (lf 1008911880453079196) (lf 783712100156801052) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8486430125394151096454) (lf 120959567364166) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9076870068535266164902) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3342685) (lf 11074183301) (lf 11074183301)) (node (lf 11745419407) (lf 9371972920119112007752) (lf 11745419407) (lf 11745419407)) (node (lf 51132995510293) (lf 792723699739787300) (lf 51132995510293) (lf 51132995510293)) (lf 1135039063399416012)) (node (node (lf 7822230220957683957892) (lf 878300893853155356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825639465) (lf 135800692539428) (lf 3825639465) (lf 3825639465)) (lf 68725718605909) (lf 1859763)) (node (node (lf 10805813389) (lf 900827140743299136) (lf 10805813389) (lf 10805813389)) (node (lf 1441187619047669808) (lf 107762474844186) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 8634112179769926238370) (lf 17249050869)) (node (node (lf 88255274378863047984037892) (lf 7084360464600666636328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 876611) (lf 17181671516) (lf 876611) (lf 876611)) (lf 66527500738601) (lf 3326229))) (node (node (node (lf 3020136461) (lf 3309929) (lf 3020136461) (lf 3020136461)) (node (lf 7583703085) (lf 9530433550) (lf 7583703085) (lf 7583703085)) (node (lf 121510330671253) (lf 999895880608383024) (lf 121510330671253) (lf 121510330671253)) (lf 140203773485287)) (node (node (lf 1261038684137005078) (lf 878307491728326696) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 16711622825) (lf 135805658841168) (lf 16711622825) (lf 16711622825)) (lf 8265136760400524181660) (lf 16980549813)) (node (node (lf 122606352326811) (lf 1144024269602144328) (lf 122606352326811) (lf 122606352326811)) (node (lf 141300197695665) (lf 127554087092256) (lf 141300197695665) (lf 141300197695665)) (lf 134706081112293) (lf 140204578824415)) (node (node (lf 11745435815) (lf 8855337967672552390696) (lf 11745435815) (lf 11745435815)) (node (lf 6241787981) (lf 7231862344203410636812) (lf 6241787981) (lf 6241787981)) (lf 128108608430249) (lf 3408169)))) (node (node (node (node (lf 155655) (lf 3547567) (lf 155655) (lf 155655)) (node (lf 128105521225897) (lf 1035933474257109036) (lf 128105521225897) (lf 128105521225897)) (node (lf 6375989319) (lf 1062927584633421838) (lf 6375989319) (lf 6375989319)) (lf 15906726115)) (node (node (lf 5436088335) (lf 3408249) (lf 5436088335) (lf 5436088335)) (node (lf 1466515) (lf 15570722920) (lf 1466515) (lf 1466515)) (lf 1117015867253227720) (lf 13577312605488242360368)) (node (node (lf 981871590655615122) (lf 126456924258348) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16980123829) (lf 81373390077966) (lf 16980123829) (lf 16980123829)) (lf 9371954918371161194654) (lf 17249018041)) (node (node (lf 4362346525) (lf 1135043458626453624) (lf 4362346525) (lf 4362346525)) (node (lf 7822338331541218279556) (lf 129754184122416) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 108203214782563847118798886) (lf 141303419248833))) (node (node (node (lf 1597603) (lf 3342667) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 8486511175887282241582) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298487368) (lf 738678305187987488) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 110016824881924623630630988)) (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (node (lf 1564857) (lf 135799618797588) (lf 1564857) (lf 1564857)) (lf 14832853203) (lf 1007733)) (node (node (lf 88521223397517) (lf 900827139937992756) (lf 88521223397517) (lf 88521223397517)) (node (lf 8523341855) (lf 90169885884436) (lf 8523341855) (lf 8523341855)) (lf 141302345490593) (lf 16846119099)) (node (node (lf 6644080675) (lf 1116978477548273692) (lf 6644080675) (lf 6644080675)) (node (lf 57729259987013) (lf 130855172161606) (lf 57729259987013) (lf 57729259987013)) (lf 66527500755045) (lf 3244301))) (node (node (node (lf 4764852231) (lf 3293535) (lf 4764852231) (lf 4764852231)) (node (lf 16040452239) (lf 8855473099850629562452) (lf 16040452239) (lf 16040452239)) (node (lf 14295916741) (lf 1062939679261327396) (lf 14295916741) (lf 14295916741)) (lf 62129856929895)) (node (node (lf 10671562903) (lf 1116999920441557020) (lf 10671562903) (lf 10671562903)) (node (lf 4362543129) (lf 98418102501424) (lf 4362543129) (lf 4362543129)) (lf 53332555767837) (lf 8121131109)) (node (node (lf 121506572181645) (lf 1080969471201927232) (lf 121506572181645) (lf 121506572181645)) (node (lf 1441187618644951072) (lf 122056126218266) (lf 1441187618644951072) (lf 1441187618644951072)) (lf 59930430971941) (lf 16980549869)) (node (node (lf 125906229469349) (lf 9371756729744811786280) (lf 125906229469349) (lf 125906229469349)) (node (lf 1679555) (lf 17181687902) (lf 1679555) (lf 1679555)) (lf 62129453998121) (lf 3490073))) (node (node (node (lf 13691363460) (lf 3309933) (lf 13691363460) (lf 13691363460)) (node (lf 7583834161) (lf 12013797408) (lf 7583834161) (lf 7583834161)) (node (lf 14430134471) (lf 140749300170800) (lf 14430134471) (lf 14430134471)) (lf 9372026984762366017710)) (node (node (lf 10805780631) (lf 1026927928699289640) (lf 10805780631) (lf 10805780631)) (node (lf 1414197357163462682) (lf 1112519965414375528) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 9298167940976408625308) (lf 991351)) (node (node (lf 122606352326799) (lf 1035951072684589152) (lf 122606352326799) (lf 122606352326799)) (node (lf 581699) (lf 96768029491236) (lf 581699) (lf 581699)) (lf 134705812644005) (lf 9445881521099733975230)) (node (node (lf 11745419399) (lf 9150593959243499175976) (lf 11745419399) (lf 11745419399)) (node (lf 7315497029) (lf 8117360102938608271372) (lf 7315497029) (lf 7315497029)) (lf 128108474212521) (lf 3211569)))) (node (node (node (node (lf 548883) (lf 3260741) (lf 548883) (lf 548883)) (node (lf 1044936279962468516) (lf 1080973869248479276) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6375989263) (lf 738671708118220820) (lf 6375989263) (lf 6375989263)) (lf 16846282987)) (node (node (lf 5436219405) (lf 3506553) (lf 5436219405) (lf 5436219405)) (node (lf 12416622757) (lf 15973376110) (lf 12416622757) (lf 12416622757)) (lf 1117015867253129368) (lf 141303419363561)) (node (node (lf 1286173) (lf 139651063988268) (lf 1286173) (lf 1286173)) (node (lf 1135012671697354908) (lf 96766553096206) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 1843297) (lf 8523849851)) (node (node (lf 6510092321) (lf 8486204919017992585240) (lf 6510092321) (lf 6510092321)) (node (lf 1630279) (lf 13153992772) (lf 1630279) (lf 1630279)) (lf 131407277777063) (lf 9482770506746634698944))) (node (node (node (lf 2483134469) (lf 3260753) (lf 2483134469) (lf 2483134469)) (node (lf 12819243183) (lf 8412616123096857378880) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 8707745996286051516448) (lf 14698586323) (lf 14698586323)) (lf 110016824868412175078228012)) (node (node (lf 83418980840614172431630340) (lf 878307490654584856) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564851) (lf 1071955127940530202) (lf 1564851) (lf 1564851)) (lf 16846151899) (lf 2007267)) (node (node (lf 10537361557) (lf 1080971125033140276) (lf 10537361557) (lf 10537361557)) (node (lf 17114341567) (lf 9932767252) (lf 17114341567) (lf 17114341567)) (lf 17248821409) (lf 1711436586065756268)) (node (node (lf 1368227) (lf 8855473069064303984668) (lf 1368227) (lf 1368227)) (node (lf 128106595147973) (lf 15570108496) (lf 128106595147973) (lf 128106595147973)) (lf 62129454243881) (lf 3162383))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (node (lf 1450033) (lf 9298240003512342544486) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 882802289357127728) (lf 117112149942421) (lf 117112149942421)) (lf 69826438324271)) (node (node (lf 14429642899) (lf 1008893184392585246) (lf 14429642899) (lf 14429642899)) (node (lf 8120639513) (lf 1071955129416925232) (lf 8120639513) (lf 8120639513)) (lf 105180088500219139439820828) (lf 8389566549)) (node (node (lf 1302559) (lf 1135014321366990912) (lf 1302559) (lf 1302559)) (node (lf 141300197744817) (lf 17181130778) (lf 141300197744817) (lf 141300197744817)) (lf 59930162274341) (lf 2089087)) (node (node (lf 1026913085091496068) (lf 9297996775047603634216) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1794255) (lf 130857722298476) (lf 1794255) (lf 1794255)) (lf 108807751488355205353373736) (lf 3244315))) (node (node (node (lf 2080497671) (lf 3260783) (lf 2080497671) (lf 2080497671)) (node (lf 132504104607919) (lf 11812134960) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798001593970114710) (lf 8707854102468317904964) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9372022478413690945710)) (node (node (lf 12416458905) (lf 1116985074618228776) (lf 12416458905) (lf 12416458905)) (node (lf 1532059) (lf 87970325725196) (lf 1532059) (lf 1532059)) (lf 69825498701855) (lf 2089207)) (node (node (lf 122606218076303) (lf 1035953271707844708) (lf 122606218076303) (lf 122606218076303)) (node (lf 1630403) (lf 120957285662756) (lf 1630403) (lf 1630403)) (lf 130307497435301) (lf 141304359002353)) (node (node (lf 57727649128485) (lf 9150620980841263448104) (lf 57727649128485) (lf 57727649128485)) (node (lf 7315496973) (lf 1062926485121794060) (lf 7315496973) (lf 7315496973)) (lf 9150666052579048063176) (lf 3424567)))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (node (lf 15704899746) (lf 1117018059967332396) (lf 15704899746) (lf 15704899746)) (node (lf 13893165199) (lf 1062930883168305172) (lf 13893165199) (lf 13893165199)) (lf 1941613)) (node (node (lf 1812127763) (lf 3375485) (lf 1812127763) (lf 1812127763)) (node (lf 16443154581) (lf 806234502648332300) (lf 16443154581) (lf 16443154581)) (lf 6241869907) (lf 132507057856689)) (node (node (lf 15944730714125) (lf 963877534318641198) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592315) (lf 120955809267726) (lf 4362592315) (lf 4362592315)) (lf 53332555735073) (lf 17114833147)) (node (node (lf 106113677893785) (lf 6641584557038233780252) (lf 106113677893785) (lf 106113677893785)) (node (lf 98531217785703672605851654) (lf 129755526299716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131407143297191) (lf 3227907))) (node (node (node (lf 4630814725) (lf 3178845) (lf 4630814725) (lf 4630814725)) (node (lf 131403519221927) (lf 9150593976835685220424) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 8191345248612301635616) (lf 1744981) (lf 1744981)) (lf 139104127590605)) (node (node (lf 6641530511650192507012) (lf 1080971123154092056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564823) (lf 882803944261713956) (lf 1564823) (lf 1564823)) (lf 9224371956933029675162) (lf 2056419)) (node (node (lf 14832345243) (lf 878307492936286266) (lf 14832345243) (lf 14832345243)) (node (lf 12819226783) (lf 17181081620) (lf 12819226783) (lf 12819226783)) (lf 15504023779) (lf 139105067180253)) (node (node (lf 29140078370853) (lf 1026913080728453160) (lf 29140078370853) (lf 29140078370853)) (node (lf 630851) (lf 122060555403356) (lf 630851) (lf 630851)) (lf 66528037642341) (lf 3178773))) (node (node (node (lf 106507) (lf 3359079) (lf 106507) (lf 106507)) (node (lf 4362477615) (lf 9396215820) (lf 4362477615) (lf 4362477615)) (node (lf 16443416773) (lf 891809488611885104) (lf 16443416773) (lf 16443416773)) (lf 110621361578709332567638062)) (node (node (lf 1253401) (lf 878300894658461736) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 135802840023108) (lf 16711622837) (lf 16711622837)) (lf 105181121531399715324264476) (lf 16712114405)) (node (node (lf 52231030431771) (lf 1035937878545055816) (lf 52231030431771) (lf 52231030431771)) (node (lf 12953460897) (lf 108862389141536) (lf 12953460897) (lf 12953460897)) (lf 128108474425509) (lf 141304358985919)) (node (node (lf 1368103) (lf 9298023796645367906344) (lf 1368103) (lf 1368103)) (node (lf 1925339) (lf 7305550241306580729868) (lf 1925339) (lf 1925339)) (lf 128108608659625) (lf 3195173))) (node (node (node (lf 113260302033030) (lf 3482023) (lf 113260302033030) (lf 113260302033030)) (node (lf 1080969475564880040) (lf 13289021510) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14430150809) (lf 8781650087062056714310) (lf 14430150809) (lf 14430150809)) (lf 62129856946225)) (node (node (lf 85232590957989897477251082) (lf 107214061027372) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16845856923) (lf 108861046964236) (lf 16845856923) (lf 16845856923)) (lf 105785658228184424664121374) (lf 1693419988264583272)) (node (node (lf 8191075032088930599054) (lf 1144039662764933220) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681115943860034904130) (lf 130852890460196) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 8707908163813707907236) (lf 141304358904033)) (node (node (lf 10920940896786848227366) (lf 9372062974519473537064) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 15906611405) (lf 7231916388498450808846) (lf 15906611405) (lf 15906611405)) (lf 9150666052578913616040) (lf 3440955))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 155653) (lf 155653)) (node (lf 101716705222821) (lf 1035926877187244076) (lf 101716705222821) (lf 101716705222821)) (node (lf 6376005711) (lf 891790796914212878) (lf 6376005711) (lf 6376005711)) (lf 7449960547)) (node (node (lf 3288457229) (lf 3539315) (lf 3288457229) (lf 3288457229)) (node (lf 1482931) (lf 2023504) (lf 1482931) (lf 1482931)) (node (lf 14295834777) (lf 140753058463824) (lf 14295834777) (lf 14295834777)) (lf 62129722695729)) (node (node (lf 102815008776339) (lf 117660831105068) (lf 102815008776339) (lf 102815008776339)) (node (lf 16980074677) (lf 129751768203276) (lf 16980074677) (lf 16980074677)) (lf 140202699579551) (lf 16712114409)) (node (node (lf 1318945) (lf 1117024662070427760) (lf 1318945) (lf 1318945)) (node (lf 112713432342661) (lf 120958090969136) (lf 112713432342661) (lf 112713432342661)) (lf 61029942616163) (lf 141304224686305))) (node (node (node (lf 1597575) (lf 3244363) (lf 1597575) (lf 1597575)) (node (lf 59926672416805) (lf 8855301942174068244526) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510223433) (lf 1062934181703188506) (lf 6510223433) (lf 6510223433)) (lf 62129722662957)) (node (node (lf 14161207443) (lf 3383707) (lf 14161207443) (lf 14161207443)) (node (lf 319511) (lf 98415820800014) (lf 319511) (lf 319511)) (lf 6376087579) (lf 1153054011731837104)) (node (node (lf 51129505521677) (lf 1144021519413788718) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228341791) (lf 17181032462) (lf 4228341791) (lf 4228341791)) (lf 123710025212065) (lf 17114816731)) (node (node (lf 1008911880453079192) (lf 900805692213264412) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8486466157489704943750) (lf 122059079008326) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9076870067985174806694) (lf 3383707))) (node (node (node (lf 13221666949) (lf 3162463) (lf 13221666949) (lf 13221666949)) (node (lf 16040452263) (lf 8855473093253559795784) (lf 16040452263) (lf 16040452263)) (node (lf 64327672045589) (lf 8707655926492527198244) (lf 64327672045589) (lf 64327672045589)) (lf 1135037413930598604)) (node (node (lf 7822230220957885309060) (lf 1008892084880957468) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825639449) (lf 1062947929356861476) (lf 3825639449) (lf 3825639449)) (lf 51133398294557) (lf 9224480056518695862450)) (node (node (lf 121506840682637) (lf 1008913531800387648) (lf 121506840682637) (lf 121506840682637)) (node (lf 1441187619047669792) (lf 108861986488346) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 1876069) (lf 141304224653533)) (node (node (lf 88255274414894044026257412) (lf 8264952085320225423400) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 876635) (lf 127558247841886) (lf 876635) (lf 876635)) (lf 57731139051561) (lf 3375385))) (node (node (node (lf 81000834017453136196747268) (lf 3178861) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4362477609) (lf 16577052686) (lf 4362477609) (lf 4362477609)) (node (lf 9003002017000365523092) (lf 1044931877553176624) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 131407411994799)) (node (node (lf 1261038684137005076) (lf 900827139132686376) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 1531963) (lf 17181892688) (lf 1531963) (lf 1531963)) (lf 9298167940976811344028) (lf 16443547861)) (node (node (lf 88521357582479) (lf 1080980471888609364) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197695649) (lf 129753110380576) (lf 141300197695649) (lf 141300197695649)) (lf 130307766132933) (lf 140203773386943)) (node (node (lf 15503532199) (lf 9150485872852442087464) (lf 15503532199) (lf 15503532199)) (node (lf 7315529805) (lf 738667310071709708) (lf 7315529805) (lf 7315529805)) (lf 132506789388489) (lf 3457321)))) (node (node (node (node (lf 548871) (lf 3178821) (lf 548871) (lf 548871)) (node (lf 828759099802173604) (lf 1080969471201902636) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7449731143) (lf 140747018469390) (lf 7449731143) (lf 7449731143)) (lf 16846266603)) (node (node (lf 5436219407) (lf 3424633) (lf 5436219407) (lf 5436219407)) (node (lf 1482805) (lf 16577790056) (lf 1482805) (lf 1482805)) (lf 1008923978503880856) (lf 132507192107241)) (node (node (lf 981886983952629915) (lf 131954482479148) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980025501) (lf 84671925010446) (lf 16980025501) (lf 16980025501)) (lf 9371954918371161129118) (lf 16712016057)) (node (node (lf 6509830173) (lf 1144050657881211000) (lf 6509830173) (lf 6509830173)) (node (lf 8412634141899923931268) (lf 130853695766576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 131407277777123) (lf 9482770506747171700960))) (node (node (node (lf 873787397950718084) (lf 3178833) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 61026184060943) (lf 8486403092794760036404) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167571) (lf 792721500716531744) (lf 5839167571) (lf 5839167571)) (lf 110016824881924623630630956)) (node (node (lf 46732801187861) (lf 3539327) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515687) (lf 806241100657721370) (lf 1515687) (lf 1515687)) (lf 16846135515) (lf 111830139851395718072385586)) (node (node (lf 10805813403) (lf 954870335466537012) (lf 10805813403) (lf 10805813403)) (node (lf 12953575611) (lf 96766955749396) (lf 12953575611) (lf 12953575611)) (lf 17248821469) (lf 2072701)) (node (node (lf 11208532131) (lf 1134992876326191132) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874311) (lf 17181491270) (lf 57729796874311) (lf 57729796874311)) (lf 57731273498665) (lf 3260685))) (node (node (node (lf 4764917767) (lf 3318163) (lf 4764917767) (lf 4764917767)) (node (lf 131403384938639) (lf 8855473106447699329120) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916693) (lf 140748494864420) (lf 14295916693) (lf 14295916693)) (lf 69826572574827)) (node (node (lf 10268893319) (lf 1144021518205829148) (lf 10268893319) (lf 10268893319)) (node (lf 8120705081) (lf 990890336124108848) (lf 8120705081) (lf 8120705081)) (lf 68725987057693) (lf 8121131093)) (node (node (lf 14832345237) (lf 1080971125838446656) (lf 14832345237) (lf 14832345237)) (node (lf 12953575601) (lf 127553684439066) (lf 12953575601) (lf 12953575601)) (lf 57731139018789) (lf 16980549853)) (node (node (lf 125905424130181) (lf 7084387486198430908456) (lf 125905424130181) (lf 125905424130181)) (node (lf 1794253) (lf 129757942218856) (lf 1794253) (lf 1794253)) (lf 66527500509225) (lf 3522841))) (node (node (node (lf 13691486349) (lf 3342701) (lf 13691486349) (lf 13691486349)) (node (lf 91882494649641645491191848) (lf 16577200160) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14967038151) (lf 999906875724660804) (lf 14967038151) (lf 14967038151)) (lf 8855513644349823500462)) (node (node (lf 101715631349909) (lf 1035935127954047016) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564859) (lf 78074720927756) (lf 1564859) (lf 1564859)) (lf 1826911) (lf 1040503)) (node (node (lf 122608365609119) (lf 1080987063388209163) (lf 122608365609119) (lf 122608365609119)) (node (lf 680003) (lf 107763145932836) (lf 680003) (lf 680003)) (lf 128108474179749) (lf 9445881518900173848766)) (node (node (lf 15503581351) (lf 8855464068462118993960) (lf 15503581351) (lf 15503581351)) (node (lf 5167947789) (lf 8707655913298387664908) (lf 5167947789) (lf 5167947789)) (lf 136905372803241) (lf 3391797)))) (node (node (node (node (lf 548899) (lf 3293509) (lf 548899) (lf 548899)) (node (lf 1044936280432255142) (lf 1117002666804314156) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 7449731087) (lf 7231916391796985692180) (lf 7449731087) (lf 7449731087)) (lf 1958123)) (node (node (lf 5436219425) (lf 3539321) (lf 5436219425) (lf 5436219425)) (node (lf 12416622741) (lf 16577839214) (lf 12416622741) (lf 12416622741)) (lf 1117015867118911640) (lf 132507192074417)) (node (node (lf 18143888236565) (lf 878300895061114926) (lf 18143888236565) (lf 18143888236565)) (node (lf 138551351525532) (lf 107761669537806) (lf 138551351525532) (lf 138551351525532)) (lf 53332690051153) (lf 8389615675)) (node (node (lf 88521357631641) (lf 1080947480969183256) (lf 88521357631641) (lf 88521357631641)) (node (lf 56630687899719) (lf 120959433146436) (lf 56630687899719) (lf 56630687899719)) (lf 128108608413863) (lf 9482770504547611443392))) (node (node (node (lf 4630618117) (lf 3293521) (lf 4630618117) (lf 4630618117)) (node (lf 11879702671) (lf 8855446067257749012544) (lf 11879702671) (lf 11879702671)) (node (lf 14698602707) (lf 8560181050895361425440) (lf 14698602707) (lf 14698602707)) (lf 110016824881924623227781164)) (node (node (lf 83418980840616371454885892) (lf 900827138058944536) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466535) (lf 1112519960179884058) (lf 1466535) (lf 1466535)) (lf 14967070875) (lf 2007251)) (node (node (lf 121506572230805) (lf 1116999922052169780) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819325103) (lf 127553281785876) (lf 12819325103) (lf 12819325103)) (lf 1153045214564941984) (lf 1711436586065756252)) (node (node (lf 1859747) (lf 9371981903129110954012) (lf 1859747) (lf 1859747)) (node (lf 15638012103) (lf 15838576720) (lf 15638012103) (lf 15638012103)) (lf 66527500755017) (lf 3211535))) (node (node (node (lf 13355835527) (lf 3539297) (lf 13355835527) (lf 13355835527)) (node (lf 26941189365801) (lf 98418102820912) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832804037) (lf 8560172052492199690288) (lf 14832804037) (lf 14832804037)) (lf 69826438291503)) (node (node (lf 10671546503) (lf 1135014319085289502) (lf 10671546503) (lf 10671546503)) (node (lf 12953526453) (lf 1112519961656279088) (lf 12953526453) (lf 12953526453)) (lf 105181121531399715726983196) (lf 8389566517)) (node (node (lf 18144022454287) (lf 1144021520621748288) (lf 18144022454287) (lf 18144022454287)) (node (lf 141300197744801) (lf 90170691190816) (lf 141300197744801) (lf 141300197744801)) (lf 107598678058756990325784612) (lf 14093884496544902529086)) (node (node (lf 8412526037914533249156) (lf 9371783751342576058408) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925327) (lf 17181802604) (lf 1925327) (lf 1925327)) (lf 132506789404901) (lf 3277083))) (node (node (node (lf 3154370575) (lf 3285391) (lf 3154370575) (lf 3154370575)) (node (lf 105564995961000) (lf 16577331248) (lf 105564995961000) (lf 105564995961000)) (node (lf 15101255893) (lf 999907975236288582) (lf 15101255893) (lf 15101255893)) (lf 1974385)) (node (node (lf 828750302635278484) (lf 1116999921246863400) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 2056379) (lf 90169349013516) (lf 2056379) (lf 2056379)) (lf 69825364451415) (lf 2023655)) (node (node (lf 122606218043535) (lf 1080989267981631588) (lf 122606218043535) (lf 122606218043535)) (node (lf 1728707) (lf 122056797306916) (lf 1728707) (lf 1728707)) (lf 134705543946405) (lf 141304359002337)) (node (node (lf 57728185999397) (lf 9298194933431208296488) (lf 57728185999397) (lf 57728185999397)) (node (lf 14832738501) (lf 8191345237617185357836) (lf 14832738501) (lf 14832738501)) (lf 9150666052579048063144) (lf 3522871)))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1335429) (lf 1335429)) (node (lf 15704998062) (lf 1080990361923141676) (lf 15704998062) (lf 15704998062)) (node (lf 16040845519) (lf 7231916395095520575514) (lf 16040845519) (lf 16040845519)) (lf 68727060930667)) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 806241099718197260) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 8255152219) (lf 141303419347121)) (node (node (lf 51129237069845) (lf 1008913530592428078) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362592303) (lf 122055320911886) (lf 4362592303) (lf 4362592303)) (lf 1585320401457348640) (lf 16980599019)) (node (node (lf 864779649745649816) (lf 6862945485923151052828) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 127008023060679) (lf 130855037943876) (lf 127008023060679) (lf 127008023060679)) (lf 9076870068535266394310) (lf 3318163))) (node (node (node (lf 10000375941) (lf 3195229) (lf 10000375941) (lf 10000375941)) (node (lf 105015240155279) (lf 8486529204579442917448) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132995625029) (lf 1153042461624074272) (lf 51132995625029) (lf 51132995625029)) (lf 9298240007368016167116)) (node (node (lf 7822122132367603810436) (lf 1135014318682636312) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1368215) (lf 891802890870874148) (lf 1368215) (lf 1368215)) (lf 1810525) (lf 2056403)) (node (node (lf 88521223348365) (lf 1080971125435793466) (lf 88521223348365) (lf 88521223348365)) (node (lf 17114325167) (lf 87971265249306) (lf 17114325167) (lf 17114325167)) (lf 15369789603) (lf 16980599021)) (node (node (lf 55528357437477) (lf 1035920280117411880) (lf 55528357437477) (lf 55528357437477)) (node (lf 745549) (lf 127558113624156) (lf 745549) (lf 745549)) (lf 62129454227529) (lf 3195157))) (node (node (node (lf 122891) (lf 3178857) (lf 122891) (lf 122891)) (node (lf 7583703087) (lf 16577036300) (lf 7583703087) (lf 7583703087)) (node (lf 14295802005) (lf 8191246178216592326704) (lf 14295802005) (lf 14295802005)) (lf 110621361574202983892762670)) (node (node (lf 1261025489527685140) (lf 878304193193394216) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12953526441) (lf 108863664291910) (lf 12953526441) (lf 12953526441)) (lf 139103053766869) (lf 16712114357)) (node (node (lf 88521357615255) (lf 1080973874818842696) (lf 88521357615255) (lf 88521357615255)) (node (lf 17248559281) (lf 10738073632) (lf 17248559281) (lf 17248559281)) (lf 130307497681093) (lf 141304358887647)) (node (node (lf 3154452519) (lf 9371810772940340330536) (lf 3154452519) (lf 3154452519)) (node (lf 1053962173398220994) (lf 8707502790911056789516) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 132506789404873) (lf 3227941))) (node (node (node (lf 113261375774854) (lf 3359091) (lf 113261375774854) (lf 113261375774854)) (node (lf 131954281685160) (lf 16577511494) (lf 131954281685160) (lf 131954281685160)) (node (lf 15101255881) (lf 140752253059152) (lf 15101255881) (lf 15101255881)) (lf 62129856913489)) (node (node (lf 85232590957988797898440714) (lf 107214463729708) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953542837) (lf 9395896332) (lf 12953542837) (lf 12953542837)) (lf 140202833862815) (lf 1693419988264583224)) (node (node (lf 8191210140627843104918) (lf 1080990367493259366) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926090784102505085681668) (lf 17181212708) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 9003056068993060733092) (lf 141304358904001)) (node (node (lf 10920940896786848227364) (lf 9372080988917983051816) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 14832738445) (lf 7305703364793423233038) (lf 14832738445) (lf 14832738445)) (lf 1925227) (lf 3522875))))) (node (node (node (node (node (lf 548869) (lf 3473729) (lf 548869) (lf 548869)) (node (lf 128104984289445) (lf 1035930175722176556) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449747535) (lf 8191246159524894654478) (lf 7449747535) (lf 7449747535)) (lf 8255299691)) (node (node (lf 5435940877) (lf 3252619) (lf 5435940877) (lf 5435940877)) (node (lf 1532083) (lf 16577691740) (lf 1532083) (lf 1532083)) (node (lf 16711852185) (lf 1153043565162250332) (lf 16711852185) (lf 16711852185)) (lf 62129722499121)) (node (node (lf 120409073901723) (lf 123158389325868) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980074653) (lf 130851279847436) (lf 16980074653) (lf 16980074653)) (lf 9371954918371161194702) (lf 17249018089)) (node (node (lf 53328528793625) (lf 1135039060579942512) (lf 53328528793625) (lf 53328528793625)) (node (lf 125908377215173) (lf 122057602613296) (lf 125908377215173) (lf 125908377215173)) (lf 61029942616135) (lf 141304224686273))) (node (node (node (lf 1335443) (lf 3260747) (lf 1335443) (lf 1335443)) (node (lf 59926672416781) (lf 8265042160611307880494) (lf 59926672416781) (lf 59926672416781)) (node (lf 7583965257) (lf 140747823775770) (lf 7583965257) (lf 7583965257)) (lf 68727060930605)) (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123072213014) (lf 806241100255068180) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 104576584825608357357961242) (lf 1153054011731804336)) (node (node (lf 51129237020685) (lf 878304193998700596) (lf 51129237020685) (lf 51129237020685)) (node (lf 8523341883) (lf 84672327663636) (lf 8523341883) (lf 8523341883)) (lf 17248821471) (lf 17114816699)) (node (node (lf 1008911880453062808) (lf 1008892084880769052) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1646665) (lf 127556637229126) (lf 1646665) (lf 1646665)) (lf 1908841) (lf 3178765))) (node (node (node (lf 13221798021) (lf 3211615) (lf 13221798021) (lf 13221798021)) (node (lf 12819226767) (lf 9150620998433449492552) (lf 12819226767) (lf 12819226767)) (node (lf 12544308434414017740820) (lf 999889283538616356) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1135039063399366860)) (node (node (lf 2080579607) (lf 1035935127148740636) (lf 2080579607) (lf 2080579607)) (node (lf 8120639541) (lf 882803945067020336) (lf 8120639541) (lf 8120639541)) (lf 68725718605853) (lf 2007157)) (node (node (lf 14832378013) (lf 1026927930309902400) (lf 14832378013) (lf 14832378013)) (node (lf 1441187619047604256) (lf 10335420442) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 59930162520101) (lf 17249050861)) (node (node (lf 88255274414894044227608580) (lf 9150395800859894513704) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 99740291233317385855844362) (lf 129757271130206) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 66528037642313) (lf 3408153))) (node (node (node (lf 10470137988) (lf 3195245) (lf 10470137988) (lf 10470137988)) (node (lf 62126769446953) (lf 12013748250) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761367) (lf 1062946276331094064) (lf 1761367) (lf 1761367)) (lf 140203773452463)) (node (node (lf 88520954929301) (lf 963877533915988008) (lf 88520954929301) (lf 88520954929301)) (node (lf 1414197357364863026) (lf 1112519964743286878) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 9298167940976811278492) (lf 16443547829)) (node (node (lf 122606352326807) (lf 1026938375871692886) (lf 122606352326807) (lf 122606352326807)) (node (lf 141300197630113) (lf 130852622024736) (lf 141300197630113) (lf 141300197630113)) (lf 130307766132901) (lf 9445881521099734106334)) (node (node (lf 11745419427) (lf 8486457129393218813992) (lf 11745419427) (lf 11745419427)) (node (lf 5436448781) (lf 7231916387398939181068) (lf 5436448781) (lf 5436448781)) (lf 132506789388457) (lf 3359023)))) (node (node (node (node (lf 155659) (lf 3195205) (lf 155659) (lf 155659)) (node (lf 8560118009301034123428) (lf 1008916274136809516) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302181903) (lf 693635711844433940) (lf 5302181903) (lf 5302181903)) (lf 1941739)) (node (node (lf 3288604685) (lf 3449251) (lf 3288604685) (lf 3288604685)) (node (lf 11363716797751741530148) (lf 15839158380) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 1117015867253227672) (lf 141303419363565)) (node (node (lf 981886983818403986) (lf 136352529055788) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105565599989916) (lf 87970459942926) (lf 105565599989916) (lf 105565599989916)) (lf 9371954918370892693662) (lf 9445854497302812360888)) (node (node (lf 4362346521) (lf 1144052856904466556) (lf 4362346521) (lf 4362346521)) (node (lf 8412670170696942895236) (lf 17181311024) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 128108608643271) (lf 9482770506747171700928))) (node (node (node (lf 1089541) (lf 3211601) (lf 1089541) (lf 1089541)) (node (lf 91277957943850287122137102) (lf 8855473082258443518004) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107619411) (lf 8560081971703559094304) (lf 6107619411) (lf 6107619411)) (lf 110016382146554406048989228)) (node (node (lf 83417800140907063963435012) (lf 878294296514854936) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515671) (lf 98416626106394) (lf 1515671) (lf 1515671)) (lf 14832853147) (lf 2023669)) (node (node (lf 121506840682651) (lf 1026927929504596020) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575599) (lf 107762072190996) (lf 12953575599) (lf 12953575599)) (lf 15101304993) (lf 68727732019293)) (node (node (lf 1351843) (lf 8486285986010308657180) (lf 1351843) (lf 1351843)) (node (lf 57729796874309) (lf 14764703824) (lf 57729796874309) (lf 57729796874309)) (lf 66528037642343) (lf 3293453))) (node (node (node (lf 4765048839) (lf 3342687) (lf 4765048839) (lf 4765048839)) (node (lf 131404458745999) (lf 9150666049822886068324) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510330785989) (lf 8781695104366632828964) (lf 121510330785989) (lf 121510330785989)) (lf 69826572574823)) (node (node (lf 14429659287) (lf 878294296917508126) (lf 14429659287) (lf 14429659287)) (node (lf 3825541145) (lf 1044933531652653104) (lf 3825541145) (lf 3825541145)) (lf 68725718556701) (lf 8121131061)) (node (node (lf 14832345229) (lf 1116998268757762112) (lf 14832345229) (lf 14832345229)) (node (lf 12953575585) (lf 129752707727386) (lf 12953575585) (lf 12953575585)) (lf 64328745918533) (lf 16980484317)) (node (node (lf 810740302977712260) (lf 8264979106917989695528) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1925325) (lf 130857453863016) (lf 1925325) (lf 1925325)) (lf 108807751488355205487820872) (lf 3162395))) (node (node (node (lf 112160656171140) (lf 3162479) (lf 112160656171140) (lf 112160656171140)) (node (lf 106114751783081) (lf 11811577904) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967038103) (lf 1062957271447371844) (lf 14967038103) (lf 14967038103)) (lf 9372026984762365821102)) (node (node (lf 10805780629) (lf 1080971124227833896) (lf 10805780629) (lf 10805780629)) (node (lf 12819325083) (lf 81373255860236) (lf 12819325083) (lf 12819325083)) (lf 69825498701911) (lf 974951)) (node (node (lf 87421577519247) (lf 1080987068958376032) (lf 87421577519247) (lf 87421577519247)) (node (lf 811075) (lf 108862657576996) (lf 811075) (lf 811075)) (lf 134706081079493) (lf 9408965512754617893054)) (node (node (lf 8486285992611741450374) (lf 9150611973642008690728) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7315628109) (lf 882782498147827724) (lf 7315628109) (lf 7315628109)) (lf 132506789159081) (lf 3424565)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044936280432255140) (lf 1144024264971190316) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 14966972615) (lf 792714903646765076) (lf 14966972615) (lf 14966972615)) (lf 1925347)) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 2097331) (lf 101716973625493) (lf 101716973625493)) (lf 1794139) (lf 141303419363505)) (node (node (lf 18143888236557) (lf 878307492130979886) (lf 18143888236557) (lf 18143888236557)) (node (lf 138550948823196) (lf 108861181181966) (lf 138550948823196) (lf 138550948823196)) (lf 53332690051105) (lf 8523833435)) (node (node (lf 123705863954589) (lf 8265042148516679974936) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217821735768226848834) (lf 122058944790596) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 131407143526599) (lf 9482761497348356702400))) (node (node (node (lf 2483200005) (lf 3391829) (lf 2483200005) (lf 2483200005)) (node (lf 16040468655) (lf 8412724213885960978504) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 1044923081460154400) (lf 14430134419) (lf 14430134419)) (lf 139104127639781)) (node (node (lf 83418980840616371656237060) (lf 1008913529116033048) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1466519) (lf 98417028759584) (lf 1466519) (lf 1466519)) (lf 14698569883) (lf 2007219)) (node (node (lf 10537361549) (lf 1135014320561684532) (lf 10537361549) (lf 10537361549)) (node (lf 12819325087) (lf 129752305074196) (lf 12819325087) (lf 12819325087)) (lf 6913040483) (lf 141304224768221)) (node (node (lf 1351717) (lf 1026907583170314270) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 15972810832) (lf 15638012101) (lf 15638012101)) (lf 66527500754985) (lf 3244303))) (node (node (node (lf 13355901063) (lf 3228003) (lf 13355901063) (lf 13355901063)) (node (lf 3288719405) (lf 9395658764) (lf 3288719405) (lf 3288719405)) (node (lf 16443482325) (lf 8707746005082144538672) (lf 16443482325) (lf 16443482325)) (lf 110621361578709332567834702)) (node (node (lf 14429708439) (lf 107213658357800) (lf 14429708439) (lf 14429708439)) (node (lf 12416622761) (lf 891820490371940420) (lf 12416622761) (lf 12416622761)) (lf 105181121531399715726917660) (lf 7852564533)) (node (node (lf 52229017165851) (lf 1008916280780783688) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953526449) (lf 96767761055776) (lf 12953526449) (lf 12953526449)) (lf 130307766132963) (lf 14093884496544902398014)) (node (node (lf 1026919682161262724) (lf 8486367057400671240232) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1794243) (lf 17181818990) (lf 1794243) (lf 1794243)) (lf 136904835916005) (lf 3293467))) (node (node (node (lf 81605370723245044522893318) (lf 3309935) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131953275027624) (lf 13154803780) (lf 131953275027624) (lf 131953275027624)) (node (lf 14430150857) (lf 1071965570347958342) (lf 14430150857) (lf 14430150857)) (lf 62129856946281)) (node (node (lf 85231410240267290920763402) (lf 1135014319756378152) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16845856923) (lf 96766418878476) (lf 16845856923) (lf 16845856923)) (lf 105785658228184424664186958) (lf 2023639)) (node (node (lf 122608365592719) (lf 1117018065000661092) (lf 122608365592719) (lf 122608365592719)) (node (lf 1859779) (lf 127554355527716) (lf 1859779) (lf 1859779)) (lf 9003074085041039229124) (lf 141304358969585)) (node (node (lf 89464347826477860678582308) (lf 9150666016837537234984) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 15906480325) (lf 8560009904213916385294) (lf 15906480325) (lf 15906480325)) (lf 8855486620552901755048) (lf 3359035)))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 1597573) (lf 1597573)) (node (lf 15704998050) (lf 1117019159478976556) (lf 15704998050) (lf 15704998050)) (node (lf 14966972559) (lf 792718202181648410) (lf 14966972559) (lf 14966972559)) (lf 68726792478821)) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (node (lf 516153) (lf 882803942651101196) (lf 516153) (lf 516153)) (lf 6241869851) (lf 141303419314353)) (node (node (lf 51129237069837) (lf 1080971124630487086) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362592287) (lf 127552879132686) (lf 4362592287) (lf 4362592287)) (lf 1585320401457250336) (lf 16980599003)) (node (node (lf 1008894837821505688) (lf 8486258964412544385052) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8486466157489772093634) (lf 17181474884) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 9076870068535266394278) (lf 3326211))) (node (node (node (lf 11074117765) (lf 3244381) (lf 11074117765) (lf 11074117765)) (node (lf 131404458762415) (lf 8855464086054305038408) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132995624981) (lf 1153043561135718432) (lf 51132995624981) (lf 51132995624981)) (lf 1135039063399416036)) (node (node (lf 7822230220957885309074) (lf 878294296783290396) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361316282518) (lf 891811143516471332) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 68725987057755) (lf 2056371)) (node (node (lf 10805813397) (lf 1116999922454822970) (lf 10805813397) (lf 10805813397)) (node (lf 17114325151) (lf 90170288537626) (lf 17114325151) (lf 17114325151)) (lf 15772475619) (lf 16980599005)) (node (node (lf 55528894308389) (lf 1080956277062205480) (lf 55528894308389) (lf 55528894308389)) (node (lf 876621) (lf 129757136912476) (lf 876621) (lf 876621)) (lf 62129454227497) (lf 3227925))) (node (node (node (lf 221195) (lf 3211625) (lf 221195) (lf 221195)) (node (lf 3288703017) (lf 9529876494) (lf 3288703017) (lf 3288703017)) (node (lf 16443416725) (lf 8560181059691454447664) (lf 16443416725) (lf 16443416725)) (lf 132507192058031)) (node (node (lf 10330428900450345598996) (lf 864783491727163403) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953526425) (lf 120958292295760) (lf 12953526425) (lf 12953526425)) (lf 139103053766813) (lf 16980549861)) (node (node (lf 88521357615247) (lf 1117002671837872200) (lf 88521357615247) (lf 88521357615247)) (node (lf 17248559265) (lf 120957017227296) (lf 17248559265) (lf 17248559265)) (lf 130307497681061) (lf 141304358887615)) (node (node (lf 6912548903) (lf 8412616109902717845544) (lf 6912548903) (lf 6912548903)) (node (lf 1679437) (lf 6493920523659648335884) (lf 1679437) (lf 1679437)) (lf 132506789404841) (lf 3309861))) (node (node (node (lf 113261375897743) (lf 3391859) (lf 113261375897743) (lf 113261375897743)) (node (lf 1466419) (lf 655411) (lf 1466419) (lf 1466419)) (node (lf 15101239497) (lf 1062971565098647632) (lf 15101239497) (lf 15101239497)) (lf 62129856913457)) (node (node (lf 85232590957989897410068490) (lf 107215269134380) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953542813) (lf 120955675049996) (lf 12953542813) (lf 12953542813)) (lf 140202699612375) (lf 13872496543863466164280)) (node (node (lf 8191210140627843104910) (lf 1117019164512288870) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681079912863791333380) (lf 107763951239216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9003074083391570215076) (lf 141304358772929)) (node (node (lf 97318121824421) (lf 864786790262095916) (lf 97318121824421) (lf 97318121824421)) (node (lf 15906480269) (lf 8560081961807954444302) (lf 15906480269) (lf 15906480269)) (lf 7449976939) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p27349 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe261b8838887230dc41c8438f86e20e3a1c6c371071911ce37b84729ab70dc46ef424d8842093235cc6b91ab534e61b88d38992f0dc464b4de7846a057c03f83d519c5379602a841b1bc708d403e48758cb613ec439884990ea2122691c05b0236026469180649bc3081c0e94ddf808e0fd42308575072137762978d789bb710641ee4c81895a32026ecc373076234e26ebc15d057d35e61fa8d789bab14bc67280ef08b20d840cf8d3500a608e403e8dd387920f4c27141ef847207ba6e8c15f19be068c01080a306a20d8403c887784720afa426c84d10ed373e2ac85690d8937361fa837108aa0e4269dc41f0952149469d4dcb884209043364d55884235526e4c5ff0cb5371e1bf8dc5998618ba6e1c3fd028a01b266ac3f519a9370630a82370435076610482be83a3076400e81d0849b014c126807c9b7f05bc15f4c8189561b1263acc750816103464047f5854e202c3fa4dbd8e0e12523e8c8990fa136ee1258da09b7317ec2fc853b0b4936d625a81731b691ea644c87a89b6f0dc4023838c9083210443a88129b6b366c0854db385ca359a6d8c7250ed536be07982be9b5b091c15f4dab8ebe093c3374da98496185410d47cf8f9e02c444b87ba9b4f04f4077819e9b4b06bc10f4da388621b126b9c5211ae5362e2938d8a90ff21fc3564da18c2a19ba6cfc02303a536760888d9b804201ea63dc24b0c2a31ea6ccc4d31b2f20f44174d6582e635923dec8990f7936560a9807e8f7f221c3df4d938f9e225c4064d9186ee185c1ee4d8f8c32363630b86c49b171a4c383878c9a5312a46944d8987ba358e30986110d8931ee1108023010131de6a282bf0e121e5a63ac83718ee104463a4837880e101463d47c78f8e20da602c1631ac52fc65f880851809361e25a810c9a9f14ac6a74cd987ea33626c2c03f00dd360e30a83dc9afb04ac6be80689b030a5c0604d7f9a8a06926bec3cd021535ee01f81af039d1ec63ff87b09af311542714d77804601f26bac24b00f935ce22c84e2907b226441e4d71895214326b7c24b1adb18546714d6b86e20fe4020856d071935a604f8cde9acf18541104d65813e358e25a810a9ac30ff40a280689abf0f341e486f70de6141a6aec3cf048606cc10d4d5b856a1b0c2cf4d598d2a19b2431c86306fd355e0a381a69aab090403e47d590ea1f526a9c459029a13926a8c6970cdd353e3ae850c8e871ce43a186c49a9b1c2c2494d4b835e074a6a4c0ef1a8f117405e4d4586aa0d9415f4d4385160a240164d41993618c269fc59107660e8a69ec7970cc21e4269dc16b0a1134e602283f508c60e2a69bc3fb0c1e0f7269ac16502d20afa699c3f30062019464d862e90d72134435450f808e0e3a285c50f07a6142a698c3d507b6142267fc6f3067233fa3b5c6f30ed534be17182149a5b03bc0d34d2b855e0aac0c14d298a4a139a415c82b078d33e6407882e914733e445148679132219a174c28305d1349e45288a29a4b12940ac80f8901f22644074d2381f2348664f87a69a3f1ec43ff88169a3b211444b882c9013202440588a08fdf223c3f747f7914a1fda68dcaf9010e2c5268cc5df1a25345e08f8b3c98bf319462f83a918a9345616b82149a2707942d04d1181de02f2687c5570d890a4615d829099fb1bc41718cfc9a1b112436247c98dd60b1c3e44d0b867a19b2684c5e703ad341e371829c85230a0414847678de61c6c3b34cf9914a222243dc2d10dd633e23f2c87b0fc93416402888d911e2232681c0e30f431e844494cf983f61bfc43ec7e510f622423e4c6ff051e0aee3f6888a82ff024467c4179867e05e20bdc17b057605fa3d1c7a310111c3e0438b328dbb223c3e442db8de21b7416d870e8f8f227c3e347a58f4a21f43564d018a7616823f6c89f0fd933fe393876a90b7229442d4cfd8db21c3a43cc87b10f133ee373829c99f3021c5874cf7875229ea3e5cb8317020ea45bf47a18f421f2a67acb7107522db214ec285053933ce38a82e699e3021c57b4cef95fa02145c14ced8e361da2675c087162d33a657e8af907522bea673c60f19c5339629780ef0282069a671c1af0435338667080b083df06b40f74ce190261f0643a87c099bf12bc0854cdd859a0b1c4e145818dea07a42a0859e8af715ec359858099b70aac15c821299b3050423184e299af027c0854cd5828a334e020806899a31b942bb4ccf827a333601e806899970d8c1a982be999311b41d04863902a17443cec79d10c5331e1ff8cc5807e01aa661c8691023221c4084cc187fa00f40a58068992f010464b43a386e60e8a65fc04107f201aa65ec2dd05c2069242fc8671132217a3f4c87b0fd1085e0f285a2842308441568216997707b429d859e99731a1465a4cb7846e19b265ac3eb0a9218ba659c4d719631eb4657c875108132b61b483eb0aa600ec1bf4cab8c120f72654c8150fbf21343ef4ca789621b12652c4c30c65328e170820e9033225c40c4ca18cf618ba3d9c8970f65327e44b87ce993b1f4444c87b4993721ac42687ae9933070c3d587dd910e1f72429c54b0c5d2146429885085cf0a0c17341cd8dea079415f41c9839207340164c9787f20e3264ac6f30cce324e0f685a4992307942cf4c8f88e6033c24a4c8d85820a040e0828e9917082c10182be99130b041a1458b8a6e162a37dc6eb0df5) (q (ReplayFast.packedGroup 6 0x3b962a48d189dc711b476e859f07493b861f5837c9bf7107c0b98dfa9dbf0ed463a4663895211b429083a50cc6141a76ec373076a1bf276dc0991d693b6639383390ed1209e42888269cab00e472a4ed7897212dc7694ed58f8620aa769c55d0ade1b1272ec7d11cb93b4622a8ecf87620e2a766c56d03a93b2e20886589d93154c6504ec78a421382762c7b100c932862ff8ca09d87127c75a85171d83327c7034ebf8dbe15e275ec4110f3d21de03d887700f93aee2288e849b5b090c6d6417782ea05dc15f4877867621da4d3c527134d38a628b8e289d7304d404f810e838b0e2c1c685591c59025e04b801101860a340e246ad8ffa1ab275bc0f1057d3ad60ab8eb3894a03e2758c52d09c136060788d809d5f014402982be9d2f0fdc74b4ead881a36aa6dfc1711b7d3aae74283dc9d530114753c3f708ba0e2a752c66f0baa19ca751c0f11d4303a415f4ddb86e6376a74fc059057d3a7604c80b09d3711a421c4e99836a150a74bc5731c7d3a5610d821f03c63a4e19a825098eb106463a4e918436007403745f78b2217da6edc6091bb53a3e1ff806c837306e405a488582b22212746c23104353a2e22c80be9d1314c42734a1d8b0e2872743c40d0b0e0e5a742c60d0c17182c3624e838c860f74396849709b13a0604c811b0ead39fe64086c50c1a0f7273ec24b044139ee2a2837e9cf320844234e7786e20fdc1ee4e27881a389a73accdd0cd939ce25c82fb021d351e0228d469cdb0fdc7364e718362163c2a14e6f804e074a736c5731b6d03162338398817f031400d80be9cd7183c10d4e5f81e6069a31bc3fb0ae2157c72f438787ee15742b78387190213a431b83dc9cd312dc3624e679a460904126816902ca34d4645836104f539961258ce69cc7057c6fe4e6187f6158c2ab8e5f9902139c271873b1a19386608d8e189a9301146a44e138c1e384a72ac3e91ca9397642384f89cb7106c03e4e598756395a6bac4211ae9395e2a6837e9cab110c1be4e538e0e14cc3cb4e51808e15cc1c84e4f8f2e1e54726c71b0edd392e19c87270edd343e2b18d0e9c9314ec2cf4e4787920f543204e459a6a01ec03f8051047a0afa721c07b00a20afa720c45d072138fe30486910c8138f634d857c9c771f541e34e398a8a190271bc6090d1a190271ac41f0a1938ce11a8ce69c63129441587d901f138be306860b1c5b112c22d86c49c57127c07e4e298932134a713c54d07560dfc2c3880d10320e6a712c1a9043d1b861fb856f0c8a1b841c84e1387ee1a6c2b286409c07384c70f48818d2622043ae8e029c471d742834e2181de36f62998dbc9c3f026408e80f89c3b0afc70dc0d101aa00b270cc09901f1385e299819e9c2b370400e80668c3f110c01c83ef0fa6327c408883b1bda187c26c4e139b2637b2708c591073d383e4068e0d893e1e7a64ecc9d00ed382e236839e8f37086c10e81a905ca1e6c3e980fc9c1300fc0334e079076134a6f4c3ef1bd1334e1fc8cd29c0b0ed41d14e0387b619a2700c23704f534960d88d249bff14cc2494dfd8252335a6fdc23500fd06b60d6802c9bf3127c07d4df78ffa22b26fac127006201926f9c045072132260948c889be3007410d4def8ac215d43624ded88860e022ebc6db0bae14ec2bc4deb8f461ab26f4c8671042131c3184ddf909a1962153c2a71151371e64f849f01fa004c3cf4dbb893e36d604c80fc9b57161c1cd4d4f8b061d4c32b4d3f87ea011423183909a67322c13d40ed894a2212073c0e701da0afa692c55b0b1a150a691c241084201fa0dcc1b90f3133261ea821a991f106c02a80809913027c05e4c7b895612b42b086c498eb16441d148a580aa202a44fc41b00aa01ea44ec20704f922661728897884231ea431c36910c5223e02d8d32910f1bdc64748858062348a3e4c6cf0f91220e2108daa910310746a7475780be349237ec4171991162e377858a86fb0da41be438186d20e021bdc36906f50dfe1b4837e8dd71bac37e47018dd61c0237fc6eb0dfd1d56376875685d71bb43aa428385060baa07fc05f01fd03de02f80f681fb017c07e40fb80be03ea1cbc36b072d0e6e1b5839a81f3017c07c428f85020a3a03bc05d00ed0e661b5839890ff0c6c644406580b60192412c82518e921be2108dba906f107c6da4825880620da405c4191a7d1ff640587fc8f9b202c3e647ff911e2092153c88f054d005e3ff80168fc31ffc3f047d98ffe1f623e1c7ff0f85208644c88208fb722643ed4861913e21fa42cc89f1139215e44f88588ff3227c3fc47e7914a1f9a29cc8870a711e6e443879a908b221c430481d910e20723cfc8970f3d1e6644b87989073225c4374829912e2112356c8850d59209e44186ac904b2204356453990ae14e2253c839094d0f1e41383c6904720941e3482190460f1a3f9c829078d1e7e41083c6854f1fcc15340178f3e005a3cdc79b002d1e663cc80169a330fac6e34d138dea344a680c6f51a3133b63798cec8a1f0dc42874cdd8dea340265dc2d119b9324e37a8cba842f1bd410b43a586e60e921cfc373073d1dbe379876e8ed31bcc3b4443986ea10e21c5c37107151db6379876c81530a2c05445a18dea1682646c6f51925169637a85a48b3b1bd42ce46d78dae3232648c6f51921167e37a859e8b471bd42d143a186e60e822a1c3770a85) (ReplayFast.packedGroup 6 0x4cc6a1502380aa00b2810c2930412073a80fc4710b360afa7b9c1371ee601b27cec3731f39407620d8055113e0e840a9846709f1406e1ac8daca033105c7054fd388da3f4a80bc2f904313e661f18f98a02b012c75650138bca15ea808c2411cb53c86790842a9b3f00646cf500f804616041d1500d8a761672805c2192013009c087500781b6144c0d250058222009c10c4d5786b6355a801c00b01f14006051815d02153ffe0a180669ffb0a640e74ffb80aa31d27fcc1331ac93fde09f835f06313fd62b8855f0d8921d603d807d02a608ac43a4ff386be0d6c3534f41879a3d027f8c23500fe0f5410e4fef81162c826acc421048235627f6c2f304393fae2b383ff1c6d3bfe11a8eff00d6006400e8cc900f93bfe11a83c9079e37c477f4fe987da00d41be4fe7876e11547be4fe5835e0bcc10f4fe380f6069402880531a893f8679b81a49fbf159c31f45d58baa324a7eec15f113d3f6e0b5889e9fb30dcc1d886fc9a2b074c0eb81e51a293c7e3a3863e86af0d5c102827c9b6f0fec78f42a1876636da072c4a91a6d037607282a101b91bae16386ea9bff1c1c6ff4e9f80ae3a7a7ebc3f907153f5619f81109e7b04e479e4fd38952105c2834887910e122a7e8c027003a03027e7c1af03ad3f3602a841b0741384620c8e1090af215c4454fcb87ea0e427dec52f034d3e262078f889efb0fd41c44d3d829a02fa690c6cd0dd527966f789e1808e0e422e5c5cb13ca16bc4f04bed813200c407e8d2100c9284e14382851f79283e5098a19084e283a509c4250852284a403c147062918b63a4862c8fd31fa440346358196060a05cc0b917d918b67e08f7d07b60d7c3c88d3d0de6115c605821a877f18b41df86349f8f29847e38a809f9329847e3c08d14e13f1654583af14ed3df67be84871f813ea67d48b929f87091412482be9f83051c7dfc74909c93ef60a3835f0e920c4a7ddc1f313d93ede3ea88329efb051c7be4f679f6e094c57e808d1ecd3ee61f58549075e0dfa7dbc253010a3d9a5f7c68f1eb52f665f7808d17b13ed62ab8c809f671bdc378848e99df3d9c6788cee98170a240da8c809803165c1d24bed8dd20a725eecc0117da2f740468bf29803302c63380871801302e049808518153ec6640874108ae13927d7cb15011a2dfa7d6c45719013eae025840f00ed3ea61d783ad172133c60468cf0980702146014ee798da05646014a4180723dda2dec5bd1481291e3678ee693e71fdc44d45cb8b9216cc52345b18b62171c2e589f29f4f1bd43798668949f007410f49ef80ae0e8a2e0c043017516f62e08a4f0b9616f44f74a4f8b8227dc2e28a4e8b83171c2e685c113d929067d38a41147e170c5244a418b7e17245204fa793c627942dd89de9f4b006c00c80d8873b11cc1ce84949f4717fc203879e9f4318743cf4d518eba35427cfc2270cf618c27cec0550df93e6e08f849f01f13e6624c8405104113ae025839a89cb13941e684ea9f2f32bc26d4f95829e01b27c9c01b00d13e4617082129a830fcc6a080649f1f08d47c6c35b04f13e2e0978cde9f13012c1cc4f8784e2086a7c2c1431d1d387e24f8e1e9f07183c10f4f81908213627bfc5331efb0d7c0d348438fb2210a7bdc7a700c93de61be884109a533361ff8ccc9eef0f841be4f75852a02ea7b9c3cf079a3dc6179810f1edf009c10f4d43813e0bcc08746478d961bea31fc63f079e191a42ac65f0f9b07b42cf40e381c6147c3e6885483cf00b46a181e7057d3db6063818701c51c7638e871f07b93a9e02283b11d4d3dae19482ea9ed316ac2c54f6795da2c4c0498b18849f093c0b4807e9ecb0dc41fa83dc9ec70ff40a284e285d31c641744e5b80aa396a3d0c71305d5037e36680df0f421baa7b0c32106893d7e16686eb1a0a0d127aec7070a66123a7adc6090c853d6638d876a9eaf12a420e83dc9bc3011c0d7856d1bc13c760238f1c9eab1a44210866c9ddf0dac7774f538a2a10aa7a8c33f0edd3c7e2968f1e9e9f1cb42704f4d897e18aa7a5c03f1ac13d2627184eb092e1cb47a3c79f10ca18c27a2cd310a0e0cfc3b447f18fca1fc27a1c16b0349399e34a8e669bab05046ea4dd1825e37427a0c3db0c813cfe0978f3d895e138a79dc3db09c53ce622484571d09335e0988cd69e6f03cc07582be9c4710747114f35823e127c2694f33878e32bc2684f318252058c66b4f2f82be067a305c6470c821c743054f2d8aca38da795c41f02d601ea794c16b03453c9e0b181a29e4b0d9c0d34f2386ce09f2790c79f10591f863f0886c9ddf3ab42ff8eee9e3f1d142704f1d8ae6373278dc57307223c6671786409e2f12dc21c4f15885620744184e758c121a441208421049a39d43204f139b2e136a788c41f0a113c3e24f88209c6302647184e3582d638d26c4c3731b1134661b485490d0a346273ec6151cf91fce6ef87f29cf339e427c4f0d8e5a1912784c2251e113c2e22e83b707153c262ff8ef71d9132a665481c29e0f00f4782c3ff00d53c0e420837c9e0305d403d4eff846a01ac03e83cf1dfb008c10d4efb896618641ee4ef9896612c47694ef790d61fca77ac41f00f53bce25983dc9de300ec2a983809ddf20744114eed88e20e826b9c4a9029635ca767c45d1d9d362620c8d889dd70ff409c80689dd30fa42218e55108238a2773c2c70dfd))) (q (q (ReplayFast.packedGroup 6 0xff409c91258a5a3eb286fc05f21bd447e61a841b074e01541d08d151dba11c472d8247113e3dcc0be511980aa0dcc01f81af223e00b46d6820903a6073c2b582970d8a02a430c9118a2470bcc18a511f80aa0dcc01f81af223e00b288cc03f035e369410482fb03a615ac36251138aa608943174d1595ee02545794c5fa23237b261acd15083644741bc83af186a025462f4d15874e0de488d80550746444c57e85db0af608445d9911117062dc42a4868503e627b489086a28bb700fc0d78d6f1a2a14ec2ed85770dce073a890c24b1cb5444e1d79112a23f323c10c8105866e04140be511ba23644765d983ab1741446e1d783a9174d444e88980951711446632c883910c9445e7d684e30e9a320288acfad0e8232027d6c4e71f5a1392889cb5d075e2d8a888cbb5075e2f3275cc4af1d71443e11e807f066209e2886c1d1061609f2737c01b1cdd140628083a48223044414580a71d0932c61f68035023e442c65880649e030144780510b893e047c26b5109853204fc883c35b063144161e683db0c85391672282bd00a621da881c055113e059443b51018dea1bdc02a83a4a1ff057c08650fd847a05a403c50fb893e12645a550f99caa364c70f50f7880e100c5d54bcb8a2a2f2a87ac361041609f2879c403080a2e9206ac2412186093c30484210d2219bc06a82790d7e0d9c3b550f18e9e18fa877cb2916be43b672a8d1f1be905d6307864081d30ea45ad40d980a205d4237809d01d2036261fc515187d43ae3a784e4a1d31bd41d24c35875e0ea461a4e7f87f639fa873c3fb0c7a0f6c27050af879242ba872c4070cfa10aa871cb33168e04545d850e1880a437e252879ea1bb2ccc8668b469fbf1a6c7ef50bb840a42ea86dc4d71847127c24c8c22a1b312940ab80faa1af183c11a821ca1ab183c11a8feca1a70a2c143810e990f146464350d18ea613ea6cdc12f02be366c66f50cd813e04cc86650cf813e433602182990185432e0eb83050c89428e30790a2a193009c08450c780860a647e750c5879a0f6c3224ebb9d7613a2861c41f02d601fa860c01f0056073a85fcf37033942f620f8080a1770a4c0e84ec98d621aec2be4e439a6a390a06ac241084218247648d550cde09dc13c807f01aa0cfc16e81cca1731bdc06b82bea16f0c440808318a16b09dc13c82dd042542ce41a842a9a530fec3a781471a5142c608d80f69f470ebc8464f9f87560dfa7aac5451dc71cb431f4e0385320742654c03b195107161db81c49b8f00e4701476d80be371a3b3c7670ed93b0e1f98f9e910b12944424bed82362fb2169c3e51f45037e16980de9c4f00ec713488182323b0a331c4171dc5187e20b86628b97107444043c5878a187a2d8c5b10b9518b6298862c9d9309047aa4e59807639626f6c3eb1d9114e61b785388f9300e46f6428185021f22826c2c7209913ae20784eaa0770c9c81d4c01883230027e0c5311f813e561fe8f949e1701147854ef187d63bc2174c32705d1093e210824e9d3712c474d4d7387fa35ca767c0451d9d37d61f88df49b7704746dd4dc587d637141bf502b87fa40aa7ebc60f1b493a660208fd685b3185c74c40b985b202e2692c6111a4942be1ea8642a0670fec81950ad87563ab2855c4af025e139a854c67b0cb1429e0ae819ca14b126427c50a385e63dbc08450a18f4e427e41484fa83cf027c844835b0252350c17983db20ba087c187821d02ba008c00e829503cd424e0219092a13b0bcc82e509b81e23dd284cc6e70aed425e11b82788dfb0dcc37e5095846e3fb2685cd0b0cd132460b083510345176e29d85db19213ff60218ffca1270a640d680e70b8135a62b6850e826b04d46b45091895a3b4a764c2251d913b1e2548ec6a11f12bc09d84e8a11b0f84203867d1cb2422e67c842a9dd3048c7745089825a0bbc0b08108a10b058c842508785da08cc10c5085896a04b408550838c1e0bb410e5081845601da83fc80f10e141f62c38862a0f70ea4656507982160f4c03d46718ce213ea83bc4110fe541d61fd84e2a0e7322c13e507188da0ed4708506f80aa3b7a44dc7a511361cd276dc0551db9045608a8eda9acb04c46b24e9d8c2a0872705c1151d39353e20b846d1c16353c285506d80aa3f62835c6150d2a32da834c36b0932102c3cf4e41808a3902798c4b51e61419e257812f1bb941962b2838ca0c7126426c4e5187ee3942768c3f51da13cf61fe8f3c995332a41bf506188da123275ec4991d793b961b48ee4a0bf0eb47564df78bfe19dc3174671864e1c641738df705d519ae33883d50cd5417604f8108835b0dcc02c81aca0b711bc284476d8eda33fc1998314a0b308dc6b647338e261ccc7b050578e2a1cd282ac6cb0b86414e16886fea0a31924175504f81ae060a822c6cf2089202679b8d568e672024399504d8d9e0a3a825c14720791bae36786eaa093194438c8f6aa08f1c4c3aa50459a0a1baa821c8011a4e0baa820c69f113940fe39a885911153d7e3648f5ea07b1d24273503b8e321d5281cc6911eb50a7616b86e703960a7281bc099016940d634e87470c8540ce3a78642a0630fcc032502f9022208a6bec15f025635f40348021079201ea816c14f09cd40ae0a78d8490af215c37f50298e9a1b12813c2bf1b5a0bb410c502582be04b417981088137026c06380f89a87) (ReplayFast.packedGroup 6 0x3f42a282e50c561cb4703502d97622d1c89f90e29dab10ec5da8cad16e240ac5d78e5522822cca68acd6f16e121be08a8afc899311348ad413188b2132208ac00f1a2a45448b1811507c20da45ab8b8d0cf2101c2ff886f170e307c41690df16820f8460f882f101e32b45b58ed5170a3ba40988b2c9dab32b4816486f8bfe101c33c886f170a12a476a902da0562daa76ac3fd07c232b42a98815102221ac418862b08561cb4289902c90df101c33c83e106d2146c215882f105a203c88c8e55168235945964115a24245445ab842122c62e042018d6f16d632b44068c9f10de2e1c5c78ed5022a2e1276acee9165a1d0601e8ed4822b29c453a83fd19822cb408a8b41095e36443a0486f995a204441883e122ce2e1428d842b0cea21bc5c7516788420ff4254824b1b06009403e51659caa110c0918f979f2e204a8b1d151171545862cd83a4a2bf1d74339515d898620828adc0a11d35456634987070be9176e02a846d1dba176c1d25157876a0e8230fc3730c3d454604a8b650d0e45445aa8f470bfa17fc5b391558496454e2108efd9dfa01f28a8cb6507c20da48158b5f1ade2d9c8a88e55229e2ca28a8c5ff080e1a1c40a880d10222134418842b0a2614545b0841f22322cf425a817300fe196e32d850ca233017c88c514f807e3b528a6c51516c1452e2c1914980aa11b41d2465b8ea608ac32d5147807e352a8a0c03f2281451608c80fca28715141bd461f8c3e3d5a8a0c149053244de061802703ad44d6024807ca0430f5403e4e7b84120a4c81081d1005e39ea899ce7b03a944c621086f30dea092c30a8672a24f05cc44f511f8b0e09562a4867b0bfe0fac1bf8dc510c6205412a8ddea233127c169510182a643e286dd135085543462ff8f46a04f205443583be9c63017c7184ca98aa632a27fdc55319e921f643e86fe9e8f00ec2a982251b893bae37f887d03f13176201840518b93a963ae8ea49caf00ec72b4ed58292019a752c5270f293a46099810e9c1b17fc86f4dbf81960afa6cec1af1ff9362e016809d1b59357651f8587201a2912082c07d07a20f5420f802d044201e40688104826b36fc09a4d3d85761baa67ac5ff1b89335e01d81f310c530d621d837a983f101428c842a8f23054c17280fe8a0b14143c844c9853234f2078c33d065e1e42007c00f01b22a141d48a7c81b3106c880400f81b22a0407880d9001e20344148c9f102a21ac264911d17062ed460f87db186a31ae4358b710aa6089466b83bf177219d4437c75d10dd318e0b9807e986b19245d08b5d1762102c7b98b4721c6055c2528cc10ce32ebc28b81190ce237e260fcbb507d60da46b789ad97422edc2ff840d1ee62d1c815805f1c1a2eba4d4c41f02e636724d3d0df1ee62d1a264c0f101b2003c406881510d613244d38bb5074e01547fd836907d626a463485ff1dba318c20890df1ee6307a4d4c3a71ff61f6a4d3c41b074e01541d1858f07423b74238846b2231132606c800f102a21ac5c18bb5099244843edcb711bda2eda264c41b074e01541d183790bb603c657e80d98752447c898400f801e2a045388097812a29aa007cc3518d644dc57e8bb5001e2e0c1bc8ba116ba025c67a8ef108761f6c5a39133175e04645d784431666036401e843b06f233d41128553074e05244d4806f1aba13244d686df0afe1aec29e8751204e1c1c29380f10929132626489a71771335e3968d8b17711f6e21d8173096a335c5998443175e148479e409797422ed48158097175d042e2ff867b1e8d025e04b8b4702162ccc06c81491b0a06bc6ae8ffd0412409a085c119093e017c01f83eb06d200e404c84430f9215140d78d6f03ae2edc14685ff081a3b5405a409787d605cc25a8cd716663bac5d787c90a8a12d409b8d8702160bbc05181d91cdd003e5c18379001e3dcc5d08cf516ba2ec45a3803b1de2154c112840b225a10ec5db84210fb6092c6608baf0a2e046430a803d094a055c0a480971352211c8688ea48fb72ec45a384a500be0fac1b490e316661f5422183c7175e17f4125814b87fa053c74840978fa21f6c04b8eb4801f0fac1b48d6f104a003c5ae8bb1168e2edc02f8157094a17fc3cf882b10761f64871814b175e145c08c90db1bf21cb41728e078532052418b414b87fa052c6c2400f97422d745d88bb7001e04c4599400f8bfe00fc1f580391dd62ebc24c85171c0e110c3e48123001e134c2a2883f035e1efc0eb828d01693bae01f8eea826304c47044741a24e14b439b87411a1a3cf289fc05f094a38ea89ec05f094a3c261b48f08a27704ec2968fbe816f0a3405b5139835e39e2703d0690932145c09184431c0d44de63583a9226144d6169882ca26714841fe84a9029e138a6c5c75d1b15076610081d8a26303a488ac095170104e61fe8139095e13a273cc2f3043131ae61a8055223e2bf476e8bb508360e9c02a83a30b1e0e842338ffb06d20fac8988c2d18c631a42ff841108e211ac88c8c431de210ec7b98c1f00be055c252882b078e39e43ec884918c2045427c83fd182e144c0a584e3222a31aa898d131176144ae02f912aa263106c1d380550746163c1d08ffb08e211ac88c8bb71ee644b2897c05f094a38ec08a512d882217fc1f5836916e22d1c6f690df10c944ae25287f2a253048c2218e289cf3126428b8e78a24f)) (q (ReplayFast.packedGroup 6 0xf841b48bd3169e44445d48a8f15222cdc5e3868100be12941cc85950b1e106c44f8e5b0742160c69a815302ca08ac23580f30e1a1fcc2fe84dd177e145475accc11086387a26ec3fd0a5e05147d683dd09ba0e72703c5ff0cb138165e08b490bfe44aa44cc1531131377e33c8ffa90df17fc4374db39caa21046604d7f82a6227a69dc0190036057c0959078817701ec01080bb05aa0672660c49f0886047426945938a6635fa007c00301fe0f841b4800f0b262e2c6b98b8d0bfe330400c803f1e562dac5c38cad101a437c68acf731681330633c83e106d235f46b08b41170a4464406882d1caa10ac0988b2d0a262e1c077813d02d6067a2c9c42119822e147ff8019007a01ec596815302be43e45a0400f87c2164c0078d150d0e34ea6b9c407080a43dc7ed8bc89a2b2ea444f815302be370c5a78bbf21f23452007c59307c235cc3438d6f049635d48618e5b00322e945b78d61195a003c5d14d73a2422ea22c9c3e10b261a1c68c8d3b9ffe006401f803d1e5635cc6e18d3b026220bc4078cad1caa2caa6b9cb7521a22f2269dcbc121a22dca68ccd7500323ffa511c6f70de6142a2c9c40307c2164c5118bd30d02370c5df8131105e203c72a8d15966e335e01e8ffe94472a4454783e10842093c1268f371c860abc6608bbf0a2a335c417842b04ba09ac5ea85331a8a092c5114cd7901e395459b803d027a35bc6ba8b79004200ec05e843b1eed33066b085cb803235d22c9ca8f15222f1c0b585291e56430c20f8f0100a631ac5488a8f034a35145ea40ff80060de407f8b050b96101457b86870b260e9c1bc85cb1982015420d83a30b06335c57f8b070a2a12642ff8e5b203a08ac6ef884a99af106c02a83a30b061a1c1f08369160e17fc72d8d9b045644ac5784cc186f233a22e5c3a719d2015437e8b008b270de48908ce889e31c1c299816b0eba172c28587950b2613c2635c0f31b5926b621d8fc081ff03fc57b49a78b0e1742437d02f19591f6e07785f5827e176e14c80be89e311bc6a243998836381207fcb050d0e03fc57a8f470bfa17fc8aa8b0681ff2c1434383e100060da407f8aff07322bbc27880210bb62c04098882d1ade2c1c88c902515e1176e00180ef02d614a409f819e89e31a1c7958b01026220b46ba8b0722322bc40af812d21390e6652c8a5d07c239544068811103220c40988b01083e05ac2948f2b1e023f6c861804900a62bec201839908ce2c242858d45067a3f82098c4051ea503fe00180ff01de04c207fcb0514b22974001836915de00e42ed8b010bea0084029867115e2017c25280ff1e6e093c58382d3101a290421d8fc1161103fe2fa805300a2000c2978a5914ba03fc69a82bf034a0d5458440ff80062c1457780390bb62c042fa80210ce22bc4252805f00aa2bec202868706d203fc583911f05a62c0c40684f08ce3057c7c544f1841200e41f0837f0a8a367a07fc05515f601240118b01080a0f842108d9b15e2129404c8671101a204464f881910620e6421584f101fe092c6d946718046006401c8b0507c23ee41bf8b030a8a082414981d48beb000c5828aef0072176c580852f14b229746ba8b070bfe1f6c2fa80f301d636b22fac0030a5e2bbc58280390bb62c046ba8b070bfe1f6c2fa8671028e067a338ca5914ba05946d645f5800614bc5778b050072176c5808d75160e17fc3388b03080a0f841b482af055a0824386886f148217d421d83b5092921be15682af14b2297440690df15e22c240af8d7e8beb2c140018b011aea00e43388b030a5e0f84520837f0876151424784730d8216942fa8fc10d491f6e20283e106d201f403c815302be2bc402f84a50132437c1e3880d0faa290407c843b0226374a338c40507c20da47dc880d1aea2c1c2ff911f21be2bec7ee8af08bb714bc52c8a5d07c2107c0b58d3b0952416c286846708da2bec2018f2b21860064011804900a60cf41cc82bf1e6e206c65e81a5101e0b54899447f8e921e5a08ac13f06b20a540d3847f017d003e28a84052115000e0078115000621ba200c137106d0dee1f5837f198618ca12ac5ff1d79052e2ff840d0f3d00162ff840d1041000e5c18b5d176a0de4002880d029600ec5b88255176e17fc001840106f5000e01d80391666000c1f583691ae61e7c5d8849919822eba12ac03b1a29052e002881510d62e0c5da83790296100412a8bb706f61f6a12ac3c1176a176c5d88d6f08162dc45d0822520de09522edc3c1176a35bc5b88c6b044a095668c8bb28297001440a880d176a0fac5c1836902962edc2ff8255134e2ec212ac86b0fb62edc1f5836904aa2ecc76d89ac84ab107c88f825522962e820a5c005101a20a464f8b5d0c92176c5d8861504963dcc5a38157094a052c33845db8842001440a8bb507d62e0c1bc8d6f16e231ac2a98225176608442bd868503e6346466b89ed0bfa092c2c1915f0d5100165c18bb506f232b45b88005080234545db837b882210345d885db174100165da83eb16ba00141bf8ee10a8a3b52002ccad16e200fc1f583690006001401c8b331ae62ec46b781af176e33042ff867b175e0a6424c8ebd03ae20ac43285450fb20dec315843b099e3ad486e4d7380722ccc002800316e200fc1f583691ae635945d78b47093e04646b781af176e17fc33d879f10560a6443287d903ae) (ReplayFast.packedGroup 6 0x16c1b48b71150a2a045db8553195a17fc406881706f609543d889ef8e5a01943c98113034e31dc0d142558a5614c45db8bb104aa2eba384c69f0832164438489ef1d96322a84ec69f06ce425a83bc2871acd353e58c81c7810e071a654c1631a9d1f762ff86790c6113162ff86790c5d071e65483a9074e227434f83670c3600d41f6805b06f20da45888b170aa608a429987070f2e1cb476181f11a1a2c8c2ff86790c663504432886905a61f7440881c7070202b42628b0b19ca2c6a654c08720ee07c444e803507da2c442a98229195233d40d48dc1164541de44e869f06ce021c01a8b110aa608a467a8e0116451c2634f8708a0371c1c7274fa59b3a2cca7cfc46d082e1422761cec30dbe17ea7c5c0ef09293b6e38385fa8e1310642c88c750bf227bc02c8709057e3b2e11f875f0cd53b0e2fd85f90a7615fa75cc3670d3e14c4383847e913b1a7c1b3889c98ef0cfc0658c77191608c413d4d0d8832164483546ef88ae3432376c6ed0dde195a752c4af0276139a3b0c7610f2933e667c90e499eb19e467a4c4982363b547bd482185e63ae20ecc14d1f7d000e0ec80031705028e2a480a28cb70fb401a85491f3d028e1f680350cee0eac83e400383b2000c1f6805b06d2028c62e8fdb113e396c5da8bb102be08ac1138b47094a196c2ff867b08223b54410886510e2312273dc5330f25385e6a28e4e9c0f1c1c299879499730d7c09681a0989332e402a8bb307323b6c2c18ecb1761196e02a8d75176d028e0ec800307da00d402d83691892089c6c08c5d17422edc2ff867b014621943d38ec300ca1cb4089865b166603bc6be8baf023e2d1c5dc815f1c2d35f6297845909c9196e0898df502362ebc5a3852f1b3612bc6be40a3881a17fc5408a851072052c24b865b17623af476a8baf168e14bc0af8671014604bc010819f18d601e232dc41f02d614a432d90c29bdb06bc0a3821b079e139a6f4c14109c93606125861522a535ce0218d809abb102c86f4c5d811e2d72624c1d91769176e1bb81b10059030614280c089e3154c2a48c488947181c251879e898711bc7d241d980060fb41b481d9074e0ebc1d48d7317022e2c5c4805508360e8c37e906f0b062e1c5c686790bfe130c81244cb880e381a1e0c6930e0e3a920ecc0031ae641dc5c581d90cf22e348688a710d062e2453a8679171a19d45c784f1170e41bc62e87070a6610841f680350852093c1268f371c860abc1b28593034e1e540a9815f02261d4c5a08065094a42820ecc0031ae641dc5c583ed006a0da453a8a7103b20f045c685ff099608a45b581af1dca2d047ed889f1cb62e1c0b28dad1daa20347dc8e7b1711132e1e08b8d0bfe01541f6803506d237b45c48edb07322e1c2c184c3913e396c0af822b1f162d021e0d06f1712434401a8fb9102220c440b87b107da37b41e0909d085507666b98a7114ea000c83b8b8b07da0da45c08d5d171207645c685ff098608a45b58ee51682132c40691191daa2e145c3852f028e107c0b590c31e02406c0d144cb800635cc83b8b8b170235745c481d9171a130c1148b6b07da00d47f4837f087615148638b2d08862e147e08b8e898717fc20183ed006a016c1b48dc50aa62dac2618fe9102a203440b881110d6052c3d888310c62125c032842b0e5a13340898513170a1394273845907922cb46cd811b1681130e2ff840300b610ec26580651a821e9c3d4872d029620bc261842b170a144c80e44cb8876016c0898de9105e10ac28984cb170a374c6cd8b4102362cb407785da9bd3044c4338de90c622e14396848f8a5e13920ecd0d1049e29c42108a75049a390c79b840307da00d42478fe9195a0dfc21d8b6b0a8a0762247c81710221ec441880650856044c86e8513033e069c5c2816b06ca2f2a0ecc24f14ea29c4210824d1c860abc0ec870d1e6e100c1f68035219e01943d387a9103220bc2158513091e119c1cb858322b22e3a867c11321ba2e14876811f165a433c5a050dd822614bc83c4d5d9ae62e04201800320ee2e2c1f6803506f2169c2a48fb90772205c40887b1106210ac84e8b8d0d46357284eca7114ea1084127824d1e6e390c84e90d1845235bc5b5509d8a260194089907986b2069a83bcd73204a000a82dc5830cb140960488b56a03b051c2724ffb8c32086a772c15f09b9381679b81a09bdb1a0c7724d738126000a2e5c4670915003e38684928007003c5c185cb000635cc0078ded1c09371e24f8dc69f17017c25290769bdb34ec0a18fff1c1200647958dec9eef00fc7ff4ded976e44b45d845cb8b9637b27a9c295017d35f61e484e69a7734ec6be4ed58822437a702c00f176937b60018fff1ae7003c57e44dd9fca0bcc09683db021903fe17990fe801f000c1b483e101fe003c1d383af075213746b980191a763cac5c48b8117162d045c3839920de396c02f8405094a160c5c6822b1bd935ce6be8d6116822e245c08b8b170a017c02a841b20de3f6c72d83a321f62e346b9822b0b0637b633c8c5f8bfe1fca26ecd1907520e9c1f083691ffe006400f803f007a34ec7958d7309ba1a1c76a841b1cb60e8c115858318be370c70290fb0a2a407442388671ea62d446f68b3e9ea720f41b4805f198220842ff8b3898bf2f245ba85ff18bd3b565d28bab168a44f45b744dd9a3235cc79583a9074e)))) (q (q (q (ReplayFast.packedGroup 6 0x2ad45eb8a2906ce28cc18e86af13be085c51e81e1045e1f9c40083468d5f0c740ee82c9045e1fa41a445859e86028c5eb83670d3e09e2051c6af016e3d0c72d80350146174c2ff818504a60de42c283b906ce44c413c8a091402085c33a831d068e28446e288050caa153c4468a170eee285416686fe8d5f3d0c357820722611abe7a180a30d5e02dc72d90c3104a1bb451fc36704f1226e143828904411bb62ff80b7006a0fb41b48b7d152e154c6568cf5101a31dc5728c831daa31f46e88c268d5f17fc01a86750d3e37142a98b7c8ba717fc2a486771b8916162ff80350b0a37142a48bd08b0b19e464244a18a660342051c0b7006a0fb411480a31e8644fc5bd84a10a920dfc251c80d016e0fb402d83692186338c88f81af1bce0f542fe81ff040a421c10c807d050e01447218ab315c6438457344a195d22bac671911f035e0f540ff8205210e390a051c0a3016e3d0c72d8229227e0de41dc90c30c3600d41f681af19c6447c843821906b60f5430b81f103fe08141438e4b04f2390c33a86af0aee2a342a488631452195452140a3816e3d0c72d90c3104a08a489f8379077217fc30d803507da016c1b4857b16ee152433b837f16ea28fc40a880d0d4221ac426879d1d7a128c3cf83671bda1bb4250827503e2218c05185d30b0a2af4364889aa27f0d6c13c82750d3e081c5be4f43846a02da511c23504f10d86861823d0a5205ac5118f2b00a6107c1b04dd18a5e37421b0cf371c860d847a1513d846a430a899c23519c544c61ad8274a0ef35540118241226241dc733512d9aaa44ae0118dc0a23f0d6c888c23504e9347e1f68df51a3e1f22627c1631f3d2ad62a98549189d2ace5598ab5057d437618a8d07061d071e2c88edf083238440e385f908d615ac3868d6321b943fe0d48dc0a1bb342c74f50d19a1a2c5a867c0871645321633b8c84a1432ecc0438b1ea13b021c5924e3b80b6129471d8e808a1305b428450278b1e0b6280fc2071b39383e7078e5495172a3454582be9f7f07fc7c5c23104e93b2e0a08d7c9bdb17fc33b862a9a9f1bcc3354d2d810e2eca65ac49909a132a62a9854916ed079e6a183d703cd286e013801d01851e4e0d78ce304320f3c18284e88bef14bc80e437b850a0a1c18740b786f602dc2fb4771966643b45d745f7810e2ee2278c695212d12fe34a8487846e3e321d5c553204e32b21bdc0b71649071e1da85f681a31bc43798794816f071c1b380b701a20dec34b8bb316e22edc11484be86f70eac1d38533223a186c1bc857b09e20d9c5d98a8116e22a1411484bf176e10643af84870e5a2ebc1bd8f8b077e17f42e382370cde1dc450d44bf8bfe19dc3c94487874e2a14540853306ce1d243af43ab806a0fb4278837f102a21ac1d586750d2e2ecc5b88ecb176d0eae299803507da13c41bf88170f622dc4114806502260d9c0d383ab175e049c0778b32875700d41f684f106fe205c3d88b7104520194089836704ab069c3a4848681a334b405b81c706ce0fb402d8369075619d434b8255074e44742998bb315022a148498bb70a9210540688b33097e2ebc3e48815101a21343cf8ebd093e2ec46548b46897f00d41f6805b06d23f043a4843b097e0e0424b902e8f271524299803507da32d4434886d06f620443d88793175d095634b8675006a0fb402d8369176615241bf8815101a21ac5408a85212609545db862b082a1cb43cf8497097e2ebc75e849f17622d1c4f7c163025a0bcc6c344bf835e421c6f6823110110eae05b81c706ce0fb402d83691766152425f83ab15022a145d0853313de2ebc84981af20b203448438bb716661f24406827d06ae3af40ff8d4f17613e2e299854907da0dec5428a810a9232d431986770e5a1d7c5db437b806a0fb4434886d10221ec43e4806506f62cca4f7c3a707562e845428a8106ce06bc82c90871f151e4e1c080650876044c7df475f88321e5c3c9870b0ebe3a7c1d0901f0745131e4f781a6897f071c05b8d2d1766152401a83ed06fe203402d8369213a12fc82c8254897f152401a83ed06fe2054435880d00b60da482c8bb70bfe105433b879f0c56127c25f84c7168e04b44d8509d976642742988baea13b152401a83ed06fe20544268367175e1d2482c8793100e2edc3a98e4b082a19dc6e484a9045637b2849c5ff20b22eda243c48709c93e2e2998749100e1e5c3c9870b1c963d3674f86fc9d9708a42ff8cb49a9f0afc0b38fe09a5b02dc58c49ef8196068a243c4870f2d0dee0898d2c816f021c05b40d1835e421c6ce80ef027e424c10281ff0342034415f40b7838e02dc4f7837b04522c424f7c367113b1a5c84b40b7913a14c40e389ef006a41641bd8d4f10261f047e08749028e355c031843b2212441c06d80b71615353e4d68ee0913b071c44e89ef875e2c7a44ec1c720b227bc58d8b23102220c440a886b101a0fb402d83690cf22c7c2a4889c93df00d47dc8b1e913b17fc8728f4d05a50dee01a8b1f0a920ebc67a8b22838f22740e38d4f06f608a45b8437b8a6642741bd83a7176e10542ff8b710aa600d41f68ecb175e27bc4d68ef093df17fc5408a850d3e0d9c40a881710d61ec44f786329d97154c01a83ed06d231dc3e48ef1166610ec3838f8a98ef016c40a880d102e21ac3cf87b10c66131c032437ba13a1a7c1b3803507da) (ReplayFast.packedGroup 6 0x1cfc8144ae98a36321a572c13f05320c3a228c451014202f23c9c2990f252ace5598125022e2d22524c5b1149229142db89e28f27010c3c94a21889210e20ffc20503fe0afa4cac233202d1e4e1bf837d0a8a10ec89b41d988b207623b8c12d2245020e72a8813195e1f0422190f9013233040a990070161018e04180631a59026e21d8dd281072c7c031ca430136018c0418ae30ee1020e0438ae30f25018e521869b01360fb44ca8a21010e020c0318a81150a2d7487a835b15c609f413c8baf040608cc72a8443057e20344098c9f195e2b942ab8563053a2ba48838311025a30361728dbb168d2ba65428a810e5a1cf426c86c5093e12640528b47210a2ec2572c69b1e3e2ee2510ca21163128ce34d82070ace44347ef4a2182fe1a6c1ad827d09e22c9478f87470bd20a743cb878f15ca0c424cac09b0e1e026c585480785e6402a0d0c4af028e0bcc403810f0e7e1d3401380a71b1a087a04dc1a11a5a026a40bc08316c5068604d85851442290c34d8a3307da00d44ca8a81150a2ebc0d08545102e0dfa0d0c69b0c7e2ebc077872d150a2a0434d813f06b6068467a827904fa144c19d8cb115d22d1a0d0c13f06b63d040d08dfd0a2632c45a34bcb876a32da5becbcb1785288604d8a210b0b021c2c24a2195d6290a4cac0870135182e0438a8481bf18fc3a5860a81372c7c613809b01de33d42998c0c813703bc0c28a331486321434d80ab07da00d458d8b7d00ca1e9c3d587ad193e2044657837f06fa151421d8cdf163a3cc4586849f0c7e1cb48858429132a2c9404d870701be288267ac13f06b6069a5beca6114ca1a6c5be4cdf893214545218a3307da00d42a28cdf00ca1eb46578ee309ad337e089811f017e2c3404f8f410c7e0c147484cb78a524182642caeb184f05fc58c4aeb88b2050429790ea902f205c3d880650226047c5758b4696fb044c08f8b0d15d70d6c04f827d21122ba2521c0f7156a290a574c2031916039c8534ae78e920c62519ca330106024458c4abd9e8212dc6874a339466428254bc74f07f61912519ca3315ce2af454b808716b92a5e34d803507da0dfc4068c9f0f6604fc1ad837b04fa09e4101822b00c6021c5428a97175e13c40f38233176e2d1c0738415093e06740a9900300ed2b9e01a83ed06fe203464f8a4300c62c3c34d835b04fa080c13c823315c604fc1ad837b14ca2c6c0f380e7161a067459281530e8e37e4172831495cb14ac7254ae38d36183c8194a978d3604fc1ad837b145240cc3a783fb0ac60f6c75d4a3387da00d42a28a9700c62af434d863f1e8228a4396808715022d745d78a85027e0d6c6a1827d04f22d1c1018233093e322c07384c71466144c21d8f0309ad2af607b8ab5810e2ed2559cd1716bd2a5e2a28a430d3618fc3a38b24948703dc5904a3d8d36391a519c60f017e0c1410f8027003a02f2514c69b21e121ee11d887a81830a2c0604a1782420192504c6f50de217e24efc35d04f926ae1428289039d268e1ae90409333185465b487b847e0afa3c9cb1b21da2c2a357cc8b04ed174e1798fed04320f6c80441ef846e359a07bc0a3006a0fb407b81ef16ba2ecc2a4837f101a205c40c87b101062c642f08a090ba601945b88bb7022e04940908bb9048210845a38baf16661d241ae807f053242da2f0c22916e2416411a8de519c62edc5d083d5226a3ab20f7c0f703de028c01a854f0ba602440bf912d16cd07be051803503de153c7dc880d1032021c0488b0f046a41646718b6707aa101c72d807d16b601246d5454f81222d8a0f7c229014602445aa41718a4e388a0b7c2371b4103de051803507da0da435789df16ba03dc3c98bb114122dc41039093142e05bc6478ba1081628a43b88b33205a048403287ab10220dfc2a2813b1cde337a0b7ca1713be028c5ae80f714122dc43c98a81150a1abc01a83ed14521dc4599812100ca1e9c3d58c9f1022438c1bf816f02e215142a782070b4e094c85d813b1b3e26944d18999057e077443d81ef0bc226aa514c9df01462d7407b8a09203e2dc2504c03507da32b440b87b100ca045c0928121168e2ebc4108b328f271abc20f8a1700fe285c4ef86af01462d7407b8a0916e2081c01a83ed02e62d1c08b80650f5620441bf8ee10a8a10ec67181af0432352c0e883db0606010c3c98770942f08d43574a09806a0fb465688170f6201940898117106e2d1a07bc9df01462d74357822916e2081c7d28235035e086409082e5040e3e9411a9139168e026467183d51b2a00d41f680f70fa620441bf8545141128066a183db1fd9277e04886af13be028c5ad8a010806416421080a316aa32b44068d55103201241cd858320d528060518b670d5e00d45008cf50a8a154c5aa8a15840e282611a8ce31b3e4082500c0910452028c5aa8207046a338c0d783d5043201f413a801905fa073a4efcde50d5d209634f8eda8fd31a7c376c35d04f11abe37686ae8fcf02445b446ed814605fa357c0a30cb72c642c2c08316b902de0438b10814702dc7a18e5b0146446c05b8f431cb6028c251869f0e0e14cc83b83670f2a1e5c38d90c31c9e392c7a890fd00fe008c1ea822089472ee41d48bac845f04b40ce40a3816e44b411780b71e86396c2c280a317562f3c251865a845f16141bc80b71e86396c1dc80a300e20614129861b0af6)) (q (ReplayFast.packedGroup 6 0x3f2c2a285610c5632047a74105812202bc5ac818d16ca37845b1804706c62d7c1fa8a6b14da11544f08561046a06bc6719139210e04141ea802100a201fc4d7817c86c70eb41f3805b081a08d40d789b5020a2cf40248daa831b011c5358a6d07ee292c78d4111a1ca1cb478940cf8ada0edc2fd40af943a04441bc80af01672a1406740af822202cc606836308fe0ea41f0803b160a2bbc58186790aa636346568e270b0e423443181bb1026002c0c681910f8202ba23fc3a907c200ec581854d0b0e19f443181f113be2c221b1cc0d016604441d483e1081a0dac1b18b0515de17fc33c8cad102220c411a842b1452144c57f8b090e0e1a7c23f436387522c2434d870715c62bbc1f08aff0a363ba48b28b010e5a149c1b14c0d81662bca526c52d0e8a0fec8738f390c7902ce04880b288ff0d7423f40b382220ea407b83e100760de41c98b65165229341dc8b630a9a389c2c3867d211a395c431800b0a26205440688130f3a20643e085cf1d0e1be423384930916036c21d80b3016206ec08d90ef167a294e1fd8c86949b2ca41d480f716ca1a6c86b860f21aa0b948198b3d16be39546c98dba8223044450ecb7116aa024457a473f89564242329c389071e0f3c6f8454f846a39e2088ceb70ca6153c39f8a1d0222292e34e8b68822328745368a6b0a9e3b6c5b18b2915e62d7c09381110a262da43a3835d0dda277c3cb823905c6084a517c60f1ced28762a7809114ba2bbc52c8aff0a360f8c76d8b03075a439441787d121ae43541728dbb15e10546580875315e2107c0b9851082230eb41f190e5105a206474384671d5a002441a879d105e19f42c38edb07ee10341b583930c92292c08880df0896294a088c3ad0cfa161c1c986490a8a15bc80685d1143a29344d981bb0a6a0544517841f1df205cc18181111ced294e1fb80df07223d0400d843894973b6c1fb87471e3e190c80685fd1c5e294c8ae8a4a8e7f3adc329854f07ee0e4c324873f15e611547628b030b0e19f43a78ec7160214645848dd107b636da39fceb70ca6153c1fb83e701222ca422a8ec516c60eb43a7908f1d8e2cf45b0811b094a1cfc41787d11b6a0b9486b473fa1ca144c5b484e10d3a44122a7c40d06d6153c39f8af315de2c1457f85ff07ca08d4514c9b515e2017c24f912f10562c043ec841f1b2a387a4dac2f31fda08641ea8d768e7f26d41f3803300b60dac2ff8679045202445948b5f024e37d46a08c850f4e2da43968b631d7a0d7434f870716c2149c3cb454f881a0dac32483f50a9e29745798aef160a29642ff83e508aa28a43a4873f100e44bc580841f095214847b28d911e8a11a46134a299d8e423c580912f15e126be7638e9b184d153e4da845507ce016c1fa840d06d617fc33c82290a9e044c7a4852d135e04845b4454f87ce00cc11480650f5e21ac26285450a963f9c2a749b581222d924d7c0911651194e75b840d06d619245428a8116ba2bf4599805b024237ec5da8a29175e0fc476d8bb30b0e08d486b8d2d0c1e435460682f5004e00740da8581168e05443ea86e11c5a1b144d7849f1d360f1c72586531369303686b90d518193b6e1fb85650d363c64762c3f7076e359e2b2838894532ed41fb8b5d15022a146b384550e9e28a48478bb31d8e438c3e9881d1d0e119c86b8d2d0c1e0bd4013801d036a2a5c76986e1190210e2514c5651451359e1fb83a708aa359c1c54dfb96ba2bf4599812100b60dac1f98229142e1e9c0a58dfb1d8a32141db8bb29bf72ccc57e8b5d07e608a450b87a70bfe016c5d78ebd093e2ec46fd8b469d8b016c1f9836b16662d741148a170f4e052c24b87af10d617fc1fa84551efa1514319872d1d622ee275bcb9316b228460488af8903f207c42484f6819f3bfc5c980cf14223ada652c69b046a435c6968023194a01f275bcb5d176a2bf45d783ed024a08d486b8d2d21aa0b940118b47145a1f4c408807d194a396434d8bb2994b09e418090ae945b43646fc8bb102a642f2508cb93019e2ed457e83ed00760e4c3248d2d0c1e06cc0da8a97206616942a286750d360ee488e8bb30afa161c3738863142206ec51640cf819e2dc263bc09f1d21033e5c980cf16ba3bfc2a9803b07d617fc206836b15fa016c1148eb7175e049463b80651de21ebc3d3886b194a052a75bc0f715021164762814d046a01f401080190046014c02880bd210e3ada762c39307920f4c0a684e90e92128a68fcec510d9033e5c98b5d16e23bfc59980cf0aa62bf45d782291a3d033e1c980ce86c70d743cb40cf8aa60fac2ff8afd0452048407b8a17111e0e9c88e87af0f5619d44358811177218cc77887070a5a1cb421d8797091612541b180cf01e93aee16881f6900f2bc409dc235095e04ec4034ea59d0a2a5a50bc031142d39be1f3805b06d608a42a5814b10ca13123f0c7e10c5d39762528e5d1c31039620f80e49c4700dc2ff8229189131ce1f283e318e537f64168653213d379e1b590e51aba20b26efc3e5183d213e3ec884e9ba31a743a2852d0c7a403452649a7875a269a6e2c8fd037e2422642c54b190936ae24f8eee9b43107c7804d8d8076377a6b3c01d1a5b08d47354d178a9a41f250ec67d143908be0af822e8ddb1a743764cdf88b236da658c0992161277e34e89de990f1d3c7524c85845217fc33b888e984f) (ReplayFast.packedGroup 6 0x2d741f38a6b14da02bc1b58393009e2d6450e80df16aa2d940198229135e2d7c11a8a01167a2acc88c8f7a809f03a407b8ca516c9013607480f680130fdc78540019dfe02bc0008009009a0eb402780911605013e78583c9079e08d477e404d874e34e40228afd175e01345d985871d5211745da838b071e19dc1e483cf0a8a013c114913316e1013e2ff83f100b610341b5862f10ca20e40a590690cb2127c5d8822b18c62d1a026c045009a2ed41fb9064809b01341148a1d16e101362ff8d39175e04941f8805b06d628842b68b7100660b4a004c001015e0134027809114ba296458185870cfa02cc57f851b07c643944178835105a1f4442688191d5a3a1c004800b08ce041458283f721ae34b472082e5004e04d4578849f228904d617d813508a63b4a09ac2fb1e2e3b4a082c3e3081a0dac2ff80052232195c7cc849702a102ce52c8a5d01662c0c69f83f508c6296452e861b020a053411a80bd07b6185c274874d0af104161f285ff1a7e118c52c8a5d008a0dc411a81af19c618646f780a1099200b46b98b0100a614646f3813515e102ce1c38b04809f02440278e131609013e20689af15fe0f8c28d836b0cf210ac416911914662bc2026c001015e2bf45428a8101662ecc0268baf024a013c5da83f71c8215742b7823521ae34b486a82e505ea009c0118b470d8a28b422987d3103a3a1c233843907a601f2027c12507e2161c055840d0bfe0d8c33b8b711f4a431c11a81af03e2151450082190ba22d1c172876d10b901365d98a7f15022a0c54284bd1a7e15140828b71009a0e1c5da404d8066161c02d840d06d617fc1f982290cee18bc432886910da206441c814b108a1ec47568e870cae19642e785d100ca013c026842f06521c5c27a82d1022e1fd4253410595022a142b040b395fa000405780b3175e04940828b7106c6384c5da436380660fc402d836b0bfe08a4169c0650f4e052c834849f17623fe45a341058ada2882059ca15000302cc00083630209000605982d30722024457c8b0315fe0f8428d90e5105e20b440788191cb242b457a80011f7238cc58240b3872611a467480910166081c05780ab1f4911a61c88a11072202441698391015e11a457a8aff0a3600ec52c8a5d07c208d45008af100be127c08c8f7908761444582869b21ae183c13c82ff01791446206836b10dd11a6508840d06d602441f0820715fe146c7198b050cf210ac417882d101e44645788e03219a151461a439195fa02cc2348b9285a702bc28882d306c60e44508836307260ee404883e115ea2c0c72c803b0b0e19f42a6908d102a2034289879d1032173c74384590df2172a1c8c0af05a61444048804307260ee43248b030b0e19f45258a451c661a840a6829906ba2b9a169c51101222c240578a590a220b4c52e869b149a337c2b18fb485a70b4c0488b0485a710341b5839307222b8c60682d301ee08a45b642d387ca19e42ff8af915ea32b42a98815101a2044403886b1062017c315842b05a61cb428984971aa530360488af91b1a2bd2571c09119d11446057839315fa02cc5c983910a21292e10b900d0b02074a1c8c459029a0e42519c23514012886022845d076e0e3a1c8c043040e0a6451040df87ee01142b2869b0722114c06f438787ee0dc40a6874f1a72118c69f838707a613a2514c57307ee3902510c0c3004e3ff250ec2070ada380a2b0c299029a34e42318d3f07ea02fc2b08489222d285605789af876e34e24d1c2070ada209205ec21b043a009c00e81b305da030c05e82951d4102be77f80ae8eab0f8c7cc882f0261178609b8e8e8a9f10ec79e436387520eb45cc417388aa0edc74c40b381662dc2082c393223a2e4a057c105015e2bf2053c0a7144102be08280af07260d8c5ae81731726144688e846981ee38cc5da417396662a04542840d06d619240b98baf07ea356c78e8511176a15842ff83f3190208d40d7821919c6153c17a902d1bde113c4d7846882e7011c5d98a81150a38cc5da8173074e17842b08235035e086467182f5079e38b41c545e1808e0e341e7913282e70fc402d8173142e178411a81af043244e440d82e5168e1f446dd41738bfe0dac3d381731d7a107c5d841738cee17fc2c3840d06d61ebc3d3884d1032052c75e86591d5a127c5d8822b00922d1c0b980808a23011c6e64363820a0d8c057446987aa14842348f4486c7268c5dc42a7876e2092082c0af081a04141f083a906c614445798aef14ae296c58180390b0e19f47198b050bfe15247dc8863102a2034408886b109a1e7440c88311bda195c32c85cf215a377c19487130eaa0774168804d054d27861f0851b19f23952288c363020a0ea41f080af040e29745798aef14b200e45198b050cf228542a2837f102220c46ef8b011612368434f904104ee08e4665447f896a05cc7884363820a02bc04883a901ee04467198b64820b02bc082836308fe2be45778b03075a044458283e5075a19f4577851121ca307c28d8b0116122bfc1fa8455135f1d2476345118bfe161c206836b105e20d441687d1109a206432b8ead1d0e1d4c0048467000a125c27a8b01083e141c288852102a605cc57f8e1f15e104465818a5914ba15cc72883f7087611547178aff0c8a048c28d83e3022111fe08280af1bc22be21b1c10515e506361fa8d5b008e))) (q (q (ReplayFast.packedGroup 6 0x29620f7ce7b0e2e186c0f786a89cf71a542b0ca71150202342b08a6089f3347427c4e7994e22a040498a589c230ea47a34431901600641d98e11079e184c1c5838d0862373a6b9c56f1ae539d65c28af7024e2cb2737c37106ee0f642be857f0d3239a271ece3d0afd39a61b883cb0c8615fa71dc1df03f517360bf85cc9997107c2794c5d800633ba628c0931611300e601911b1f512b6e1ca8c508cb7332c62e8b8282ff05fc32d4aa195b6024c5504c7798ee0b4c7344c3b80f633ba617c15919f130a62098e3a97eb30ec5fa8117185113ce029807a865713cc19590468ca319447b54c2d95e631746658c2c98130fdc6f94bff8b92414a5fbc00317fe2fdc044808d186d2fde604809517ed2ffe6178bff01163192451c8a32075397e58d808d175d14361e483cd0a192946198817c9493016420c916093ef01345ad45cd95da16d657e808b15e516c64fb8a490b6216d42e689f093ef29242d88a510b7227da2e1c5451cbe170c2dd88ee9cbf23d44c285bf12ed31c658f80871605300e88d8b98902f2c0c40b8b1e97f7014c11c807897b32fec5ec809318052fee5f38c53010e2fea62ccc7118b219e46294c718d0e19ec6384e5987ca436a726c467109d37c624c85151be138be1f1849f0eae14547604e038faa0f141e344d1893214541f484431caa2034409881120d232bc41884d10c3a04c26fdc61307b913fe27f86689be3049c1f380310752110c7bc4ded87d2020a6f3c01d1b81003e79b800e9bbf08dc74e4dd18d9616ec37f4dcd83c6094230bc047035e338c7fd83cf0c2e37bc4f286c50dd2075a655c4211955020e08e808282f3015c0bc4dc7879e3cea6dbc60f043936ce5cc854b16d936ae36086bb09751ac635886bb0afd1a2e3458d9d8c923232455c6510d170bac3458879115536462e281bf16ed362e15c82ab041935f60a48cd29ae70dc477c8eaa97973be47a0450988da105c077852909920ed476e8bcb2032124c22f858f0e1a1b1474f84b30a11313e29484b5189d213e70f884f214930d60208c3507f210746b94d79813200e408d8ce11fd135de1e68d7386e23bcc0e24c35879e30d26b3c14319a5085e2ef82169467078c5194d5d850a0b5c15f4d53867a39321a5c32519e50d1e1a5829f068d0a463678291148d35461a18d399a0a291a67cc3e91d69320e2998c82800306140004cf786d63572660c3e919811f761f287dc99bf0fa46d94c5d81263172665c093204904c61f18130987f146c61f443781b210da647c3e91b8d21be2928c8e8b9f050c2e744a7808e129a40ac327102912de1ff886e814f12dc0534c7387c231ca659c69d1e3d0e6602a8398994b185484a47c987d21f2255bc097156d21d620888748f37017c3cd41b9806e06e2206c40d1ddd328639183dc99130114077845d1911323e2548f62990f1084126824f1c85320e1b28e5e899719e4265414b86d6052a63ec41d1aa1318e1b38e7a85f7155c17d4c41808218aa3b6c69d0e8a44143b64c358c26071260fc3b50e111abe6aa805104821a5488786ae981b355402a8e7497df04ac6694be3901600643154ae78bfe3bdc6504ae3844a070a559c6691a1636c203ac0751c3d175632f85d494d718e475f40838072020a526c127196637d23f8c2c30fe1291619d8634943b28745cd4a33867642e2516c2ab069e0cd486e48558d66215250ec229044e310250acb9b17ce08945f141eb87d244a205dc07b00fe00640f580e70176390a332c66503da0412169c4b905a51db63a28e88861733940a0876d061635f24efc53b074519b620e86730cda1d7435449af80323b424d4c2e51b7521be3a38bee8a830fc488541e983d215042d04863835e362a42ec5c9148d1fc614787f103f1120e021829903ad033606580cd00f511e623c8483074120e603e833b00f5205638c82e6886f106c88140d3886e034c054480785120a1c10c47f5808e081c25347d3810e29823e7c05508360e8a3b6c14101de3a2a38bc4c1151d19661da86588df31d3c80e46598b2217e2145c28905160dcc8114303825e0c0a2e7c287050a173a315c3f70aca0ecc1c645cf86b60c3a2e5c04703ad158614482871cf9025e04b856114c2022c535456194e23bfc535809114b1144622e8e98898b00fc26244f58752290a0f7c289050e07ba262c2071355130614482871f05129e14482851d9911a61fb83b31acd10be67b8a768723090421086090d2219b21c3c4b513510d8e36a9056860712bc86942fb8ac639fa17bcb97075e2f12169c09f05ee3a420a8c235191d04d60238ed082231f3c70f41058a7e167a074cc7d0a2e320a059c0b3009a379406fc09115f502ce0268de5174102be3f8828e814f11ac053404f9996393a026ceff000202bc5ae8af314da29ac0278b63009a02cc5aa80df16ca0fdc720823521ae34b4307908305ea06cc7698453017a0c0c7518fd081bf00cc1d6867d07ce10341148e6f0a96125c262886d10d61ec441a80650856044c28984c11af22d7a059c04d000202bc0598001015e29ac536804d0ac22d7c0278b5d16c619f41b58235218e367489c854503e22cf44d3911910b902ce5148b64809b00045ae804f16c60eb433e858715e60f9c1c98b59006a01345b280b316aa153443181f113be2da2059c00107262d745798b59009a0442027c00115e6) (ReplayFast.packedGroup 6 0xa647fb47eb94d2299c08d8b27010e024c5868dd51681125e24b8ddc8fa7021c586412188aa17da08dc11b0fa6048459e81130fd60fec401876d16a5200e5a387fd81262d023f5cb470fd62d3a3fccf5103451fd6298903c8fd7024c5a080a3168611547e08b528fa7049c08d8b488f0f07cc68b47739c863cdc83c473f9f5a445c2248c268e6b1bdc37a839e8dd71cfc86242fb8c1e34dc17d8a9688c30d7c3a38e52832f0fd425584ad1b9e0e2423083d307b632042c7854300460e8a065c0cb067e0732080c2ab055e065c080817c85f712ac1e982fa8da30f2c00f806a85230b1c14846c38366090c735458b85720aac10a41e183c219542c546718ce2057c01080788d7f04b485146b98932104479946b78952412a357c44306d2134c41d883f0f3e20442fe8e390f911a9630783ff07b918c63bc87688bbb0b740f1820c8b9f196c57b434d8532011450d80c309063ff4050809d1bde07fc1a682f1061d172e2b683b70a1d158610d821d036a0bd471644d19b76364c3e444c58c320bd46d244a785e6087c0da8c76885f183c1fb8fd7035e15cc02390ca86f720e40be436380b2166c1d1434587c63664215433788421aba191c035023e127c7bc41998086218a0c0c337019613f40cc8e4b049a0602189c33b1c390ba619d8dbe85cf1b5414740e18966141a064c0c901c1053e0a78e8e856f0a241368a7685130a2438b42a98bfe1054415429f840e0742144ca8114e20a2477f8a710626025a144ce7b012e173c538427f87521342136ca71043209b2139c583099509c61db8dbc84db09b43e98a8084db32fc52c4219846a201a0f7c21904da13040f78ab904e209cc5634271843209c41368acf05120a142b685ca83df09b410c8acb012e130456881ef04522a740a1856106f60d7c352426d898209fc136821903de1c5c1128a9b1f8e000c5608abb1ace025a13fc26d03de089c11184c1158909b626081ef04da089c547426d84da08641448285053e179c0eb803f008e09fa14fc26d04320a2414281cf094e00fc13fca9f04e7000c7e3426d84320ad4154821504d909c626085a704321584351426d8d861adc1448285039e0744023857684331304136871704e2086414f8ae11582152c77f8f730b9e2a945578ab7197e3e543a0815515b22b7c6478aa8843309b438b81ef05120a1c139827f1536086411a87d284ff07bc38b822914b109c638b826d03de1a7c1388345012e09ce5608229154509c634f86bf0d6e0a241438285043209cc1888f950ea109b613684c50fea1c5c5408a5914ee028c04b426d89821b0c35b8289050e0a14136857704e20742136c289050e0ba20f7c71704da07bc13f8363012d09fe191826d05ce09fc217804d056e2b74020828a885f09b40f783638d3e186c1a2c35b0d7e1adc143828506220c3c0a387508683107c292816b1ae10c8e191826d05ce09fc1a0834514ee01341b183a915010d8e54080a31b1a3bfc54d434595ba2b5c55f842f1b190d061368de505cd0c9620d80551f9a17741d2432384da07bc26287f504fe0b9c15b8a770627028c52c41ef84da0b9c0f78a811dfe3f1453b80f714b10ade0598ab683df0ad415982a9056e2a2c0f782e715020c4c30d81ef0d4209b404b8367030a1ae413f8253050e0a1453d8587140e2814505831b05820d244028311111a1e043758a1e86271ae41d887ce85d3011c4d5827184e20862173ca8104da39ec14fc5cf012d0a0e025905e84ff07bc549426d95021c5c30d826d14ee000c7e4426d856a09b415481ef0e2e186c35185ef041a35ac73c426d950209b413f808d14c109fe38b861b000639e465f8a7684db09b40f786750e2e186c35286a315a62b2c38b85ff012e06141f28a5504fe284c1af8acd06f6044c0a1812d027e2a745568aa7093e37d4447803117da1e9c6a091190da21c541b7836d10c2200c4458707068e41544a7426d83de19d414382851cfe09b45698acb012e284c1af8acd061e1c5c2ff8097030a0f9452a827f0226050c096813f153a2ab4553849f1bea223c0188bed0f4e350488c86d10e2a0dbc1b688e110c2200c1a3426d9cfe07bc54087170c361a8c1368097028639e2136c289050e09b42fe821e84db169c1438285062609b44e689c1133a1df43c487870f1627544e889d3139e1c4c3678a47099a40fa136c3130b4e1c5c1f2867505ce0d041748707068a0a7c1918325064e09b43f588670fa218c414189d90efa27ea141c715148e0a4444588590506387c1b142e987ca19d439687870ee61e0431888e111be27744ec886505d2291c87088a2868b0c4c1738341068a33cc4ed43458efa205467989fc8683169c3fd87fd111a2284523870713b21e1c4ec89a113f21e2c1b184cd13d50b9e14289c313361df43c487870f16272c4e389c9138a1c6419386c9099a0b9c4f987348627169c04b8185050e0a141a0831313820c6c47889c90e2a0b9c3fc8803068a32ec38389c691e30c6c3c089c7059a0d143fbc805111a1c02189c3410b4e025c0c2871707ca19d41608d3906360d144028801111a1fdc6938a4706261cb43b987810c6223c447989fb10ca0ba4870903a86270a1c14283129a730d042d38097030a0a1c142831305821dcc3c089d513a234e47b04e89899a1cd273fc1ef09821a920f7c1ef0d2e158273dca61010e)) (q (ReplayFast.packedGroup 6 0x941b985a51aaa01a472985cc8b8b09bc1ec83cb0c7a2f341aec35d122227ec486435d93b6189c312897884df0d7403483d907960ddc1b8826f0c8615ec2bb8a13036e1c0c2e1c93305022612137c0690796007c01283d104dd0d7603483cb003e00941e8835d0b8609be2dc89f907b20f2c321826e8b870f641e5864317990d761ae80688b7f218448c435d8c360dc41b9835d04de0ee460189610c4e2402137c01f0796073c035826f06e2081c2f485b90d621e3c3cb85cd067a149c120876e86bb186c1e5801f004a0f4403e835d13fa16e61b38e5286bb0f44012807d07960dc42bd8cc5147e205a167c6490f41073e034835d039d0a9616782a503ba247449081910fd5073e0e780690d3e09f22d9c70700d1073e0e7827786e20dcc60189a0839f01a412983d907960ddc1b88373039e06dc2d9861b0d3a09dc31e857d0b5a1b1c60183b912ba257c168905311221f9443c86890c92167471d895a8b670dc40e781b70af606f61b8837318060ee44ac81bd1201073e1ec83cb0056007c2d985b903a6073c3218a128b7316cc034869d0b72284c86045b994d216ce034837706e20dcc5bb827b04ee1a5c34e859d0af616e44b9427780d209ec1ec83cb06e209dc2d986430af516ce4ba85b312e516b61bb8371135509de1bb83730b4207b413b427b87b20ddc1e883730b5a17142df899d0b8625f42d0859d03da19bc3bc827a933b0ddc1b883730d2e16744ce4a698056007c0e947f580763e8a170c60f1ee1032e17080ca8d6f051c3fa45238a461ada2adc55b1ce10a862b682a08c630ccc3184a6787ee3cb21b1c41906c529561448ac6949b007478240bd913602f23afc0d10ebd28261f48e0e838f28240e34a2380623122181c3e91ef1068618181a0943f0fac7844a1d941236e23b6c3fb0ed9286e1f88a4c934f19f44d349e1875e2782059c185016523ae1f59112800b0dac002411581de04520e0c92f11d6236c0e088d693f301ac4fc48e586ee0dcc4ad8d0111c928564b280ad1265284e1bb837121310ce619c822094171b9c2bf4a0786ee0dc436d857e940b0dc45cd49fd80d617324fdc623121127e603e85cc85fb0dc41ec802b003e27cc6d282fd1a12073a4f9ca1d142927ae137821a93bb23dc4b089791b2224da4edc9750c52261a455c5c3115527661ec802b05fa087a4eac25f11fd274e1bb83730cbe3232497cdc5037606f449749d186e22dfa48fc91704d6247a4e7caa1159127361e5801f139701ac67749c987b200ac10d49c786ee0dcc4a48d1311c526761dc895a8b7725fc2dd897291e323c44ce8984938b0dc41b983b8938724ac173c2c105cd16e62dc83b912b127062db85b912bd26ae36d857c93430ee4472499d8b6e23ba4cdc37106e6300a180c301129f0f64015821e91e7330470581871c3d23c62d785b311e91f9e0f285a480d31b440348bb90fce2c2246fc2e521b122ae4ba88eb0b9225da034c371173e0f2c00f806b161222ac46f806917a20dcc1bb859d06e20ee44ad8bad0b0e2f5a034cbb900d22e3c0128d55213922ae36888aa83fb0b440fe48ab9156169c0348b8f11be23860318b08915701a45c7802507a2378a034c8ab16120f2c00f814300d1237e1b8837309462e7a455c0931771228e20f84b31bf522861fb8d72911f0fd422a83b1071121f60b18d8690ef2f0458d8d55170921a629e8cdd0cd11f1e1f48f810f91122e378848a8a7f16842d1853f0eca10743374713846a19c2229c2e108a50ca6194825d1155111e36487131d1110b61668dd11a0a21820fec87d03f90cc62ec900c865f0cc4197807e819310b406487c7088d177613785dc84cf099c1a1486783160d1a431c4071cb10b6e29982da863b096c18e834890c30c741a14845859a0d246828dd09007115427247fd9d3e0e923f5cd030dfd020675780808fa71bd40f682be8a7b19a40f6866e89d307a42d0837700590bc61788b4688a7078c17443bf9a7e33646ad8c7a869b12b438e84e885e30bc40488b3c85e31f4c1a6811b164e044c1df84530fd60bc435a86c10ffa0d6c8848e3d14450bc6089811b164e0d343e987eb08a60efc5348a670a7a155c2b186c501262d041ad869b062a43d4857827d05e2080c721453d8a7a200c14d91070ff9200e422857c8a7b14f40498d2d16811fae3a38b5288a70efc5348a67008a1fac39e8ed308a6200a3f5c3bf008a11743f58803814234423f5c5650ade0fdc5348a671da63a143f5864308423fcc17a83148fd729a42b78a671d0a3b4c73b872b062a0d6c3fe43bf8ffa32cc5a9434d81262d041a6811b164e2d3c0518b4306b6044c5348a67010e2c34077845d1e1606746a380bf07920594010829510ed09c6077845d04e10d36089811b164e1fac5a48b4f10062d4c5a6868310c20d3459f854b077e21ac41a808701262c345a08de5046a2d1486183ad02622d2a1a6c7fd05323fdc1af8ae50e4229a453380a316860d3422987431bde06c4241486194d2299c113822916822cfc05190c7098a2d0c6f784530699200e08d8b270e5a2d4c40182291fee0a6459f480396a61cb45a688030a962cfc422d1090ff9200e4308869108a1ff45a68683010e2c341af8b4d100644446f28b5103e2269c5a24861969a0f9c6fb8b5101262d04401c35f0d2e38044018ff7052a37040d982129007) (ReplayFast.packedGroup 6 0x26040ef8ebb0fc61fb482640af85c6169c0c8818903de02bc46d81fd126902be17185a703220624057828111e902be0c881ef03aa0b8c1ca84e90586169c4af85d912fe077c05781f689d3169c0fe4395839e0cb61b883730f950b765c083a9170507560e781890056007c0ea83d9079618f416e42e385c606240c888ab0056007c0ea81c116ed0b8e0c482e306590d7645f826911910cb619681cf032206241ca835d17110e561bb83730b42167412681cf19dd0d7647888ed12fa17244bf432d86e2007c1968f050af50cb60c48d7a85cf0cb45c142e386e20dcc4e28277180609a44ae42dd86ba070462242bb976a083e0468b2083230624860819080530f6400f802507a200a41b9853d09d219a20dfc1bf11de09944a641bf84d209ac471419187b20f2c0c8863d0b6616b20c8c189039e0dc41b98a070b660ee4601827713ba25744ac892b04d206fc3118c448313272417182dd041e06dc2aa85050312078c0c881cf06ba0e5415d82e71266261414085a704290b9e1ec83d106e6189c17385a70d0a1a0c33b886918d10aee1ae81b706ee0dcc64a82bb05ce189c2e142e791fa0a0448742bb8c360ddc1b885a719a20aec313890b0b5e243a15dc933130a2594163904d05763482171c20f036e1554282818900d227240c8837706e60d741ca878f192a0b8c313894d1266261469e82e685c723f4485890d121e16bc140420f9392177403489c903c6073c29b82e30e0e083a29bc5ab0a6e15541884537832201a43c787970aaa073c1e5801f004a0f4403583190a6e30ea2d5c9c903c6073c10645558a0a06442aa45a986ee0dc4505455587b20ddc1ae81cb0dce39a229bc4fd020114161e5819107b2190c00f806b039e2f740018a0487af1bc4379878e85af0b5c4c282d712fa16ac4ba42d78b7616a42d78976831306444c3850507ae06444c389c903c6073c1ec83d1031219a416b85368313073c0c88987031214de29b896083130dcc1bb89c9192a26040e7837114aa06441e883d907ae3e9c3248987079615542f585f10c7a25e44c580690312254c3bf897108520d746334189859a3744444885b1ed20a8c422818f031222f422988d48aab0dcc1bb89c9192a26040e7819107a20f641eb8fa7130e01a41b88a550c920ddc1ba87590d8a1b1c381898b0b5e1bec62a8c65112210a443c89710d1214cc30d8bf685af0ddc1b982d687af06444c389c9039e0f641e5837706e20dcc646898107ae193c4c7833d1b9a155431e85c50bd3000c62c8c568b8b261c0e783710d0219ec0018c6e8aab06444c38505039e0dcc0c8898706e214dc4b085eb077114de2138b8287af06444c383d70a0b098c48843d7839e2e321cac5e90b890cb6196896f084a2572196c4270852255a18ec37706e61f9a17ec08b16250b5e2f185a08597247c12d825d12990786312897c83230bf40c8896106e607841b88c0284df0abc15e821484a30dd41b980d708e507be36a86c9126906460f0837306e20ee40c8875303c2073c0f782b104dd07be0f781e103220c740f881cf004a0f444cd88e512860b5c32486550d46246430d81e30596114c651807b04a20cd47eb42cb916a34bc0c782cb12be1b2439942d783220c740e781e11336250c19087530f42229c3f6821104de06dc16b89c2863b073c0f081910ea60b74137c37706e634041ec802507a2084410a81e300fa19cc6778cc70d4506460c881cf1399064603481e1039e007c01283d100fa09bc17e8191063a19843518f05042230b47eb8f2b1c950c761b88373063906461b8837303220c76601896283230f44012807b00fa07bc379877b08a6064217ec1e11389064617e818f0322251217ec8b3032622da137c3d1004a01f40f182dd042907860e783710bce09bc0f080690d321df417e897b139a000c5cd862912250bf60e789cd03c201a434c826f129e0b740f781cf0796007c01283d100fa01ec0018a3300d601a43c583d707a21df4283869907960d7c17e82ff05e6241448388c109ce13bc2668bf483c309bc4a7832d0bce17b42d3837706e634040e783cb003e26044c5897900d21a64349877d131e191c444885b03c2248c0f18251000601ac17e891084df179c2f685ef0b4e0ddc1b98d01039e0f641e5802b003e01a434c869304de01ac2aa89091216243c47f86cb059a1bfc44a87a3063a0e5410f431d803e0f2c0358371004a0f4403e88fb17b22f742a9831c872b24040e7802507a20cd46e6800300f6141429b8395120915561ec8371005627cc0018e948a0b01a41ba83730a09149e0018b7e8a0b035c23985270a0914de1b8837317210c7612d831d1886022c5fc426f841206dc03486990bce17b42f785a706ee0dcc68081ef039e0f2c1b8801f004a0f440358cef000601f403d8b9b146614dc4b989591212251c13789668a6f1ac4485890f122223fc29b86c9059a215c2aa46b186e20dcc3148953130225844b4826f84c22b6a0e7c26f039e0f640158f868cdf27144ad45c587b20f2c1bb83710b891896214896a84df0dcc1bb81cf04de169c68983d907960dc44e28c0312ba256c2d785a912be25642e2c6db0c8615da137c26f06ba073c1ec802b13d618942e2826f0cde16cc2f9466f8da2073c2e283d9079609bc31e85f100d21e5c2998b65160a02445da46258da2073c2e2820306ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8c18681d4805300ac00f80250eea1e0c3c2837706e602bc4c2898d12fe09ac19080290b4e06fc3888721019a24fc213895f0bc623d41648191068506fe00f80250f0602bc4bf86f506ee0dd40df8935050a1b8c36241bf803e00943c180af12fe1bd40158785130a09ac3ba898d06ee0dd40df893f050e1d0a0dfc32106ee0dcc43f871903232004693904905d6367449040af8056007c01287750f0a0ddc1b9819112fa262401483210b4e07844998a471112222c44a8d270fda1e8c05781bf050e0ad449e85a50e3241420dfc025003e1e1449986f500560ddc1ba86c50dbe25d436b890c815f00ac00f80250eea1e144c48321015e1c4439082eb127a192443f831d037d0786012801f0f0a1dd401485a70056262419086f5059a02bc1bb837506e60a1437186c50e221c0444488951a4e1e8c17583430c92323416541918322078437a802506ee0dd415b874283c309ac01541bd8056064e16687008323064401582cd003e00943ba898304d60c840c98931037a1fdc1a441bd83160c344634193859a35420c8c01f004a1dd43c285a70b8e00a4337402b804a007c3c28775015e25344aa878312a200ac0c8837506ee1d0a0c8c285050e24a449d82c70d9e0644454888d17fe1bfc2d385af138d064638c832706ee0dcc32882eb0326245a015c0af003e00943ba89550f0a25341ec83d10dea3e9c4a4864f1529007e1e5801f00d600aa056c1e1126500ae0c8802506ee0dcc0f781f703e202b436f86d900d21a5c34f802a815b07dc0f7819100d200940f8837706e20dcc34b869d0d3e1e042bb802b8b3a00ac13d80ac80571a7c0f8802b003e074c0de8b7683ef07bc0c881f700d21a7c13b41f787b200ac0f78f87032107be0c88253015e00941bb8375056e01a4068874283c324e40efc37706e6194417589150c92193c6468930839f1b3449641c186420c6c4a041bb84c209ac48641938c92193c6468948832301a4012837706ea1d1c73c874306e231744e741898b9a2bd40518b788303021c585402986ee0dcc014859c819b0ddc1b987110e420ca449f8921064e1a2a057c301004902b64bb85b712e5009603480af015a06241b88373004a169c13b83b91806099412c894312321e244e989c112b500960e789cd07a2009403d81cf031202b40578181019a06441b8827700061a4c383819311c61df447c81bb172e3cac0ee8b92837713b4277825111cd064e47b81930376064c47b837111ea1b2416686ff1126214428f851d0126133457c8b59028622fa0ddc4ed04a2239c27788f90eee392c47a88dd06363d7a0c8c8e90f16238c13088d6819b02bc056826504b203340c881bb13a625243c5896a837724743c58916832302b40578259019a064412f82650382245c3be87890376249449082d10d92414c44488911a4e1f9419588d103be13b427782511235077e82382a303f1070605689d31215064649189d3130103360c880cd015d064605780ad03221df40e04191832202bc0e0c26513a906460ef80ad0f1206ec0c881ef0381077604a8b58838302b43c487f1126a0b447754191815a1e243c580af04be07040c8890883b7000c15d41c1815e097c0c080ad039e0f2c1b8801f1426179403581c1120d06ee05687890f1602bc12f8181036e06ec0ed85a91211076e056878b015e06dc12f8181039e0f2c1b8801f00d6241c497901303832404677842500062e4a0ddc0af04be06242a281c10323241c487891320aa222c42c8309088e23020c0c0af015a06241b8837300d21a6413b83b91806097c48040cd84be2442057c069015a02bc0e7832d06ee0dc41b986990d1e0ee42ce895b17022e242c38b8c815f073c1e5801f13a2000c4e540ad815a01a405781cf019a1e5c38389c505cd033603480af039e0f2c00f80cc82030bf45ab40cd8a6601ac2e740ad93b202b2057c189015e23bc13188d6815f097c134890c815b062405782e30b4e064406681bf015a236c1348932815b01a41488281036e253c17f81c11cde0d7437280ad142a098c48140cd91ea09a44c240af815e01a41af86d1039e173a057c2e30b4e06240c880af11ea23dc46d82c703de1bfc44a87a300d2073c1b88a5507ae1e3c3cb88e31aa20d1c430887f063e062c0c788d911ba233c45f88af030213f408082e8815f02bc0c880cd126a06ec48741d5868e062c46540cd872a075417185a70322073c1bb837305a201a40fb81ef20a6222444888951a4e1f943d180cd03f60a8c0ee81df03fa076c3bf82a5170632540f041db83be02bc0ea82e3032206240ed85d9126206ec48541fd86ee0dcc3c782670bb2325448c40cd85c6169c0c8839503ee07bc82988950f460b440c480cd03fa0b3c16142679292099c4be42cf85c6169c1688191072a07dc0f7905311221f940fd81fd019a2224693806903121dfc24481db8546076c1b98963059e2872161c06906ee0dcc3c784890bf2250c64a85be83fb0b8c2d3819103aa0e540fb81ef20a622443f282d1116a176471d88b8819b0b8c0e7819103ee07bc03487970f1a1bcc19980cd117622dc2148b82819b169c82988910fca0b440e7837114aa0f4416f86d103f6076c15f80cd19dd07de17181d5072a0b442d38987126e258442e85d9112226043f28e3a815f075417185a70322062405788f7126e262c1ca89610bb2) (q (ReplayFast.packedGroup 6 0x8360f2820c85c3110c3468f5b1c6e1cb42a287c685a704b4170401f8d1a18242108fa707fe0ad422183e915022d1c5ae809911022ec400f84b11a1e05d20e8c3b91349027e6a184a705a612d422f809e83630fdc21085730c1219141518e510896011c71681b103a104ce7648dab09761ad42be40c383e62bd204fc6b5053612ec04f8133018512ce6d5828689170ae46d844639dae0a1a0ebcbb3170607cc5b84109804204220d8c26f0b1606c42a185991aba075a15cc2b919ba342a228c14101de011c1fa846308a214bc7d98dd305922792213c0ef084d12261db89a289071a841e8c52d07a1120608f82f088e70d6c0d78235210e447c7df821b08a708141ea8e42889f068c22981a6888f112c1c540e19c5a1d8c070442987c6145465a442788ba17d214cc299027e170405f80270876450c24143dd872633a2186c60d06190f662998f2487af3f0c10d43d18e92200a1e5c691046e37046ef827903d20d441b389990cd61074393876a878703ac0b384c28783051c39f4395963e0d845e2435386a61d821bbc3670a66406a0fec69503f90dd63a7860f08461bac7b241fd848207f473343739f36054c285434d8e5a0d321b8c15f0d7d0d763a4834d86be394a1a4ce2d07110d0e1af83c080df379c0374337971615945c4433388e637fa196c52f0ee50cae308873e865319143a386a6864f146c0e943218c2a08dc63e431f86b6020a18ec08306be2e3a18dc12b18090c4e82c8b22860b1074182430d89660a1a184c3a916290c1e30a8fe482e312d40b843058966184c14343019ee62d0a17fc1371c110bf635a8457110d0bee3078a9685db2c2c0268b2c85d73ce427042d785e64012147c41d051e0b5a174cf7316190b9e590804d17a50b8e20e82a305ad0b7e1ff81fb181905d61ff817485af10747d38ca7050d0b463a386990c8509de02f8f0e83f308a413941d384ee074c0fc82cfa25a1732166c2f5043d074e13b81d303f2173200fc01f11450b2e00f82fa8593007c1a642c7803e386a161c01f06250b0600f86a4856b007c6554199803e0662152c01f1b050a8e00f871c8523007c7ab428f803e3bea0e4c01f03910a1e00f83dc805b007c0164285844a17fc34383ad0b0e09cc2a581f310be1742140c2ed048e08720e8c01f0c8a1c740e841bd8a0606f213dcc3f187902960528ff484ef30b40fccb5b197e07e2139c3e50d06214a0fcc1f904d22d647ca83a900960dac204805d16be1d0459480391caa20341398b651ee62cf424f811d1412026488c85fd0f3608dc5b342738e822ca45af83a906d60ffc7478137167a2824136c5fd206a2da20fcc1f9161d09a60fc826484cf12641a24265961e02345ab425fa24a3ec439b86ef09c5070e1d48cde802b00541e187e10385096622184d283f33bfc65f81f916b2088400142518932145426b41f9997e07e430d800316b107e60fc80411e0a2d920fcc1f907fe331c3078f0516ae2d9c5ad8b5916aa01b401e868107c20ea40898b2904a22d8c12c8f9516bd096600f83e11caa110c409881116d232bc418869902623a0c20f8b6084a300ec3c342218496293473540e5803e03920fec6f51a9d07ee6aa801908421a5419b806b079e3e9a0e5c5690ab2072a040c177010107e60018c3283ab12540ea849283a727dc5b340ff825a03fa0e8c1d303a206c437486c483ef199c6a941ef825241720f0cd451c0d077e307822083ab1b946d141cf895e41d20e5c57f0af209b41fa8dcf1902113c27141c185720d8c3b741bf8b62324c2de41bd803e36c4650876a837700c408d806483270fcc6fb4191810e2ff20c5c0551cb6106c115827307490336179812d21920882057c699077102b637b848a80d33fbc5b2402b97620ea45d2402997520ea45da40259de2330c475401f80d2009400f87850f0600a405686e30326062c01580af059a033419081910685064e2c1837706e2169c47882d7039615f20c8c805111a00ac0c980ae831700ac012801f0f0a06ea066c0ad005602bc166801f004a1dd43c2898904d603340c888950f460d240c5830d119906460578029003e00943ba8785131216bc0de40cd804a02b4015801f0eea0c140e040ad815e00a4015801f004a1dd43c280ad131224e42d7826b148e22543d1887f12820c1c43388cc815b009400f8785005606ec0158321019a02b40158321015e0b3400f80250f0a064449e81bf208a0d220dfc18b060e23220c8c0af00560c8416680290b5e3542056c02b015e0b34014801f004a1dd43c28933124e16bc0c880ad0d561bfc44a87a30692062c18388c283230b3445488ad111a1e8c37f83490d9a063c4968481116103360158321015e00a42c1801f004a1e0c3c28719032224cc06681de83230b341bb837110fe354440285a705ae1fbc36f857d036e4132066c2cd115222b444687a310fe0d24499818f0b5e22c437f8481039d02be014802b003e00943ba87830f0a26144c6826b0c9e0c840578935019a24fc38c904310fd0336015801f004a1e0c0578775131a00a43c289850c9e09ac1e883d90b0619a43908287126a0b0419083d907960ddc1b88375121e0d0c40288010fde349c36b82eb12ee1aac36f828f0d8a06dc56a90350afd02be00f80250eea1e0c4c680290f0a2614327802b04d602bc182893e815f0c8438c82eb115a) (ReplayFast.packedGroup 6 0x206040866c851f0da450441c7876a071a137c4c10595065e1d9819684d7017415441e587e20c8a0e6c8070c2d06c61638182803f007c135808102663fac06a419180f603a60af8486810312dc3a3808081ab15dc5d040818266331c0998e65003e09ac0c8826f0266331c22f80d5083a18243488fa70266186c1358717060a09041c8827d03ca14fc102808081ab04cc663813301aa3a5c15a801f04d6064421081331d2e186c38b84b70c12162c0d88f590562073206ac4c3051e03541fd8e3f092103560998e65003e09ac0c8826b096e0ad467e828f0266094c348847d07720c1406a82410a6a03a45138a39147628dc2168a30860b007c1358518856b04cc66381331cca0c14248428f8c361c5c25b81330c12157c2b886390c760a3c15a42d599fe0cd433542b5826609ac00f84b70c720b5431d84b90c12108415a848b10d1146616f8c788a0314a471a44b7826639942808133198e12da280c13304d6007c7ad83ff20b2064225cccc7032112de348849184d615ca219c6f30e4a1b1421a8433092111f61d38e6d1805117e099826b003e39940c8426f86b61732110c039006a2bba10ac735073503a611080e9187107362c5826f042a07340f18672889b31445dc439b9d3e3bb415f426b8266331c16a857881a7034c0164263874a11f41d1425d88be02fa12dc6f721d1095e12d826304c2095c512425b84ba280c12d8a0c84bb09ac12e89fe862f12e458143058d2209f2171c44d1fe90b7e84e8b0885ab4164099427b8a322d7a110cae904f504ce110801f17420e6c0a7813284cb0c5c18a82d519f504ce1cd83ff1bb604cc25b907104c905be2a6856282670e6c110816f02663e142aa413385be0e6c7c280d900aa0b8c1ff8ddb0832182426083050266190441c807d00f60dec32f82af01ae1ff2182c0d907360ffc6ed8419060a12c428042e38bc20e6a0b7c39b04a60adc0b782e300323c12110c39b029e088223bc4770bed16a6091856284430e6c00f84b704422eb22d2cc0319be2e42110c39b0c361c5c11083ff0c12107414384b1060a3e14782801905c6040406c8501a29214042cb910509ff1d2c36242e387fe182420e82870d2240e43a582e30b2e13fc60042df997e0e6a110c61b0e2e0e6c00f8f850b4a08840e982df222916961cd8e8f026e3c1400c8cbf1f0a12dc1ff86090832376c0b7826502661904322873d097610d41d2865f1cb60402132c4190c121a342c88ab282df106425b816e84430ffc1108ba3162e2e941f1805d011a022c24c85151702074c3488cbf1d1e333c5c881130d5e2cc2080c101012a09922d0cb7f075e2e222cec16d0eca142a280c0550832396c44f865f0a01166e28d914c84a30f8c128439b8b360e6c00f8ba08b371684677859d0736166c551868d083218242c88d0b1f4e015a2d0d06f0b3516762cd906f19de41bc12982b70d1a106430485911a163e9c5f185a707360b3c5c98063074e31d487a8e9e8b3715e420c8691046e26642cd90b489c312b425584e08af3448467744e19da6223a1cdc4e119de15e404384e10af20244587839b1649138689084e08973024c5c4434987ee118c25c83488b3304fc7a9457989c244842bc8cee8afb0fdc2b08e6b003a0e2a02bcedf00ae3a7c645870d0cb115e62e68b0907370d9c1cd44e18afa15e4270801f0a87024c5c044e18c121a4430d8717003e150c5d384e10aff02440e945438722169c2a1457d803e2bea2bcc01f0aef33ac57d437b86f601ea2b1c3e90ac515ce00f81908acb022c0e945638f92210412c450584560b946db416f8d22377c67f816e87371a4484b419183222fc462d419183222f6c0468be88323024c0c84221880a1024603401f8a0a0e6c00f8221090d007e1c98505003e0e442a1c1e91a5914161cd85cd0a8614142aac503163114161cd85050b99150e1c981d3012a1414080453d888600e4181439b89860e6a1e5ca85079629d228ec74f02410f2e0498a5c8187030c581439b8a3a007c1c983ca8613056470f426985ca38943cc423b81262be200fc01f0a0a08ec167801e84773e14304801f0d1a094c15b84e10476169c1348a6706122bb40318b1484d3182400f868d04a60adc270823b1631007e11d83930736121c7478f051e0e053c09b8041003e09a404a8b850a362cb45a081c316fd007e2438b1916662ebc00f8b92890f196c61685cf012a2bf21eecb2d01262bba1cdc4c30a3908ee11d8cc705c301c482c8cee84770e4c170808b03a63e1424382e10726022c0e980870c361c5c346823b1f1a04b487a8a5d0a7908ee24382e10726022c0e980870c361c5c025840f0d1a1824819835b1f1a2bfc53390f514ba2bd4578822b047e08ec1f1849f15f20f7415f803b01062bbc09f80e7034e0674289815302ce01dc1cd8b00890f0b841c9808b03a63e1467882e18d1a1824243850304a640cc15b8a670a860ffc7838e8f1c7e40e45998113026e158c2ab82e3175e308c1708b928a87121c29bc0710b99121e34684870a6d0e6e3da87b70f72203c40e884906fe0e6c27d85450b061d4c51e86688a7b21ec80084b9157914de038851d9f0a33ba282cde71e09140e5c1808916b913f660b8089182113be72f8c6083731efc0dc44e9975e2d740918b3289c70fc483144e188423e9c73344c38c124552253c15f03dd))) (q (q (ReplayFast.packedGroup 6 0x227c7e6815302be119c4278be084f700fc5c7853304be10b40f6840504f60ec415083dd19de227c7e68b8502a6057c23385151cba2d02150c3b1027e3b3c02280ef084e11746a483c9071e125401085d7074509ee01f827a84bf00fc57b842d03da00fc5c7827b0982016c5c7835f030a0f942998cef096e03c45c28a7314de39d41ee84990a2a0a8418b8e530e5a286c26b822910762dac0a5825e8543145424c836b080a1a0c1d68a350eaa0d141a386030c02111421f8dea84f731745bf41ed807e2e0a0edc7a7206103c6077813f034d01f61e483d30d6d00fe01f807d01e2077403e803f172503c6078803f00fa09545cf403f800600fc15d4173a04e1b1201fc03f000603c462e81731e9604020b9c1db007e000c592810101e201f4001803f0d0e076c1ae82110af62c440b98b1e83c32cfc7068b7a83b7023401fc0030576000c01f855483ab17fc012403f977203c41ae800301e201f46778d61007e0752078c07d01e22e6c0ed80f180fa09ec5ca827b03da01f40ee81e11eee03c20f0c1ed04f601f40ee842d03da09ec343807d18e603c47d78b9f16da08940f082a084af0e9c09841e19a762d0c02f8a7714f2126428a8687080a34645ce85ff04ae2e4420d80551cb6227c43a824302ca1d4c0f0425786d6095a150c2110af62db40b98b9884f709ec00181ed01e23ddc080427b8006397c00181ed020207b421686870a2a000c0468b25162214cc1128a1883db01f40f68b9284af0d3408541ed800613bc00182570aa9071e2c884191a4a0ed428c8707038e0e7c1b185f3041215ac0f6425781e23ddc0018257163107067b981c084af03c4216800304ad07061af8533076a14643838e531c0e034439c8ec30382362c26142579f8e2dc45dc814306be126402e8413143e14cc06882571906131c7e18bb683ab075c108857b19520a8c4f640f181e201f40498c5d15f103c603e8c5d172501f6150827b054201f40788bd507623a6464b86e500820fe40ea820e854303c403e828581262c1213dc0f104030254669814303a506b658f854b162101f665f807c819f07cc2a58ae280fb01f424340c38a2a09ea03ec44d01e210b4299807d019e030c1db809315ea089450740c380fa14cc3438211012633bc57d831701862bd41d689e9050a05cc4f1851503920e0c57f84210971066e09f8d48819f10b4078807d0336130429986870126084406189e90a2a2bfa03ec533008e01f40d6856d076e172c383838d0896033c2f983c90666080437a8cef1cf2390c69a835503ee01fa0d6c4c1035a33ba145c1311b2e09420d6c5330d0e06b41d3809315f62bfc1b58515093225b4154825f9ade07220d6c68701262bec18b8aff075a145451c407d8a660ec403e856d0542172c383851907920f3c22d844b019e17cc2ad8209040216440f682b306be393a03eccef008e0ec406c841b00aa0a2c3e782fd079a06b412f845d0a1e324c03e42fd8762011c1c6838b0aea07520fbc79703ee1e520d6cfcd08e211ac3e7828b0a660d7c0d680a902be396c65c810d01e61f4a0d6cfcd08d61f3c145805501b206b42ed832f0b3d0956298814706be095212fc419076214cc767845d01de0d8c1e7849511061c2c1cd40f1976a32fc07841d581b20a2c0ea40f1892203c42608bb881e303c424882fd04bd0cbe3a1875e85fb33bc21383b1008e01547e681af1dca034a12fc42d092203c42138afd1666089c2b08d6f010a2c62078c0f104be0a8e3428bb284bf12446b380f10422075c29f89be82c30fcc02d811f20621e9c3d69069195e18742a0410d82c20bbc08641d5883601547e687cf08f211d423d853b054607520b9c54b1f7503c6078842d1ace0edc74c843b0a2205cc5ae8baf09d20fbc714883b193e3dcc87140f1833603c20f6c5330e6a1b142a1839a8337121c6778e79089a0f2c72d85330a320e64452870703da091c70b40f1890e03c4138844c81e30edc243819b008e15b42e5838d08960f246778e79089a0f2c38385330666033c2f982011a6a390c03f832f01e207dc703419b876e121c2168cef1cf211341e587070a6615c41fa84551fce0bf41c58dbd0ab200640798c8104be321c7588195033601e46a98e068ae311341e58e7919de2ccc29f83b70ae6112c2b88333855e03cc1994573879639e4677853f1b7a03cc2b8cc870ac32bf45d08baf0ac22eda2a1cd450a85158624c83ef00b6052c3d38df48a871d6c3ca453f844a089c5f2452d8762396c4478c930f9d10b62168b8688670ed4710442d976210cc2164519876a03ac2388dfe886710cc0018b96886714646b384328a332ec40498b0088672e1c5d8809516c10a8e15184750f1a1c8c219828683b314b40ec44c383063812260c749024112e631682a4896f150c57d4491997e121a0e4c1c91719122e8678b06847b08f458342eb87f61d3c819910505d511f60a7848688c301346f28afa88bf2d9c0458b22847b02445b341ff9afe33e20e4c093160d02967c6823d04720d6c13e835703fe390c0288e47215e072439e80a4885b023458e439f88d60e7a099ca5d010e2992086c12d0219007e0998e65003d06f61e981bc84b30fa412c41bf8b4e06fa1c8c6871c210a3e02f828e86471a6423043058d3e16e2166c61905990b2e1f486ae858f00e447942b591361582154c67910c5) (ReplayFast.packedGroup 6 0x173421190f7097a122c06a813306d6057402d8087163a145424c8c891616049c0d88b2105520eb40b98b1e83630af41fb84990a2a0dac1f1867d075a10ac790882f0bfa20f42318f0d04a1057624583e3097a2bb4580851500ae0ad458140578cfa0a0c1d68f148037039c6f28cbf00360adc2e6835b0916015c0ae83e30362021c5908ca5161a047c0d6c313046e370458881ad035209d4019822903e2326403241b18b9a0d6c11b82790d2e2c220cac08b16c5038658286831605003e070800e82bb007c245401b997e0adc2e6801b0c92003a00dc15d056e021c52f8a630b9a0d6c00d8b0d0362384c59081950cf217fc08f809107c600cc1148d4100ca1cc439787a705be06fc88c41b182ba0adc043801b161a047c1f18b1f021e2c842ff81f91622011c2e6835b02660adc0d78fbf210e06c479b81a50a660b7a0fcc0330452347c0fc410f87ee183c81a82de8037006c08741959bc22c4200dc5cd0c92006c16f410f8b9a021c58f81951642098c588812d06b60bcc0d791391f7e0c3c4ca810e84c717fc0fc822910da1ec46fa8c891615065609982d30b99043e179812d1fca137414983d507b6199485c810f00420e920aec2b70c92173400785cd15da2974580815d15e20ec40ca830115dd06560ac84990a2a101c1f1811d0132098c70f884f1c5e1cb43e887d908ce10ec42384fb0ea62c2463185330d3a1234582826b118a0654469415d8b9a0adc25e815d056b384c0b9cc89025a0d6c6f082f30ee20c3c3718d0719061d4430c8172837f0dbc1b682b482bb173452e864916060b641d8812d06b60bcc2e9830f046608c479b819d034e3dfc0ae82db0d4235740df42d994ba0b4e1d8860f05e60b4c10f83d3036a0d2215ece13163d0ace59080871609071639a81c48153227c20d805501510a1e68e810c820b10dc0798598815304141bd402d883601547e683a507661f342c086650d8236ac14380a9070a00b20e2c3f70ade0aca082c2bd01ae0e942cf81050965003e00781c4839b338c0e683cf0762111a0e2c3b1082e3f64236852920321cd400c80591c92167c1c686bb079a3e7c283816d0ed23d3479b8d4c81a308cc13c401b8d3e0d6c299830506ee034400d400f8766105c7ec846d0a521cd402c81c502da003c1cd42b58d3e1e944a58801068d082e11a83b706b6444413c820b0406085c2f38d3505b2194c7f88e2d0e520ad21a9c35b02be08bc5fd8f3721fa008484440cd846a0332180c35b01de066c09f81e719ea009c04e819d0a52421c0c142b39d0a118a03cc2351a5a008c03c410d880a1454852401b8e72043484483cd0035071620b85291fb211b47cf80191a6235da00dc01b0389038620e80e107621cd2131c11d056503861d88363083214a423690190b3a165c79b80e1196d015e20c83b10e6a1a542c884311a16015a081cddf00de040c152423fa0e208fa073c0e71dfe039c1a982631f0a2e6a131c0e706ba0adc2ff83530602127c58a805d14f2101c1f1835b1ffe050c3a08019003a01b4597908707920f3c10f821b05ca08ac1188dbb0fae1f5442683c709960dac79b85831722098c0d343539dfe0d4a12bc515113e054c70f884f0faa119c41982571f990d1634f83448707106c02a847108da0dea1aec0e71dfe2e7416a8353962a0d3e0458b58847f106411f82d7876a1cd216ac1431c2908fe34a859108323b7c02b8c1f004208fc16a8d0b0cd60f6c7ea40cd85ae0f6c06640e781ce2be21a2c3b51dba11b402c82ef8a521c1c6ff83531e6d039e1a282b70122021c5ac8b6d162a039c5cd82350dda2e7a073d12d173a00cc1ad8a7907c608a41ae8b99069e37d40328b2f023e2d0c0af84a7045e2fec17780e6869f1ebc43587dd069e2e7a1aec2290bfe00cc1f181f910da1ec46fa8065165e047c077822f16850d5629980f0869f1cb4182417188da05c21a6c3db1a850d1615b8a1115f206bc843808716b229e458a835b046a447c7df845319c50b4630782d0867f0ffc30781750c8a1d1c17e4187813200e424f81190ac61f24647818719c10cce1f483ff0c1e05d432185450e5a3e5c1c0432f8d2607020edc2292232076a133c3f50a45073e28a826682e73dbc739412f87f614bc09781cf014e42ac73084570e7605ca17ec6a9003e1a9a159c1591c3e210c12842a387ca100c1d4908b20f50a8624f80991c3e36ec26c80b1016a0d2c16287fb0dba3db214dc359069e0afa069c3a1201e034a13dc163025a068a12ec29b04b9097e28a8499075214f20f6c033044601920e3c36b09321d547cc881b108e0e5c32784f6838300fc5c581c1197e07b20e0c03f0a4e00fc0e0810118a6000c2aa41c183da359c01f8b8f04f610b401f8b8f03da097c2998b83056e050c1af80d103823ebc64184c71b5a396a0e0c35f02862e0c28a849904be14cc20282b7000607047bb81a316d6054c656880d102220a441884fb02621d4c3418e07171107061af81430a6616847038e530e361fe40a181c70381097e12f827b84aa2e1212fc53306be03440a18b83056e145412f8faf190603c469d8c87182a30742f4811d1361097e7bb8003170614541af81430f9614cc12f8e071efe068c19f8f730c69097e1dc857b195228da0f6c48704be10b40f68405007e2e3c299825504f62fac28a8c5d17ce0ec41508bdf19de)) (q (ReplayFast.packedGroup 6 0x72c15981331a520dd20f8c0871641072e15b81cb20ce051c24586790c3615dc0f88087163e161c0fc8b11008e11445258b0b0236120c4d941f9810e17fc1f281f902360c2c58541f1828e0f945768b0300ba012c1d684970819072e6f0861b028e04cc1fa81f1084611547f3852f0592072a0f8c147095237720b0c161197e192457f8087225621da0b0ccbf15fe021c0488b1b16be05845df8f8f0d3a2f0a0b0caff17820adc0fe8bbd01222d7c0438b1b150e08d48618bbb06b60d4c239911116922dcc0f88033045205820fecaff056e02445af808716362a1c10540ad997e02b2064cb5f01162c6a056c00b056e032480885cd015a07f211bcc0b1b81032615b800b03fa02b42e680c90a59085e5768461160d07f60fe8de5163507f60438afe837f3cdc7de41bd9aaa006412681fd08aa14bc7e58cdd037e093c69183f5048210847b28dcb0ce61a5c0de4205828e0cb20fac4751f99077e0a3835b0a4a3ca20edc5211fa506861ad81a082e708d422a835b1f8205ca0e7ccf710c906fe0a38dc682e71a8413c41618a9619e42ff83e504e6005476a886481c3392c18840c9883603640cb8f6507663f34447846b0ad2363a027c69d009d02b61d8888f1da2006422a83f5028e14bc056873f1ba6277a01bce4b0ece1d1c18a402d8e8e0382005c00b16fe32fc005802d1b0233ba016c00b16fe32fc0058b8d080e2dfc1f18af700b633bc0168b8b0bfe19e401b8b41093e121c0648f2b1fb6430c0b58019170208ac1b580050fe6076c438858716d637245c487530ada14a41db850d071903265c68af719de2e2c01b8b41093e047c243867900b60f8c5c3851501920f7403f8b8106d6052c0ed82a910762dac1d383ad09a62e2421d8d6881932e3c0e082710d4500de6778b8d090e057c44f8b81006e2e1c0968836806f121c2ff8af700b60f8c25e90691076322473a8251171e1cb41af8770805b002c6778487005a05ac20f84f32186368453a82b71b5a2e3c0798592805b002c5bf848719de2bdc5c68407170e05745a0811f005a2e0406483dd023e126428a83f70c360f8c307803717120cdc76283b708760e34269801d1076087c64f89a8806f0dac08f84990a2a016c2038a7314de0f8c1d6867d02e60a2c0e78f21105e1b4c21f86050c0e1f443ff8e19006e36ea064c00b171a101c5c0851516fe0fdc1f180ab001203bc7208a291d522e242a2900d16d60e9c2c3867d02e60a2c0e78835105a1b4c3ce8819134e3a1c0fa80c9027e264a016c515090e12f472d889f02a6059475383dd1c9a00b20aec371090d043e635859281cf107c25a90c3070e332c2948501066a3cdc7f18ed8819b359c080407f880a095a00dc3f70c1e28bc5e58ef90651005e5178dab09761f3439581de8017039c00d80171dfe005c896807f002e002c026823c801701fc00b82b7019a002c0ae8b51021e2f4c0b0913d179105865a88a9502c211cc5bd41618a2a047c019822902c240c43d4882f026208d45eb83ad0fd22f3a087c49f227a043c5e4415d802e0adc0ae836106d643ec0df8b4b15122f1c0ed847316e9076e019811f03b506fe02d835b06d608d488882790cea06fc6f08ce3035e3efc10283d50bfa421c7218755075a2a320dfc23506b609e48888217037e082c3f48a98837f19d402d835b06d60f8c350853301e206fc11b81530506098c5bb42838a2a100c1b583e30b0e0eb40b98a2b1bfa1d52131cbcd1c462cd211bcbfb197a084a0dfcb3f05e22d345a78c85164d057600b82b706c2005c03882b702ba2d2c08f8e13035b0e541f184bd046a01e486b86ed02a60b945be8df91f6e05ca0aed0fb021f384c28a835b080608d4719911100f23e3c86b8d2d0c1e1b0c10981530cea0bd40138023003a06d437082b11bc638b4362857d07a60e9c21c813108ce13e2005cb0715e2002c582810f06d62c1c88c882d14ba0f8c28a817304162c0a005caf10016043e1b08b008017127c52e83e30a2a3b6c5818173105e20b43e8881920be01e486b800b0f21038634e8c6280ff005c8968afb002e0adc5d580e1168a15fc08f8017056e043c5d485ff06b629f411a911104f205745b78ce31f7e08141ea8d3500fd05761f181f9174e1a7c5d6410f846a1bb45d640e195f615fc53e8352819b057c0664017997e005c087857701c2145416f815d010e0c8458e415d86422c02070c5cd07c603840438b0d023e0d6c278801f010e2c8432481ac81c3173457884bf003e100c1f180e116060eb4215882f0fa237040138ddf03360b946dd8aee821f329400bc3e3056e43dc0ae80170916043c2e680d5010e0dac5868b21223219e43d381bf0a26109428a82df163a08dc58f827109122c2c58882291be908de1b5849f00b617fc1e387d5000a21c440d8587081a3a1c32b800b08ce1d4c1b941bf86d6446441d882d010e17341f181730a822c7c0d8c72d060a0b7a01bc7fb0695005e1f18b0714ba2bb457d8af100ba127c2e6810f160a001440d82831606005c212851505be13ac7c48b010d3e1c1c2c18467076e0bbc10185f8802f2bb41f1805d093e001440d828316060dac13591191076173402587d9093e2bb402e8a5d14ae296c6f0830115ea2bbc08e80991c3e00dc6dd84d709a6005c38a834b0e6210fc0d586ac82e70eb4872415d856e05744f785cc82bb) (ReplayFast.packedGroup 6 0x10946f283a707260d6c62785290dfa03c40248181009e078c16f404f86d202b457f8aed16062bc4221811d1982017402740ad86d2016c043811b16362c7c58684431982013e056849f013220ec41f80b70372158a01bc04f0a5e355c0798437039600dc027852f1aae051c1ad81a3098e03cc21b8133020a07e45218aed08122c146728181091606860ed81a115e1076e2ff83e106d2437c4068a41135a0b7a082c0f303b611b40b68f4d057e12145248fc119da17da027c03706b60f841b481e504ae07e428a8499009e290c5828aed00ba0aa4583889d05bd013e1ad8fdd020a013a12bc35b1fb6313c2948a4301e20952027c1150146095201bc037028e0fec3a791070a5e17dc6ab84e7090a02e41e990c50e6a18da01bc01f06b6013c0968fdd189e00dc01682de809f0d6c1f08263009e095c097c01f09160f84077812f11c22df4872882f101e395c14c80b6809f007c1ad83e101b2015421b90fd020a013c12a8b7d16762f0c08d90fb0a79098e1ad83e11fb614a4078825784aa021c58d8b0d01062c2a12acaff15e2020c5774251a09e42fa127c4051639081e294846d078605b40d38a491b5d07d65a88bc11bda2ce208acb4f177e37b459b4105886e0d6c078811503ea04120e3c379177a2c7c17b8b4d038e2cd2010c0210032426a0b7c59b07fe331c1038b0f16c22ca45aa805d09320b2c0b7869b16c5093634d82ca84632ce40268b30840f022c10389e11615082e1738ba8840f2c2c58f869b0072110c1994205a1a22c7a0b9cb3d01162c32048c09102e507f61d38f9d175507e658080a3178d06fe52e81be816f02dc57a41f7875203520c0c18115dd07c605181f083cb2bfc0518bbe83c7078c0518a5d15f60d1458141e380522a441a28bcc838f1454617413584f208c41198f37009e375c0d2412f86ce1a7425080ef06ce14cc34e827d034a09e40f18d2b067604d41bb8212818b3d5426c40af80c62c0a029c0531f2a014c68a8b85018a2e1c28a80af0016000c589810100a630bc66b8b2c818b002c057800302022e2c5c2837906d20adc06282dd0b4210948388c4f03f22e345a08b2d01cb446441d8cc0818b014c68a800b015e000c0808b8507c2031418e8b2c818b014c01e800b015e000c7ff8100815f2e14029800b07fe02bc5c38515018a2cb40728b13020230bc5a0812b00d903960578053001603941d382dd1f9a106c02a8f8508e23dcc1bd40e5818a2cb40578b870016014c5c28f851dd22d5a062cf0700a502be02980af1f0a0402057c053001603145a08f05015e00641d386fd05b9031620f84b5058102be5c2805300163c1400c803d1dea44045964053890e002c62e8af714ea002c1bc82b7003e2e34203805319de03945c380af074e0b742d084251f9a227c233812f02a62d0472e830b165902be5c7805307f62bdc00587450a6242ac5a08ecb07ba051c7e08f7f0876036c6bc4053971e007c5c68b8500a633bc53a800b06f20adc05783a705ba16843e78e5b0d321c1c28c85330b2a35140fb40af970a007c5c68053170e126428a8cef15ee002c0578e750a7a0f72057c01f171a14cc05580ef018a02bc5a081291e5d02be5c085330a2a007c5c68185001600d402d8a7314de0f841bc8369023e079421d8441087a071c0988755051620bc30286070e5a203c3d2837f0f8a151406e863f015e265a0e3c4990a2a101c33e8b891eba119c0e3864b0c9a207c1cb40c589321454203800b00b629cc53783e106d2227c0a9815f1682047c0f2843b088210f42198b890cfa43943aa882f105a181430387d110521ffc6fc84fb0ff62052029c407171e33bc79580530092002c1bc8fdb0f962e046d0816b083e29d415b852b1a8a3f8c07783dd1caa37b44068b411032031423f41f9882e0b5c284409f813e0bcc52741998086339c7e782970331073e72d841f06ae42ec2ea914882f314842548f9f0c3e05e40ed41c58d3641ca0d7c12b1e4d05ce6f281d2817b08d405e404f855a0abc299870b009d04d602180ef034a06bc16140ad840e3b742b38d9e801702b40058b851f2a02b4243817300162e1409a8421049e093453a82b7040904d60568b7f00162e140e281351e3a2e2a09ac1c5015a2e34243817315ee0f9c5bf8a7500162e1415b86790bfe07e45c3813517021154833852f031a073c5a04135815a002c5c28b7f026a07120fcc4870952107c1a090c31eca0cf439182670ed10716056848716fe002c5c281c50a3a2e2a0e2c0ad16d62e34203848702e62bdc1f3805b16fe002c5c283f50cf217fc11481c517020dac22a852f028e3d220e2cb6b0452106c44f8fdb1b36054c5c38b4101da376459641bd8a5e051402a841b10720e642ca877281a707140694173815a33ba0b0c9af101502b60b08eff015a2c540058b9502c2370c1a74161801602b45ca82b715f205840438b15225a021c58a809116b229e42398b91173a021c58a809116b205cc5cd8f8f0d3a2e7a0b9c09116b2021c58a913d172e05cc3898b4282e72db411485ff01222d641b583e714460c2c5974161815a379468d40ad997e002c0568161056e05cc89685cd037a072e16f869704a905ce00580ad02c2072c0b981d3047a013406f4173801602b40b081cb0a3a05cc1fa823506b6444413c85e70bde0e3400c801d1992378a0e5c5cd056e)))) (q (q (q (ReplayFast.packedGroup 6 0x20e00080531f2a1d04014864900962d94590820b166e2efc5a7851b03fd01fe061859b17750006025802118ba000412980368043012c010804f84a63172025c01f009e01f4025814f1781012e00f804b009e01f45d583a900fe0c9c7838e8f167204dc66f8b5080ff007c0278f8500fb072412980290479013e027814f009e012c30d871700020084129809319de0f2c29786f9028e112422b8e8516120d7c3618281037d013e02785e1009e0ffc025807d03a6022c04a80531e0e3a3c089807f009a0ea41768b1b02e60c9c66f407f803e012c87b837917462d14598832700be127c12685a480fb3e14027c01f0096186c38b83790002008402782530d02024c67783cb19d22bfc03e8b01026220bc407807f1caa2bba03fc15f03de398c09482f907a602ea03ec15f01cd00060e984870b9a000406f404f8096186c38b83e106f20084129809319de0f2c6748aff15e2013c580851519be0f7409f80ef1efe3142027c41f02d6368402784f30535012e00f804b00fa2c8c046802908bd01f6025807d003e01c402a8f071f0a2ce45b38095029e227c747887702a604dc28d8cf916a1012e03e814f00fa020c02580951f0a2d7a025c04b01061a0403e8f07011a02547c28e8f16c22ca4587813700fe2cf2043c2870261012e043808304a601f430d8717020203641ff8417061a007c02582c10d8612c46878e492291021e7c2807c810701f400f80530052020c0438f07080e0324747811302dd021e1ff841b00aa3a3c09b838322ae02a2041c07d1e0e00a402983ff1d1e3c14089813700321bf41d380830116021c0b980c91616127c28d853c810f014c77f807c8107101c5af8b29167a09b4147407d806e094c243803704a6007c0e4803704a6007c03e8cef0796106c02a874f01061f3c23b83a48107106c17d826f0d86392203ec03704a61a040498cef1fb62c0457f889f02be2bc403f83dd027e059472d83cb0c361c5c226835f0e8e0c6414a8dac80b3183c0118059043e3a4c73540578c1e1912025c60f083603641ff833f058205d43229027064a1c7c21a84fe80933f5c6738d4b1f9e1b0c19a8d5c806f00a402980370b9a01c48088216806f00a42e6805300520242015cb67167a44645b2402980a6002c15b803700423e147ca8fff02861d047bb806d0092012c1d4802900562e8c5988b6f0a2a12642a98563023a3dcc5a2404b9ffe050c03680491c2a3dcc8798f770e82050c7ca8f8506b6045405e81f50cf2012c77f80ca80970f841b4842b054620b40f08b7480930f3c00e835b0a52069c0d18d5f02da3a3479b4021806e014c1ad800b07c20adc01081470a5e012405b83a919ca069c079804b03f2015c09982b309ea01f40e58b0680fb0d6c67281810752100c0d0405786b6051c0d380db0346057c02b8a5d1c8a01f4584405781462a4459b8b4f1c8a026c6bc404b804214bc0a3835b07c2012405b81a3034e03cc6728221098e0ea41b481df04f605b40998181056613d45768af100ba012c04c805710f6020c0578fb9101a43fc3cc40838d2a34ca02bc3e10042012405b81df0a5e051c1ad81a302da069c0998f37098e122c02b8c8b1f15015e27a8aed00960ea41f080af1f7e389c0c440498a5e051c1bc8aeb07f61d3c3b68a530df2088488384e708760a3488290c50d361514601837f10262cec5848b530f82046c81b402186b60f8401080490566079405b80a307522bb402e804f03f209fc577835505bd013e2948082809300841f08049009e021c88d83230945013e00f848b21ee2bfc57d8aed1602145402b804e810f0124010813301aa021c58d8b1d1be206040f3812e809300840fb852906b60f84024808381e209ec12a40498a5200841ad808701e209ec58d8b0d1bda2c2a010c35b07c20da41b0804903ca02dc0fc8499075214540418a5d160a0d4c578825500be04fc1548b071aaa008464340838146020c09f80ef07b22f52024c379003e02942518379003e02945848379003e029405c804915320d4a024c35b07c20122052c361064600b434e8cb30dda1bcc19e80a51d921dba05ecba3168a37b459840b9803e0d84879835b027e03bc078822f033a0f64289816502d22eb405c8bd7006a016c1f08369020a10ac417880f0f260df421d80bd16e62a1c3fa81c5177902f63aa85fd153202f2082c6750cfa09f454c8c8b17a102e600f836100e20d6c5dd8a8917922d2c0e2811f035902de57d80a3175102b60a3874f220e355c05c86f88107028c59b8df1175100de029800b056e00dc7b98fff0032050c03683c901060ebc1ad83cd015a3ddc3a08f951dfe04140e340839ee60d6c7ff814300da0f241e680ad005e00647bb87411f2a3e141f08115016e020c065810519520dfc408883108561a0c58f8bbd178a2cd46178b4c820b096c1ad83b507420e8c2ca8251145a09d42ef827881970d6c2898b7d034e068c2638a45030609d43f48cda816f0f8421b8c83009102b600c846d0a520f0c7cf83a50a0e069c0b680f301961f4c13a40838812093a024cbc316a6020c59d4037806e0ebc024852f1aae03cc21b8c711d720b7a024c037084a0ebc1f083691bca0124638804f03ca07e40f88b0515da01740568181088630bc578823f091617fc0d886b8815b379409f80ef07b20b7a027cc7106460b7a024c037075e) (ReplayFast.packedGroup 6 0x2e5c202800b0d0e094c30d889f1cb6054c11581c10d460c94233810d010e212c1d3884d20b61f3a012cfdb004200040ee800a804300040058093004a00ac57f80210002002c04a81d3028e0f44584402b804a0004005825319de00ac6c08b0680570094000800b04a633bc010809503a600ac57880ff02be04b417983d3021201ea015c02500420004005809503a62bec0158b01002e17fc24c851508060dac129868707ca017c88c8f2110760eb418b80370792010408e8aef04e23142020c01707ca1454000800b0d0e126402f8f21074e296412983cb19de134c21d8b091c4236f41ee80eb01e638c46d68d94806f0094000800b04a6008457d801707ca00ac58085150bfe0dac34384990806017c79083ad062e0f1c3ea83a7223220ec4118a5714b63c2c1ee811d1c6236ec26984d702b633cc38a843b088a10fc3fd83890b961ffc2a28af50356162429c402b80420004005809503a6094c0128cef083e05ac27990c31b4229641e5810f1611009601080010402002a010c0010016094c0108cef0002002c12980cc804344840108cbf0002002c12980170c362c1c01280298d460702012c021197e2c0444f80010016094c243815f15e2129402f840514b2396c115815301b2005c34383e507663f343e784670b06132c62f887110e6004c3e888491d6604340898aff032e3772010c001001602547ed8cbf15e5006630a824b010207a46d440178032005c000800b012a074c5cd80931ace2c1200cc0170002002c04a81d31f0a0004005809315f210bc000800b0032024c57a8017003e01f4340825319de02540e98021160608442c381f30d86168c4de89f104c23fcc4eb40218002002c0498af907ee0b446284019802e00045c88cbf002e00040128afa802f006465f80170002002c1298fae8033005c0008f670015005e00c8001173632fc00b4019802e1c5c010801f0082310400c4021802e00040058f8503b9005e38b800100160a14010841b01b228bc27080210836007c02a80010016094c83683b10f9e3f342358029201e064400b402980420ec43e780d90c5611a42c7801d059a38b2012c09300150086000823b001500661d88fcd08d63a9c1fb80550836034c1c640018032023400c80290aca00047ca8036800300640388025019200640468021075e009400c819500a60064000808b004a00841d3809703a629b43848b688043006404680250056008400c840900ba0f841b4808b0e822ca42218e55101a204c4088caf1062012c03f8b61085612647d0842880970064045802500a600041908b688003009400c80710002117a015c01900e2012c0348025803202340144021803201c401085cc8033012c012825300060404025802504a6000c00c8b1b1b8600aa00cc04b004a094c00181010002012c012825300062c8c02783af163e0ea458b8edf00323ffc015404f809600941298003009e2c745908687005604c4417880f195a3954588914f1615013e01580250096094c0018b210d0e0004591804f16360ff414885fd00ce2c447a3839101062c5a033c02b009600941298003009e40ac58d404f80560094025825300062c84343800116460de4080804f162e0ea47bb81431622089415183ab099a2c941a181d0809f0094129804b000604040158a6514c200045918143164a3ffc3ae853306be01b4103850c8057012c0278025804a3e54048802b004a0adc014805306f201fc0338b0f16362c743a08b0b1dd2048c12f83af0409019e80884211aaa348c0fd81d30e8200640288c030772019c09b817d14a20aac88780f50d2e14d4518818f132d0246012805300023bfc591402b80a6009401487411f2a00ac77f8b1716362c2c1d48327012100ae0158053004a3e543a0802920222c3c58d80831616146c048ccdf05d100ae0128f950e8200a40008b2300562ce45e0840107260c9c0e18b5081070ebc8388b1e80572eac59181fd00aa100477a87411f2a2d440a98b3921f22f02012c02900a60004167823c8003012c015825300060404015808d004a020c025802b04a6000c3408001080e2c7404d8e5f07fa05140488d85161a2c44297854f03a9026e025802b04a6000c0128b1d0106000420384990136017c174409187fa094c001805f094a287c0524025809600ac1298003020200ac046802b010617fc3408001012221bc21d8025028a0ff40258253000602966c28b10812300ac04680830bfe012c015825300061a040008b1b014a2c347988b0b0886009404840a5809600ac12980031636020c000840700be127c04dca1f01233ddc58840838056012c1298003041d00ae0008f7300023e543a08029080e19240258369010601c40458069019205cc0158b290bfe047424f828f1076109412c40838002014c7ca87410052101c32483e106d2020c2ff809b009a024403f80a503a62d14118912f1749029633c8407113e106c02a837b01ae062c7e6884d074e42ca048c09b0122020a04dc08300023e543a0802906d203240b98b0f1616146c07240918002014c7ca8741005219241b4804d01220e9c2128f9d17462d1407282308123014c014804d0bfe00047ca8741080e192405285ff0002014c7ca8741056e101c04d846d0122062c83f8cac814b2e8c5a2828f0461026e72d889f01b2073c11c817681232dcc59f828f1655)) (q (ReplayFast.packedGroup 6 0x11c06a85ff07e6094c15b841500ea003c05c8077010e04c411581cc80ef03ec096835b01aa01da03ac06b01f60324041835b0cee035403f858700ea021c096807780f6094c15b8fbf020501d61b583f3082a017424f826b18be1f6403a4073893e0402035c0610125018e07d80a30192018c03e852f00d610ec37c406b80c601f429780731fd2203464f8d2914a602e4740808680c701c407d807300c603fc72a880d10324054093844306f201ac01880d500fe01dc1818513021e01ec043869d189e041a039c0730a6601ea03bc49f0932021c62780b880e703ec039869d00f501ce07d80ad024e110c0688379180603fc20a83ed00d60da4018805d0212021c04c849f0c1e031464f80771c5601cc13440c5901a20ec062838082130354627807b020f0d9c12982b7026902b603e852f01aa03ec12982b70c1e044c0568ce304662022056c0ad01f5034607d8253056e1a6c06a80d100fa14bc17540d181f6035434d83a704a60adc1bc806b015612f4307811321ea041c084835101a1042629482bf1e6e059c2378493091a0694285870508ca1af431841078d3601ec29983670e0e042413c40ff86f201ac04940f58452152c0ad8064816702cc04940cd8836435c0a88107145d0136049804d00fd032e1ad8f8f1c6634b436191110d36009c00e8f9102d2084a046c123011903061f88f3480a3227c03f40499fba021a021c043033201440244061803e01840658ab50199018603580f5028a14a4030804508ba1324077813f03363ecc06080bf04ba009c04e82951ac60f5a030c11f02b2047c090807d07e603fc09480870f4e327c0308071013636ec1728ddf19dd051607a814502cb04fc0778f7f00f5051608f80ff010e1c3c08f814502b3089c0b98066828b047c1f98885017104a60dd870e8243047c035806101ea01c409081470e9a3774677860b046d047e065802482330bf40b240ff80e203fc0308ca519dd040e29983d919223cda07fc0f500d62fbc012408d8232023207ac537019732fc035c01f019601ac030813301f5032e2c2806b804a1d0400f806a814f03fc26c80cb093a126c413406b80d602da037c12919bd01ae064806b010a01ac07a806680d70fac1b4806f00ba009403f80d501ae026c207810300d2047c0a2807d0c2a3dcc043849f023a01ac6d282e51c0636ea035c10300d2047c03580a7068601ea0a2c52907fa0514195817c823f01bc03f840f01360fac1b480b91f2a01f47b9811e820701ac044806680d701ac081411f810e04740ac8e31078a387a035c09b00d601f408f80b902730c8403d411f8a2e12642d4855302dd01ae1fe8dc1003a01aa037c06f00c202dc62e80b7019201bc030807101461732037c183004a026c03780a720e2047c03d40a7809603240338225016e154c2bd8001042226ea037cd0d019202dc025855306d20fac2bd806f00fa029c081c2d500d1029e3e48813195e005c0f58087017205c403d406f883201c41fe8615020601bc6e182a502fa021c0bd84df00d2029c0aa89b70c4226e2053c3fd00e201a4053808702f202e4209912e814f0ff406b80d5014e12bc6c484570e9a04e20c1c18300c20b820c1c4190192009405b809b205601f430a8d6d1b4a092412282e50306035c2a28549228e020c10483b50429060e2688307010d03d607a858483030fcc0dd417d87fa0a420bbc675038105d66548db282e708a40b7d059009505a609f8f7482cb21a415c8f5882b7326c0c94077993e400c03b4137813630bc043403f8cea00fa099c0f5004904c60ac8c291d02003464e412f8bfe42a2094c11d054104161f58104823f007c19740158776005208ac21908e500fe129803e822706cc746405787fe015a04fc821013d043e1f4831e821b110c163410b87de09aa082c369082a01742ff8104802b001c00a41098f2a354c3cb40fb810a019a03bc7b3193e01dc28280fa820b40bc7784101817227bc04340ff89b60ef426a40f58192028c05b40f18cf60752000c00103ad03ae000850281cf000427e40e58002438a071c0011dcd037e00080e281b3000453f40d780022a0206ac0011509034e0008ab0819b00045f940cb8002147a064c0011769030e0008c4a817b000463f40bb8002306a05cc001176102de0008b92815f000463640a9800230c2052c0011831026e0008b32812f0004555409580023042049c001176d02460008c20811b0004607408b80023092043c001168d020e0008bb28103000461b407f80022e8203ec001175d01ee0008bb880d300045ae406780022e0a02ac0011505014e0008c46809f0004626404b80022dc2020c001185500f60008c12806f0004561402b80022c62012c00115f900861728cb080371a7479140178886061a005c41f003500060108001001607741298faf002e2e740498d1915f1005e00080210016024c57c80171f2a2e5200bc0170bfe0004010800b04a600945c88faf01262be40ee8d3b1686017c201836b07ca127c1e387d502863ddc5b6822502162e7c3968fff06be0c5401e82e51b762cba012c0010042002c1298faf22420004010800b04a63ebc0008021004a005c015800b04a6186c04981dd15f229dc53c81c1037a1a8a012c0010042002c12980251f5d00ae01080010016094c7d7802100022e540129121002e00040108b9d0bfe) (ReplayFast.packedGroup 6 0x49c1f780b9093203540158009010e00643d38065044e08a4033804b02e6379408a804c8033001402d802b193e38646da815305ca227c44b807f0296024a004c00500fa002c0038cbf004a016c1f7809b0172126401582f3001201fc00c8df50f4e052c0498d75004639f200cc0050056089c4da823500cd0026002802b113e37940744007801601f405c80d501ae001c0088025001200640138005005608d41f88069009a007c82c80c9009605cc01980650f4e28046ef8c9f11be021a00cc005005637940034011800a3bfc0154007803200140048067000e007c06483ef0172126401581c100f61a4c041801d0f5e1e9c3ef8c9f1ade012c01980cf002206a473e82e505e603f4043401d800a00ac03381ed1ade012a004c12509023224034400780ce117402280b9012600241d88ecf1d4e3a641c783df079a032401f80250a8a17fc113801d0c5e001c43687b100ca350c24040098172024c03f836b0012032400e8545144200a200ec3ef0822019c24c801900b6089c57340199afa0092004c07f0126019c22e8ea914520024604804b01060844000855d066219fc2c389f114d6279c4fa89bd099e088c4cf81490049002e002802b01aa035c03e841f0032024c836801d001611742648021019222846044021800a019c015906d00fe0fbc010808700be127c0a587a71afa0094240808f03da01dc0344021800a00ac6b28c89090d002e00280d700560064836801d00ce01fc049807d013632fc012800b01920084243400b800a026c06b802b003241b400e8cbf004a00c403e812707e2019c20f842f145e012c25a81ed010e1e9c3d587ad193e1efc657800b1d8a10ec15080c080170014015801920da035c00e80d5001500861f8805b09da089c6fa87a700e6052a00ec36100990066002802b0496006409c80252186196a00cc0050056006477f80668033001406b80d5186a094c015906d003100360a98020800b00347ca800500f9006e29783c080271b04359855f1d49003e1b3801b196600b43a3829d01c10016002800d801e0092002c0051f0a00e2002c741001a004c01d80050072016405d8047088602f47b9808b010a144c617401380723e140028cbf1735003601c80051f0a3ddc061400580b200e412982b700d601741f785ff001a004c00e83790e82050c7ff835b005e00140208053007a00dc75e8443101a3b843e483a70a8a05d402788250a66113c3f44041800a01047b990fa808300743a0806b020a110c04d4005800a00e200ec03919ae00341f7803900d6359c0528005015e12641358f730fb20c2404840139eee00e2006c36900d6105401c8cbf000a02bc009800d00e21d040a18fff00da029400e83cf1ee6024408e80e30eae1f543dc9081043500e60468039197e02a201cc06b0112023402385ff07de02547b98b3d0132047424f8059082a01741b48039088609ac3cf81050f86203402080b50f920a342a28549053e0202046c09501123dcc3a0806b011a025c24f809902aa03e43ec804702160da403040979ee6021a04ac7410135022603480b90a2e3dcc3a0813700c101663a0807100ce01640758f85057501660338059012a01ac04480e7197e02a422180f0812b01ac20a805d000a02e424c8a1f00c332fc05b405980b23ddc025405980ce022402c804105fe2cf202cc06b0bfe0fbc033841500ba127c0448095023a026465f80a906d200e422183c70f821f5465780b1016a387c3ab8259018e0b1406f40478192183c03083ff00b2011c0754061801e16d402cc00f004a00160028067012e0284002828900c214a402c80d302860d6c03681a30146069a04bc0a1000a0a24294809d02860d6c3a0806d0346069c04b80a3879e05b40898f36813b028429484430072021608e809902860d6c0d181a702a6036c088405982c604ac04e887d010a3b642864005800a313c12980a107d20da403080710126021c20a80a304ee17fc06480591e0e1bf404d83a700dd028e0518cd70135028e438806104a6024c1168415000a313c04380a100e201bc1d390190dfa160c09780590191001605080050136028c27681010fa21ef441e803908860fa408e82a11981028e05080610a52001404d807f012608b420a805d0f6a21c47d58153014e021404380a301b6050c0cf40a787fe143406487530cf63722051c03908860fa424f8099023a02c43dd87c10f7e052c409883f01921f2426c85450e5a015a002c0610a52028403f8093045a0fa402e8f31027a021c24f80050f6a3eac0a98da6800b001466680c880df39544098caf0f82203464f803908860fa403740a1816e003c65f8024813f044c01181b50cc502761b381ae810b04ac7c9831a80ef109c0254075869a027a007c00f00e2026c0b2817e804f1174077819b027e097401380a1013a02fc6c79087052a044c15f400f801e1612031c74700f5003e0078063016e0fdc04280670c1e011e81a807a801f01ec03180b7001e130403e400f80c601ac01880fb0192035406c8055016e17fc1f9818504a60adc20a8127001e012c11480f51bea020c3d787ad076e21ac4268caf00f614cc18283670d3e1c1c3968e070c661d4c2a285510a8e0a9c2f982030b061974115804708760e241c78495079e007419c8f36808f138c053400f80c603ec05b8de100c601ac07d80c9016e))) (q (q (ReplayFast.packedGroup 5 0x1a41b88004801b00340088066801f002c034400d800a001c129800d016e33540078068801b00340104017802e0012010c2530005007621d848e801b053c003400b801e001400580071f2a02cc12080c9004a05cc1f9801d0136285c3d38c9f0042021c30a8d23001a0872010c0070276001200ec00b0192003c00380051f2a009400e80b701ee02cc06a80d7004602e400380211042021a011c459029a0e9c29084c91f3a371c272911b1ab216346134021801603240078005000e3e54059802502e600d408b90310f4e327c86c82e51bbd0076003801d03b201ea00ec00b0192003c00280071f2a02cc012817307e6026c50b87a7193e007403d400f830a003c243401d800e1d241fa845522763b1c0ec80e4801f0014005800300c1002e0c2800708fa001400f81850015002630d8176800b00140154007800a00ac00380b70012000c77f813300d244b40594009800a002405c800f0056005e0b5852901aa035c6d090c31b5a03cc1ac81a4801f00140158009017201f400380b7001e01a400e8021010e121c00b854500c6015a010c00500fa00ac00380b7001202e4034800f003a107c25a82c1090d007600f804d1f3a0e9c72a880d1026327c3e08caf021a449c043401982a60142007c09b000a00ac00480b9001e3c1c243400f8c1e007c696809f00990026002801f000e02dc015807d0012026c00780cb0015003e04d8f07090e00141b483e90136019c783802501aa035c03a848100b6007c049802b0032012c0f682230f4e003c75e4019898a1f6c1718042801f001400f80930c0a181c04d813f030a0fa4783802501aa035c03a848100561b0c30782811d4600d424c805501b201944c887ab0f5a03744088caf0f8a0064007807a803310f422087a4801f001401a83e901aa00ac06b8fe9070213641d385450e5a010c025854d01061a643838e530be617ec1b2820c8013001403e8007016e007c004800f0056006400e83a700de012200ec00500fa001c00f8009001e00ac00c80ab09da035406b8fcd0f9e11ac238807b1cb614cc12382431b5a3cdc6a2870b073a393c232869910a9006600280b700560dc4043806f18060c8c03d400f800a00ac243800b9bca0132004c09700fa001c05b844307d202644408f8500d1001e002800f00ce001c04d8019010e01f400480c9001602e406a802b01ae32fc01283f10c1e10bc025822301da054c0ab806900f614cc140835f0d863f82007c0050016001c00480c90056007c6f2804d001e01ea00cc0050012032400f802b0032033403c815f0099006600480c9000a32fc0ae802a80130014003809b00fa002c65f80250062) (ReplayFast.packedGroup 4 0x2e400a807f06d6102c67b8f490f4e05040c0809a802b005c003800f0022001400180b707ea002c0348f3f0002024c006802500ce032411381610106005443687b103023b3c04d4015801e00440028003016e003401280670192089c1f980130012035c06a8007002e18bc0c6854b00950006003800f0022001400180b707ea003401280670192089c1f9800b00d2004c05c80170bfe006c79f80870002026c51180ed06d60062000c01b002602e42088011019217fc003800f000a000c05b83f5001a0094033822707e6002c034805b0012035c06a80171bd237cc0a083bf19b21c7c2a28f49009612ac6e780010029006e00d8006802f003c0088005000e000c00b400f802203240038005046a003c00286711cb60014043807f003a44b4049401d802602e4205836b094a003401283f300b617fc41587d9028e0d6c00e81530a5e068a00ec4a5001a009470c8ce50135006e005852f00d1005e22a80b68027005c0074011801e001c1fd80d501ae0044025801300350046008800701aa002c06b83fb00d20bec2ab801a8023001c00580690a3a002c0348083000e02dc2a68aeb001a00941f68369001601a400b80b9000e1d3c0a3801f012600cc1fd81b7013600741c0880d193e0044043811b094a3b546da85fd05ca099432240118016)) (q (ReplayFast.packedGroup 2 0x3c0088003016e0fd4006802500ce032411383f3001601a400980b901ae035400b8f3f010e00242fe8f65095612b412584b90032026c72d801480331294076889917d900561fa8de91be6373c08c4009802e001c0078011000a000c05b83f5001601a479f8087001a009403380c9044e0fcc02d80130012) (ReplayFast.packedGroup 0 0xe002c034852f000a00040498421000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27349 : (runProg 6 (evenMask 217) (s27349,get4 s27349 0) p27349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h4 h8 h64 h68 h85 h86 h94 h104 h108
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s27349 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1019,(R Z5421 u86 86),Z1019,Z1019⟩,⟨Z1958,Z7115,Z1958,Z1958⟩,(R u37 Z2706 37)⟩,⟨⟨(R Z352 u69 69),Z3837,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z5998 u4 4) u68 68) u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2262 108),(R Z7810 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z2869⟩,⟨⟨Z647,(R Z4332 u86 86),Z647,Z647⟩,⟨(R u94 Z1530 94),(R (R Z6726 u4 4) u68 68),(R u94 Z1530 94),(R u94 Z1530 94)⟩,Z2421,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨Z775,Z4704,Z775,Z775⟩,⟨Z1737,(R (R Z6820 u4 4) u68 68),Z1737,Z1737⟩,Z2593,Z3301⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5503 u86 86),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z2000 101),(R Z7354 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2762⟩,⟨⟨(R u65 Z441 65),Z3879,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1365 27),Z6064,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u37 Z2287 37),(R Z2906 u104 104)⟩,⟨⟨Z682,Z4412,Z682,Z682⟩,⟨(R u27 Z1560 27),(R (R Z6745 u4 4) u68 68),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u108 Z2462 108),(R u121 Z3138 121)⟩,⟨⟨Z826,Z5085,Z826,Z826⟩,⟨Z1813,(R (R (R Z6848 u4 4) u68 68) u104 104),Z1813,Z1813⟩,Z2644,Z3337⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1184,Z5776,Z1184,Z1184⟩,⟨Z2134,Z7502,Z2134,Z2134⟩,(R Z2802 u86 86)⟩,⟨⟨Z509,(R Z4132 u86 86),Z509,Z509⟩,⟨(R u27 Z1395 27),(R Z6370 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2333,(R u121 Z2942 121)⟩,⟨⟨Z710,Z4512,Z710,Z710⟩,⟨Z1606,(R (R Z6767 u4 4) u68 68),Z1606,Z1606⟩,(R u121 Z2529 121),Z3196⟩,⟨⟨Z901,Z5340,Z901,Z901⟩,⟨(R u37 Z1880 37),(R (R Z6872 u4 4) u68 68),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2661,Z3417⟩⟩,⟨⟨⟨Z247,Z3795,Z247,Z247⟩,⟨(R u8 Z1215 8),(R (R Z5958 u4 4) u68 68),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2160,(R Z7661 u104 104),Z2160,Z2160⟩,Z2841⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4271,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u91 Z1428 91),(R Z6614 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2376,(R u121 Z2978 121)⟩,⟨⟨Z753,Z4584,Z753,Z753⟩,⟨Z1649,(R (R Z6788 u4 4) u68 68),Z1649,Z1649⟩,Z2577,Z3247⟩,⟨⟨(R u27 Z954 27),Z5377,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1906 37),Z6920,(R u37 Z1906 37),(R u37 Z1906 37)⟩,Z2681,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3619,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1030,(R Z5454 u86 86),Z1030,Z1030⟩,⟨(R u37 Z1962 37),(R Z7148 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u101 Z2729 101)⟩,⟨⟨(R u8 Z361 8),Z3858,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6012 u4 4) u68 68),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u108 Z2267 108),(R Z2881 u64 64)⟩,⟨⟨(R Z665 u69 69),(R Z4348 u86 86),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u94 Z1538 94),(R (R (R Z6730 u4 4) u64 64) u68 68),(R u94 Z1538 94),(R u94 Z1538 94)⟩,Z2430,Z3096⟩,⟨⟨(R u8 Z785 8),Z4720,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1759,(R (R Z6825 u4 4) u68 68),Z1759,Z1759⟩,Z2606,Z3308⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3668,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,Z5545,Z1114,Z1114⟩,⟨(R u8 Z2031 8),Z7383,(R u8 Z2031 8),(R u8 Z2031 8)⟩,Z2771⟩,⟨⟨Z455,Z3883,Z455,Z455⟩,⟨(R u91 Z1378 91),(R Z6202 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u101 Z2304 101),(R Z2911 u104 104)⟩,⟨⟨Z698,Z4428,Z698,Z698⟩,⟨(R u27 Z1571 27),(R (R Z6749 u4 4) u68 68),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u108 Z2468 108),(R u121 Z3149 121)⟩,⟨⟨Z830,(R Z5096 u86 86),Z830,Z830⟩,⟨Z1819,(R (R Z6853 u4 4) u68 68),Z1819,Z1819⟩,Z2648,Z3373⟩⟩,⟨⟨⟨Z88,Z3754,Z88,Z88⟩,⟨(R u85 Z1189 85),Z5783,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2144 108),(R Z7542 u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z2806⟩,⟨⟨(R u27 Z522 27),Z4176,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1399 27),Z6456,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2341,(R u57 Z2947 57)⟩,⟨⟨(R u94 Z714 94),Z4536,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1631 u64 64),(R (R Z6773 u4 4) u68 68),(R Z1631 u64 64),(R Z1631 u64 64)⟩,Z2553,(R u94 Z3200 94)⟩,⟨⟨Z913,Z5350,Z913,Z913⟩,⟨(R u101 Z1889 101),(R (R Z6876 u4 4) u68 68),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2665,Z3434⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z3813,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u8 Z1220 8),(R (R Z5968 u4 4) u68 68),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u108 Z2197 108),(R Z7665 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z2853⟩,⟨⟨(R u108 Z595 108),Z4288,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1470 u30 30),Z6694,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2380,(R u121 Z2982 121)⟩,⟨⟨Z758,Z4644,Z758,Z758⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z6792 u4 4) u64 64) u68 68),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2581,Z3259⟩,⟨⟨(R u91 Z977 91),Z5399,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1910 37),Z6973,(R u37 Z1910 37),(R u37 Z1910 37)⟩,Z2688,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1038 u68 68),(R Z5468 u86 86),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u37 Z1972 37),(R Z7194 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u101 Z2738 101)⟩,⟨⟨(R u8 Z368 8),Z3862,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R Z1330 u30 30),(R (R Z6020 u4 4) u68 68),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u108 Z2273 108),Z2889⟩,⟨⟨(R Z670 u69 69),(R Z4364 u86 86),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R (R Z6734 u4 4) u68 68),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,Z2434,Z3105⟩,⟨⟨(R u8 Z795 8),(R Z4906 u86 86),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1763,(R (R Z6839 u4 4) u68 68),Z1763,Z1763⟩,Z2626,Z3313⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3691,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 Z1175 85),Z5710,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2093 121),(R Z7445 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2777⟩,⟨⟨Z481,Z4072,Z481,Z481⟩,⟨(R u91 Z1382 91),(R Z6264 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u101 Z2313 101),(R u121 Z2931 121)⟩,⟨⟨Z702,Z4452,Z702,Z702⟩,⟨(R u91 Z1585 91),(R (R Z6755 u4 4) u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2477,Z3175⟩,⟨⟨(R u65 Z866 65),Z5174,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u108 Z1846 108),(R (R (R Z6858 u4 4) u68 68) u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2653,Z3380⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3762,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1199,Z5863,Z1199,Z1199⟩,⟨Z2150,Z7643,Z2150,Z2150⟩,Z2815⟩,⟨⟨(R u91 Z550 91),Z4200,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1403 27),Z6482,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2350,(R u57 Z2951 57)⟩,⟨⟨Z719,Z4544,Z719,Z719⟩,⟨Z1640,(R (R Z6777 u4 4) u68 68),Z1640,Z1640⟩,Z2559,Z3205⟩,⟨⟨(R Z931 u86 86),Z5360,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u101 Z1894 101),(R (R (R Z6880 u4 4) u64 64) u68 68),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2670,Z3443⟩⟩,⟨⟨⟨Z300,Z3820,Z300,Z300⟩,⟨Z1234,(R (R Z5982 u4 4) u68 68),Z1234,Z1234⟩,⟨(R u108 Z2205 108),(R Z7746 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z2857⟩,⟨⟨(R u108 Z607 108),Z4301,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u94 Z1477 94),(R (R Z6715 u4 4) u68 68),(R u94 Z1477 94),(R u94 Z1477 94)⟩,Z2389,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z764,Z4668,Z764,Z764⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R Z6798 u4 4) u68 68) u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2585,Z3291⟩,⟨⟨Z989,Z5408,Z989,Z989⟩,⟨(R u37 Z1914 37),(R Z7001 u104 104),(R u37 Z1914 37),(R u37 Z1914 37)⟩,Z2693,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),(R Z5490 u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u101 Z1996 101),(R Z7249 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u1 Z411 1),Z3868,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1350 94),(R (R (R Z6028 u4 4) u64 64) u68 68),(R u94 Z1350 94),(R u94 Z1350 94)⟩,(R u37 Z2278 37),Z2896⟩,⟨⟨Z675,Z4384,Z675,Z675⟩,⟨(R u94 (R Z1552 u86 86) 94),(R (R (R Z6740 u4 4) u68 68) u104 104),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,Z2444,(R u57 Z3118 57)⟩,⟨⟨Z810,(R Z5073 u86 86),Z810,Z810⟩,⟨Z1787,(R (R Z6844 u4 4) u68 68),Z1787,Z1787⟩,Z2633,Z3317⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1180,Z5770,Z1180,Z1180⟩,⟨Z2112,(R (R Z7467 u64 64) u104 104),Z2112,Z2112⟩,Z2790⟩,⟨⟨Z501,Z4104,Z501,Z501⟩,⟨(R u91 Z1387 91),Z6354,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u101 Z2322 101),(R u121 Z2938 121)⟩,⟨⟨Z706,Z4468,Z706,Z706⟩,⟨(R u91 Z1592 91),(R (R Z6762 u4 4) u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2511,(R u94 Z3188 94)⟩,⟨⟨Z892,Z5301,Z892,Z892⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R (R (R Z6862 u4 4) u64 64) u68 68) u104 104),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,Z2657,Z3386⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3776,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u8 Z1207 8),(R (R Z5954 u4 4) u68 68),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z2156 108),Z7650,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z2829⟩,⟨⟨Z560,Z4260,Z560,Z560⟩,⟨(R u91 Z1423 91),(R Z6538 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2354,(R u121 Z2973 121)⟩,⟨⟨Z739,Z4568,Z739,Z739⟩,⟨(R u94 Z1644 94),(R (R Z6783 u4 4) u68 68),(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2570,Z3239⟩,⟨⟨(R Z935 u86 86),Z5370,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u101 Z1899 101),Z6891,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2676,Z3449⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3829,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R (R Z1251 u72 72) u86 86),(R (R Z5992 u4 4) u68 68),(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨(R u108 Z2252 108),(R (R Z7775 u64 64) u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z2862⟩,⟨⟨Z640,Z4312,Z640,Z640⟩,⟨(R u85 Z1487 85),(R (R Z6721 u4 4) u68 68),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2404,Z3052⟩,⟨⟨Z771,Z4688,Z771,Z771⟩,⟨Z1712,(R (R Z6803 u4 4) u68 68),Z1712,Z1712⟩,Z2589,Z3297⟩,⟨⟨(R Z1013 u4 4),Z5415,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1938 101),Z7083,(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2698,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1022,(R Z5427 u86 86),Z1022,Z1022⟩,⟨(R u37 Z1959 37),(R Z7129 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u37 Z2708 37)⟩,⟨⟨(R u8 Z355 8),Z3840,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z5999 u4 4) u68 68) u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2263 108),(R (R Z7811 u64 64) u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z2871⟩,⟨⟨Z654,(R Z4336 u86 86),Z654,Z654⟩,⟨(R u94 Z1532 94),(R (R Z6727 u4 4) u68 68),(R u94 Z1532 94),(R u94 Z1532 94)⟩,Z2424,(R u108 Z3090 108)⟩,⟨⟨Z776,Z4708,Z776,Z776⟩,⟨Z1750,(R (R (R Z6821 u4 4) u68 68) u104 104),Z1750,Z1750⟩,Z2594,Z3302⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3663,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1107,Z5535,Z1107,Z1107⟩,⟨(R Z2009 u104 104),(R Z7372 u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,Z2764⟩,⟨⟨(R u65 Z443 65),Z3880,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1371 27),(R Z6070 u104 104),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u37 Z2290 37),(R Z2908 u104 104)⟩,⟨⟨Z684,Z4416,Z684,Z684⟩,⟨(R u27 Z1564 27),(R (R Z6746 u4 4) u68 68),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2464,(R u121 Z3142 121)⟩,⟨⟨(R Z827 u72 72),(R Z5088 u86 86),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1814,(R (R Z6850 u4 4) u68 68),Z1814,Z1814⟩,Z2645,Z3339⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3749,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1186 85),Z5778,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2135,(R Z7504 u104 104),Z2135,Z2135⟩,(R Z2803 u86 86)⟩,⟨⟨Z510,Z4140,Z510,Z510⟩,⟨(R u27 Z1396 27),(R Z6372 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2335,(R u121 Z2943 121)⟩,⟨⟨(R u94 Z711 94),Z4516,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R (R Z1628 u30 30) u64 64),(R (R Z6769 u4 4) u68 68),(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,Z2537,(R u94 Z3197 94)⟩,⟨⟨Z906,Z5341,Z906,Z906⟩,⟨(R u37 Z1883 37),(R (R (R Z6873 u4 4) u64 64) u68 68),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2662,Z3420⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3799,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u8 Z1217 8),(R (R Z5959 u4 4) u68 68),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2161,(R Z7662 u104 104),Z2161,Z2161⟩,Z2843⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4272,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u91 Z1429 91),(R Z6624 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2377,(R u121 Z2979 121)⟩,⟨⟨Z754,Z4588,Z754,Z754⟩,⟨Z1650,(R (R Z6789 u4 4) u68 68),Z1650,Z1650⟩,Z2578,Z3251⟩,⟨⟨(R u91 Z967 91),Z5378,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1907 37),Z6949,(R u37 Z1907 37),(R u37 Z1907 37)⟩,Z2683,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1033,(R Z5459 u86 86),Z1033,Z1033⟩,⟨(R u37 Z1969 37),(R Z7149 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u101 Z2732 101)⟩,⟨⟨(R u8 Z362 8),Z3859,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6014 u4 4) u68 68),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u108 Z2270 108),(R Z2884 u64 64)⟩,⟨⟨(R Z666 u69 69),(R Z4352 u86 86),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u94 Z1539 94),(R (R Z6731 u4 4) u68 68),(R u94 Z1539 94),(R u94 Z1539 94)⟩,Z2431,(R u108 Z3097 108)⟩,⟨⟨(R u8 Z791 8),Z4724,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1760,(R (R Z6826 u4 4) u68 68),Z1760,Z1760⟩,Z2616,Z3310⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3670,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1148,Z5567,Z1148,Z1148⟩,⟨Z2032,(R Z7403 u104 104),Z2032,Z2032⟩,Z2774⟩,⟨⟨Z459,Z3884,Z459,Z459⟩,⟨(R u91 Z1379 91),(R Z6204 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u101 Z2307 101),(R u57 Z2915 57)⟩,⟨⟨Z699,Z4432,Z699,Z699⟩,⟨(R u27 Z1572 27),(R (R Z6750 u4 4) u68 68),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2471,(R u121 Z3150 121)⟩,⟨⟨(R u1 Z840 1),(R Z5099 u86 86),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1821,(R (R Z6854 u4 4) u68 68),Z1821,Z1821⟩,Z2649,Z3375⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3755,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1190 85),Z5807,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2145 108),(R Z7543 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z2807⟩,⟨⟨(R u91 Z544 91),Z4180,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1400 27),(R Z6462 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2342,(R u57 Z2948 57)⟩,⟨⟨Z715,Z4539,Z715,Z715⟩,⟨(R (R Z1632 u30 30) u64 64),(R (R Z6774 u4 4) u68 68),(R (R Z1632 u30 30) u64 64),(R (R Z1632 u30 30) u64 64)⟩,Z2554,(R u94 Z3202 94)⟩,⟨⟨Z924,Z5351,Z924,Z924⟩,⟨(R u101 Z1890 101),(R (R (R Z6877 u4 4) u64 64) u68 68),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2666,Z3437⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),Z3816,(R (R (R Z296 u69 69) u72 72) u86 86),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨(R u8 Z1221 8),(R (R Z5970 u4 4) u68 68),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u108 Z2198 108),(R (R Z7666 u64 64) u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z2854⟩,⟨⟨(R u108 Z598 108),Z4292,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R (R Z1472 u21 21) u30 30),Z6696,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,Z2381,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z759,Z4656,Z759,Z759⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6794 u4 4) u68 68),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2582,Z3260⟩,⟨⟨(R u91 Z979 91),Z5400,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1911 37),Z6976,(R u37 Z1911 37),(R u37 Z1911 37)⟩,Z2689,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3637,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1039 u68 68),(R Z5469 u86 86),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 Z1973 37),(R Z7207 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u101 Z2740 101)⟩,⟨⟨(R u8 Z369 8),Z3863,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u94 Z1344 94),(R (R Z6022 u4 4) u68 68),(R u94 Z1344 94),(R u94 Z1344 94)⟩,(R u108 Z2274 108),Z2890⟩,⟨⟨Z671,(R Z4368 u86 86),Z671,Z671⟩,⟨(R u94 Z1549 94),(R (R Z6736 u4 4) u68 68),(R u94 Z1549 94),(R u94 Z1549 94)⟩,Z2435,(R u57 Z3106 57)⟩,⟨⟨(R u8 Z797 8),Z4916,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1765,(R (R (R Z6840 u4 4) u68 68) u104 104),Z1765,Z1765⟩,Z2627,Z3314⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3692,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1176 85),Z5711,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2096 121),Z7450,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2778⟩,⟨⟨Z483,Z4080,Z483,Z483⟩,⟨(R u91 Z1383 91),Z6286,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u101 Z2316 101),(R u121 Z2932 121)⟩,⟨⟨(R u94 Z703 94),Z4456,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u91 Z1586 91),(R (R (R Z6756 u4 4) u68 68) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u108 Z2480 108),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5183,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1847,(R (R (R Z6859 u4 4) u68 68) u104 104),Z1847,Z1847⟩,Z2654,Z3382⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,Z5864,Z1201,Z1201⟩,⟨Z2152,(R Z7644 u104 104),Z2152,Z2152⟩,Z2821⟩,⟨⟨(R u91 Z554 91),Z4227,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1404 27),Z6486,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2351,(R u57 Z2952 57)⟩,⟨⟨Z724,Z4548,Z724,Z724⟩,⟨Z1641,(R (R (R Z6778 u4 4) u64 64) u68 68),Z1641,Z1641⟩,Z2560,Z3211⟩,⟨⟨(R Z932 u86 86),Z5361,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u101 Z1895 101),(R (R Z6881 u4 4) u68 68),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2673,Z3445⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3822,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1236,(R (R Z5983 u4 4) u68 68),Z1236,Z1236⟩,⟨Z2222,Z7756,Z2222,Z2222⟩,Z2858⟩,⟨⟨(R u108 Z610 108),Z4303,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u94 (R u85 Z1481 85) 94),(R (R Z6716 u4 4) u68 68),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,Z2392,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z765,Z4676,Z765,Z765⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6800 u4 4) u68 68),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2586,Z3292⟩,⟨⟨Z1002,Z5409,Z1002,Z1002⟩,⟨(R u37 Z1915 37),(R Z7013 u104 104),(R u37 Z1915 37),(R u37 Z1915 37)⟩,Z2694,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),(R Z5496 u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u101 Z1997 101),(R Z7269 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2753⟩,⟨⟨(R u1 Z417 1),Z3873,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u94 Z1352 94),Z6046,(R u94 Z1352 94),(R u94 Z1352 94)⟩,(R u37 Z2281 37),Z2898⟩,⟨⟨Z676,Z4392,Z676,Z676⟩,⟨(R u27 Z1554 27),(R (R Z6742 u4 4) u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2450,(R u121 Z3132 121)⟩,⟨⟨Z815,Z5075,Z815,Z815⟩,⟨Z1788,(R (R Z6845 u4 4) u68 68),Z1788,Z1788⟩,Z2639,Z3321⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3742,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1181,Z5771,Z1181,Z1181⟩,⟨Z2117,Z7474,Z2117,Z2117⟩,Z2796⟩,⟨⟨Z506,Z4108,Z506,Z506⟩,⟨(R u91 Z1388 91),Z6362,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2325,(R u121 Z2939 121)⟩,⟨⟨(R u94 Z707 94),Z4472,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u91 Z1596 91),(R (R (R Z6763 u4 4) u64 64) u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2516 121),Z3192⟩,⟨⟨Z894,(R Z5321 u86 86),Z894,Z894⟩,⟨(R u37 Z1874 37),(R (R Z6869 u4 4) u68 68),(R u37 Z1874 37),(R u37 Z1874 37)⟩,Z2658,Z3412⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3784,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u8 Z1209 8),(R (R Z5955 u4 4) u68 68),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2157 108),(R Z7652 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z2830⟩,⟨⟨Z565,Z4264,Z565,Z565⟩,⟨(R u91 Z1424 91),(R Z6540 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2355,(R u121 Z2974 121)⟩,⟨⟨Z740,Z4572,Z740,Z740⟩,⟨(R u94 Z1646 94),(R (R Z6784 u4 4) u68 68),(R u94 Z1646 94),(R u94 Z1646 94)⟩,Z2571,Z3241⟩,⟨⟨Z936,Z5371,Z936,Z936⟩,⟨(R u101 Z1901 101),Z6892,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2677,Z3489⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3830,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R Z1252 u72 72),(R (R Z5994 u4 4) u68 68),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2253 108),Z7789,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z2863⟩,⟨⟨Z642,(R Z4316 u86 86),Z642,Z642⟩,⟨(R u85 Z1493 85),(R (R Z6722 u4 4) u68 68),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2406,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨Z772,Z4692,Z772,Z772⟩,⟨Z1733,(R (R Z6804 u4 4) u68 68),Z1733,Z1733⟩,Z2590,Z3298⟩,⟨⟨(R Z1014 u4 4),Z5416,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1939 101),Z7108,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2699,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1026,(R Z5438 u86 86),Z1026,Z1026⟩,⟨(R u37 Z1960 37),(R Z7137 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u37 Z2712 37)⟩,⟨⟨(R u8 Z356 8),Z3841,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z6000 u4 4) u68 68) u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2264 108),(R (R Z7814 u64 64) u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z2872⟩,⟨⟨Z656,(R Z4340 u86 86),Z656,Z656⟩,⟨(R u94 Z1533 94),(R (R Z6728 u4 4) u68 68),(R u94 Z1533 94),(R u94 Z1533 94)⟩,Z2427,(R u108 Z3092 108)⟩,⟨⟨Z777,Z4712,Z777,Z777⟩,⟨Z1751,(R (R Z6823 u4 4) u68 68),Z1751,Z1751⟩,Z2595,Z3304⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1108,Z5538,Z1108,Z1108⟩,⟨(R u8 Z2029 8),(R Z7374 u104 104),(R u8 Z2029 8),(R u8 Z2029 8)⟩,Z2766⟩,⟨⟨(R u65 Z447 65),Z3881,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1374 27),(R Z6138 u104 104),(R u27 Z1374 27),(R u27 Z1374 27)⟩,(R u37 Z2291 37),(R Z2909 u104 104)⟩,⟨⟨Z686,Z4420,Z686,Z686⟩,⟨(R u27 Z1565 27),(R (R (R Z6747 u4 4) u64 64) u68 68),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2465,(R u121 Z3143 121)⟩,⟨⟨(R Z828 u72 72),(R Z5092 u86 86),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1817,(R (R Z6851 u4 4) u68 68),Z1817,Z1817⟩,Z2646,Z3341⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3750,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 Z1187 85),Z5779,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2136,Z7509,Z2136,Z2136⟩,(R Z2804 u86 86)⟩,⟨⟨Z511,Z4163,Z511,Z511⟩,⟨(R u27 Z1397 27),Z6390,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2336,(R u121 Z2945 121)⟩,⟨⟨Z712,Z4528,Z712,Z712⟩,⟨(R (R Z1629 u30 30) u64 64),(R (R Z6770 u4 4) u68 68),(R (R Z1629 u30 30) u64 64),(R (R Z1629 u30 30) u64 64)⟩,Z2541,Z3198⟩,⟨⟨Z908,Z5345,Z908,Z908⟩,⟨(R u37 Z1885 37),(R (R Z6874 u4 4) u68 68),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2663,Z3432⟩⟩,⟨⟨⟨Z272,Z3810,Z272,Z272⟩,⟨(R u8 Z1218 8),(R (R Z5960 u4 4) u68 68),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2168,(R Z7663 u104 104),Z2168,Z2168⟩,Z2845⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4276,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1447,(R (R Z6628 u64 64) u104 104),Z1447,Z1447⟩,Z2378,(R u121 Z2980 121)⟩,⟨⟨Z755,Z4608,Z755,Z755⟩,⟨Z1651,(R (R Z6790 u4 4) u68 68),Z1651,Z1651⟩,Z2579,Z3257⟩,⟨⟨(R u91 Z971 91),Z5379,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1908 37),(R Z6951 u104 104),(R u37 Z1908 37),(R u37 Z1908 37)⟩,Z2685,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3632,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1036 u68 68),(R Z5460 u86 86),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 Z1970 37),(R (R Z7151 u64 64) u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u101 Z2734 101)⟩,⟨⟨(R u8 Z363 8),Z3860,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1307,(R (R Z6016 u4 4) u68 68),Z1307,Z1307⟩,(R u108 Z2271 108),Z2886⟩,⟨⟨(R Z668 u69 69),(R Z4356 u86 86),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u94 Z1545 94),(R (R Z6732 u4 4) u68 68),(R u94 Z1545 94),(R u94 Z1545 94)⟩,Z2432,(R u108 Z3098 108)⟩,⟨⟨(R u8 Z792 8),Z4728,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1761,(R (R Z6827 u4 4) u68 68),Z1761,Z1761⟩,Z2621,Z3311⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3689,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1158,Z5612,Z1158,Z1158⟩,⟨(R u57 Z2067 57),(R Z7426 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2775⟩,⟨⟨Z478,Z3886,Z478,Z478⟩,⟨(R u91 Z1380 91),Z6246,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u101 Z2310 101),(R u57 Z2929 57)⟩,⟨⟨(R u94 Z700 94),Z4436,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1580 91),(R (R Z6752 u4 4) u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u108 Z2473 108),Z3158⟩,⟨⟨(R u65 Z859 65),(R Z5100 u86 86),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1824,(R (R (R Z6855 u4 4) u64 64) u68 68),Z1824,Z1824⟩,Z2651,Z3376⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1193,Z5843,Z1193,Z1193⟩,⟨(R u108 Z2147 108),(R (R Z7545 u64 64) u104 104),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z2808⟩,⟨⟨(R u91 Z546 91),Z4188,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1401 27),Z6470,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2345,(R u57 Z2949 57)⟩,⟨⟨(R u94 Z716 94),Z4540,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1634 94),(R (R Z6775 u4 4) u68 68),(R u94 Z1634 94),(R u94 Z1634 94)⟩,Z2557,(R u94 Z3203 94)⟩,⟨⟨Z925,Z5352,Z925,Z925⟩,⟨(R u101 Z1891 101),(R (R Z6878 u4 4) u68 68),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2667,Z3439⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u86 86),Z3817,(R (R (R Z297 u69 69) u72 72) u86 86),(R (R (R Z297 u69 69) u72 72) u86 86)⟩,⟨Z1223,(R (R Z5972 u4 4) u68 68),Z1223,Z1223⟩,⟨(R u108 Z2201 108),(R Z7743 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z2855⟩,⟨⟨Z603,Z4296,Z603,Z603⟩,⟨(R u94 (R u85 Z1475 85) 94),(R (R Z6713 u4 4) u68 68),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,Z2382,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z760,Z4657,Z760,Z760⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6796 u4 4) u68 68),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2583,Z3262⟩,⟨⟨(R u91 Z980 91),Z5404,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1912 37),Z6979,(R u37 Z1912 37),(R u37 Z1912 37)⟩,Z2691,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3639,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1040 u68 68),(R Z5470 u86 86),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u37 Z1974 37),Z7228,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u8 Z373 8),Z3864,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u94 Z1345 94),(R (R Z6024 u4 4) u68 68),(R u94 Z1345 94),(R u94 Z1345 94)⟩,(R u108 Z2275 108),Z2892⟩,⟨⟨Z672,Z4372,Z672,Z672⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z6738 u4 4) u68 68),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,Z2437,(R u57 Z3112 57)⟩,⟨⟨Z804,(R Z4962 u86 86),Z804,Z804⟩,⟨Z1773,(R (R Z6842 u4 4) u68 68),Z1773,Z1773⟩,Z2630,Z3315⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3694,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1177 85),Z5734,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u121 Z2102 121),Z7457,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2779⟩,⟨⟨Z484,Z4084,Z484,Z484⟩,⟨(R u91 Z1384 91),Z6288,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u101 Z2317 101),(R u121 Z2933 121)⟩,⟨⟨Z704,Z4460,Z704,Z704⟩,⟨(R u91 Z1590 91),(R (R Z6760 u4 4) u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2485 u104 104),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5186,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u108 Z1852 108),(R (R (R Z6860 u4 4) u68 68) u104 104),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2655,Z3384⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1202,Z5907,Z1202,Z1202⟩,⟨(R u108 Z2154 108),Z7648,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z2824⟩,⟨⟨(R u91 Z555 91),Z4248,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1421 91),Z6488,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2352,(R u57 Z2953 57)⟩,⟨⟨Z726,Z4552,Z726,Z726⟩,⟨Z1642,(R (R Z6779 u4 4) u68 68),Z1642,Z1642⟩,Z2565,(R Z3233 u64 64)⟩,⟨⟨Z933,Z5362,Z933,Z933⟩,⟨(R u101 Z1896 101),(R (R (R Z6882 u4 4) u64 64) u68 68),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2674,Z3446⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3823,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R Z1248 u72 72) u86 86),(R (R Z5984 u4 4) u68 68),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R u108 Z2250 108),(R Z7771 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z2859⟩,⟨⟨(R Z612 u68 68),Z4304,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u94 (R u85 Z1482 85) 94),(R (R Z6717 u4 4) u68 68),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,Z2394,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z768,Z4680,Z768,Z768⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6801 u4 4) u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2587,Z3293⟩,⟨⟨Z1004,Z5410,Z1004,Z1004⟩,⟨(R u101 Z1936 101),Z7022,(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2695,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),(R Z5499 u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u101 Z1998 101),Z7333,(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2755⟩,⟨⟨(R u65 Z434 65),Z3874,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1357,Z6054,Z1357,Z1357⟩,(R u37 Z2284 37),Z2900⟩,⟨⟨Z678,Z4396,Z678,Z678⟩,⟨(R u27 Z1558 27),(R (R Z6743 u4 4) u68 68),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R (R Z2458 u44 44) u64 64),(R u121 Z3136 121)⟩,⟨⟨(R Z824 u72 72),Z5076,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1799,(R (R Z6846 u4 4) u68 68),Z1799,Z1799⟩,Z2641,Z3326⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3743,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1182,Z5774,Z1182,Z1182⟩,⟨Z2122,(R Z7478 u64 64),Z2122,Z2122⟩,Z2800⟩,⟨⟨Z507,Z4116,Z507,Z507⟩,⟨(R u91 Z1390 91),Z6365,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2329,(R u121 Z2940 121)⟩,⟨⟨Z708,Z4500,Z708,Z708⟩,⟨(R u91 Z1597 91),(R (R Z6764 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2523 121),(R u94 Z3193 94)⟩,⟨⟨Z896,(R Z5322 u86 86),Z896,Z896⟩,⟨(R u37 Z1875 37),(R (R Z6870 u4 4) u68 68),(R u37 Z1875 37),(R u37 Z1875 37)⟩,Z2659,Z3413⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3793,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u8 Z1211 8),(R (R Z5956 u4 4) u68 68),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u108 Z2158 108),Z7655,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z2832⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4268,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u91 Z1425 91),(R Z6570 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2361,(R u121 Z2976 121)⟩,⟨⟨Z751,Z4576,Z751,Z751⟩,⟨(R u94 Z1647 94),(R (R (R Z6785 u4 4) u68 68) u104 104),(R u94 Z1647 94),(R u94 Z1647 94)⟩,Z2573,Z3245⟩,⟨⟨(R u27 Z941 27),Z5372,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6898,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2679,Z3491⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3833,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R (R Z1253 u72 72) u86 86),(R (R Z5996 u4 4) u68 68),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u108 Z2254 108),(R (R Z7807 u64 64) u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z2865⟩,⟨⟨Z643,(R Z4320 u86 86),Z643,Z643⟩,⟨(R u94 Z1527 94),(R (R (R Z6723 u4 4) u68 68) u104 104),(R u94 Z1527 94),(R u94 Z1527 94)⟩,Z2418,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨Z773,Z4696,Z773,Z773⟩,⟨Z1734,(R (R (R Z6805 u4 4) u64 64) u68 68),Z1734,Z1734⟩,Z2591,Z3299⟩,⟨⟨(R Z1015 u4 4),Z5417,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1940 101),Z7109,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2700,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3617,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1028,(R Z5449 u86 86),Z1028,Z1028⟩,⟨(R u37 Z1961 37),Z7140,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u37 Z2714 37)⟩,⟨⟨(R u8 Z357 8),Z3854,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6008 u4 4) u68 68),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2265 108),(R Z7836 u64 64),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z2875⟩,⟨⟨Z660,(R Z4344 u86 86),Z660,Z660⟩,⟨(R u94 Z1536 94),(R (R Z6729 u4 4) u68 68),(R u94 Z1536 94),(R u94 Z1536 94)⟩,Z2429,(R u108 Z3095 108)⟩,⟨⟨Z784,Z4716,Z784,Z784⟩,⟨Z1752,(R (R Z6824 u4 4) u68 68),Z1752,Z1752⟩,Z2600,Z3305⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3666,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1111,Z5544,Z1111,Z1111⟩,⟨(R u8 Z2030 8),(R (R Z7376 u64 64) u104 104),(R u8 Z2030 8),(R u8 Z2030 8)⟩,Z2768⟩,⟨⟨(R u65 Z450 65),Z3882,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1377 27),Z6186,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2299,(R Z2910 u104 104)⟩,⟨⟨Z689,Z4424,Z689,Z689⟩,⟨(R u27 Z1566 27),(R (R Z6748 u4 4) u68 68),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u108 Z2467 108),(R u121 Z3144 121)⟩,⟨⟨(R Z829 u72 72),(R Z5095 u86 86),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1818,(R (R Z6852 u4 4) u68 68),Z1818,Z1818⟩,Z2647,Z3372⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3752,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1188 85),Z5780,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2141 u44 44),(R Z7541 u104 104),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R Z2805 u86 86)⟩,⟨⟨(R u27 Z518 27),Z4172,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1398 27),Z6454,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2339,Z2946⟩,⟨⟨(R u94 Z713 94),Z4532,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z6771 u4 4) u68 68) u104 104),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2548,(R u94 Z3199 94)⟩,⟨⟨Z909,Z5349,Z909,Z909⟩,⟨(R u37 Z1888 37),(R (R Z6875 u4 4) u68 68),(R u37 Z1888 37),(R u37 Z1888 37)⟩,Z2664,Z3433⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u86 86),Z3811,(R (R (R Z294 u69 69) u72 72) u86 86),(R (R (R Z294 u69 69) u72 72) u86 86)⟩,⟨Z1219,(R (R Z5966 u4 4) u68 68),Z1219,Z1219⟩,⟨Z2170,(R Z7664 u104 104),Z2170,Z2170⟩,Z2850⟩,⟨⟨Z592,Z4284,Z592,Z592⟩,⟨(R (R Z1469 u21 21) u30 30),Z6684,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,Z2379,(R u121 Z2981 121)⟩,⟨⟨Z757,Z4628,Z757,Z757⟩,⟨Z1652,(R (R Z6791 u4 4) u68 68),Z1652,Z1652⟩,Z2580,Z3258⟩,⟨⟨(R u91 Z973 91),Z5385,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1909 37),Z6972,(R u37 Z1909 37),(R u37 Z1909 37)⟩,Z2686,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1037,(R Z5466 u86 86),Z1037,Z1037⟩,⟨(R u37 Z1971 37),(R Z7180 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u8 Z367 8),Z3861,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R Z1329 u30 30),(R (R Z6018 u4 4) u68 68),(R Z1329 u30 30),(R Z1329 u30 30)⟩,(R u108 Z2272 108),Z2887⟩,⟨⟨(R Z669 u69 69),(R Z4360 u86 86),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R (R Z6733 u4 4) u68 68),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,Z2433,Z3100⟩,⟨⟨(R u8 Z794 8),Z4732,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1762,(R (R (R Z6828 u4 4) u64 64) u68 68),Z1762,Z1762⟩,Z2623,Z3312⟩⟩,⟨⟨⟨Z35,Z3690,Z35,Z35⟩,⟨Z1173,Z5643,Z1173,Z1173⟩,⟨(R u57 Z2076 57),Z7430,(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z2776⟩,⟨⟨Z480,Z4060,Z480,Z480⟩,⟨(R u91 Z1381 91),(R Z6262 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u101 Z2311 101),(R u121 Z2930 121)⟩,⟨⟨Z701,Z4448,Z701,Z701⟩,⟨(R u91 Z1584 91),(R (R Z6754 u4 4) u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u108 Z2474 108),Z3166⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5110,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1830,(R (R (R Z6857 u4 4) u68 68) u104 104),Z1830,Z1830⟩,Z2652,Z3378⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3757,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1194,Z5857,Z1194,Z1194⟩,⟨Z2148,Z7562,Z2148,Z2148⟩,Z2811⟩,⟨⟨(R u91 Z548 91),Z4192,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1402 27),Z6478,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2348,(R u57 Z2950 57)⟩,⟨⟨(R u94 Z717 94),Z4543,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1635 94),(R (R Z6776 u4 4) u68 68),(R u94 Z1635 94),(R u94 Z1635 94)⟩,Z2558,(R u94 Z3204 94)⟩,⟨⟨(R Z930 u86 86),Z5356,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u101 Z1892 101),(R (R Z6879 u4 4) u68 68),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2668,Z3441⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u86 86),Z3818,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨Z1232,(R (R Z5981 u4 4) u68 68),Z1232,Z1232⟩,⟨(R u108 Z2203 108),(R Z7745 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z2856⟩,⟨⟨(R u108 Z604 108),Z4300,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u94 Z1476 94),(R (R Z6714 u4 4) u68 68),(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2388,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z761,Z4660,Z761,Z761⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6797 u4 4) u68 68),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2584,Z3263⟩,⟨⟨Z985,Z5405,Z985,Z985⟩,⟨(R u37 Z1913 37),(R Z6993 u104 104),(R u37 Z1913 37),(R u37 Z1913 37)⟩,Z2692,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1041 u68 68),(R Z5472 u86 86),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u101 Z1995 101),(R Z7230 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z406,Z3866,Z406,Z406⟩,⟨Z1347,(R (R (R Z6026 u4 4) u64 64) u68 68),Z1347,Z1347⟩,Z2276,Z2894⟩,⟨⟨Z673,Z4380,Z673,Z673⟩,⟨(R u94 (R Z1551 u86 86) 94),(R (R Z6739 u4 4) u68 68),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,Z2439,(R u57 Z3117 57)⟩,⟨⟨Z807,Z5014,Z807,Z807⟩,⟨Z1786,(R (R Z6843 u4 4) u68 68),Z1786,Z1786⟩,Z2632,Z3316⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1178 85),Z5768,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u121 Z2106 121),(R Z7464 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2784⟩,⟨⟨Z485,Z4096,Z485,Z485⟩,⟨(R u91 Z1385 91),(R Z6318 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u101 Z2320 101),(R u121 Z2934 121)⟩,⟨⟨(R u94 Z705 94),Z4464,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u91 Z1591 91),(R (R Z6761 u4 4) u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u57 Z2490 57),Z3187⟩,⟨⟨Z883,(R Z5216 u86 86),Z883,Z883⟩,⟨(R u108 Z1858 108),(R (R (R Z6861 u4 4) u68 68) u104 104),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2656,Z3385⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3769,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u8 Z1204 8),(R (R Z5953 u4 4) u68 68),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u108 Z2155 108),Z7649,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z2827⟩,⟨⟨(R u91 Z557 91),(R Z4256 u86 86),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1422 91),Z6534,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2353,(R u57 Z2955 57)⟩,⟨⟨Z728,Z4564,Z728,Z728⟩,⟨(R u94 Z1643 94),(R (R Z6781 u4 4) u68 68),(R u94 Z1643 94),(R u94 Z1643 94)⟩,Z2568,(R Z3234 u64 64)⟩,⟨⟨(R Z934 u86 86),Z5368,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u101 Z1898 101),(R (R (R Z6883 u4 4) u64 64) u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2675,Z3447⟩⟩,⟨⟨⟨Z326,Z3824,Z326,Z326⟩,⟨(R (R Z1250 u72 72) u86 86),(R (R Z5990 u4 4) u68 68),(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨(R u108 Z2251 108),(R Z7774 u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z2860⟩,⟨⟨Z639,Z4308,Z639,Z639⟩,⟨(R u94 Z1483 94),(R (R Z6719 u4 4) u68 68),(R u94 Z1483 94),(R u94 Z1483 94)⟩,Z2403,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z770,Z4684,Z770,Z770⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6802 u4 4) u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2588,Z3295⟩,⟨⟨Z1011,Z5412,Z1011,Z1011⟩,⟨(R u101 Z1937 101),Z7078,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2696,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),(R Z5500 u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u101 Z1999 101),(R Z7335 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2758⟩,⟨⟨(R u65 Z437 65),Z3875,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1363 27),Z6062,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u37 Z2285 37),Z2903⟩,⟨⟨Z680,Z4408,Z680,Z680⟩,⟨(R u27 Z1559 27),(R (R Z6744 u4 4) u68 68),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R (R Z2460 u44 44) u64 64),(R u121 Z3137 121)⟩,⟨⟨(R Z825 u72 72),Z5083,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1812,(R (R (R Z6847 u4 4) u64 64) u68 68),Z1812,Z1812⟩,Z2642,Z3327⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3745,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1183,Z5775,Z1183,Z1183⟩,⟨Z2124,(R Z7482 u64 64),Z2124,Z2124⟩,(R Z2801 u86 86)⟩,⟨⟨Z508,Z4128,Z508,Z508⟩,⟨(R u91 Z1393 91),Z6366,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2332,(R u121 Z2941 121)⟩,⟨⟨(R u94 Z709 94),Z4504,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u91 Z1598 91),(R (R Z6765 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2525 121),(R u94 Z3194 94)⟩,⟨⟨Z898,(R Z5323 u86 86),Z898,Z898⟩,⟨(R u37 Z1876 37),(R (R Z6871 u4 4) u68 68),(R u37 Z1876 37),(R u37 Z1876 37)⟩,Z2660,Z3415⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3794,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u8 Z1213 8),(R (R Z5957 u4 4) u68 68),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u108 Z2159 108),Z7656,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z2839⟩,⟨⟨(R Z588 u44 44),Z4269,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1426 91),(R Z6606 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2365,(R u121 Z2977 121)⟩,⟨⟨Z752,Z4580,Z752,Z752⟩,⟨(R u94 Z1648 94),(R (R Z6787 u4 4) u68 68),(R u94 Z1648 94),(R u94 Z1648 94)⟩,Z2574,Z3246⟩,⟨⟨(R u27 Z945 27),Z5376,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1905,Z6905,Z1905,Z1905⟩,Z2680,Z3495⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3835,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1254,(R (R (R Z5997 u4 4) u68 68) u104 104),Z1254,Z1254⟩,⟨(R u108 Z2260 108),(R Z7809 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z2866⟩,⟨⟨Z644,(R Z4328 u86 86),Z644,Z644⟩,⟨(R u94 Z1529 94),(R (R Z6725 u4 4) u68 68),(R u94 Z1529 94),(R u94 Z1529 94)⟩,Z2420,(R Z3076 u44 44)⟩,⟨⟨Z774,Z4700,Z774,Z774⟩,⟨Z1735,(R (R Z6819 u4 4) u68 68),Z1735,Z1735⟩,Z2592,Z3300⟩,⟨⟨Z1016,(R Z5420 u86 86),Z1016,Z1016⟩,⟨(R u101 Z1941 101),Z7114,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u37 Z2703 37),Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27349 ok27349)
