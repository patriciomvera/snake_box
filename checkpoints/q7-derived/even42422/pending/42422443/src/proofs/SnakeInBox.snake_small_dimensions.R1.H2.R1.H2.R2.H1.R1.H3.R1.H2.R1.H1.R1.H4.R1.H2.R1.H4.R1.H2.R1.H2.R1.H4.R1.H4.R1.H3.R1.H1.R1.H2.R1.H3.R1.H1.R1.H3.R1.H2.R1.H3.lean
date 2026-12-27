import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s41831 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 7305703376888051138596) (lf 57349)) (node (lf 88255274414894044227608580) (lf 8412471988117571960860) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8657575985) (lf 9150666047623862812768) (lf 8657575985) (lf 8657575985)) (node (lf 15772442795) (lf 990868890009583628) (lf 15772442795) (lf 15772442795))) (node (node (lf 7379454317793767399558) (lf 3252619) (lf 8781541988576371720240) (lf 7379454317793767399558)) (node (lf 1053937981860438178) (lf 7084324435803647606824) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1513271053890756680) (lf 98417028366350) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 141303419363505) (lf 999876089399083020) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268893331) (lf 1008901983707070510) (lf 9445732885811436437596) (lf 10268893331)) (node (lf 26941189365801) (lf 8855247897879028072492) (lf 26941189365801) (lf 26941189365801)) (node (lf 68725987057693) (lf 1062947929759514666) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 1153018270220419086) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572181645) (lf 6420178589958019465240) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564839) (lf 9372062981116543303732) (lf 1564839) (lf 1564839)) (node (lf 141302345474209) (lf 74772159512584) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224751857) (lf 8781641052375011262484) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1409359877) (lf 3277117) (lf 990882084149657636) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 8855220867485170778140) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15369674953) (lf 806221308240166920) (lf 15369674953) (lf 15369674953)) (node (lf 1135039063399415980) (lf 9445399575458545303564) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 97317584773261) (lf 864774701003046936) (lf 9445723854422925869104) (lf 97317584773261)) (node (lf 26941055082509) (lf 9297942731852075089960) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832803989) (lf 806232304161914900) (lf 14832803989) (lf 14832803989)) (node (lf 2023603) (lf 8781713105571002810380) (lf 2023603) (lf 2023603))) (node (node (lf 84628054252200188107210772) (lf 1026922979286351930) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 97318524493969) (lf 8855392013067104190508) (lf 97318524493969) (lf 97318524493969)) (node (lf 1826911) (lf 1153057306105086000) (lf 1826911) (lf 1826911)) (node (lf 1153060609606910172) (lf 1062970465587003406) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10625612834976808796184) (lf 7084333434206809341976) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 16711688377) (lf 8855337980866691924032) (lf 16711688377) (lf 16711688377)) (node (lf 130307497681061) (lf 7305649318299359805448) (lf 130307497681061) (lf 130307497681061)) (node (lf 3227907) (lf 765699902952259616) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006706695) (lf 3342673) (lf 792726998811541546) (lf 1006706695)) (node (lf 31339370061861) (lf 9150449837458353291292) (lf 31339370061861) (lf 31339370061861)) (node (lf 1035945575865450695) (lf 1071931485487259656) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 132507192058031) (lf 738667310608580620) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46730922074131) (lf 1026906486611935260) (lf 1071965570348023878) (lf 46730922074131)) (node (lf 130304007577765) (lf 8265042157312772997160) (lf 130304007577765) (lf 130304007577765)) (node (lf 53332287348821) (lf 98417028759584) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549845) (lf 87966299193358) (lf 16980549845) (lf 16980549845))) (node (node (lf 12550643859) (lf 1135023663994601556) (lf 12550643859) (lf 12550643859)) (node (lf 8855301943827497320616) (lf 8855247898978539700270) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 9371954918371161194702) (lf 130853897093200) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445881521099733975230) (lf 8781388850795878055956) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 106113677893777) (lf 9150449835259330035736) (lf 106113677893777) (lf 106113677893777)) (node (lf 3959857181) (lf 9372026958916594040896) (lf 3959857181) (lf 3959857181)) (node (lf 1108012517094375590) (lf 8707655911099364409352) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3293453) (lf 8117459193125526880288) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205152083657170950) (lf 3424615) (lf 1153014971685797930) (lf 9740205152083657170950)) (node (lf 792726454291169416) (lf 9371954881531346681884) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13490512009) (lf 76973800554508) (lf 13490512009) (lf 13490512009)) (node (lf 7584210993) (lf 792710505600253964) (lf 7584210993) (lf 7584210993))) (node (node (lf 86321931657349) (lf 1008898685172187176) (lf 1062971565098647632) (lf 86321931657349)) (node (lf 61027123585039) (lf 9150611973642008690728) (lf 61027123585039) (lf 61027123585039)) (node (lf 66526426767385) (lf 135800692539428) (lf 66526426767385) (lf 66526426767385)) (node (lf 113643749955258445950812216) (lf 1153011673150554126) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51129505521677) (lf 1117019161089736806) (lf 51129505521677) (lf 51129505521677)) (node (lf 101716973625493) (lf 9298023803242437673012) (lf 101716973625493) (lf 101716973625493)) (node (lf 70925010329633) (lf 5903588682303826657288) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889525345) (lf 891794095449096212) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 11476967587) (lf 8486529178191163850776) (lf 11476967587) (lf 11476967587)) (node (lf 11658900732827557789724) (lf 8265105231896812109908) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 6778593321) (lf 8191345235418162102280) (lf 6778593321) (lf 6778593321)) (node (lf 3211553) (lf 8191345248612301635616) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286727) (lf 3211569) (lf 8191147092427720228900) (lf 286727)) (node (lf 125905692565667) (lf 9297915703657241051164) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197744817) (lf 9372063005305799114848) (lf 141300197744817) (lf 141300197744817)) (node (lf 13429788193594314358828) (lf 1152998479010840588) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 95118293082253) (lf 3219847) (lf 999895880608383024) (lf 95118293082253)) (node (lf 1417261) (lf 8412490009113151242280) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 98418102239246) (lf 14698602707) (lf 14698602707)) (node (lf 1153054011731837104) (lf 990868890010189836) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10671546515) (lf 1116988374764159022) (lf 8781713150650979549278) (lf 10671546515)) (node (lf 62125695688745) (lf 7084387488397454164012) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709890978005) (lf 96762392371248) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658067565) (lf 1062958370958917646) (lf 8658067565) (lf 8658067565))) (node (node (lf 34636831121423) (lf 9150341748868272947224) (lf 34636831121423) (lf 34636831121423)) (node (lf 2023591) (lf 9298023806540972556346) (lf 2023591) (lf 2023591)) (node (lf 140752589668512) (lf 1152996279987585032) (lf 140752589668512) (lf 140752589668512)) (node (lf 141303956250849) (lf 9445795896623801139220) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 1153011673150914596) (lf 2483200005)) (node (lf 6912598055) (lf 7896017197248293535772) (lf 6912598055) (lf 6912598055)) (node (lf 14228717700) (lf 806234502379896840) (lf 14228717700) (lf 14228717700)) (node (lf 69826572574823) (lf 7305631306099873546252) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 96767761850508) (lf 1080947483117223960) (lf 8781713125362212110384) (lf 96767761850508)) (node (lf 59926672416781) (lf 8412526037910170271784) (lf 59926672416781) (lf 59926672416781)) (node (lf 1761367) (lf 98416223453204) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 792714901499052046) (lf 1859795) (lf 1859795))) (node (node (lf 88520954912905) (lf 1144016569598197818) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030849681) (lf 9371909854331165917228) (lf 132503030849681) (lf 132503030849681)) (node (lf 69825364418591) (lf 1112510067527876678) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023726687) (lf 1071986461069115406) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 88521357631641) (lf 7084360455804573614104) (lf 88521357631641) (lf 88521357631641)) (node (lf 1531963) (lf 9150539929242110165056) (lf 1531963) (lf 1531963)) (node (lf 15906676901) (lf 8191093033839028895752) (lf 15906676901) (lf 15906676901)) (node (lf 3514795) (lf 8707628902695739670560) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764852231) (lf 3227993) (lf 8781442906086034505770) (lf 4764852231)) (node (lf 2751766537) (lf 8486403079600620503068) (lf 2751766537) (lf 2751766537)) (node (lf 1035945575865442438) (lf 806232303625043980) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 140203773452495) (lf 8781388846397831544844) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 83417800140907063963435012) (lf 837756401773658142) (lf 8781641079862801956934) (lf 83417800140907063963435012)) (node (lf 1062946280693907620) (lf 9150485872852442087464) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526963769431) (lf 990890335050367008) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443416757) (lf 1062937480237678606) (lf 16443416757) (lf 16443416757))) (node (node (lf 14698373279) (lf 1144031962760986710) (lf 14698373279) (lf 14698373279)) (node (lf 8855301943827363070096) (lf 8855446057362144362542) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 9371954918370892693662) (lf 135804584968280) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023841401) (lf 8117333085738890510356) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 123705863905425) (lf 8855337958876459368472) (lf 123705863905425) (lf 123705863905425)) (node (lf 8389091357) (lf 8265105225299742343240) (lf 8389091357) (lf 8389091357)) (node (lf 6913040425) (lf 891787498916200456) (lf 6913040425) (lf 6913040425)) (node (lf 3260687) (lf 9445624766435030515744) (lf 3260687) (lf 3260687)))) (node (node (node (lf 110511187370119) (lf 3195245) (lf 1071950177185234986) (lf 110511187370119)) (node (lf 1400875) (lf 9150620974244193681436) (lf 1400875) (lf 1400875)) (node (lf 1925339) (lf 990890333708189708) (lf 1925339) (lf 1925339)) (node (lf 8657969261) (lf 8707655913298387664908) (lf 8657969261) (lf 8657969261))) (node (node (lf 117108257235077) (lf 1116985076229275688) (lf 1153051255569743952) (lf 117108257235077)) (node (lf 131403519221931) (lf 9298239969427482083368) (lf 131403519221931) (lf 131403519221931)) (node (lf 103972048137830297449857048) (lf 990882085961695268) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136905708437688) (lf 93464394285070) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 6241361941) (lf 1135043455203901560) (lf 6241361941) (lf 6241361941)) (node (lf 1098979476296319124) (lf 9150485879449511854132) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 70925010313297) (lf 7305541231908302716936) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926621089857) (lf 8781541973183208931348) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 15235113123) (lf 9298239960631389061144) (lf 15235113123) (lf 15235113123)) (node (lf 12953575599) (lf 9150593983432754987092) (lf 12953575599) (lf 12953575599)) (node (lf 8120770601) (lf 8707863076682223829000) (lf 8120770601) (lf 8120770601)) (node (lf 3326241) (lf 8707863089876363362336) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1204357) (lf 3326257) (lf 891802891542118436) (lf 1204357)) (node (lf 99517145063557) (lf 8264916049926136627228) (lf 99517145063557) (lf 99517145063557)) (node (lf 141300197695649) (lf 9150666049822886068324) (lf 141300197695649) (lf 141300197695649)) (node (lf 130307900350637) (lf 6493920523659648335884) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 94568470151309) (lf 3309953) (lf 990888681219489840) (lf 94568470151309)) (node (lf 59926672416811) (lf 6641611585233067819048) (lf 59926672416811) (lf 59926672416811)) (node (lf 51133264076821) (lf 12013207566) (lf 51133264076821) (lf 51133264076821)) (node (lf 111830139851395718072385586) (lf 1152998479011446796) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429642887) (lf 1008905282241953844) (lf 14429642887) (lf 14429642887)) (node (lf 62126769446953) (lf 8265006130714777223212) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709890928797) (lf 98418102566960) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224768221) (lf 122052099571726) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 14966595743) (lf 7379472332187444281368) (lf 14966595743) (lf 14966595743)) (node (lf 8120639529) (lf 8855446063959214129210) (lf 8120639529) (lf 8120639529)) (node (lf 15772459235) (lf 8117233999950018412552) (lf 15772459235) (lf 15772459235)) (node (lf 9482770506747171700928) (lf 738678305187987488) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1122437) (lf 3260743) (lf 8191345250811324891172) (lf 1122437)) (node (lf 15503532199) (lf 8855247889082935050268) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 1112497968739041288) (lf 1630279) (lf 1630279)) (node (lf 1648386740367253606) (lf 8191075021639542636556) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 10134659219) (lf 756690508969213980) (lf 990900775847329862) (lf 10134659219)) (node (lf 7315234829) (lf 7379535391378320605224) (lf 7315234829) (lf 7315234829)) (node (lf 122609976631495) (lf 1112518860265586708) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131093) (lf 990873288056143886) (lf 8121131093) (lf 8121131093))) (node (node (lf 6789122479188201341064) (lf 1116998270368809024) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751766673) (lf 9150593961442522431532) (lf 106114751766673) (lf 106114751766673)) (node (lf 140202833862875) (lf 16576610384) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304358887647) (lf 8117288049742616723476) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 106113677910169) (lf 8486313005409049673752) (lf 106113677910169) (lf 106113677910169)) (node (lf 16845889723) (lf 8855446067257749012544) (lf 16845889723) (lf 16845889723)) (node (lf 6913024071) (lf 7305676339897124077576) (lf 6913024071) (lf 6913024071)) (node (lf 3227913) (lf 792721501253402656) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355901063) (lf 3244381) (lf 8117459198623085019178) (lf 13355901063)) (node (lf 92919941079177) (lf 8265105201110486532124) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453641) (lf 806237801183264780) (lf 44535120453641) (lf 44535120453641)) (node (lf 9372026984762365821102) (lf 765688907835981836) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 83418980840616371454885892) (lf 1144001176435408926) (lf 122052099637328) (lf 83418980840616371454885892)) (node (lf 1062946280693858444) (lf 8855401018067335692328) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526426882073) (lf 1071944679626792992) (lf 66526426882073) (lf 66526426882073)) (node (lf 2040055) (lf 792723697592205326) (lf 2040055) (lf 2040055))) (node (node (lf 119859250970780) (lf 1117015862554853472) (lf 119859250970780) (lf 119859250970780)) (node (lf 417811) (lf 9298276001523035996206) (lf 417811) (lf 417811)) (node (lf 53332690051153) (lf 1062970470351863900) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023808609) (lf 7305703368091958116372) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8264866511433774596240) (lf 9150539907251877609496) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 4362444829) (lf 8855446071655795523656) (lf 4362444829) (lf 4362444829)) (node (lf 8121016393) (lf 74772696924168) (lf 8121016393) (lf 8121016393)) (node (lf 3195157) (lf 1062937480238071840) (lf 3195157) (lf 3195157)))) (node (node (node (lf 92919001391241) (lf 3162479) (lf 8707863095373921501226) (lf 92919001391241)) (node (lf 1342104577880981547) (lf 8855193846986918133790) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 663565) (lf 1112518859728715788) (lf 663565) (lf 663565)) (node (lf 70926084186161) (lf 891789697939456012) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7822122132367603810436) (lf 864785696119324716) (lf 1071977664975962200) (lf 7822122132367603810436)) (node (lf 131404458746027) (lf 8855220876281263800364) (lf 131404458746027) (lf 131404458746027)) (node (lf 1810651) (lf 1071955128611618852) (lf 1810651) (lf 1810651)) (node (lf 17114833147) (lf 1153014971685486606) (lf 17114833147) (lf 17114833147))) (node (node (lf 10805813389) (lf 6346382606463792283672) (lf 10805813389) (lf 10805813389)) (node (lf 1515699) (lf 8855446060660679245876) (lf 1515699) (lf 1515699)) (node (lf 53332287299617) (lf 8190984947447971807240) (lf 53332287299617) (lf 53332287299617)) (node (lf 116061638510494949099438144) (lf 1062930883168305172) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 29140078370853) (lf 8264852999531353325596) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325087) (lf 8855446079352376918102) (lf 12819325087) (lf 12819325087)) (node (lf 13282196226605524254760) (lf 666609712007069708) (lf 13282196226605524254760) (lf 13282196226605524254760)) (node (lf 3260709) (lf 9445804910420125663264) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335443) (lf 3424567) (lf 8707755005684329529380) (lf 1335443)) (node (lf 125906229502117) (lf 6641611578635998052380) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231119008) (lf 9298276037806919712880) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 139104396091565) (lf 8117234002149041668108) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 148437157003279) (lf 774702708455473176) (lf 1153018270220746800) (lf 148437157003279)) (node (lf 3020251149) (lf 8412499016312405999656) (lf 3020251149) (lf 3020251149)) (node (lf 14832804051) (lf 129754385448974) (lf 14832804051) (lf 14832804051)) (node (lf 2007251) (lf 9445723834631716569100) (lf 2007251) (lf 2007251))) (node (node (lf 18143619751945) (lf 1116991673299042356) (lf 18143619751945) (lf 18143619751945)) (node (lf 11216124835161333678124) (lf 8486403088396713525292) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1008927827197329564) (lf 1112518862144634928) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224653533) (lf 120952453791758) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 999903581619609750) (lf 8855211858086892765208) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12416622745) (lf 9298239979323086733370) (lf 12416622745) (lf 12416622745)) (node (lf 1053968771944571042) (lf 8117288043145546956808) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 9482761497348356702400) (lf 8707601881097975398432) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 11074183301) (lf 3211601) (lf 8781713118765142343716) (lf 11074183301)) (node (lf 15503515783) (lf 8855274910680699322396) (lf 15503515783) (lf 15503515783)) (node (lf 127007486189767) (lf 990890333439754248) (lf 127007486189767) (lf 127007486189767)) (node (lf 140203907735787) (lf 6272631652368769122316) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14161207443) (lf 837755302262030364) (lf 1153030364848586822) (lf 14161207443)) (node (lf 95119232770189) (lf 7379562412976084877352) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108007568553951382) (lf 806237802525442080) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114405) (lf 738678302235164686) (lf 16712114405) (lf 16712114405))) (node (node (lf 828750302635278472) (lf 1080973871396290632) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 132504104607913) (lf 9150666019036560490540) (lf 132504104607913) (lf 132504104607913)) (node (lf 140202833862863) (lf 135804584968272) (lf 140202833862863) (lf 140202833862863)) (node (lf 140204578693311) (lf 7305649324896429572116) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 123708011454623) (lf 7822284261949826400280) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362559533) (lf 8855464081656258527296) (lf 4362559533) (lf 4362559533)) (node (lf 131407143526599) (lf 8781415865796572561416) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178765) (lf 8781442900588476366880) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740061028098481635332) (lf 3342687) (lf 990885382684540970) (lf 9740061028098481635332)) (node (lf 101716168319113) (lf 8412724189696705167388) (lf 101716168319113) (lf 101716168319113)) (node (lf 5973352521) (lf 891811141905858572) (lf 5973352521) (lf 5973352521)) (node (lf 7584211053) (lf 8707628891700623392780) (lf 7584211053) (lf 7584211053))) (node (node (lf 117108257235091) (lf 837761899331797032) (lf 999920069864292432) (lf 117108257235091)) (node (lf 26941189316623) (lf 9298167911833444024360) (lf 26941189316623) (lf 26941189316623)) (node (lf 66526426865689) (lf 806241101328810020) (lf 66526426865689) (lf 66526426865689)) (node (lf 2039929) (lf 990882084149297166) (lf 2039929) (lf 2039929))) (node (node (lf 18143888187405) (lf 1080989264559079524) (lf 18143888187405) (lf 18143888187405)) (node (lf 1466515) (lf 9297996781644673400884) (lf 1466515) (lf 1466515)) (node (lf 70925010329689) (lf 1071986461069115443) (lf 70925010329689) (lf 70925010329689)) (node (lf 70927023611969) (lf 8191147083631627206676) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8265006124671490523280) (lf 8486511163792654336024) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8389042221) (lf 8855473093253559795784) (lf 8389042221) (lf 8389042221)) (node (lf 7584129097) (lf 1071931485487497224) (lf 7584129097) (lf 7584129097)) (node (lf 3408153) (lf 999887084515426336) (lf 3408153) (lf 3408153)))) (node (node (node (lf 6198790635083801870468) (lf 3309935) (lf 891809489148756016) (lf 6198790635083801870468)) (node (lf 102815948431523) (lf 8855446048566051340318) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972615) (lf 1112519959240359948) (lf 14966972615) (lf 14966972615)) (node (lf 7583965233) (lf 8781541968785162420236) (lf 7583965233) (lf 7583965233))) (node (node (lf 7822230220957885309060) (lf 1116987275252531244) (lf 1071986461069115480) (lf 7822230220957885309060)) (node (lf 1071961176731410602) (lf 7822230229749414133804) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 1794259) (lf 98417699848234) (lf 1794259) (lf 1794259)) (node (lf 17114816747) (lf 990888681219162126) (lf 17114816747) (lf 17114816747))) (node (node (lf 14832345229) (lf 8412417942723020161048) (lf 14832345229) (lf 14832345229)) (node (lf 2023609) (lf 9150620987438333214772) (lf 2023609) (lf 2023609)) (node (lf 106390194929469984315408416) (lf 738665108095483912) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (node (lf 141304359002337) (lf 1062930883168370708) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 88255274414894044227608610) (lf 6641584557038233780252) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325151) (lf 9150666042126304673878) (lf 17114325151) (lf 17114325151)) (node (lf 15906726059) (lf 792710503452491788) (lf 15906726059) (lf 15906726059)) (node (lf 3162411) (lf 765702102512386084) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155653) (lf 3326251) (lf 792723699739787300) (lf 155653)) (node (lf 99517145063587) (lf 8486258964412544385052) (lf 99517145063587) (lf 99517145063587)) (node (lf 8657575969) (lf 9298240000213807661152) (lf 8657575969) (lf 8657575969)) (node (lf 16846250155) (lf 999876089398542348) (lf 16846250155) (lf 16846250155))) (node (node (lf 7379454317793767399556) (lf 3449251) (lf 9445624775231123537968) (lf 7379454317793767399556)) (node (lf 1053944579064430763) (lf 7379472340983537303592) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14430150867) (lf 135800423710734) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347121) (lf 1062926485121794060) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10671562903) (lf 1026916382216585262) (lf 8781713149551467921500) (lf 10671562903)) (node (lf 35737416622125) (lf 9150395803058917769260) (lf 35737416622125) (lf 35737416622125)) (node (lf 8389369941) (lf 1112518861741981738) (lf 8389369941) (lf 8389369941)) (node (lf 9372081034554964132026) (lf 108857020432398) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 990879889489035404) (lf 6420223625954293252120) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1564823) (lf 9372080995515052818484) (lf 1564823) (lf 1564823)) (node (lf 140752589668572) (lf 990866690986328072) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224751809) (lf 9445723839029763080212) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2483101701) (lf 3309885) (lf 999889283538616356) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 7084360458003596869660) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14295834757) (lf 1112466082901360648) (lf 14295834757) (lf 14295834757)) (node (lf 1135037413930598572) (lf 6051252709085342334988) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 97317584773257) (lf 900803498022076440) (lf 8707863098672456384560) (lf 97317584773257)) (node (lf 59926672416805) (lf 7084360464600666636328) (lf 59926672416805) (lf 59926672416805)) (node (lf 134705007206549) (lf 1112477078823108628) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056419) (lf 9445795892225754628108) (lf 2056419) (lf 2056419))) (node (node (lf 84628054252196339615170568) (lf 1080966174814896186) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132503030849705) (lf 9150539918246993887276) (lf 132503030849705) (lf 132503030849705)) (node (lf 69825498701911) (lf 108863664291910) (lf 69825498701911) (lf 69825498701911)) (node (lf 1139548161054703836) (lf 1071977664975962126) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10625756950164884652056) (lf 7895990173451506008088) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12416524441) (lf 9150485886046581620800) (lf 12416524441) (lf 12416524441)) (node (lf 15369789605) (lf 738665111048454152) (lf 15369789605) (lf 15369789605)) (node (lf 3260675) (lf 765699903489130528) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764803079) (lf 3391829) (lf 8117360119431282688042) (lf 4764803079)) (node (lf 26940786647049) (lf 9298023790048298139676) (lf 26940786647049) (lf 26940786647049)) (node (lf 963883583378350214) (lf 98415686041612) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 140203907735759) (lf 8117306059743079727116) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 29139004497941) (lf 1080949682140479516) (lf 1153030364848652358) (lf 29139004497941)) (node (lf 130304007577741) (lf 8412616109902717845544) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426882133) (lf 135800424103968) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980549813) (lf 87966836064270) (lf 16980549813) (lf 16980549813))) (node (node (lf 14698127507) (lf 1008923973939626070) (lf 14698127507) (lf 14698127507)) (node (lf 8855234388183685070992) (lf 8855301942174068244526) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8265145767599913156766) (lf 135805658841168) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445881518900173848766) (lf 6494019607249497178132) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 123705863938193) (lf 9298023787849274884120) (lf 123705863938193) (lf 123705863938193)) (node (lf 8389091381) (lf 9298276011418640646208) (lf 8389091381) (lf 8389091381)) (node (lf 1108016365720617126) (lf 8781442887394336833544) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162383) (lf 8191246169420499304480) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205152083657170948) (lf 3211625) (lf 990885382684606506) (lf 9740205152083657170948)) (node (lf 828755251310133384) (lf 8855464061865049227292) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13490503816) (lf 135799081926668) (lf 13490503816) (lf 13490503816)) (node (lf 70926084202577) (lf 792710506137124876) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 99516339658901) (lf 1026913083681701928) (lf 1071978764487606352) (lf 99516339658901)) (node (lf 91277957943850287122169894) (lf 8855473075661373751336) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103972048137830297584173128) (lf 98417297260580) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 140754200477940) (lf 792726996127137806) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 6241394717) (lf 1117024658647875696) (lf 6241394717) (lf 6241394717)) (node (lf 134702322458773) (lf 8265042163909842763828) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332555800657) (lf 6051162634893771505672) (lf 53332555800657) (lf 53332555800657)) (node (lf 70926889525313) (lf 8117459186528457113620) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 15235063971) (lf 8855464059666025971736) (lf 15235063971) (lf 15235063971)) (node (lf 11658900736126092673052) (lf 8855401042256591503444) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 8121098313) (lf 8707854069482969071624) (lf 8121098313) (lf 8121098313)) (node (lf 3244321) (lf 8707854082677108604960) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286739) (lf 3244337) (lf 8707655926492527198244) (lf 286739)) (node (lf 125906229436579) (lf 6641602571436743295004) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197744801) (lf 9372081019704308629600) (lf 141300197744801) (lf 141300197744801)) (node (lf 132507057873125) (lf 5903624713299868942348) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 774704907479523460) (lf 3416479) (lf 1062946276331094064) (lf 774704907479523460)) (node (lf 26941055131685) (lf 8486276985408123666472) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 135801497583630) (lf 14430134419) (lf 14430134419)) (node (lf 140753663541424) (lf 999876089399148556) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 14429642899) (lf 1135002773273673774) (lf 14429642899) (lf 14429642899)) (node (lf 62126769446959) (lf 8264979109117012951084) (lf 62126769446959) (lf 62126769446959)) (node (lf 139103322218715) (lf 98418102501424) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067549) (lf 1071965570347876366) (lf 8658067549) (lf 8658067549))) (node (node (lf 52229017165839) (lf 6420241640352802766872) (lf 52229017165839) (lf 52229017165839)) (node (lf 9076653869361316282518) (lf 8412670162993851039802) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140752589652128) (lf 6493920521460625080328) (lf 140752589652128) (lf 140752589652128)) (node (lf 141303956250817) (lf 6272631663363885400096) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 990882084149723172) (lf 9463472261)) (node (lf 11342766243) (lf 8264952078723155656732) (lf 11342766243) (lf 11342766243)) (node (lf 15302459524) (lf 806237800914829320) (lf 15302459524) (lf 15302459524)) (node (lf 62129856897071) (lf 720652911562194956) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 96767761850504) (lf 1116976280136253464) (lf 9445795912016963928112) (lf 96767761850504)) (node (lf 3020201997) (lf 8486313014205142695976) (lf 3020201997) (lf 3020201997)) (node (lf 48934106587207) (lf 135799618797588) (lf 48934106587207) (lf 48934106587207)) (node (lf 1859763) (lf 891794094777597966) (lf 1859763) (lf 1859763))) (node (node (lf 101715631349909) (lf 963875883037933632) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751766697) (lf 8412724198492798189612) (lf 106114751766697) (lf 106114751766697)) (node (lf 1576329145255452758) (lf 1112519963132674118) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 115457138711704186634616894) (lf 1153051255569743886) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 106113677910173) (lf 7379508360984463310872) (lf 106113677910173) (lf 106113677910173)) (node (lf 11585104751532957909034) (lf 8265105220901695832128) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16443547813) (lf 8707601867903835865096) (lf 16443547813) (lf 16443547813)) (node (lf 3383707) (lf 8781415878990712094752) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134560903) (lf 3277145) (lf 9445525692740786323498) (lf 10134560903)) (node (lf 3288670217) (lf 8855337961075482624028) (lf 3288670217) (lf 3288670217)) (node (lf 1646665) (lf 1112477078286237708) (lf 1646665) (lf 1646665)) (node (lf 9372026984762366017742) (lf 9445471633052583362572) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 83418980732527781374738436) (lf 963857191340261406) (lf 8707863110767084290118) (lf 83418980732527781374738436)) (node (lf 8707655931444491223180) (lf 9298059825442386935848) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332287348761) (lf 1112510064977739808) (lf 53332287348761) (lf 53332287348761)) (node (lf 991351) (lf 1071944679626637326) (lf 991351) (lf 991351))) (node (node (lf 14698373267) (lf 1026943870007279712) (lf 14698373267) (lf 14698373267)) (node (lf 434227) (lf 9150611976940543574062) (lf 434227) (lf 434227)) (node (lf 9371950412022486253726) (lf 129754385449048) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023841393) (lf 8191120062033862934548) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 123708011454617) (lf 9150485864056349065240) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362510381) (lf 8855401035659521736776) (lf 4362510381) (lf 4362510381)) (node (lf 8121098343) (lf 8117459179931387346952) (lf 8121098343) (lf 8121098343)) (node (lf 3293455) (lf 87966836457504) (lf 3293455) (lf 3293455)))) (node (node (node (lf 110512261111943) (lf 3244397) (lf 8191345254109859774506) (lf 110512261111943)) (node (lf 32438747504683) (lf 9150666010240467468316) (lf 32438747504683) (lf 32438747504683)) (node (lf 15705260238) (lf 1112510063635562508) (lf 15705260238) (lf 15705260238)) (node (lf 7584194641) (lf 8781442889593360089100) (lf 7584194641) (lf 7584194641))) (node (node (lf 117110136316053) (lf 1134999474738790440) (lf 1153052355081388112) (lf 117110136316053)) (node (lf 131403519221927) (lf 9372026945722454507560) (lf 131403519221927) (lf 131403519221927)) (node (lf 14967087323) (lf 1112510065246175268) (lf 14967087323) (lf 14967087323)) (node (lf 140754200477880) (lf 990885382684229646) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 6241361933) (lf 1144050654458658936) (lf 6241361933) (lf 6241361933)) (node (lf 9002839869819446395028) (lf 8265096207105371308084) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332555735073) (lf 630578719991365640) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926620958785) (lf 81369766690836) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8338730055520019054755) (lf 9372026936926361485336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953575583) (lf 9150666041026793046100) (lf 12953575583) (lf 12953575583)) (node (lf 13282196226605658701896) (lf 9445732839631948070920) (lf 13282196226605658701896) (lf 13282196226605658701896)) (node (lf 3178789) (lf 9445732852826087604256) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 891802892078989348) (lf 1335429)) (node (lf 125906229469349) (lf 8855211860285916020764) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197630113) (lf 9298240002412830916708) (lf 141300197630113) (lf 141300197630113)) (node (lf 139104127639725) (lf 7305577262904345001996) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 94568470126724) (lf 702645114417414168) (lf 999895880608448560) (lf 94568470126724)) (node (lf 3020251173) (lf 6862972514117985091624) (lf 3020251173) (lf 3020251173)) (node (lf 64327403610133) (lf 16576610318) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023669) (lf 8191345237617185357836) (lf 2023669) (lf 2023669))) (node (node (lf 7895918115861830975622) (lf 1026919680751468596) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11215908654132681343016) (lf 8855301941074556616748) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 139103322218653) (lf 990890336124108848) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180253) (lf 129749620490254) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122608365609119) (lf 7822194189957278826520) (lf 122608365609119) (lf 122608365609119)) (node (lf 8120639513) (lf 9298167921729048674362) (lf 8120639513) (lf 8120639513)) (node (lf 15369789603) (lf 8707529810309797806088) (lf 15369789603) (lf 15369789603)) (node (lf 9482770506747171569856) (lf 738678305724858400) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 8707854084876131860516) (lf 10000375941)) (node (lf 15503515811) (lf 9150395794262824747036) (lf 15503515811) (lf 15503515811)) (node (lf 1468229559387750471) (lf 98415418146824) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1648379043718676526) (lf 8707583855704349605900) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 1220755) (lf 774704907478728732) (lf 999907975236288582) (lf 1220755)) (node (lf 97318390292645) (lf 7822257249148155150376) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609976631447) (lf 1071938082557026324) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121131061) (lf 999880487445102606) (lf 8121131061) (lf 8121131061))) (node (node (lf 720660063086346376) (lf 1135012668878323776) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 132504104607917) (lf 9371954890327439704108) (lf 132504104607917) (lf 132504104607917)) (node (lf 123710025195679) (lf 120958292295760) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304358887615) (lf 8707583860102396117012) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 123705863954585) (lf 8855247886883911794712) (lf 123705863954585) (lf 123705863954585)) (node (lf 16845856939) (lf 9150593972437638709312) (lf 16845856939) (lf 16845856939)) (node (lf 7449927751) (lf 765686708812726280) (lf 7449927751) (lf 7449927751)) (node (lf 3260681) (lf 8117360113933724549152) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13356032135) (lf 3342685) (lf 8707755008982864412714) (lf 13356032135)) (node (lf 97318121824393) (lf 8486466129995403804700) (lf 97318121824393) (lf 97318121824393)) (node (lf 5973286983) (lf 1112482575844458508) (lf 5973286983) (lf 5973286983)) (node (lf 9372026984762097385646) (lf 765688908372852748) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 83418980840616371656237060) (lf 774711504548495400) (lf 129749620555856) (lf 83418980840616371656237060)) (node (lf 1433647) (lf 9150548923247225389096) (lf 1433647) (lf 1433647)) (node (lf 53332287332425) (lf 1071955128343183392) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089207) (lf 891802890870751246) (lf 2089207) (lf 2089207))) (node (node (lf 119859250954386) (lf 1135030261064368224) (lf 119859250954386) (lf 119859250954386)) (node (lf 1482931) (lf 7084387492795500675124) (lf 1482931) (lf 1482931)) (node (lf 70925010329693) (lf 1112518865097424988) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023808577) (lf 792714903646765076) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8265006124671624773784) (lf 8265105198911463276568) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8389140525) (lf 9150593976835685220424) (lf 8389140525) (lf 8389140525)) (node (lf 8121016361) (lf 990866690986868744) (lf 8121016361) (lf 8121016361)) (node (lf 3227925) (lf 1071944679627030560) (lf 3227925) (lf 3227925)))) (node (node (node (lf 110511187435657) (lf 3211631) (lf 8781650071668893925418) (lf 110511187435657)) (node (lf 1342104577746755618) (lf 7895981169550786134046) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 893021) (lf 1071933684510515212) (lf 893021) (lf 893021)) (node (lf 62129722499121) (lf 8117459182130410602508) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7822230220957885309074) (lf 1008900884195442732) (lf 1153042459476590680) (lf 7822230220957885309074)) (node (lf 855780697969082534) (lf 6862999537914772619308) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14967070931) (lf 1153019921904435236) (lf 14967070931) (lf 14967070931)) (node (lf 16980599019) (lf 891809487940616206) (lf 16980599019) (lf 16980599019))) (node (node (lf 14832378013) (lf 6420169582758764707864) (lf 14832378013) (lf 14832378013)) (node (lf 1564857) (lf 9150593965840568942644) (lf 1564857) (lf 1564857)) (node (lf 70925010280481) (lf 8707493781512778776584) (lf 70925010280481) (lf 70925010280481)) (node (lf 116061638501487749844697152) (lf 1071938082557263892) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 55528357437477) (lf 9297870667660967264284) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325179) (lf 9150593984532266614870) (lf 17114325179) (lf 17114325179)) (node (lf 16040960235) (lf 720652908340822028) (lf 16040960235) (lf 16040960235)) (node (lf 3309861) (lf 6494019616045590200356) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 89070240841860) (lf 3522871) (lf 8781541981979301953572) (lf 89070240841860)) (node (lf 125906229436549) (lf 7084333436405832597532) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231053472) (lf 9372063014101892137072) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 139104127590573) (lf 8191020978444014092300) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1215997190170861574) (lf 783709907710230552) (lf 8191345257408394657840) (lf 1215997190170861574)) (node (lf 7315234859) (lf 8486285992607378423848) (lf 7315234859) (lf 7315234859)) (node (lf 121510330785941) (lf 135805524606990) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007219) (lf 8707863078881247084556) (lf 2007219) (lf 2007219))) (node (node (lf 48930482233365) (lf 1135006071808557108) (lf 48930482233365) (lf 48930482233365)) (node (lf 11216124835161333661736) (lf 8855337969871575646252) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1135030266232520860) (lf 1071953475719815216) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139104664527069) (lf 122052099637262) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1318945) (lf 9150359763266782461976) (lf 1318945) (lf 1318945)) (node (lf 16711622837) (lf 7822320312737077985344) (lf 16711622837) (lf 16711622837)) (node (lf 1876069) (lf 8707583853505326350344) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 8781388857392947822624) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1220741) (lf 3244369) (lf 9445795905419894161444) (lf 1220741)) (node (lf 8486285992611741450374) (lf 7822284264148849655836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 1112510063367127048) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507192090799) (lf 6493992581253686394892) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1728659) (lf 864776900026302492) (lf 990900775847395398) (lf 1728659)) (node (lf 130303739125925) (lf 8265006128515753967656) (lf 130303739125925) (lf 130303739125925)) (node (lf 1108003719927611542) (lf 806241101060374560) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114389) (lf 765699900402040846) (lf 16712114389) (lf 16712114389))) (node (node (lf 828750302635262088) (lf 1117002668415320136) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 132503030800529) (lf 9298239971626505338924) (lf 132503030800529) (lf 132503030800529)) (node (lf 123710025097375) (lf 129754385449040) (lf 123710025097375) (lf 123710025097375)) (node (lf 140203773386943) (lf 738671708118220820) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88521223381137) (lf 8265006119719660945432) (lf 88521223381137) (lf 88521223381137)) (node (lf 4362559517) (lf 9150620994035402981440) (lf 4362559517) (lf 4362559517)) (node (lf 131407143297191) (lf 7305703361494888349704) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195149) (lf 9445525687243228184608) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740205143286557491204) (lf 3440993) (lf 999892582073499690) (lf 9740205143286557491204)) (node (lf 101716705222793) (lf 8855446047466539712540) (lf 101716705222793) (lf 101716705222793)) (node (lf 48933703852041) (lf 1112497969007476748) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856946225) (lf 8781415867995595816972) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 99516339626131) (lf 864783497096069160) (lf 1062970465587003472) (lf 99516339626131)) (node (lf 61026184060943) (lf 9371954888128416448552) (lf 61026184060943) (lf 61026184060943)) (node (lf 66526963769417) (lf 1112485875990003748) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121131097) (lf 999889283538255886) (lf 8121131097) (lf 8121131097))) (node (node (lf 2214830101) (lf 1117018061578109028) (lf 2214830101) (lf 2214830101)) (node (lf 1482805) (lf 8265006135112823734324) (lf 1482805) (lf 1482805)) (node (lf 53332690018337) (lf 1071986465699643500) (lf 53332690018337) (lf 53332690018337)) (node (lf 70926889590897) (lf 8707655917696434176020) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 1335331) (lf 8855446045267516456984) (lf 1335331) (lf 1335331)) (node (lf 8389042205) (lf 9150620998433449492552) (lf 8389042205) (lf 8389042205)) (node (lf 7584129065) (lf 1152996279988125704) (lf 7584129065) (lf 7584129065)) (node (lf 3490073) (lf 1062937480238137376) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7379382255801213173892) (lf 3342703) (lf 8117459201921619902512) (lf 7379382255801213173892)) (node (lf 129205167038635) (lf 9372026940224896368670) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714439) (lf 1153019920293822476) (lf 16040714439) (lf 16040714439)) (node (lf 70926083956785) (lf 9445624755439914237964) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1237015) (lf 810743600102408238) (lf 1153051255569743960) (lf 1237015)) (node (lf 1071961176731410598) (lf 7896017206044386557996) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 2056411) (lf 93466474971178) (lf 2056411) (lf 2056411)) (node (lf 17114816731) (lf 999895880608120846) (lf 17114816731) (lf 17114816731))) (node (node (lf 88521223348365) (lf 8855139800492854706200) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564851) (lf 9150666023434607001652) (lf 1564851) (lf 1564851)) (node (lf 141302345490653) (lf 765686706262360072) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304359002305) (lf 1071938082557329428) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 88255274378863047984037892) (lf 7084306414808068325404) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 9298239994716249522262) (lf 1581121) (lf 1581121)) (node (lf 16040943843) (lf 891789696731037708) (lf 16040943843) (lf 16040943843)) (node (lf 3195179) (lf 8117333094534983532580) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 286725) (lf 3440943) (lf 792723700276658212) (lf 286725)) (node (lf 125905424130211) (lf 8855193845887406506012) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862469153) (lf 9372026976508780085344) (lf 70922862469153) (lf 70922862469153)) (node (lf 1941613) (lf 1062926485121253388) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 3506553) (lf 96762929479728) (lf 1155085)) (node (lf 1053944578930204834) (lf 7895981175048344272936) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14698586323) (lf 98417296834574) (lf 14698586323) (lf 14698586323)) (node (lf 140753663541484) (lf 1071933684510752780) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10268893319) (lf 1035923581471342638) (lf 9445795936206219739228) (lf 10268893319)) (node (lf 62125695688749) (lf 9297969755648862617644) (lf 62125695688749) (lf 62125695688749)) (node (lf 68725718556701) (lf 1071950177184931882) (lf 68725718556701) (lf 68725718556701)) (node (lf 2072701) (lf 108857557303310) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 6641584554839210524696) (lf 1302559) (lf 1302559)) (node (lf 2023615) (lf 8265006138411358617658) (lf 2023615) (lf 2023615)) (node (lf 123709958095008) (lf 1062924286097997832) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304224686273) (lf 8707863083279293595668) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1409392645) (lf 3326269) (lf 1062939679261327396) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 7379508363183486566428) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369576581) (lf 98415417606152) (lf 15369576581) (lf 15369576581)) (node (lf 1135039063399366828) (lf 6272613637970259607564) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 87970662154376) (lf 963853892805378072) (lf 8781650074967428808752) (lf 87970662154376)) (node (lf 3288702989) (lf 7379508369780556333096) (lf 3288702989) (lf 3288702989)) (node (lf 16443416725) (lf 806234503185203220) (lf 16443416725) (lf 16443416725)) (node (lf 2056403) (lf 9445804899425009385484) (lf 2056403) (lf 2056403))) (node (node (lf 84122774184073) (lf 1116994971833925690) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751783057) (lf 8265105209906579554348) (lf 106114751783057) (lf 106114751783057)) (node (lf 53332690001951) (lf 135802974240838) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153060609204256988) (lf 1062971565098647566) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10625756967207516225564) (lf 8264925054926368129048) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 16711622825) (lf 8265096213702441074752) (lf 16711622825) (lf 16711622825)) (node (lf 16443613413) (lf 738665111585325064) (lf 16443613413) (lf 16443613413)) (node (lf 3293443) (lf 8117333092335960277024) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543626759) (lf 3178841) (lf 8191147095726255112234) (lf 1543626759)) (node (lf 3288670245) (lf 9371810766343270563868) (lf 3288670245) (lf 3288670245)) (node (lf 1035941177416278150) (lf 135799081385996) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 140203907735727) (lf 8191093036038052151308) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46731190542357) (lf 1116978479159509020) (lf 8191345269503022563398) (lf 46731190542357)) (node (lf 130303739076749) (lf 8486403086197690269736) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106603545) (lf 98417028825120) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443547861) (lf 990879885126008846) (lf 16443547861) (lf 16443547861))) (node (node (lf 14698373277) (lf 1080981567977685078) (lf 14698373277) (lf 14698373277)) (node (lf 8855301943827497320592) (lf 8855337970971087274030) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9371954918371161194654) (lf 140754065293392) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9408965512754617893054) (lf 7305676346494193844244) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123708011454621) (lf 7896107267041817853976) (lf 123708011454621) (lf 123708011454621)) (node (lf 3959791645) (lf 9372062987713613070400) (lf 3959791645) (lf 3959791645)) (node (lf 7584145509) (lf 9445525674049088651272) (lf 7584145509) (lf 7584145509)) (node (lf 3211535) (lf 8707755003485306273824) (lf 3211535) (lf 3211535)))) (node (node (node (lf 84122371432583) (lf 3309929) (lf 999892582073565226) (lf 84122371432583)) (node (lf 828759099802173576) (lf 9150611967044938924060) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1794255) (lf 98415686647820) (lf 1794255) (lf 1794255)) (node (lf 70926084202545) (lf 8117360102938608271372) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 117108525703317) (lf 1035920282936459304) (lf 1153043558988234832) (lf 117108525703317)) (node (lf 97318524510375) (lf 9150620980841263448104) (lf 97318524510375) (lf 97318524510375)) (node (lf 103971162662587912732344344) (lf 990882084149420068) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1153058410315284664) (lf 891806189405683726) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1946329101) (lf 1135039057157390448) (lf 1946329101) (lf 1946329101)) (node (lf 828761849185206420) (lf 8486403092794760036404) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 70925010313305) (lf 6272523563778688778248) (lf 70925010313305) (lf 70925010313305)) (node (lf 70926889394241) (lf 8191246162823429537812) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 11476983971) (lf 8855473066865280729112) (lf 11476983971) (lf 11476983971)) (node (lf 4228243487) (lf 9150548947436481200212) (lf 4228243487) (lf 4228243487)) (node (lf 8121098281) (lf 8781641045777941495816) (lf 8121098281) (lf 8121098281)) (node (lf 3277089) (lf 8781641058972081029152) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1161947396767268868) (lf 3260721) (lf 8781442902787499622436) (lf 1161947396767268868)) (node (lf 99517413531813) (lf 7084324429206577840156) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115288670369) (lf 8855473108646722584676) (lf 106115288670369) (lf 106115288670369)) (node (lf 132507057873069) (lf 6051198665889813790732) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 85771571798148) (lf 3441023) (lf 1071953475720052784) (lf 85771571798148)) (node (lf 3288703019) (lf 8855211866882985787432) (lf 3288703019) (lf 3288703019)) (node (lf 981902380739747986) (lf 12013142030) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140753663525040) (lf 1062926485121859596) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10671546503) (lf 837768496401563700) (lf 10671546503) (lf 10671546503)) (node (lf 35737416605737) (lf 8855274919476792344620) (lf 35737416605737) (lf 35737416605737)) (node (lf 139103053766869) (lf 96765009854512) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389501021) (lf 5906235406) (lf 8389501021) (lf 8389501021))) (node (node (lf 10805829783) (lf 6641602569237720039448) (lf 10805829783) (lf 10805829783)) (node (lf 3825639449) (lf 8486457139288823463994) (lf 3825639449) (lf 3825639449)) (node (lf 1859683) (lf 7305577260705321746440) (lf 1859683) (lf 1859683)) (node (lf 141303419248833) (lf 6493992592248802672672) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 1062939679261392932) (lf 10000343173)) (node (lf 11745435815) (lf 8412526031313100505116) (lf 11745435815) (lf 11745435815)) (node (lf 125358554284164) (lf 806241099449761800) (lf 125358554284164) (lf 125358554284164)) (node (lf 69826572574767) (lf 720652912099065868) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 792721505079361672) (lf 1134990678645768216) (lf 9445804919216218685488) (lf 792721505079361672)) (node (lf 7315234853) (lf 8855247895680004816936) (lf 7315234853) (lf 7315234853)) (node (lf 52232775721031) (lf 990890334245060628) (lf 52232775721031) (lf 52232775721031)) (node (lf 1728691) (lf 81369229328398) (lf 1728691) (lf 1728691))) (node (node (lf 101715094446217) (lf 1008911879311720512) (lf 101715094446217) (lf 101715094446217)) (node (lf 97318390276241) (lf 8486511174787770613804) (lf 97318390276241) (lf 97318390276241)) (node (lf 1576312652513853470) (lf 12013207632) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 141304358985967) (lf 6051252713483388846100) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 123705863954589) (lf 7822230218754297856024) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819325099) (lf 8486466149786613104704) (lf 12819325099) (lf 12819325099)) (node (lf 1099008066820260004) (lf 8781388844198808289288) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178761) (lf 7305703374689027883040) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3178845) (lf 891806190077001770) (lf 11208302727)) (node (lf 89462576903014139050622984) (lf 9150485866255372320796) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 48933703852103) (lf 806234502648332300) (lf 48933703852103) (lf 48933703852103)) (node (lf 9372026984762366017710) (lf 6494019602851450667020) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 83418980840616371656237074) (lf 1008893187614048286) (lf 8781713137456840015942) (lf 83418980840616371656237074)) (node (lf 1062946280693907596) (lf 9371846801737359360040) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526426882121) (lf 1062947929088426016) (lf 66526426882121) (lf 66526426882121)) (node (lf 1040503) (lf 1153009474127265806) (lf 1040503) (lf 1040503))) (node (node (lf 102265185861778) (lf 1035951069262037088) (lf 102265185861778) (lf 102265185861778)) (node (lf 483379) (lf 9150666020136072118318) (lf 483379) (lf 483379)) (node (lf 1843297) (lf 999920075568562268) (lf 1843297) (lf 1843297)) (node (lf 70927023841345) (lf 8707628896098669903892) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 123708011454609) (lf 7896161310237346398232) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362510365) (lf 9150548940839411433544) (lf 4362510365) (lf 4362510365)) (node (lf 7584145481) (lf 8707754990291166740488) (lf 7584145481) (lf 7584145481)) (node (lf 3326223) (lf 990879885126402080) (lf 3326223) (lf 3326223)))) (node (node (node (lf 84122371432581) (lf 3309933) (lf 8707854088174666743850) (lf 84122371432581)) (node (lf 10994520702001000833058) (lf 9298239962830412316700) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 761937) (lf 1112511163147206668) (lf 761937) (lf 761937)) (node (lf 7584194609) (lf 9445525676248111906828) (lf 7584194609) (lf 7584194609))) (node (node (lf 117110136348821) (lf 783720902826508332) (lf 999920069864292440) (lf 117110136348821)) (node (lf 131404458762415) (lf 9372062974519473537064) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832853203) (lf 1112518861339328548) (lf 14832853203) (lf 14832853203)) (node (lf 2056315) (lf 999892582073188366) (lf 2056315) (lf 2056315))) (node (node (lf 10478164982626875768844) (lf 1144052853481914492) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1098977826827436180) (lf 8855401024664405458996) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 70925010313249) (lf 630578720528236552) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926084087873) (lf 990873288056635412) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1351717) (lf 9372062965723380514840) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 9372026969911710318676) (lf 17114341567) (lf 17114341567)) (node (lf 13282160192310947151912) (lf 8781713103371979554824) (lf 13282160192310947151912) (lf 13282160192310947151912)) (node (lf 3195173) (lf 8781713116566119088160) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 8117459195324550135844) (lf 1204359)) (node (lf 125905424130181) (lf 9150359765465805717532) (lf 125905424130181) (lf 125905424130181)) (node (lf 869299194036617376) (lf 9298276031209849946212) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 139104396091621) (lf 666609716033650700) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 148436083138566) (lf 711652313672171544) (lf 1062946276331159600) (lf 148436083138566)) (node (lf 24741897609229) (lf 7084333443002902364200) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544200349672429731860) (lf 120958292295694) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2056437) (lf 8707854071681992327180) (lf 2056437) (lf 2056437))) (node (node (lf 1253401) (lf 1035926880006225972) (lf 1253401) (lf 1253401)) (node (lf 91882494649641645491191848) (lf 9298023798844391161900) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 139103053717661) (lf 1112510066051481648) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719085) (lf 130849266335758) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14966579351) (lf 8264916047727113371672) (lf 14966579351) (lf 14966579351)) (node (lf 12953526453) (lf 9150611983537613340730) (lf 12953526453) (lf 12953526453)) (node (lf 15772475619) (lf 8781316786604770230280) (lf 15772475619) (lf 15772475619)) (node (lf 9482770506746634698944) (lf 8117306070738196004896) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 8781641061171104284708) (lf 11074117765)) (node (lf 11745419399) (lf 9371756723147742019612) (lf 11745419399) (lf 11745419399)) (node (lf 1468220762355195910) (lf 135798813491208) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1648386740367253550) (lf 8781370831999322030092) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 14161191059) (lf 783712106733486108) (lf 1062958370958999622) (lf 14161191059)) (node (lf 97318390292621) (lf 8412553059507934543912) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609976533143) (lf 806234503990509600) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852433461) (lf 1062930883167813646) (lf 7852433461) (lf 7852433461))) (node (node (lf 828750302635278484) (lf 1144019868133081152) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 132503030833297) (lf 8855473077860397006892) (lf 132503030833297) (lf 132503030833297)) (node (lf 123710025162959) (lf 135804450734160) (lf 123710025162959) (lf 123710025162959)) (node (lf 141304358756543) (lf 8781370836397368541204) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 106113677910161) (lf 9150395792063801491480) (lf 106113677910161) (lf 106113677910161)) (node (lf 1126004372998078634) (lf 9298167925027583557696) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6912794663) (lf 8117333079141820743688) (lf 6912794663) (lf 6912794663)) (node (lf 3293449) (lf 8191147090228696973344) (lf 3293449) (lf 3293449)))) (node (node (node (lf 891803995751907463) (lf 3277151) (lf 8781541985277836836906) (lf 891803995751907463)) (node (lf 101716705222821) (lf 9150548916650155622428) (lf 101716705222821) (lf 101716705222821)) (node (lf 48933166964745) (lf 806241099718197260) (lf 48933166964745) (lf 48933166964745)) (node (lf 9372022478413690945710) (lf 8117333081340843999244) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 86321931657363) (lf 783718703803252776) (lf 130849266401360) (lf 86321931657363)) (node (lf 26941189349391) (lf 8855446054063609479208) (lf 26941189349391) (lf 26941189349391)) (node (lf 66526963769429) (lf 1112519960582537248) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023655) (lf 90165322481678) (lf 2023655) (lf 2023655))) (node (node (lf 119859250970770) (lf 1144037460319125600) (lf 119859250970770) (lf 119859250970770)) (node (lf 1532083) (lf 8264979113515059462196) (lf 1532083) (lf 1532083)) (node (lf 53332690051105) (lf 1071977664975962163) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023743073) (lf 792714904183635988) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 8265006124671624773776) (lf 8855401009271242670104) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8389140509) (lf 8855464086054305038408) (lf 8389140509) (lf 8389140509)) (node (lf 6912811049) (lf 999873890375827464) (lf 6912811049) (lf 6912811049)) (node (lf 3277077) (lf 1153009474127659040) (lf 3277077) (lf 3277077)))) (node (node (node (lf 110512261177481) (lf 3244399) (lf 8781713122063677227050) (lf 110512261177481)) (node (lf 1342104577880973346) (lf 8264916051025648255006) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 761869) (lf 1071955127001006092) (lf 761869) (lf 761869)) (node (lf 8657969233) (lf 8191246158425383026700) (lf 8657969233) (lf 8657969233))) (node (node (lf 7822230218758660702340) (lf 1026915282704957484) (lf 1062971565098647640) (lf 7822230218758660702340)) (node (lf 8781505959783715651750) (lf 7084360466799689891884) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16846151899) (lf 806241101731463210) (lf 16846151899) (lf 16846151899)) (node (lf 16980599003) (lf 96762392346638) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537312397) (lf 6641530511643681980440) (lf 10537312397) (lf 10537312397)) (node (lf 1515687) (lf 9298167918430513791028) (lf 1515687) (lf 1515687)) (node (lf 70925010214945) (lf 8781280757807751200776) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304359002361) (lf 1153002877057892372) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 55528894308389) (lf 9371657643955939688476) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819226783) (lf 8855464093750886432854) (lf 12819226783) (lf 12819226783)) (node (lf 15906726115) (lf 738667307118739468) (lf 15906726115) (lf 15906726115)) (node (lf 3326245) (lf 7305676355290286866468) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1089541) (lf 3440955) (lf 9445624768634053771300) (lf 1089541)) (node (lf 6641602578041397330052) (lf 7822203199355556839452) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9445602264933327044768) (lf 9372081028500401651824) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1135039063399416036) (lf 8707529812508821061644) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 88520417976457) (lf 810731505474502680) (lf 8707854091473201627184) (lf 88520417976457)) (node (lf 59926403964941) (lf 8855220874082240544808) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916693) (lf 130853897093134) (lf 14295916693) (lf 14295916693)) (node (lf 2056439) (lf 8781650055176219508748) (lf 2056439) (lf 2056439))) (node (node (lf 48929945329673) (lf 864793392700719162) (lf 48929945329673) (lf 48929945329673)) (node (lf 97318524526737) (lf 9150485875051465343020) (lf 97318524526737) (lf 97318524526737)) (node (lf 1135028616763703452) (lf 1112519961656279088) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1153060609606975724) (lf 129749620555790) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 35736342749209) (lf 9297933715856727310360) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953526441) (lf 7896107289032050409536) (lf 12953526441) (lf 12953526441)) (node (lf 7315693605) (lf 6272631650169745866760) (lf 7315693605) (lf 7315693605)) (node (lf 3195139) (lf 6494019613846566944800) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1351813) (lf 3260753) (lf 7305703380186586021930) (lf 1351813)) (node (lf 1384489) (lf 8265006121918684200988) (lf 1384489) (lf 1384489)) (node (lf 127007083520135) (lf 1062947927477813256) (lf 127007083520135) (lf 127007083520135)) (node (lf 140203907735783) (lf 7305649320498383061004) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1220629) (lf 954848892573876252) (lf 999907975236354118) (lf 1220629)) (node (lf 130303739125901) (lf 8855301938875533361192) (lf 130303739125901) (lf 130303739125901)) (node (lf 1108007568553853078) (lf 1112485875721568288) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114357) (lf 792721498568917006) (lf 16712114357) (lf 16712114357))) (node (node (lf 12550660253) (lf 1008922874427998292) (lf 12550660253) (lf 12550660253)) (node (lf 132504104607889) (lf 9372026947921477763116) (lf 132504104607889) (lf 132504104607889)) (node (lf 140202699579599) (lf 135805524607056) (lf 140202699579599) (lf 140202699579599)) (node (lf 9445881521099734106334) (lf 8117306064141126238228) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 106113677893785) (lf 8486367048604578218008) (lf 106113677893785) (lf 106113677893785)) (node (lf 8389140539) (lf 9150666030031676768320) (lf 8389140539) (lf 8389140539)) (node (lf 1108016365720846534) (lf 792708306576998408) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3244301) (lf 891800692518862880) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205152082650513412) (lf 3490145) (lf 1062942977796210730) (lf 9740205152082650513412)) (node (lf 6789194545579406164104) (lf 9150593952646429409308) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436416009) (lf 76971183071244) (lf 5436416009) (lf 5436416009)) (node (lf 8657969263) (lf 9445498654650347634700) (lf 8657969263) (lf 8657969263))) (node (node (lf 117108525670547) (lf 900812294115098664) (lf 1071977664975962192) (lf 117108525670547)) (node (lf 61026049810447) (lf 8486529186987256873000) (lf 61026049810447) (lf 61026049810447)) (node (lf 53332287234073) (lf 891811143516471332) (lf 53332287234073) (lf 53332287234073)) (node (lf 8658034777) (lf 1062939679260966926) (lf 8658034777) (lf 8658034777))) (node (node (lf 51129505521685) (lf 1135032460087623780) (lf 51129505521685) (lf 51129505521685)) (node (lf 3557072917) (lf 8855301945472603127860) (lf 3557072917) (lf 3557072917)) (node (lf 70925010329681) (lf 630578715562180616) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926889590881) (lf 8781442893991406600212) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 2885984291) (lf 9150593950447406153752) (lf 2885984291) (lf 2885984291)) (node (lf 8388976669) (lf 9150666034429723279432) (lf 8388976669) (lf 8388976669)) (node (lf 8121000009) (lf 990866690986934280) (lf 8121000009) (lf 8121000009)) (node (lf 3375389) (lf 1071944679627096096) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7379454313395251101828) (lf 3391859) (lf 8191246178216592326704) (lf 7379454313395251101828)) (node (lf 102816082649251) (lf 6420241649148895789096) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040845519) (lf 1153057303689166860) (lf 16040845519) (lf 16040845519)) (node (lf 141303419363565) (lf 76971720179724) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2080579607) (lf 837765197866680366) (lf 8707863122861712195676) (lf 2080579607)) (node (lf 1071961176664260774) (lf 8264952087519248678956) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1810525) (lf 135801095192618) (lf 1810525) (lf 1810525)) (node (lf 17114816699) (lf 1062946276330831886) (lf 17114816699) (lf 17114816699))) (node (node (lf 121506840682645) (lf 9150287705672744402968) (lf 121506840682645) (lf 121506840682645)) (node (lf 1466535) (lf 9298239976024551850036) (lf 1466535) (lf 1466535)) (node (lf 123710025212065) (lf 792708304429236232) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358969537) (lf 8191345242015231868948) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 88255274414891845003001860) (lf 7379454319987958022172) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362543153) (lf 8855464099248444571744) (lf 4362543153) (lf 4362543153)) (node (lf 16846282987) (lf 76971182768140) (lf 16846282987) (lf 16846282987)) (node (lf 3244331) (lf 8707628904894762926116) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155655) (lf 3178801) (lf 8117360116132747804708) (lf 155655)) (node (lf 99517413499043) (lf 9150341751067296202780) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115691323553) (lf 9298276029010826690656) (lf 106115691323553) (lf 106115691323553)) (node (lf 68727060930661) (lf 1071933684510212108) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1206988891270258692) (lf 3187075) (lf 990888681219424304) (lf 1206988891270258692)) (node (lf 1053944579064422562) (lf 8264916056523206393896) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14295916691) (lf 98417699536910) (lf 14295916691) (lf 14295916691)) (node (lf 132507124990128) (lf 1152998479011381260) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14429659287) (lf 1080959577745129518) (lf 9445804943405474496604) (lf 14429659287)) (node (lf 35737416622121) (lf 9371756731943835041836) (lf 35737416622121) (lf 35737416622121)) (node (lf 12839492374438441811996) (lf 1071955129014272042) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389615709) (lf 990900775847247886) (lf 8389615709) (lf 8389615709))) (node (node (lf 18144022421519) (lf 8855193843688383250456) (lf 18144022421519) (lf 18144022421519)) (node (lf 1368215) (lf 8855301948771138011194) (lf 1368215) (lf 1368215)) (node (lf 1153045214564941984) (lf 1071931485486956552) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224555201) (lf 8781713109969049321492) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 1071946878650286116) (lf 2483134469)) (node (lf 8412526040113757855876) (lf 7822230220953321111580) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15302557896) (lf 806232303356608520) (lf 15302557896) (lf 15302557896)) (node (lf 1957999) (lf 6493974566855176880140) (lf 1957999) (lf 1957999))) (node (node (lf 96766755176584) (lf 1008889889079164952) (lf 9445732861622180626480) (lf 96766755176584)) (node (lf 7315267629) (lf 8264952085320225423400) (lf 7315267629) (lf 7315267629)) (node (lf 1098999269653364884) (lf 806241100255068180) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056371) (lf 738671705165299726) (lf 2056371) (lf 2056371))) (node (node (lf 88520954929289) (lf 1135009370343440442) (lf 88520954929289) (lf 88520954929289)) (node (lf 132504104607919) (lf 8855401020266358947884) (lf 132504104607919) (lf 132504104607919)) (node (lf 69825498701855) (lf 108863664357446) (lf 69825498701855) (lf 69825498701855)) (node (lf 2089087) (lf 1071978764487606286) (lf 2089087) (lf 2089087))) (node (node (lf 10625756967207516209176) (lf 9371729699350954491928) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 16711622809) (lf 8486457142587358347328) (lf 16711622809) (lf 16711622809)) (node (lf 134706081079461) (lf 8117306057544056471560) (lf 134706081079461) (lf 134706081079461)) (node (lf 3318163) (lf 8191120068630932701216) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 3211609) (lf 8707655929791062081578) (lf 2617368583)) (node (lf 3825541157) (lf 8265042150715703230492) (lf 3825541157) (lf 3825541157)) (node (lf 1035945575462789254) (lf 806225706555179020) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132507191861423) (lf 8707601870102859120652) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 46732801155093) (lf 1134992877669023772) (lf 8707854103567829532742) (lf 46732801155093)) (node (lf 792728653582860428) (lf 8855337967672552390696) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332287348809) (lf 135800424169504) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443547829) (lf 999887084514967566) (lf 16443547829) (lf 16443547829))) (node (node (lf 14698143891) (lf 1117010364996714582) (lf 14698143891) (lf 14698143891)) (node (lf 8855301943827497287824) (lf 8855401021365870575662) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 9371954918371161129118) (lf 135804450734168) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2105473) (lf 765693305882492948) (lf 2105473) (lf 2105473))) (node (node (lf 106113677861009) (lf 8265042148516679974936) (lf 106113677861009) (lf 106113677861009)) (node (lf 8389091373) (lf 9372081002112122585152) (lf 8389091373) (lf 8389091373)) (node (lf 8121016421) (lf 891787498379329544) (lf 8121016421) (lf 8121016421)) (node (lf 3244303) (lf 8781541979780278698016) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110510650499207) (lf 3342697) (lf 1062942977796276266) (lf 110510650499207)) (node (lf 828759099802157192) (lf 8855473069064303984668) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1925327) (lf 135799081992204) (lf 1925327) (lf 1925327)) (node (lf 62129856716849) (lf 8191147079233580695564) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516071190661) (lf 1080956279210246184) (lf 1071986461069115472) (lf 99516071190661)) (node (lf 105015240155307) (lf 9150666016837537234984) (lf 105015240155307) (lf 105015240155307)) (node (lf 103972048137830297584074776) (lf 990890335318802468) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1153058410315284664) (lf 93463857414158) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129237020685) (lf 1144046256412147824) (lf 51129237020685) (lf 51129237020685)) (node (lf 1098979476296319140) (lf 8855337974269622157364) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332555800609) (lf 6493884492663606050824) (lf 53332555800609) (lf 53332555800609)) (node (lf 70926621089889) (lf 8707754996888236507156) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 15235080355) (lf 9150666008041444212760) (lf 15235080355) (lf 15235080355)) (node (lf 12953575611) (lf 8855446078252865290324) (lf 12953575611) (lf 12953575611)) (node (lf 7583899689) (lf 9445723832432693313544) (lf 7583899689) (lf 7583899689)) (node (lf 3293473) (lf 9445723845626832846880) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 1106053) (lf 3309873) (lf 9445525689442251440164) (lf 1106053)) (node (lf 125905692598437) (lf 7822194192156302082076) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197695665) (lf 9150621013826612281444) (lf 141300197695665) (lf 141300197695665)) (node (lf 139104127639781) (lf 6272559594774731063308) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 94567664820356) (lf 3277185) (lf 1153018270220681264) (lf 94567664820356)) (node (lf 26941055131661) (lf 9297933724652820332584) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 16576544782) (lf 1744981) (lf 1744981)) (node (lf 958547) (lf 1071933684510818316) (lf 958547) (lf 958547))) (node (node (lf 14429708439) (lf 864790094165835828) (lf 14429708439) (lf 14429708439)) (node (lf 62125695672361) (lf 9297996777246626889772) (lf 62125695672361) (lf 62125695672361)) (node (lf 139103322218709) (lf 135801497845808) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224768237) (lf 120952453726222) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 12819112095) (lf 7084324427007554584600) (lf 12819112095) (lf 12819112095)) (node (lf 4362543129) (lf 9150539925943575281722) (lf 4362543129) (lf 4362543129)) (node (lf 15504023779) (lf 666607517010395144) (lf 15504023779) (lf 15504023779)) (node (lf 9482770506747171700960) (lf 7305649331493499338784) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 11074084997) (lf 3227975) (lf 1071946878650351652) (lf 11074084997)) (node (lf 11342766215) (lf 8486313007608072929308) (lf 11342766215) (lf 11342766215)) (node (lf 15302557828) (lf 1112485874110955528) (lf 15302557828) (lf 15302557828)) (node (lf 69826438291503) (lf 8117288045344570212364) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1204243) (lf 1143997877900525592) (lf 108857557385286) (lf 1204243)) (node (lf 59926403915789) (lf 7084387486198430908456) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106488855) (lf 1062947928283119636) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056518695862450) (lf 81369766199310) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 101715631349897) (lf 1080969473349779520) (lf 101715631349897) (lf 101715631349897)) (node (lf 132503030833321) (lf 8855446056262632734764) (lf 132503030833321) (lf 132503030833321)) (node (lf 1576329145255452702) (lf 7986675792) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 141304358985951) (lf 720657309608706068) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 88521357598865) (lf 8264952076524132401176) (lf 88521357598865) (lf 88521357598865)) (node (lf 138001528610987) (lf 9150548936441364922432) (lf 138001528610987) (lf 138001528610987)) (node (lf 1892455) (lf 6494019600652427411464) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 792721500716531744) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3195229) (lf 891806190613872682) (lf 13355786375)) (node (lf 97318121824421) (lf 8855392004271011168284) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436416071) (lf 1112479277309526028) (lf 5436416071) (lf 5436416071)) (node (lf 8855513644349823500462) (lf 7305676342096147333132) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 83418980840614172431630340) (lf 1134993977180651550) (lf 120952453791824) (lf 83418980840614172431630340)) (node (lf 1062944631225090188) (lf 8855392010868080934952) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106505241) (lf 1112518861070893088) (lf 48934106505241) (lf 48934106505241)) (node (lf 974951) (lf 765702099425329166) (lf 974951) (lf 974951))) (node (node (lf 119857371906194) (lf 1080987065535823968) (lf 119857371906194) (lf 119857371906194)) (node (lf 417827) (lf 9372026949020989390894) (lf 417827) (lf 417827)) (node (lf 53332690051161) (lf 1112511168515915868) (lf 53332690051161) (lf 53332690051161)) (node (lf 70927023808625) (lf 8781415872393642328084) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 7084274890716363292816) (lf 8265096191712208519192) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8389140533) (lf 8486511190180933402696) (lf 8389140533) (lf 8389140533)) (node (lf 7584145449) (lf 8781541966586139164680) (lf 7584145449) (lf 7584145449)) (node (lf 3178773) (lf 999887084515360800) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110510650499205) (lf 3342701) (lf 8781641064469639168042) (lf 110510650499205)) (node (lf 1342097980676988962) (lf 9372026939125384740892) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 893009) (lf 1062947927746248716) (lf 893009) (lf 893009)) (node (lf 70926084186193) (lf 891789697402585100) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 6641530511650192507012) (lf 810742500590780460) (lf 1062970465587003480) (lf 6641530511650192507012)) (node (lf 131403384971431) (lf 7084333445201925619756) (lf 131403384971431) (lf 131403384971431)) (node (lf 16846135515) (lf 1071946878650048548) (lf 16846135515) (lf 16846135515)) (node (lf 8523849851) (lf 1062942977795899406) (lf 8523849851) (lf 8523849851))) (node (node (lf 10805813397) (lf 6198808653873847435288) (lf 10805813397) (lf 10805813397)) (node (lf 93696104730989123072213014) (lf 9150548929844295155764) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 70925010280529) (lf 8117197971152999383048) (lf 70925010280529) (lf 70925010280529)) (node (lf 116061638510497148659695712) (lf 999880487445594132) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 55528088969251) (lf 7895918118056491204636) (lf 55528088969251) (lf 55528088969251)) (node (lf 12819325103) (lf 8412724221582542372950) (lf 12819325103) (lf 12819325103)) (node (lf 13282196226605658472488) (lf 9445795890026731372552) (lf 13282196226605658472488) (lf 13282196226605658472488)) (node (lf 3227941) (lf 9445795903220870905888) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 8191246171619522560036) (lf 1335431)) (node (lf 99517413499013) (lf 9297933718055750565916) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231119024) (lf 9150666050922397696102) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 132507057823917) (lf 666609716570521612) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 148437156880390) (lf 756688309945958424) (lf 1071953475720118320) (lf 148437156880390)) (node (lf 59926403964965) (lf 8264925063722461151272) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544308438262711230484) (lf 135804450734094) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 2007267) (lf 8781641047976964751372) (lf 2007267) (lf 2007267))) (node (node (lf 48929945346057) (lf 1080962876280012852) (lf 48929945346057) (lf 48929945346057)) (node (lf 11216124826914795126824) (lf 8265042159511796252716) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1135030266232520916) (lf 1062947930162167856) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224719069) (lf 140746078945294) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14966841503) (lf 8412490000317058220056) (lf 14966841503) (lf 14966841503)) (node (lf 12416622761) (lf 9150666026733141884986) (lf 12416622761) (lf 12416622761)) (node (lf 15504007331) (lf 720650712538939400) (lf 15504007331) (lf 15504007331)) (node (lf 9482770504547611443392) (lf 8191093047033168429088) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1155205) (lf 3178833) (lf 8707863092075386617892) (lf 1155205)) (node (lf 15503581351) (lf 8264979100320919928860) (lf 15503581351) (lf 15503581351)) (node (lf 1468229558448218118) (lf 98415418212360) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 13503584177088541540398) (lf 9445453618654073847820) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1237139) (lf 810733704497758236) (lf 1071965570347958342) (lf 1237139)) (node (lf 130304007577771) (lf 8855274917277769089064) (lf 130304007577771) (lf 130304007577771)) (node (lf 1108007568553951430) (lf 1112479278651703328) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980582645) (lf 1153002877057400846) (lf 16980582645) (lf 16980582645))) (node (node (lf 828746454143238280) (lf 1035937875122503752) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106114751733905) (lf 9150620983040286703660) (lf 106114751733905) (lf 106114751733905)) (node (lf 123710025162911) (lf 122057803939920) (lf 123710025162911) (lf 123710025162911)) (node (lf 140204578824415) (lf 6493992585651732906004) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 123705863954577) (lf 7084387477402337886232) (lf 123705863954577) (lf 123705863954577)) (node (lf 4362559541) (lf 9371954901322555981888) (lf 4362559541) (lf 4362559541)) (node (lf 108203214782563297027211302) (lf 8707628889501600137224) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326217) (lf 8707655924293503942688) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3318163) (lf 93464394596394) (lf 1122313)) (node (lf 97318121808009) (lf 9371909845535072895004) (lf 97318121808009) (lf 97318121808009)) (node (lf 4899528713) (lf 1112485874379390988) (lf 4899528713) (lf 4899528713)) (node (lf 1974385) (lf 8191120057635816423436) (lf 1974385) (lf 1974385))) (node (node (lf 99516071190675) (lf 810740301567524904) (lf 140746079010896) (lf 99516071190675)) (node (lf 61026184060971) (lf 9150593959243499175976) (lf 61026184060971) (lf 61026184060971)) (node (lf 53332287332377) (lf 806237802793877540) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023639) (lf 90165859352590) (lf 2023639) (lf 2023639))) (node (node (lf 1286173) (lf 1035953268285292644) (lf 1286173) (lf 1286173)) (node (lf 1466531) (lf 8855274923874838855732) (lf 1466531) (lf 1466531)) (node (lf 53332690018385) (lf 1112519964609069148) (lf 53332690018385) (lf 53332690018385)) (node (lf 70927023743041) (lf 8117360107336654782484) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 8265006124671624741008) (lf 9150548914451132366872) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 3557138461) (lf 9150611991234194735176) (lf 3557138461) (lf 3557138461)) (node (lf 8121098341) (lf 1062924286098538504) (lf 8121098341) (lf 8121098341)) (node (lf 3293461) (lf 990879885126467616) (lf 3293461) (lf 3293461)))) (node (node (node (lf 110512261243017) (lf 3285391) (lf 891809488611885104) (lf 110512261243017)) (node (lf 102816082665643) (lf 9371720695450234617886) (lf 102816082665643) (lf 102816082665643)) (node (lf 892941) (lf 1071933685114978316) (lf 892941) (lf 892941)) (node (lf 8657969201) (lf 8707754992490189996044) (lf 8657969201) (lf 8657969201))) (node (node (lf 7822230220957683957892) (lf 1080958478233501740) (lf 1153043558988234840) (lf 7822230220957683957892)) (node (lf 1071953480082866342) (lf 7379508371979579588652) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1827035) (lf 1112485876392656938) (lf 1827035) (lf 1827035)) (node (lf 16980598971) (lf 96762929217550) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832345237) (lf 7084252369413516525592) (lf 14832345237) (lf 14832345237)) (node (lf 1515671) (lf 8855473082258443518004) (lf 1515671) (lf 1515671)) (node (lf 106390194929471084095537184) (lf 9445363544462503018504) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 141304359002353) (lf 990873288056700948) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 88253503491431971867082756) (lf 6420223628153316507676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325167) (lf 8855473100950141190230) (lf 17114325167) (lf 17114325167)) (node (lf 16846266603) (lf 765688905285615628) (lf 16846266603) (lf 16846266603)) (node (lf 3375401) (lf 765702101975515172) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 872488965) (lf 3195197) (lf 90165859713060) (lf 872488965)) (node (lf 8412526040113757855906) (lf 8264925057125391384604) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1153027619828400288) (lf 9372081032898448162936) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1080994218402152620) (lf 8781316788803793485836) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 97316510998665) (lf 837753103238774808) (lf 8781641067768174051376) (lf 97316510998665)) (node (lf 3288703013) (lf 9150368779262130241576) (lf 3288703013) (lf 3288703013)) (node (lf 16443482325) (lf 140749501890574) (lf 16443482325) (lf 16443482325)) (node (lf 2023651) (lf 9445732841830971326476) (lf 2023651) (lf 2023651))) (node (node (lf 48930482233353) (lf 1008908580776837178) (lf 48930482233353) (lf 48930482233353)) (node (lf 106114751783081) (lf 8265096202707324796972) (lf 106114751783081) (lf 106114751783081)) (node (lf 1135030266232471708) (lf 1153019922709741616) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1153060609606975708) (lf 130849266401294) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 35736342732825) (lf 6641611576436974796824) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953526425) (lf 8265042170506912530496) (lf 12953526425) (lf 12953526425)) (node (lf 15906676963) (lf 6493992579054663139336) (lf 15906676963) (lf 15906676963)) (node (lf 3219847) (lf 7305676353091263610912) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3293521) (lf 792726998274670634) (lf 1105927)) (node (lf 26940786663461) (lf 8855301932278463594524) (lf 26940786663461) (lf 26940786663461)) (node (lf 127008023044231) (lf 1112518859460280328) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507192058063) (lf 738667310071709708) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 29138736029715) (lf 963856091828633628) (lf 1062958370959065158) (lf 29138736029715)) (node (lf 97318390243469) (lf 7896107275837910876200) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076798001593970114710) (lf 1112497970349654048) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549861) (lf 891800691847462926) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698143901) (lf 1035944472192270420) (lf 14698143901) (lf 14698143901)) (node (lf 7084346957107568115856) (lf 9372062976718496792620) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 122609976598687) (lf 130849266335795) (lf 122609976598687) (lf 122609976598687)) (node (lf 9445881521099734106302) (lf 8707601874500905631764) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 123705863938201) (lf 8855301930079440338968) (lf 123705863938201) (lf 123705863938201)) (node (lf 3959857197) (lf 9298239982621621616704) (lf 3959857197) (lf 3959857197)) (node (lf 1108016365720846502) (lf 8117360100739585015816) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3260685) (lf 891800693055733792) (lf 3260685) (lf 3260685)))) (node (node (node (lf 79791760605869319544422404) (lf 3514795) (lf 1071950177185169450) (lf 79791760605869319544422404)) (node (lf 828759099802173604) (lf 9298167905236374257692) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5973286921) (lf 98415686582284) (lf 5973286921) (lf 5973286921)) (node (lf 7584211025) (lf 7305703363693911605260) (lf 7584211025) (lf 7584211025))) (node (node (lf 117110136283283) (lf 963862688898400296) (lf 1153042459476590672) (lf 117110136283283)) (node (lf 61026049777679) (lf 8855464068462118993960) (lf 61026049777679) (lf 61026049777679)) (node (lf 66526963769369) (lf 98417297195044) (lf 66526963769369) (lf 66526963769369)) (node (lf 8120901689) (lf 1071946878649925646) (lf 8120901689) (lf 8120901689))) (node (node (lf 2214830093) (lf 1080990364070707302) (lf 2214830093) (lf 2214830093)) (node (lf 93091568007182266614972436) (lf 9150449850652492824628) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332689952801) (lf 5460866824533992112136) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926889590849) (lf 9445525680646158417940) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 11208532131) (lf 9371954879332323426328) (lf 11208532131) (lf 11208532131)) (node (lf 11658630516849915559964) (lf 9298239987019668127816) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 8120999977) (lf 1062924286098604040) (lf 8120999977) (lf 8120999977)) (node (lf 3178785) (lf 1153009474127724576) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7379454317793297612932) (lf 3539315) (lf 8707755012281399296048) (lf 7379454317793297612932)) (node (lf 837765199746654370) (lf 6641602578033813061672) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 130856783569094) (lf 135799618306062) (lf 130856783569094) (lf 130856783569094)) (node (lf 132507192107185) (lf 990868890010124300) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5838675991) (lf 864786795630952494) (lf 8781650099156684619868) (lf 5838675991)) (node (lf 1450033) (lf 8486313016404165951532) (lf 1450033) (lf 1450033)) (node (lf 53332555767837) (lf 990890335721455658) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250171) (lf 1071953475719790606) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682637) (lf 9297861658262689251352) (lf 121506840682637) (lf 121506840682637)) (node (lf 1466519) (lf 9372026952319524274228) (lf 1466519) (lf 1466519)) (node (lf 141302345490593) (lf 891787497707782152) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358904001) (lf 8707854076080038838292) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 88255274414894044026257412) (lf 8264898035527627112476) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362477601) (lf 8855473106447699329120) (lf 4362477601) (lf 4362477601)) (node (lf 16040943787) (lf 76971719639052) (lf 16040943787) (lf 16040943787)) (node (lf 3260715) (lf 8781415881189735350308) (lf 3260715) (lf 3260715)))))))
set_option maxRecDepth 524288 in
private def p41831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x87a414c4ed0d5d206e1b78829103548d63ca92350f2d1f963f2925500b548ee300923aa4ff1ebc3ddc8890f7549f61078260a4f7047c22a805aa4f300f4215527780aa006a93ac6fb0e8149ae1f5926b033149ce9288130a4e3047c02d526f8d4617f42e08654a4db24d449687511261470e36b91c2a4d70ddc20a44bb8dae12ea934c3ff0631499e30186aea4cb07841425213a42a484a430c88310c120464138810a4c707540e8839f082d498624186aea4bf092c8a6525d8bfe194292dc03302ea02cc07b5259802e088292bc0170439495643b87b2a4a71ebc3e8c8890fa11ec6406921b1085018e44087b100c3018c0008060a4a30e0c20a524f8f622204405524d893e126491f524b8ab62c42432c10310c9492624c9240a38b1b5c8e247d391021f4a4d4c9a9078626da923c60108d5491630186010d5d474e27591d2a48721043f4c8270fd14906235923f8bfa17ec357523d8e16431a421c3ff03491f663ec8842a47707a414352018afe480291cc73b0a8d48de3988650a46b1adc3915233806a0ae404952318dee0ed2917c5ff245b0ae44cd522b8ab6047c0d3522983c20872913c809103f222440f5225873e1052911c12d071548864058316a43f04a403d521d83c20ae410e482190ee208290dc8770fc91fe63fc8887100d213e444884ea43317fc235521789d6151a90ac4eb0e6215ec2a352138afa05fc27585470a32146c39b92118d821c72907c0b3232548362ff8286a41705fc0465209901e20fa903c6d70da61502902c37d0d5616fa901c01f00b948063988546a3ff00c403f51fd809e118422251fb83c20882205c40b08220e2a8fcc35906ae006a8fbc24303ed3f667ec85630ae23f827ecd0ed0ad63f628face930ac63a2a407c857101d47ce8f991f50aae158c88051f5a3e6437c2a790e4a3e715642b7856521b147c60088092a3df44541c58445088e08ac23c801b091612e28f6c03b094210a28f5c5f908d547a603e807b074604d28f3c031085521b642b886c8a930e8c09c45458a9211942a251e588ce11a42a146398c8618e423551e3821612e240ac6d307e620523a0c6d30e81478637b871c86cf0d541b483670072081c8efc0b3003547761a980e307320da28edc45f00b5476624e86ae8dd31b4437451d7812a475602d87c38f86221c3d651d38afa146a8e8c39b01dd473e1f68416a2c322043d851598da24582434c88910d11bae36886ea8dcb1b448ac43a58da20e9437251cd838a106a8e5c1c10835472673691c788e2423a8e2c10f2387120c25d51c1905e22043e351bf87ea0bca8dec2310b8146ee1f4822d063e0bca8dcc6d10dc946de33d86710cca439a373c6d10dcd44a63689128a36b1a9438f51b387ee193a8d8c39d07da0ce420b51af8da61bc439e41238f52048a8d6c353072a1b0c1b451ab8d7e1c7a3d4c7a911090db61a9836ca3531bc438e51a786a60e541b451a58c2e088a8d1c7bb11121f828d0c6c30e3d222e36886bd07361b923ecc88b0fb1204e40987d8a33f163c2e048139116204a40ac6fd0e811eae3d5881506dd190611b86410b854676353838a8fb71bc435747a98f521f6a8cdc3550da61bf4357519986a60d9a1b5c35306d50be6378873e85ef0bdc1c082f8a32f17e44cd519582fa07624cdc1e10501264e4cd84d513251f5643b87d4a32713c40a7472586aa0ed434e838a86cb0d4c1b247218e4a1a54390519193f62a8c1e08aae937f1b5c0838483097126ce4df89b3079a25ea8c7c6d10d72273a8c6c6bf0e46462e35185aca30b1b448c251898d821c8a8aac6d122a9107e36a82330b2e16fa09dc6950d4a129a099c13b06ee04ca20dc41f06e6106a8c3c7190f32145c8c2c3a50d761ba28c1cbb7180a1da46045181874604e41c38262a2ff0dcc1c08262a2fb2ef460c874d183545ee0be84a10a3145e60bf9177806e02328bacb110ea62cca8b9c3a304c945c60bd916ca2df03948b6c033011945ae09c8193071521961cf81b10271103e207840907151e9e3d38864a2d30b1401a808ea2cf0e7413291658702105a8b1c033030202328b0c3a10dd5457e01b842aa2b71b448ad515d806e023a8adc3a50dd527464e883830e85274636984b90d4a1cf2133c2310b850986130837504cd273e1d286e88983273c4e889d7098227728acc6bb0dc5455e1d386eaa2ab0e9c37449cf939a274c26189ce939b132426a89cca2a708dc2c785bea2a31ae4371514f8f762224404514d88ae44b28a5c8870ff11fee174864e8f3f1e7c3fd826ea2930afc0475147809202528a2c2dd012d450e011824900b920063d38800a28304a407747f390ae1fca89fc4f30d5d44f642e826ea27722243fd51398082025a89bc049226b0b6c04b5133a2321faa898c09710bb21743fd512f89ee11aa896c04300b944ae16b826ea2530e94373c6b70dcd449e1d1825e90fb222c43e51258fd620ae443882aa2470174890c7ed11121eba88fc25700f944760248096a2371ee488cc8870f85217e093838a90bb22243e247ef91021fba070c85f10b9035606a80e10035445e23e8652a22b1b54118838a842b081410a801aa2270e8c08384bb175204dc23c804f00ee1112888c1bd0269443e8878c170bb62b92887c5c50b922b9a886c2310b7d442e118843b0b812ea608384b8938327045d484d71765) (q (ReplayFast.packedGroup 6 0x1b1c0969198a78b0d6c0fb53c38d7e16b29e0c39906d14efe0f082bb04414ef624584baa77705dc9dcc0b302a54ede43e8043259b12b496653b582a61bfc1da53b3896612329d8c0b5275f12c424653ad89d611aa9d5c20b00354ea60ef838aa74f0b0410f53a5a6aa11aa9d1c3f30dfa0ed29d0c01704454e7e91f912ea71b12449c6539d90ba02629cdc18b0ab64e669c7939783464e5690d87c8a72700bc03d807f04ae02a29c8c05307154e3e0c58094a71b046c065538b83c20acc110538985ba0262251c71b094614729c3c5f3225d4e1623c846aa70707a42cc5381a66a1aba981c5a926054dfe2d49230a6fb09248a6537b8be64de623e846aa6ef118401d84a101e203dc081839902714dd608f93738082016a9b8c11900b54dbe1408285045a0fbc17d536d806e024a9b5c2d5012d4da6015809d01191e8640087a4817f077414581f7017e1e829b3c2c5006a024a9b2c5f3253d4ca62329328a6c702841618090a6c312b49ab535f85ca0a02129c0ef0d9203c2093c12704a54d762c0851aa6b70e5c8cc53598b662cd29abc5b308654d562fb93538bea1aba9a8c0ef01e24d3e3649198a69b1b1c1b645a7843a08842d38368a69706148c953498d061c643105347886e0b4c2d7864ea68b0a549615343814600c42d482c104ae10bc10f82210d92005c03c8129025e0da29a0c4f108d54cfe4078316a67b12b421a52c383ba4b0a99dc61f0c461c64345533989f60ecc0a95337a5921f0c02c5335816a1232999c0a704c22372998c01904414cbe2d49278a65b10dc07cd1c1223903ce07c801101e54cae2fc82b705014ca62cf85a5084220a428e93278c1e11aa992c4f90d5d4c0e2f982c126054c8e01e85a9252917ae15d85eaa5cf00c49735321801210da8f7c25b00f1221e38c861c8e7711842d491e6824f19fc23d85f30146013c018846125ce10a403e8443025e049c4df91ef0e760bb432842538146013c018846125ce479c214807d0252167c12985bf110d4b9616a930d0f8a1eec89d92e5010d4c7e1cb8368a63b0e5c98dc6c906d14c6605093178586457298ac03d0b5210ba88dd11b010d4c4e3cc87970de21d12988c3f30dfa1d12987c58f0b7d4c3616a911ca6170b7489c530988ce187a983c48309714c162f993038cfe187a980c0a122b917ae01e85a9085e17e40f092f9044a08841cb85ea90bf04bc42f52ff896a044a443c887088d4bf6296885510614bee0a284f909f60a140f486aea5f3169431186c1085d17ae076836883e717bc0f985eaa5ef188c97ac6c10e3d4bce275847923d54bc641587aca5df16a4976c6230a2a10ba975c03301ed022e01a82bf01154ba601a82b901154b9e230804f00f54b96002826ea5c71cc42a052e187160424086801aa5bf446404a52dd8fda07ea96dc1dd04dd4b6615a927aa25f11f489752d788524b5636285aca5a700a410080d10b36123c21752d1809e006a967c0f10d8e08641cc9198a59b1eb44158434a5970b5489889d0a42711f490952c9808244d2963c4130146075a962c16f24dd4b0e16e826ea583077c00d52bf88261a041a352bd807610ba95dc5b90b314ae60b7916aa56f168c2d586ae910713dc44152b5824e096a095c03902554ace018804f08c201f2958c5b3086d4abe21b92ad8c664a6e43c8832a52300bc12b8078a4df02cc0a75239880e4a42918c03b094210ba90ac0410129480623d8442a2d702cc078511389da13bc2d186ae93a30b5413849cd8012026a12dc25304b60e2a448c04f2535223e081916a91131a7493748878906444a441c47d2401220623e923890ff1b4c4e8487789be27322dbc6cf0b6d0eae1a683aa8dc31b2c370472b8d9a1caa1afc34b06bd21c61aa9230904f11f490a436f91060dba412c8271049200e41388028feb209c3fa47cd904e1f323cec8890f391fb644487ec90af215c448482390ae208a425c877111d212643b884a8f4322043d0482f9102212240cc881105d1e6e443879a8f47221c438469190fe1a421b7c81906dd00363d1800c8f3b1e7400647a58f4a00323d0c7a100191e6e3cd800ca55705c404652058f1645628dec6d52379478e24591e285f31b4c17c46418daa19028cfc6d5233d46c63bf91b0a2af1b448ab51518da245424e7c6d1139d454e36a915284cf1b54133473d8da61cf23a2c6d30e891cfe369873e876b0d541da46e38da21b8a3a1c6d30e850da61a983688b831b542e045bd8daa16f2886c6d5221916fe36a85be8b871b542e141eb86ae07aa885c6d722152ea636b8ba8896f1b5c25b44bf8dae12fa25cc6d7097112f636b84bc8d431a8490251978576465a42ac87710a94aa600c827902a54a9e159899a82570e2c095836101dd4a9610e86c7234d4a8e01e849f254316ac217529f88f611aa414c4ef10514a7636e8962a53700bc0f0801aa533096c129818f031a0e2a94bc4650a3121e642b8878a52b118c21552938e5218d2942c12925094a46206928f80964a3a941c09d25054a3e026838aa50b4a14078520b8142482a946c5b30bd54a2e0509178a51311f4275857d0a854a1e010811d00b54a1600a8078a50705fc3dbc02b0119020e41387b6810302040078082a5031afc38e527b8bfe0ba41405255823e159c0d3487d808649ea40bc3fb0f2d089e1b7869110fa205a10fc2270026) (ReplayFast.packedGroup 6 0x1c5c7f786c10d8643ec0798f8902b6480c35f86b70d2a40ec6f7811912de25e42ef897ca07703cc7c4835d207600bca658223003213c40a9814f07e20ed287dc71b0e2e1b0c36086bf0d6e144c951903b21f648c47c450fb86ba3fbca7e89ad136a26bc26a90faa9fb046c87d54fb8032088aa7cc4d921f553de9d08078a9e31c5c38d86c30d7e480ca788f890d6e53dc46b89190bbe244aa7bc7170e3653d61ae94f3a54640eaa78c6bf24615076016941d00f1480e38b86bf0d821c6ca788def047a480aa78c6c10d7e53b6018842ea4072b24918842f29da109c81d8f89003a00dc3e087bd08960d7475187f322c2480c155800903ed53be3d787bb29db2b24918842f20763e2400e80371d4653ae0b294e98556021aa18c3f90e8503a625d94310971036607480d90035537e03b8462a96712e426052dfa56e2b22572c917125e0edc4914ac9807a10ba562cae51592172c5624bc98582521a58ac04125be0172587cca706ba3362584c299054a0ac482349d39612537c4e94b0996120ac414d8e4c9613275c7344a159422135450a4b05a966397a579caf3162a2c141db8b0e95e72bcc58483c315e92bce1de83cf15e504160758bc882030414080801aa9cf05f4250803b01ed475602091d5012d53962378c32a9c7238c2f28958a5d70d4c1ac92ea85e30bbc178838aa9c3091456f54df8552275aa6ec47129b711bc73454d988e237e2a6bc67d290d2be64c684d715f1535640782450cf20c5aa69c35d048a0802a68c7bb010d52de23b94b6a99f042c00d54cd86ae07a441454cb83c200bc11154c988de3a32a63c5b908912f26364836a93af0a94155900a93a70a9c14f8e469397079412f49c78e2e1b1428f49c587ea0fc490644cf899e27144e989c70992272a4e9c4d109962f4a4e2c4cf1792271426f8bcc899f133ca6389d309b6275aa63c4e109ba2fca267c4c7099a133c4ee54c588e2397aa61d2331e7d2f562ab848095872f545614997849609146d54607933a26643038996a98311a45edc67d0c39299e2e98a6695cb17942e78bda8b9b17342f185e715c9349e693844f08a634b2693cd2308b2349aa5fc6d50da6192aa5ecf250aae3c72a5dc0232973010402e54b788e23c4aa5ac35d15492f9601c80ee97c32f845f2845308ae37425f2cbe1215e117c6e34be1889e117422c8dc890ef0c64a1c911c8983130443b8be1099613145f44be197ca135c5f9487789b221dc2688be097af11c423b90d297ab2f545eb85e70bb22b825ebcbd515ce17846084bd58bc617a42ee8ade95872b0c5eb8bd50bbe2f725ebc5db0bca2f5a561cac71592175c56154b39cce12b473154b1830a150aa03c049086d273614882d506322024403913b22322734a0353eb80564faaa57c15328ee053aa56c7290a5d52ae008808c87470e8c13154a982e6464aa53c4ad294b012421a54a3806e10a28f7c5f905091036094802d080e10349a8928f0162028c8f754a180320a12a4fc043086952763a1873d06e61a548dc549b89ee0542a4cc6f30dea11aaa4bc00f002e0892a4ac2d704e1524e0bf8518a923463c8c2842ca91f1e5c3ca86b7139d52362ff92a68f531ac426c81210f521b82a45c4d50dc152260638120a90f17cc31054858de21d029bcc4eb26f1520e15a915ca90316cca4051178e62445aa40c5ed28ff1e9c419547d857e024a8a4c03522911cfe23391e50a820fe439f547b8be618729f7d3ef24dd51e60a781530a3a51de1f88870a8eb11a430f547382e651c62788518a8df0b4c88e546d8af64b8aa35c0330302024a9b8c02126e151a625291d8a8cf13dca32c17524dd518e0bf9362a8c313c40a952e388fa4b8a96fd2df0f59517e0b7819124dd4d4e312861f0de64d4aa2ed1ad043d516e28b94598bee17d424f945789321abaa2ac1dd0f39514e08e80caa8a3104c1a4544f8f9a2102a26c0a122e11fd63fa886ea897020c4205449891a4f6aa23c7190a2d4e9e2d493a6a88b21c40aa54438b8a10daa20c1dd03f550fe40c883aa87b4cd491f543b862e0264a1cd119100d164e2c9858f0036111c222847923c550de2bd851aa86b0b5488c914b226a0024a03543388f226faa18c479088950be00a807ea85b13dc0cc408b813e022aa15c21901e54b2e14892caa76b4ed423554298be61942967c037259d509e004805ca84b118c8af5423876a1bfc2355421a24207ea9dbc455276d507e2cd915ea83b005407a541b8b1e1abaa0cc4f50c0611aaa0bc4f509e64f6aa0ac4f508d5504e04982c3015550462ad818b009212b42968859281f1f349c752cf8166496c9678092a7a3047c9e8540d88f64902a05c2db0131502616a826ca80f0a4413754058bfe44baa01c2d504dd50061d48272a7ff4aa400d53fd801609ba9fdc67d08354fe60bc808ca7ef0b7488e53f3a7e6032a9fac51b0a321b0437986aea7e7001c02d53f18dfa0fcc39f53ef87e2054a9f6c2dd22624b0a9f5c09f27d30b0c04753e7909220c29f2c483094d4f8e0c5855527314f8623593df89f613e49ed53dd856a023a9edc59f0b4a1aba89ec2dd03ba0a5c89e911ca7b3010c010845725624bc49b848538f9a214a9ebc17927ab02ac8bb53d388c610a29e8c04127354f3e2d98632a79b166c9e5c7050c114f262568bcaa78f11848f6412d805a128491880f101ee))) (q (ReplayFast.packedGroup 6 0x1c9c31a525ba8d6060401980b309e2519492d815301e2147436183f110e20e6415c9198ab5f0b1431155ad8bfe0a0aad5c2dd11a956a645384d11285490624c85092481569e2cd8426a52b00ec94a55a581da087aa2fc4f728bd568e275857d08fa4e82ad0d4990e3d567e2fc8280ab3b155c32b8480ab3700c42308428ab3344840fb5597848601040119595ab1e0172ac9c0a122ed21660c5855510b156460bf936cab1f1eb488c936aab1b05649e8558b890612daac4c44f2561561e22b92b0a733062c9cc465383621062326c65308ce1932ac2c0b302994b0602992c0ab0702848b45581820e04d2a46c2e9291955fe36480eb27811e963f987a4aac70e54ab147838f060e84373557d84ae0882395c6b70dc50fde1fb87428ddf1bbc395557b8b5208929ced39d258555e62be81d2aaef11c4abac475219d55ce1cb86c7042646625e4c67f179155c61cb86c704260daaab7c5a90c3d55ae35e956aaadb0e6c1b4556b87361ba2ab4c39b0d7a4662ab3c8210f7d20160ee81f685c70dbc40282e2aacb1b2407691a6aac71b0c8cc47f78fee01143d552e5851e4b928e7c7750dcd1df61d0877d239d49ce1cf81bd24e5558618c914f010d557e36e8950aabb08dc17d555b8e6a064c2a35559a26e01248e092b0aaaf0e0c25c5555a2ae456c040485990b214b2aa9c0992aa350e418c554f853e49a2aa6c1790125552e0ee912aaa870474aa1554983ba09ca8b6c17522d9551e14f9470aa8b090c02c554388be0182aa0d2c905b654f2a9fc2d526d654f6a1c8316aa771ca431a5539a47e4de2a9bd395242954d616a8316811b00d404654f189e253c2a99c39906c954c60ee83170f3f1e7c40446358c6a025aa97c3ad04fd54b602492b0aa57027c3db4045808a061c04a5259801e496231ac7cb10f218d2a94c017083e1112a93c4570b664e4441988790c614df6011937ca55b4ab49c85525805e4e2aa91c8350f9a025a43dc6331007200c43d5521809e1112a8fc58f0b79216642c87cd0129494e02f925301915476978805eaa370aac1ae8afeaa330d7448d55178056023a8a6c04308ae453497892b0aa2b063c0e7551382f21edaa88c0b7031a053aa87c39706c9542e0b18842aa1302c409280f4aa0f0b748ea442d806210b2a80c18b16294f7601593dca96345a40e19366a91319e42405265857649929a3c049223220ac9a38096a8e30ffc18d540fa94e0124a078834a88f057c043460b8c16184454653a19056446402494a5012a12a4a585391808610da901c4050ae6069a8f4c59f0b4a2fa6414851697a7078413f4ba5820e47a25b9c4f709622dae05d848c95f3188c51dc6c1094d28562b8845b023e277690184808d1f13ac2bd9446892f13ac8f54495892e1a3c24a49d7871a52224e2c9c5033127060289390937305e4a3848bf917e1c6c36086bf21a654144d7c4711d1925f62388d72917f1b0435f897d13ae540445f806d0d861c6c36086bf0d6e26bc4dc8ac92a0a391c4ddc35d0dba2dca4dcc56f0ae6542ca828e32935f02f40b289bb13720cc419b821f135e15bc812842706ba0aaca848af8935f02f44d7835d084e53b4a848dab023a1b744ee49bb82ca02f44dd89af079627045f48bd314ba031c5cd89dc93831da44e084d9274228545cd8426942b284419a8a5a93832c7c19a8be6935f2dac5158b6316e613645cd89ae937715bc3b6876b159240941ae82ab16060cd45bd49b9817a28544dc8b9b1476541c51e49b9938226e45ad8ba5018e26ea5cdc073037604ca4ebd5010d821afc5cd897d004a275a5cdc6c1117e51c435f86c10e36540403686c30e2e472c95195051cd2391c168840106ba0a7c57a4a0f86ba0a7c50549d78d7e1b0438d88bf2a0201b436187170d6e275ca768a0e942b2e8c5cd84d5173d283e0b280851b822b2420082a51b560b44507835d23962bd24ebc6bf0d821c6ca808165023a2b244eb80870f7a45843e9928700c2001c064835d0496402a507c08513ae0b4450a8a0eaa1b15bc240550b81423a0aa84c1c700e604caa81c4eb08f21502a80c71b0d7e5404a81550789aa2902a80c4712a01540e38d86c10d7e540ca82c037085d540e9188e1caa0348c47b849b989be13544dc54ff8032004c07a53a193b60cd44ca48bf8d821afca7686c10d8622fc38d86bf274206dc2178011295153f694394f9a8961202a7ac67b090153ce0209286a9e317fc94f53a18a2603cc564842f006e4e847b884711c394e869d0815b29e611c46b994f11c8d53ce6eb902529e30464a77c35d12e94e867e8897988e238ca45fc6bf039222fc4bc5203a896018220cc39f083143ee08384baa077110c23c85889f13010c99e4979a46204ca45fc07323cd01b638d86c10d7e1c5c4bc88bf1bde01b4a7848bf92f21c6c38b86c10d7e3e2245ec8c5117a130c45f4f899f1200742174f89822a3cac02094ef1f113fbe00793a09f13016c4bec44b084d01b6039806d085925e638d871712fa25e40bf8ea308e243a24bcc97d29e21c6c38b86c30d821afc0798f8912f2059475184f1292606dc8c98a27802210ba4bcc71b0e2e1b0c90186bf144e25bc4ba897903ea53ca513c71b0e2e1b0436180f31f1253d4361871b0d821c5c35b8a2729f228ca4bec71b0e2e1b0c3608fef21f603cc7c4815b12fa53f44ba497d8e36) (q (ReplayFast.packedGroup 6 0x7d457b569786ba2892b4ac00726795a461ba9690ad27136426b8b30ad230dcc17e5381816605bc0a94deb9bd637842ae8de68947128c28e871327014a163f681f69a0b13ac0be8d04a47311a428e440d825248e420647d9805a028c94241218fb20482b47c0b32d1b05bc0774adb85a608f41a04abb95aa2b6c3ab8abaad17062c8a3563f8b5e58fab43c3ed0ca109c642e827085d70bacb43566386b2598ab44c35306ae08723fdc5ff0ff55a1e176838a8c57447431594069fd70924a204fdf9fbe12b47f5547790d64eeca3b9266acbb0d4cb2e568585d2483292ec2e924b95a0e384840307c55a061748db2acff1c9c93687530eb22542b3ec33f08261a12b16c6930d3a1b4cb16567b9056527ab3cc35506ae0a1a3a2d313291e273c34a8744825705bc09553c18d8e4f02a92c04f088d4a4612b9524a47348e494851d78082475ab3bc6d30c993e0e0b2816b1f0504ae059812aa50b05f4942511f809e447ab3ac6d10da61e5ab39c1d902060752b38c6bb22a959beaeb8154acdb1f1c40c94a6ac0b06140ea519582524652933c1772c0948ee143923b24cd59ae2ad8842acd305ccafd566782fa147a202c405034d59960f1801aacc70d4c07a520f8ce2483a531c5df14c5598611b85c2acbf13c40aa46038c060a02b2ec3950715596e2ba8480acb315f42758880acaf1b5c3698544acab0a9c3868608aca716cc2f6565183c20a1ab27c77b05f15766017812f2bb159361f48416ac9710047ea534b815e4d2ab24c11f02323daab23c78d0835580e08d9602ac8b486c406564387da1d0ab20c46d1f6558fe169864cac7b15c42b59090ac7716ec2245427a84e07dab1cc35d03ed58de0f18598833f067c50247178e2e145aa1bc4eb286d47ee01a82b923f558d62bd8516ac67060428e563185ae0a3418c53b982ea4ee2b17c55f1d3558b6391879093c7278c60884d117e902de05b801aac570d4c1ab8222ac5315ac84d55f78b6657daae0c65f2b8107be0f7879c816300b409280b101e1589e4138ea2ac4b0a34a38425984b209441c55623854e49a2089c1250162044ab10d51f17b1587e14b92daac3b157c7ec561b891e138ab0cc5710901585e71885711d15580601782592c01585600c821cac27251403989d4ac2305e4919486fa3c6006a412c82510dd57feaff8608ac1f002c068560d820602dc8c941a5880a15840d2560b86b6034ab04c46d1b95581e0bc960589e21472b01c15b034d58061b0821cabff0c6c4348808abfb05e4afdc4f102a1573e27b95ceabf34fd423555f785ae18caafac1752b094eee27893baabe7100c0d255f182be059479753ab84364eaa998c011266157be0af816b1f9957b614c82ab1fed57aeae78182abd311a431055e782d6059479855e585560a647ff4deb8aa215a46f555e38bf20adc30f55e18aa215a47f555df8daa1122aeec61d08d2145aaedc35906aa054a084c10902062f92880c55f0aea4402aecc25900f1575e27d9324abab00640a655d388d2188aae8c6dd09d1573e0598154ab9b119c31155cb8d8e4662abed5b903ed556e0818134a2d7028c8b5407b814601eaa69c02929a5164e34f8592a5f711a497d5377a6ee47b29cec2dd27391ea61c987a8a59f4b3ca8252cb80924b2aa45c57f2ab52b1600f94468b9b173456246b18d62522a97fc05125fd194e1f58652aa1300b4a8453dd813e4f72a63c47b298d220e0c88882a4cb17e493253838c024e0a082c3990209545e08391c2a3c71b5c8f146b98d720e92a8ac4670c4150264b589350ebe25b29ffc4f1253d4f2e2cd8622a56b13c40b9851aa41f101418c51f787d20bea8d9c2d3232d45ae016921f025205bc03d92392a2935660168129257135568d9864a9a7f00bcabe434b869634fa639c58f22190d2e1a5847118e5346e2758d058afa1462677d3cb0a3933463e987e2801b1f54006434b869634fc0bc846d1aa9310601580928f4b027c8a447a1813e545a1a5c34b26d90d46019817501250d3e08c80c886970d441a6834f05121e9468d834b1882010469f84710f4231ca659c45b250d1e8615f82b519de341401187a090d705dc90747a18f4209ca1a5c7a51a360d2ca0443e188c2479a1a5c289069a0d3c1a593eb057e0ad404f8d5919de3414139859d0ffa1ffc3f7882103fe00a4659916322ee35540ab83e08f4b0a2495a9409057a0ae46ac8cef0f4a31044358029196633442398d5499a300ac6ac82ff23da12840c0916300e601d469f868722d619cc1228a0490d7502495a82bd1ab20ae467782890f4a31042ce802b06a20d341a7834b03fe1fac3f8879b104200fc435870d1aaa4a0c66883ff07be055c0ad8cb309e202cc9ff486b8fde21ac30486731a7d1e961a8834f0082008c3d2834f069647da1f0c70d07c14ad695a940998e611c469f52b59a7e4ad467782c508de356295ac34b1a0a0a2495a940900021ff43f7834f048a07daa04c2891a0a4ad440087cb26d54ad61a6834f281145ae0ab916a84b711449c8407b84b601ec95a807c84b70134025885f04b60202ae4c0070fc21f4406555c78ab612b4296521f805a487aae2c2d30135447e017911eab870e9c8dc55c18b66257aadfc5712b7b046c0d155bb857a024aadcc7ef0ff956de06b801a8a17142c23555b58bf2187aad9c041271d56c692386ae8c6b) (ReplayFast.packedGroup 6 0xa346284cc986ae0d548f74c4995023122652c2b905092c2e42e961e850b0df41bd835706aa09fc14285ff05f52a8e2289370950303d4237846d154650b4540829f051a335c557c5f925a12a062368a81136e3322540c37d06e203d417f837b082a11bc2368aa3285a097c1ff8a81155e09146734aaf86fa0dc417f825f07fe2a041bf8d4d026a2c2c557824519492abe0ad811b155d2c2e1228ce2955f22845858976954726dc6a84a8186aa0d4c5408aa3077e2abab31c35506a62476487891d078624caaedc0ab22b94646a1c962295030d541a98a812322022446d5121a2425102968c35706aa4b42abdc3cf077a2d5aa16c037058a2ac2968c2bd0509353625089a8996b1fbc0fb40f581ea32d2688c03723f132d62388cb499a70d541ac965e999b0afcb5e4cb5996a4b42662c1dd197300a4b614cb5936e3442656c02b146d329e1ab83552d09328601d8c818942598a20ec2c1156103d620e80f52e89309e018842884d70dec1bf835506b20534a1695da81eb03d4135841d184e5d341bd837f06aa0d64ba384f102ae05540c281991872320464ac471188532061bd837d06e20dfc2388c5118ea0b7404c87c9243656fc6324c3989e24dea61bc2c12d79309e1aa97452776329a558c35706a655ea20ec26b01ea4fac20e8ab108b230da558c45d083b0b0c9b693eb083a05e42368c38883b0b0c9b6841d02f211b464a441d806e47e401f82c326da2ac490a938f030a11b40bc835506b210746a64ab1806e47e401f87c722c24dc4236817902ea32b2135c0f506fa0dfc6408c4908de333416193eb184e010401b936d23f2015422e826b012e1f1c2369161199206046508cb3198909ae613974d19720df41b8835505a60b7466993030be619fc23d8cb504c6193c124843d156209ac54155198e1a5462ba6c35706aa0adc8f756bd84ae5af20b3c15702ce5d1c6644c4988e23122ba5c47118995d262388c64ae8b11c4975c46d18d14b462378d1388da3542688c46f18dd32ee2388c20994f11c462340f5ae8a03d41bd837f06aa0664afe9748946f0d5c1ac92d0936f05e4ba349a983024baa07ac0f52e91107627b815481eb28dc65d837b06e20d4c1ac857b083a347c68889b71352045408d8ca7005a03d407749a99a2628dc65d837106fe0d544d493bb026926de1b88a370af6344468f837b083a344c65d837f185a04e408f89a986aa0d4c20189a9136e270c1e0851312ed344e68980ab2e95344eba58d1300de528c0544d13946e11b4ba68d12ae9f013cb79574d8a225d1a037c06700de47e2ba5d74919760dc41bf835506a634449dd8ca7026a046c44e4a37ae8a28dc8b6837b06e2105451b8cbb06aa0d4cba58d130ad6247c48883b712595d2e51b837b06e2105465d8ca702b605e41aa8353117222dc1db88baae9311b4689574789e2576aba2c47118a928de65d8a370ae23442585c089131d28de1bd8371082a0d541a98a3716b62e141e083bf147a5d145884a3786aa0d4cba38b55079a0f2c51b974516155d1e1a983b707760ee457e8a2b2e8b0224054574381e20e6407b5741a6a61c6c312573f88b649c2b9ec24900c15cee23b8e6eae7311dcb8653fda7fa032a2cac5950b7d5cde86f855521c94c4e1b99312ae6b11bc6cd573388de5b9ab98c2672a3e107c110572f88da390ab96c46d08de3a52b95c46f1c8d5ca614992daae4f119428e57258b524a52b91c46323d920f63b9884b10795c862368de2ae3f00dc9fc571d88e63db2b05d3152c164e9ab8dd3a30a95582e247960aae1f1a0cb8757198e320b042d486830c495c5e23a9020ae2b11c46b1571388de38cab88c35d16cd5c3e38c8624ab0f010cac3563589d658d2412c15b06ba0ab43848824ae1b11cc73f570b88ee5c2623a90daae0f20a42bd85170f2a126439786aeae0b11c46b0570388da3662b80c47108da35bab7fc46f1ae55bf623a8dd2adf726ac1b685a50d92109ab7ccac524fe4dc2006c00d2d915476477953311314536011824922994c8622b8043049254749584825ad062094304487588e239e2439c63310e621d489d8819264209ba075d315058216a4075821eadef11bc86656f58b8e5102b79c03123f15bc623796ef88da431ab76c59d12b15bae23690fcadd3438423990d8adcf11cc7e656e588e6433ab71c4712db15b5e23896d6ab8f2154ae356e1a2764b6ab6fc4ad06ba2db2b6ec6832bc55b6e2368e72937726ec73d56d988ea42c2b6bc4751f994d862299360adab20043e0808690f721ec96d56d38bb607da9a4c46726915b462ec85e72881594e2279652ad9f4b6c2d9887aad9b123ca7656cb8d4a1c72b64c02902b60d7406456c7895a2fc2b62c10709795b0e1ae81fead2b5a5406456c1852e5102b5fc5b30cb218ca628cc5318a20e2ab5ec02f2d115aee1498e4ead730a4c62853598cbe4d62b5bc56b0aa238c2b5ac6751d495ace081935081eb144407a51b58d3246d2b58c4130b020762b57c3b502a944062b59100ad5b15b486c416182c23db28cec69d23395aae1e78a16a2eb45d459856a98c1e145a1cfc39f02695a9e24d80b501e12f662e68bdd17b2174c56356a58b8a501ab51c04126e15a86a168152ad3f15bcae852a584ae00bc0f092a5252154be12a824f07150b9e173952ead3b1c64a1b569b870e0dd409a56999506)))) (q (q (ReplayFast.packedGroup 6 0x90ca5d542180465084a5c576d8cf22852bb5c6a90b595da6162861eaecf0a8c0fd52d18cc24b42bb2c4670c395d8e3548697094d5d868a886e525794c1e36e88aa8c2b18549e145378a6e4c1ab5fd1c129494a6ea96929b2d7d5d7ebad917d183f5d6c60f575daebe45f4bad975caebf1d3c3ab874b1785307e3b18c1eaeb71da43a9975aaebb1d3c3a48bbeaeb71d7c60e57598e921d445da5757863e0e74b26575596262cec3a68b3caa7b54f404b4c9d85aa32749b555bd8ab656f29f1c15d27c55d4e250925aaea3062c8eb574b88aa010c7c49749a5e24a1aba3c4f102ee1462689c3e108c2013c2c98d12ae8b20a4251537781664ddab7dc3ff2aa504b6059817702595b0e0bc82c326d94d7638c935cad731134a07568d8b365412b31d50526da186c28e559582324e62a6bc47d0caa193c398868ca9ab17dc233804f2b3632442418442a8fb57aca4d538589ee4e12a0dc85d04e94f9688c9134a5fb5164235524d88f247e6027844518e601f28e2c80f06311236357849d091945062508d04a23f0644a5450f389e613d4234847d0e6219f4a6b861f0c961c54a0d4d51a946352e92693789a270f8496a959a9413282404488ea9a0f007c0434cff8466165c2e047d989421f62678c4ad25fa52921c6c6bb27c90d7e1c680c706bd337666e8cf117661d5c6044cf18eaa1db45e24cdd8ed21d9c3a78bb6995f32bc879855121ad33668f9894312a2130c49e4cd78e9224ca65dd67f12a932be2a9855d219d327e8f990f721a215a48764c998bea166264ac38706ea04da648d3db07c1322627592e3238a209a643c667226a14e6a2784808a6314e4298846a990b16a401e822098f700bc110839704b24a3c05b4c758e32535a637c17b26d131a68ae936d0adb05ec05544058ada1012632c03528f9316635d91b898ab239c46d830b11a93146230911e988f0d5c1aa82b304fd30f6237801c985b00b41a9835902525a32615c85d25b530961218a80935b0df41b8826513592c3e016914095030104aca49ad86ae0d4c01a82c5043910761ae8aac80df05ccba3401d81ea0d4c1ac801d00de32bca738d1280df007468989ad003a01bc68b841d150230f42118d4a9503007407a92831a0d108e22d8021023a475220ec2d305aa0b6c540425d923e24441e1895280df007407a825d2e8e01bc6a880a108ea31ba12ec01d01ea05c4683406f803a45dc683401d803a26b40378471184a010420e96850f5e1fb412480f504ba4c640118c2b06fa0dec1b8837f06a60d6462881dd2d7207dc1ae8c4684bb10740f68c2b184a0df41b8825d161e029c238837d06f60bcc1b8837f18a2315416a8422961f30ac587846d136e33fa587c41d184a008c02080f5185a1174b428249162a1ebc0c287ed161e31260b8936c961f07740f68355051207dcafa8b0e985b0104ac79684883b30ac612804101ea0df41bd837106aa0d4c238841d05e6237c66b825d19b20b549b587cb101e092c33c8a9315220efc18b441da63210746264c2b984a01041aa9265155e59e416980970f8e4584ba580412d0930966128aaf1975309607a8c25263232ea612cc2b185a47e416a88df18520a2c01f936b29aa1f2a49dc245062d237e1be83711562598c160826480df26b400e806f190a237c557974a91bf321407a88df013a5d2a46fcc8501ea237c98c974a91bf335c355869b06fa0dec1b8825f19b20bcc33c82d511aa241c51b85c119ba241422795590ba633c4484867d237101be00e893b189211c41be837103da097c07a8c250cf2091403784610d5a0dfc25d869b06e21ba4355837d0b820d5c1ac88e711ca237c474801b0b8e01a447188970c2e13448ae8c64989324ec230869b06e21ba4355837d0b8203d498c80a308e231646328c4918d21b745418c7b0d06257c2e988e698d3258447485b30b9e31d433f89629507172c2f288e492770074541847101ea4c6449d845918c924ee07a80a30d561a6c1be8371146e170462c89370b6631d433f89390b961ba449d4a83a3ce07b407a837d06e2097c2388c25048a19e4541845918ca0274047861711cd2a0e1be837b06e20dfc46e809d158e185c6648a8305163142612c7b718a926b607a8c69193226b461287b7192932169979663189301acb7947b7813a05c43db49ad99120df41bd837f00ae11742388c431a2250b45578055190a321c17989ad0486008c14587af0f6a458433c87ed101e20ec18b8481288231242cd85f308f6457c21e864f192219f42b78c9ea3df0a2466491eeacc70d5c1a985a904454bae2539504988f311ca7392ea98d3326407a9319192926b6612803f2d09108e12188d4803b00ec01e8031006e007407a837106fe0d4c1ac966308e231bc6218c4d188e0d74b61845b023a04dc8eb96fb030a108c4d68491295231a2b61c0372e915a1622e9142acf317e4b3c5663806200dc65d52d1a2560b5c3fcc7f9062d47be8f78cd9052a33d28f7c2a1051e335a6add20d18a12a061ab83551a0248346ad40f581ea2a042378d0788e231ba624cc4905ae0b6c6434ce3a412120264ed4390625312664e82d51a0d03d607a8c4907fe2a0417f8ce306f60dc420a80a92cc6186433c892e99cf01049b54ce381ea2a046248ce305fe0dec1b8841507fe02a44784ce3950203d41448cc9054a0df41bd837106fe) (q (ReplayFast.packedGroup 6 0x4774435926f056611a427b899b2b6e3194193803f117a12fc2a687872bd225b44f78c4b18d63114638818b0e1a27ca4f7c9ef19964e6464b49ef93ea4e644f78cce93eb326c4f7c2b10e1a285a4b6cc6d08ea353a25fcc65117a1b4c36b89ef097d22f645e8c4b02c631aa45ec16b02be332a25fcd4f08da34e2244c39907ce1c940e581c7036206f425f88bd28be12244fa896d13de2944b2e919d18da4ba41da4a51836206f41f388ce92db22f4abf81cb036212fc435836301ce06f40e3839907ce1c9424489f512da59748ce83b524de4aac232846918d631b4633854f14a25e9c8cb97a518e129461f383b504ee29cc1ee8a5124c6315c17d82a7297e19f46384a5188260ba463e871f18f21ca4605496d836212fc0de839907ce1c94467c38906c60d4c93784650e0213e44b695b720961abc10c8239270522f6abf81cb036212fc43581bd038e0e641f38725119e22f4937896d14a256da4b6c46508d256dc8258235133522f61f3965d0dae1b44b2b8d4f1a9205ac45e48cfaafe072c0d884bf10d606f40e3839907ce1c94290848913ea27bc0b588cf2cba46746a383b512da29cc15d84771aa525b6368816b054a34542098cd8919f27bc1b183e72b6e08d4bd38a5114e60f744a988cf0a4e25b2528c36306a608641c4823914a21c049374a5187ce0ed49379383264927d61f386d3102a4e8c3bf97912cba09dc13d97a32b6d122625f81bd03620f9c36b84892cb927be4f789f514a214a453049f58a4e149452b49ef93e227bc29189f4af4f21c437b91970e455e9638684ff918e250427f8952af47005411c814f08ca13dc3279310897f0e641b486950d261a64abf835325bd122607380d7258212fc244926eaf430e641b481310d8e34fa392c1df03c21c92bc8c3e7072a0d4c36993a3262259740f282f10bfe0a02adbc0e72b6d493692697908bfb17f4235579f803259bab54d4592d525412b19c4eb030248c425096630a3258cc2bd949925015e7625485af2a4957260c5939b2b9256f2bcdd24727e95e6636e8c16a5c75294bbf84a908d24b8abcbc2890c114cb6024932caf2b1b8c8a886b70c395d6e2f9817909e20b0c33f954d23e2188400992d9295d56b60c5940aa8cb2054326542785d256b2a0fc1a70fc2213c28346f98df21cf29d2c4ad0ab2138a994c1572b7549de1ae81f8a3e708b417d51c9807a078495382b30c0618048e3d2b725be1abc36482249fbf3f7c7e4518b8046202440587ed22c2509a141c5f905050806011805883f3080400281f8a2df42b4803824b1b4d42b612282491b7d42ae8b794a2a14f0b7494d50a1894a541284cc69523152dd65ba83b717693fae1d086e8981b008c7f54ae1a91e0d1a56ec5cf15c1172e2e58add15be171c5714add8bbe174c60645cb8bca172c2eb8adca11f179449145978466165c0f5508386ea49da825c3b5016613ec9da4c2b85aa4dac1458c2aa01f008ca0f4f5fa3824c32780d4172749065e0ba84f728ca4ee40cb92332845348624e84a526a5347ea0b9474900b47244028f5f1a3e34847804fbb80764f6c2154e6da38e39b44028f5f1a3e34848478f0188de11b485590a11b8b47b4250923103024ca4b314caf803e4eda4f2c3eb082d20168e4880513ca4a0c7dd4805a11e47cc65790a11b8a27940bf909908b6047401b802126da0a2478093730f5e1fb423790ab26ce56ec807904b06ba092440249e5a392279401b93f91f77423c23690a093cb423c78080ab1f76347c6909099023615c465790a12eb6112c230807321065ae485389e529da126424f9539215a197ca96943fa87e12024f2d08f13ca30e4bca49e5a106423c856868b2a3e197c2d989e4aeb732bc8508fbb2132046c05480ab1e02423c8f394a30d8a454422c9797215a1a2c32f89c92eb601c49878bd8af2f528c24c8d1f1a42354491f90a72d724ffc841579588de42aabc9c18b2b7947ce2388e6c995f11b48474b53842a5d72594c353072e0e2a1ecc75718150f1e1ec83c716a52c961d9923a94ef14848f98cae94e729cc5928a750a522cca539cb2914e6148c53b4b298a4a149c594575b86ea0e1c8f6813496b30ee41e983cb16b145f6b2c917d2eb62f02bc8c04f08c200c4973807d137e31cca924d138062344abb6d1692eda4d9abc7c037057a56ecbb9d15d2edb05fc055512d8046090c896575d80621184027807eaeb3092cbb656598e4e5d72b0ec7532eb1237e01e88deabc3066cb0e554b8ad65782967c175259d524e2be9492a7df0a2caa553bd8b425dca558c0b327dd059e0ac81668d6b00f4558435f8d6a0d7a9d8c4f3276114de0c996588227012c089410f821e14da085c10b2779330607a8cc09a77007469d5187acea461a929c02124a54fce01093f2a7eb11a49fa578d82324f8aa0fd30d2266507abc5c7a70f69018e3e3824b00c53e2622a8f88af13114caac532180464c82bc3c031057e344abc2c6c5094d5e0e41b9488a57313c401d84a110d645ec0d992b8a92713aca495781816605d427b8185029d5dfe024873108fa4cb6328864b05a616bc996567b8a4a59eaae7c197075a573abbec00126d55dee3998794aef30b248ae479b83ba1e6abbbc67d0c3d5dd6011824300b95dce0f185b919315dc634187192bd24d72bb7c2c518d1507e61282430516112ca0f9440a977) (ReplayFast.packedGroup 6 0x1084034941d08de34ec28286931a5a32a444d811b19811eae688915f00d61eaa485cd11007e34ec17f835706aa0b2490682d32a7a11bc1228cde8efb1df4442cc3d19191df63be8885119230f4282890b123f5d3c691490b8cae0124a9e877f11f9232661e8c5e910b1df432b8885003a180c2828c8d04962322442c77d0cae22123bec78b11fa1df469d48fd88ee34ea467d11d2872483a464c0412a7922161be837b06e20d5c1bf835508ee30846218041049654f416982d51ab51eae01e962a8f17181433f801d1a151e1eb7088088eff181400e835706a608f41228cdf005e469410e477d88de317a358c8e911ca171c4714693a50615da316c69b0d5a4baa301c01d186517a612582451851179e01a962a8aef11cc699450586ae0d54169920d191a0b5467c44ff88de342a244c91b076e249a1c8c2d516164c32199c3e501fa1eaa11ac5a51e0108be4a889530e92255203ec04d00f908ae1158a07149a179c535422b845627f42f18a04845717a42f28a4a84373ed44f98fb2842322d435888b28417409c742829520bd04e6017813883bf11bc84e416188de370209cc2510f0d039e0b08f2e81c3359c1248e3a81af17cc311408b8d26022c06b95712a660844abf842e81af08ac11795b681170e6409c8693070210540de81b10116035cac291ac81af082c1cc81390d260e0420a81c7082e022c07086bd2ad21df43c5836901ae039c10d81df046a56da10dc3c911b2248c18488fc81cf0e6409c8693070210540ef81bd039655fc28f81c70712022c1e495b7119a08e432686031252248c47e862d213d035e1cc81390d260e0420a808b036206f40e5957f0a3e082c0e380d709fe0cca06bc39902721a4c1c0841501c21af41b4956903be105c3c581c711d6035c073839902721a4c1c08415038e0e244b2801b0612233448540e1873204e43498381082a071c045821b0912249c1cc81390d260e0420a81c701162494105839902721a4c1c08415038e022c46c839902721a4c1c08415038e072c045891f011604e41cc86930702105c20a819b038e06c428288c90e8e13541c8888501c215dc293839902721a4c1c08417082a071c04589290efe423a244c20b07920e6409c8693070210540e388eb011604e41cc8693070210540d881bd2b0a04e41cc8693070210540e383690d8e25742ef8968866756140a694ab119d086e1cc81390d260e0420a81c72afe2504105808b2afe086c1e48b8e8437082c349808b2afe086c2ef85d3079255fc1cc8b8b171a1b1c244836884370f24559420baad6082c1cc81390d260e0420a81bd038e27d2105c39902721a4c1c08415037a1b1cae5820b04360da406b81292ad64b04adb823908c60cca49ed49923411ac618088b087230e443584333866624f24fac8c1118a177c45849f38aaa15447d746938d260e64071911093df072cb23496d94ba29642ef89fe8d27022c34983eb02a20534ac2957f017613ec1c2835325be54ca4a4cfd92bc2155c7eb48f988de3f8a468cfe102b63df2301c1570c0613fa467cf5702ca3992329c653119e234429188ca919f149429389488d2704e40458399082a59740d881bd0d2656141b448cd87d208d4b2e48bd94ee327a432c05308f658ea3c3c1df04411c9639283dd07922c32392cb3b078a2e62329c955128614a446645d585662f4a25fd525088611ec20f43278da21b4c3c7421388e23a4a09cd56b0732084c19381c7067a04e41b481310d8e01cc5614139864e12fc0e38399027112fe07384be827301cc09c45d1aafe4c522e6c5d517b217342e885e915c50c9e19386c723ba1c94329839906d2022cac24725864e1b1c8ee841308120e641b480d701161c92199c3330ba217a450144bfaafe10a2199c9fd0ba62922193d57f064e039c2174327873204dc1cc83690d260c9c19984bf1a7e077cb2e840702690c9e19384bf04260d0c3c3821929c62192193c86504260c9c45e88cf0bca174c4af48cf9506239a45ec3e90daa08dcb2e45d597b2173460b85d515cd2196045892510ca22f446788f8927b293450385d514d1233e43283c5118922f61098787097e081c10c833314ca2b0c2e588bd091256dc034843d00a922f63c3808b172a46b41e48c1490cb1e1c8ee86c712b5084e25f957f04262b223c6d65f03051e1e2cd84bf2afe2b22392d6a10299122611984888b97172c8878c1115ba303a25fd533073212fa045c399011654cc25fd5cb2afe4af2244c2392b6d106615a809281170f9c1cc8353091210543c384bf01160ed434e88650831180e2828501127910661cc83e701160ed434a83690e4a56da045c39907ce122420a87250566022c8ce82e50c05022e1cc83e7091210543c384bf03320f9c244841912da233c3c683992afe1c9420a878705665e8456482130af604e404588bd13de01a4adb49ef8da21b542e68a0514ce29aa4b6c39907ce122420a872505665e843c384bf06a656dc432d28f10c9233eabf93152afe0f9c2448399082a1e1c25f8149119e1b4c368872505665e841b184190e461e3c19392a70332119c90348cfa52e481c0cc47878732477407186950d8e04c494883b4897f12fc1cc83e70e4a1e1c1da8695119e0da23c3c4bf07320f9c24484150e4a0acc46797a0897f0e641f38489082a106439281152cba467434983b506d2))) (q (ReplayFast.packedGroup 6 0x1f0c04b47f98ff24fba2f4c6670bd1250602094b90f8644d2494c65b2a81249e0808134924b127c920492399221274acd491f807610bc9d88234922711f433e923691fb1dd4a4248f5874246e2409c3ed24e9067e0cf89868f430fd497046bd8d76570a1afc35f1026275a35ac38704c91aae04481828d371af4ab645778d7a0e6c1b541118222533a27fc48301d10dfe37c91af0c410cbe1499548864b0a34a4a426ba6ce16a498a94590a2a56ba0b3c0332b7504c6124950081ab180c0988069987a059c13f832500620d5c1a9835923da128464080f700d203520b3c03104fe30f41358d3b146e5d3467c8c3719be0a546548d2d191a348c693832f0f7211d4699806f004a059c043432f8092452c4159345267a35049c38d3684d711dc13f41a1aa6e068a098c60304fe02141b8837f06aa0d4c19780f5014a3304619826b02ae13fc0c285771a664eec0988ca90232227c44e83bf076e341c8d181a08aef180c23a827e89ff334c192432f865e09fc1a9835929ce13fc1bf8371026e1a6c374828506fa098c2bb8ca7187a30cc6468cdf195234b467c824903ba0a5408e845f2842261c2eb89888aef30f41be837104c60a14355869b1a8230cc6468cdf04921eac67c974d1a7616b432c859d15bd13fe46f88fc865f09fc61e832588ea34ca14ecc3d186509fe61e8c5f04fe34441be837f00aa4fac69d89b70aed09fe01b835706aa0d4c197974d056a520c13f83250642487466f8d3b0d4e1a6c1aa8353136e1c8c14e432f865e33e4149829b19be50b469d432f865e26dc699432f806e1a9c34d835506a613f4197808f09fe50b4b448723066e2bca27fccdf195a30cc9b6837d06e20d4c131824914fe0d740ba8ca8865f0cbc15f82c309fe022413544ff8d4e13f434d872306a6337c69d870d12360d748b68ca8865f1a9c34d835301424c6494582fd289a34ec3918d331952546466f42fd81424522157d6592ebe2f1a14ec2ad15e50a1617e8289055e0a7414286b523dd0a1614282af9a760abc15382fc855f0cbc14e82fd05120aba197cd3b05360bf2142c2850c0a007462f942d19bd0a1614e82fd05120a143028cc9003a342c1458cf8850b0a7417e8289065e345c14582851a010cbe14e82fd05120a5c15182af850a33d214ec2fd053a0abc302974d003a33e41498cde855f0a7417e828906ae0d5469d82af065e337c14b8cf904fe0ca48ae432f85120cba157c2fd053a34ec2378cdf055e317a197d30101e90a761978d3b08de34ec17e828906ae0d5401e968911ea0c8c62f827f053a33e2197c2fd05125af446f42fd85fa30f448984ff0cae32341978c5f195a33346918cdf0f420ad467c885d85ba5b3a3d0c4ff05fa30f419787a118bd0cbe61e8c8d12260cbc67c865709fe0bf416e885d19be21ec2d9891e90bb30dc47e432f865e13fa17ecc3d122613fc4918c8d1866317c17e8cdf0f560cbc67c47aba68a217498542fd987a248c62f84ff05fa0cbeba688fc85fb13fc4898c3d191a248c62f8925065e0df41bd8cf905fa0b74476803d0f55249616088fc924713fc01b88f5187a337c4898c3d191a344401f84ff124a0ad449149259226344401f84ff06ae0d548ae832904fe248e9f68cf892430124ac44913865e242e61e8d408eff092ca9e44ff987a342c1978d4109fe08f432b8c8d05b654f40208049123e30ca27fcc3d0c0613fc3bf824b18651dfe19784ff0efe180a3c5c04927c91dfe3bf86868efb0d4c1ac8b0e89ff13fc301cc3d1a1513fe61e84fe8bd301242f3c2db2a7913fe1978687065e35041be837b09fe33e417d967889ff0cbc350869b06fa0dec1b8826905ae0bd453e8a9b0c2e2a642e386e9153d0cbe27f8605003a1df4197867f135a337c68585e9155e33e430186570bce166c60687ef0a0a48822f3c4ff0c0a00743be832f0cfe26b466f8d0b0bd219f41b8869b23720df41328603155e008c67c8d0b06fa0dec646850505e6179a27fc4ff1a75179e6128a990bba2a7a27fc32f0efa13fc65385e701ea30cc67c80370f1623d68a482bf0f570cecb44478b9a2200fc355869b0b5a337c8af802304921674a20844b2245179e1b8869b09fe1a048dc832f0efa1aac353837d0142452438e82630b5a1e2c2ce85e719e61c24475478b86aa0d4c4898921078625722f3c35506a6177c4928919078625a227fc32f0efa195c2f384ff186603d4349c17122ed13fe32b877d065e179c27f868d06e20df4132835506a6092c46b88d9076e0f0c46d878511d5179e27f837106fa09941ab83530d2600d42f3821d0b360224a728d11007e092c3c5845d08be34b23c5c46f06a60d643c5806100ba045401080ef19511e2e3d787b510d2203c304831b079e0f544fc469386e20df413286ab0d360d541a985e90b5a11bc66f859d15122aa455a808907822802197c6930f1634ec23786930f1634ec355837d0efa32b42e0869b06e2342c04f8681199a46e42d68cdf0b3a255c47a895b065e174c35846938efa32b432b88850d26181400e8d230a0a1dfc024953c8d2732b469d8693013a03d46608d230a0a1ab68c8911c8d270bfc015837d06f60dc48ae890b194a0bcc3d5820f0d2610a404090ab0d5a03d466084150a0a0ffc47f46ad8d361ab494184a68d27457448587ab041e0df41bd82ff194a0bcc6888d3b06a6) (q (ReplayFast.packedGroup 6 0x458488c882b1076527cb44974f1fc2118c91b574f8a4a4854762574d80ae11b49918f94acb73f04b2d846d2e9345347f2565b88da015c7ca80ab22d13f067e28e2908da3f04b61965b08b63efab2dd65b1f1e3eb4121805704c2118c05588dcae7b18240fc83cf063538a62388e28adc3158c22d8480acb7596cb67c46d1f81596e65f84711c5209ac7e2c46f1f89497623e925c8ff30b5c121828b0ff1583e110821f03c61b243575565816600ec00d484b82de5612406c84b10190e5eba58e7c86d71b241cb836aa5af08c48cf52618cea596a8d3d2d723cd2eae9b695652a092e8e36491a6973f13eca064b9d8d8a498226dc18128d613c408143678896528a129c46f214504361ae960f1971040e05980332772053c5588199182e040c086825306ce03ba069c0d309b62ecc2638bae89b7136c2668baa81a72e8c5cf84c9173903363a6875312d1000e069800301995b2e23094d527095ace0bb84f1016652bc558886b22c600cc9da851b0a7606dc60b96b303315af6ac292c509f6538ab55c3c30782231ab50d3f118722052b26d64d2ca20b32119c2330472006a3bac77505f12b0e2e6915315855a7e5608ac70b021a32896c45122595a2622e9488ad0f25642ef8962acf3113c22c9012acbf17242f09406abab09146d6423b809a08ea171c045228e44740c482e2965b11dc238908a850f57541434b2b965a2cac2e48a86aca709dc17b485980922162b27d0c70b66440ab23c46d220549461bb9250ac773f6c08c8f78ac5b01d419b8264ac573a0423b90e0abf311b481a55e786f20e1420b55e588da40ca19ec33d2395570e2b78565204156c600e8cdeab4f05e42c2559588de41faab6c46d202955260dd807eaa6f11b484e4a73854e29caa99c379070a1052a8cc6f729c5539eaf28e490526396aa72d0770b664232a71c3e70769534e36886d30f21533ea6782db05ae3b9aa67cef505ba40fa35ac3770d6952ae17b83ef24c9525611691f6a85b4e8c3c8477d831633c239fc4690e7d10363be840c84d750b413544bf809e12fa1e3c3d3078d307e3ab8c1e8b7711ec2dd43ed87da593a63dc35318f50036014800c817f1fbc05f440d81461032a1cc2c32f0d307e32b8c1ea71b05749c64c898af63222a0ec65f2ca50d3e010834ea54b0acc952541388b25a7a8b5c6d12c5930b6616916aa7df0a7ca69508f87ce423a9f2c3e92d0d0bd61f482f4a2cb0dd48b2462ba23220ac31553c9803e47529a4c4711cf5473e364836c8dc31b541c283890da60bcc32a45fd8e2618821c9c00b03ed085e1258940840f13d42fe4123840e085c00d40ff81fe0e4c26881230dc13336af090cf0aaa4342506c03109e6479cbc2842886b304a41ac857d26911dde50596ab14190d66094812f00620d6423c847d23ce10a49a4810b093e121c0b981912cd2474c2a2919b239e0fcc2c787772c9e075403885cc86b30d64094803123ce10a49a4849f090e13ac23592070b2205cc66653498062479c21486c5264b121c253531f89e24d92975c4eb093e126482552e98d325b2a970c57d232949d60c8949aa49b100cb0152498092062c04a8843a72a210a907d20f1e8d12ee25c93850975483e1478f52900b19d44024b3fa41e057c0b1815b1c31192e11b919f0c952cce36a86d10b992cc69248b3f16661d3c5984b3f8eaa1d9c59f524996722cf43a88b2ea48323dc469830911d948de60a842aa443107c9878222a43b0af4047521187f6195c1888c54a41f579c70581691c5d2c8e37b87229327264c26b84df16451dde3bb82f8816f012c05b51ef88c217028eec6f710d646828dcc375261d4696106950e86570e741958416a3470e741958414a33b0e5420a51238d721892889c4eb0a354446237906ca21f0104a9f50ab8a3604ea62cc3a118b1423e1ca8416846f192c11b8650979f2f4456085cf179d412ea0c95b09e0333fc00d4d5b8086047402f4d4f831650ea6a4d23122f64a8c8894d3f89de526428e4d39830a073a69bcc0118061d7c5d84d2792a625443af892c9a2f566c24c849f07c2013c230803108ca13bc6648a370b261aba685c4590ade5222680d1510dca10ba67ac6dd274933ce2ce860899b30a8416a953099a70dcc09b4ccd905257e2664c6d70daa1102653c45f17293296ba49586993f1b742ac84e6992f123c2744c8185422932621cc0918161d7c5db4c3d8cfe521a614c5b92c6d3096414924898434584aa14c1786ee0dcc0cc4c15a82e4dea607c4eb0af6322428b4a578572078452b91fa97b310c42d9951f182d2f4e1ca839d04452f1e3618368972b090c0118940971f1174b9e4b8d806605d4a09916c971752649084b0f87020dcc13249cb9336272c1404b0b88020a7c18c4add8586024a55ac11b09d12ace27b814e95531554aca4a9f891e569a54dc17709e221ac558819895330adc9a491ea951300c49264a83a89652e253ed459110d293e0ba816692f7293c51880c712f529de09d9504942f08b450b826494e70a947198289053e3e647e8803508da55347f14a6792ba52e2089c11102252986125954294bb55642298f9294af4c7c1124a518dba2f72526c66104965502524c4532791285e1b982fa94072c6c93e8ac68b77014c2dd844493e716cc16b887a93af0af4acf49ad8b6621ce16b8872931312b42ab852c92bb) (ReplayFast.packedGroup 6 0x17e49958e2d25f215bca668a991c6d25e64bc83252e092eee2388bba9f1b3f5c66a8fe0977711bc5dd4e27854654c25ddc3251c663e341928e270cf238b46f98049175b33549c38e30974f0124a9f49bd937a2eec26884d9175a470c5d34f8d864a38d4713844f2ab237ca7c5d2a5067d3b36aa58fe69d8f0b749574873851a21ca761c289056e33147124ebf85264b0a75ec73124b93ae666285c903ed333eb698cc4998f452c41592db2c7e501a47cc65f10b917a667f8654864b17a4192971e8bd30c94b2d802b0bd223e265ec5c9280d23e6b678cbd11f132fe11e81f8997b5804192965b00564874b20846d2f4e3e922f4d3e911f10c96192809f12f217a4641d6c32e6924ee0bc80bb28f119ce15a97a08bd30c9404f965a864b0c947d68ebd2e9202acac48fb1197a00ac1358f8d0bd229747ce45e9889a012414981dd27da3ee461c8fb50aae4cf4678882d030a44eca0095fc864b5d2405583251f8a3efc75f8cbf005609ac7c7867908b2091414f85e91f8e30e47e18557090220fc407831706360b542008f9f1f920af463a45e9997e09ac7c7829f048a19e475f82db0bce24ec18b80090002342c40492d11f921fb47cf871903f60af42fc93ca864b5d24055802b064a17a464192a30ce629ce15c954c8ce702ac3398679009229cc6638cd508de03d46678fa91fd20b54986827109d654e41d480bb02f2054a641c0ab2e920c942f486730092320c2ff9379198e19e466a846f1fd133562268557287e4cf2663c46f1fb5320e01582c92a992c66b3b88388ce700ac2f98673058a4bbc9b34673987219cc52ec2bd2a9919ce339829f089e091433c80492a7a0b547d18fa70aae50fca5346739f163e4c7cb930d089a59b22f4c3252e925ebc761844d190630e41358ec71d725cf42ab8679048a120441c883f106e1fb4407882b06364cf4200800900023b340fb8c750e3219f41e783cd011229b2192d749015600ac58c83250ce629cc2f482b90d0e5cc49ac8a5c8bd302acba48b19064a19cc5398ff10bd229762378fec8ce700ac15e85f92b7617aca3592f906da19cc14f8a5d0bd309142f44a5d853e3f7479a844d2f5119ce52e8f9a864b2c64ba482f7198e19cc53997ab05aa4c343e287cb2276203c18c868715e2022451083bb25960c947f64cc7af465ec41358cd52f12331abd8d30d0f8e20643e2913b05aa5ca44908f9a96332c64bd7c46f1d915eb603a91fa963302acba48ecb2f5a3aec641802b04d60af42fc95bb25da547c58c57ad8cce320c146846f1d9209ac4f98eb8ae935904ba488f8af5711bc7d4574981565d24b67844f2c0217cc236802b2f4e3e9415e8a4f2b764be479885eb1f2a0db414f97a9848a0d7457bcaf700ea29fabd3c67900920b54986828d2a7a1f1411e8245227609bc7ca81db058a321249dc2db107e203cbd28f9f2b7617ac7c7829f12755e9614687a0ac0311b476247a1907220dc89d91192256002489a42f18be619f4bbf42ef963602245254113a32e0784b0082ef05e21e840895749ad9e11b4ba44b199d963ae4b9e85b3089e091458c807515155d2676297491fc95e8e75d8fab1f3e5d262279558ae7b0a7c75c57038b3a0914b9e56778fa21fb4969565b92f25c0a7e0c7d3000525e6237897894131b54b3b4979ae9225e4ba4965b14123f0423884511be64df48a687ad1c6a20ac2f9867f293e4d1c23e8e31095a38b212dc73104b55adeb5b8e2eae93596c5048fc100ae5d24a12859b2f464df43d787ed2f420a2415a8c0d1f515e8eb618a08af4300dcaa6579185264fb2ba4d65b14123f0422880f508da23e4ba48ccb05864c149be8c150f5a3b147f0882b294e3f5abc3c525293d5e161498cc4acb711bcbc2965b00ae4c8c4bc4d5188c63542bc2ca092cb600f4bc282bf2a9a23e2bc2d65b00ae4c8abafc2dd1f49596eb2d8a0908da11bc7ca96c31f315d3e71293f71be5596e2388e229fbf0b74211425b8086446441580972c7e096a504ca091fbe56262378fb6a8db13b424c8b6aa83b13aca364fdf88e22824b898fc10086015c7ef958904965094419859b0f4e50727f8c46f1f313f7e7e0965b1412015c07a846f199e3fb42318fdb1aa247b4799974b1fd1328ea3584a1030250ac9184a09acb63f046518a09008611449be914d0f5a3ee44158c391f6a4cf47d84a099946596c7e0845100ae11c4896824322c220ec5048fdf1c6a19e42f980ad09023fc471b867d18ea239c93e88869fe315bc7164fdf972a37ca504c6792cb63f042288ca3225a1eb4415949f0f6a203c1218057141217cc7968fdf0cfa31d4443828908c6280a7efcc391fbd3cb614f8a8f88020c6a504cca31f8244b4b2d87b5101e1ebc3f6824300ae45340f6829f063610047f88719284a166c0fc8261079e0f345048a8e9947596c651974f197a09ac7c64ca3acb63f040218ca308e2388c2d492311c1638b4659974b0f5a38c488c8c391c6a44dc6f94ca3acb63f0402b932301ea328c05e80431e5a3e5c61c8f9b2ebe1eb488c91371d713cb607a8ca32e963e4a65bc5a90c49328e65b82c504d651ac6514cb7996e3714796575f9f2632cc796565bacb623e623688f8abb70ae4aed46738ce6199c7f6574f88e2389ab2dd65b2e9b11b42388e2eacb711b4ba680571f82596c01b845101ea332c7d9912d0f5a))))) (q (q (q (ReplayFast.packedGroup 6 0x5f96125856d270e56ec2368f491ff641ac010912d162a1eb48b0882b107652942929488aeff1edcb9081710f6e00dcadd97e508da5dfabf3c24525a55efe010912d04860d74bdf87af00164a12bf2c46d1b7d5f8e1ae96c92fc3002c0fe57df8dba2462beec7ed19895f6e32f97caafb30a5c2ce8cc4afaf352ca4957d58cbe3ca2be9c65f09015f462189283284a166c0bf936d05124a2c2b697d11e6e3d6cb12978f1e855f469418d8b28c6364abe7c03726ce4c542d482c504d6144428a92ed0da21b4ca9986250be61e4c34557058ae23f9e7f38eaf90821fa48ec4ea78cf23a9c12297051d5d5f362d98872af9716cc5dd57c9906e498299fd33f0f695f1e84e9169200d5f0e146802103ba5f0abe2c36d14fd5edebdb932eaf7f090c896829f2f7d19ae335865f21514b4e0148169053e0d741c9829f06ba4b4abe1c243225a0d74acc57c18d8e5412bdfc35d2cee1ebaa2ac02928a95ef604e9168a69f3dfc9f58d90a10721ac92d80b309e251ac0c0916300664a0ca8881af036e03bc28d94af05724aa4841934e8adb5d4c2b657bb88625c8abdad7b522c55ee60559162af6f10c423157b5a3da01cc6515783a71e157c88c9782af673b749198eeea4d306049b3916323da12849188dc500e603cc1bc95ca985f06040198add185e37127c6d30d05aa1f2c40792688adb113c7c6856d08da5ecc7d3d3eb1f4d5ece7c6846d1f4e15b4a268b8caf4f203ca38562580865e9cb42524f8cf2589433c8ffb1b6a551c021924f2d0915b62368f8d1f4e3be433c84312b4a3b64122856d18de0c9478c9705ae0a551a2b6c4312b4a3b6477c829f252a360c2b6859b00865a1477597a78f5e4ee63f68c0c9f1b3e349dc942182ea31929dcc46f1f1a5e9c2368033086240cc0ba936d2a56106414492951bc641b42cd8f8f849250827c6c17508da5e9c0ef846f08da5e9c7c7936d051248ccbd4804920da4c3416a87cb2a7a09c4407824b07520c646f193b907fe31bc27b8f8c9f1f05d47c757b1848a40ae41f8fc9901e551a7c7c46d2f4e077c23697a72f6210c4637832526da0a24bd997a92ab240ac8a3968b1f1e17fc2378fc8af675ea40ef804908de40cc83682452a7d5ec60ba846d2f4e45dc05581df08de5564bd3846d1bc6440cba7945f29125ebe87e855721dd5ea6335867921395e9e01997a702ea2b72bd3c4312f4e56969b39169058a16a49979315252a01d4ad257a782ea5e9a815c7cb2232203c41b8fe72f5640aabd3c46d2f4e10c463783252f520124019936d2b760a24bd790072086424442e8cd5213e4e1c84d57af88da5564bd791472d164c347c7938720d55ebe3e5880f24d20b547fd97ab848a551abd4c65f0cf219d484f90911cda5ae4178909aaf4f11b421882610ada45bc94a859b2f5205ec055915d0512185cbd3867911cd5ea621892950b3611b48b7856d04c24db414486172f4e19e42318ac6af4f401c6df904328430774a10456d806656ec2b6921caf474684079577f9b4e30ac6da566dacda4c32ba7c837107644648b0911d261a44b4169906d245e40caba6c5630aa23c6aba4d5110255081e23e8206ae7b11b4790573588da401ab8fc46d20dd5c4e236909eae0b48247f356cf88de3bf2b4bd11910564e8488e94070b160b4c2d791178d02445ab2dc6d301664e8cb3756418b16106c89f892cac7f44fc51e56218ae24762b00c13b234156260b183ff24a954e623690eeaa633114b5c8c6ca8f31624453542f9bea5ae47224629ad16446441b8628a80321ac70f53e98aea157c74f53cb82323aba9dac15b06ba0db4514535981565de2977c5f3110d4b6e0ad9248834b056c0d252cb866a0cc44d9462b809218ac01b954d05120ad49f68db6a54b056cb4b462b809211445ca80230c56425401b92a51ef20464a8381790832419a952c18128d61064833828927d918ae2289375289618aa949c1810942598a92ec463114548361ff84812486580a8ecc3ff2c054646b628078a27f0ffc2018e6c8c231844a12480390064a4a892c7af03ba0d7494250a1a28e44740c282d302aa00649064365872a0d927f8c10326d923461b688d11efa0d7448b8b01011228c2086c029053e04327f3c44d2c313f26024938f225e43f2615c04918553f1e0058cb89f8b02cc7e1cab1276904360ad810c8c5711443154fbf809220dc41d911922c24e3c8a3937121fa0614a338f7e9f6b44dc16d91909f6311bc6f14fadaa0a42848ec4fa788de3c8243ec011285d18ae2b8887d0c561202763c47d29323b1a314c18b09021f1c3e4881910aa14bc31494068c5718ac3d64fa3906e12027cfc023276d3e6e1ae84911f353e761ae80029f37046c0014f9783ee0f041394f938bf20af430f4f8faf0243fa763c47d297e3b0e89f846a9c530a7c1ae870b07c5248615b8620864b0c944908e289c4700c412b8c4a975b1a0c3478bad14fb108453e4bbb80923b1a5d6c68312f358848f3492197760c944bc8bad08e22482625c2c1262a16a424c94590c461c4cb07492192424c0cb894bad92f20c945dd8471189638b4b898e231be65d3409685f30cfe113cba680491c162eb433a8e37110e5dfc63a859b1c623b0c89294a6989711c4490c031189638d46f985b31242197c2278833106a206443c87cd107611bcba686332e9e120471982d3056e) (q (ReplayFast.packedGroup 6 0x18462788179006e56ec9b691770c2202ac2358f7d08fd3d2e33c808d04b64e1c0bc9367009213c42b68431006e45dc9b696632b760a2424f836d05de4a0c192978307fe3d2c7bc930c9e9741947a58fa78ae24832177c289284a118c30b861b05de32c65b383db17bd1a7e2ae8480811b096c0bc869f246611bc6589047011a42a433597ca811b11bc658869f0862096c0469283064a34645669095281e428a658c25b0d3e11bc0bc92330862023494183250ada19e4aac8cb105ee1a1c7c3907502b60b545104cb18ada096c0bc808d250610c4192869f246611bc65880492f0619e412d8179246610c49418325159a3e9a658c3ff070a0e246818cb12a660bcc16a815b14352b369518179246626dc2788acc9f4f41c487a930d289e58627bcc7cb05aa4712566d39f1a9624ea34fc46f04b602349418431064a05e4015809300921a7c84a8571281e428c29190a90cd6263ea1f92b08d3f096c046846f250610c40bc802b01260a2419280490cf25564bc1869f207243e4468c24511a11a7e33c817901260a2434f82450592501487a88d1a8e24824b0c469fa06e148ea0282c8811b15b412d81790a4648cc01a8093051211bc46884f1011a02aca8880490862509410784631efa3de425e86790d3e377c66a8de88d3f19e4010824b162a2e9c55f969f0a4a41c2291c46f0092096c0bc843122ee5094055846329464b542c885232fa2402c6e08f79229a4de485445238862096ca12817909e2118ca5192d50d3e54448e1849f26da0a2413089b70ada265c33c969f14062afc34386391aa22b344c7852306da52d481b4f7da23e15f40c8949b02164e8c2a24f799b824254ba590a2931f3cfc6c98f5b1ef23e14966912c869f447c9bc857d0322042c8f2425b869e096c3d2898e973707848cb926502820eb400d804d05f5263e12d846f08da0d3c2b684310f6e0c947be8f210b520b148b4932f26ce17ac03a8b9b1dd63be47588f19043e0a341ff811b1756263a7bec431089e096c3db8325069e11b42b680491efa16a498a82c522d24cbc9b385eb00ea055c09d821f26621b241b484a706ee0dcc27c83b502aa06140cc8095270e1f1c3e491ef1032486ca9695bf21e13df60248431089e096c3db832508de11b484e97a91efa5e0c1ff90fd280a41b498682d5051a554212dc431069e3e9c17e832508de11b42b6825b1b063c84758930327b23c8a12dc34f08624c8c0248431069e113c7d382fd064a11bc236856d1efe378c7be802126e23efc08c87ad24c25d44882825b21f93e9e227846f08da0d3c2b684311f4e444419295db26463dfc6f1909d2f5241b4021937104960a34bd387b4a22305c49b38f209f4f0d3c237846d03da3e9c0b880ab22d25f1c8ae8de32f520a2415c824b174e44427d3d36726da48cc6f1909d2f520a24836824b174d379e16a842291a3364c7ad8f4d049619e45d3425b8d02096a1a7c44f11a211b49278fa7249e379c23688d10ada10c47588d8308de4df48a682491e421ebc79182c30fa21fb4982859b00524c049b6832502ae0d74bf0834ea49f23442368de70ada10c47588ef9005219e41228037249e360c3db8325053e0d74aa3815b24a720243f683932ced493e01b856d1d6211bc790829f2f865efc9948eea9bcf11b44688ed8954705c4ac948d188de10c4b3d8325009215b401b846d154623447be924f27d60b0c56e8157269e494c6f2865f2a5a16cc1ae979110324abc6da883b05a617e4995926125f233fc6f3836d0d062dda929c02900925a8c08c82490f5e0d743e887ed24a6000c005848f2d1a07f29a7cf81229a4d3a927c4312cf60c94237846d11a23df4551856d23de493cb27909f0cbe54b440c883b2c7a1202b27c0372ab209146158de520de0af42fc921d25f20a7c1ae836d15ed493e2b684312cf611b446891ef064a11bc7be8aa3006e015c9ec96a3049202ac84f87b5243a203c92751ef9eae55647c04f7d8ada10c48818f7f2c9e556432f93d9213a2eec6f193dd20d92346551846d006e11bc218967b064a01242b6971f11a23df47bf90fd005250141ae906d03ba0a4c877857115ea498424091050cae1cc466387eb2da632e2119c23323dd2bd61ae802915e94fee01496a3049256627bed38727d60b0c56e93051efa37840ab859b00520d7465ed6a3023209243d792530fda5f8257ac839106e1fb441581f7197a32e2468c03708620c942b69729270e17cc7be909b0cf230ac83582bd25f20ffc14f835d06da2bd49fd88d0ae53427487e8c2b280a41b2b8fcaa308da11bc218967b064a01240c5968b0abe503cbc187c50f8e1f2488c913b22c2206442a88372d0a501c29784810b5e1c9c32b864d05a64244174971f27d65ca46da571fae5241b2551c46d08de10c4b3d83250ada40cc79e8aa320624e1c81a955927b2401c9f58da6954715b479e846f206610c4b3d832500925a2cbc187c7200e45849f58aa31b4d5c4e8059387201159ee0b895932cf542861d990a0acf711bc0b8967b2efe5c7cb89914d2e695c7e2b69559049619e401b936d05122e9cb8f95bb20723e1c88181692f7d59ee0b8977f006e4db4144967b2a6e015c0b880490ada56ec236900720863d5c8b78023224a5a12b3dc56d049619e45d397e508da41b47bf90332e9e5014010912d291243f458a967b0f59) (ReplayFast.packedGroup 6 0x381c2d98efb0062380c27591410afa37c41ae8f4b0d1e10bc704868b1a02547cbcc4f4b893e0db44898e090d1615bc5b84eb38cbe19e47354ba788e226260468dfe8c2b11b430a462b88fa152c23486548c2b11c4227808d08622e9c759846f1ae63a5470280490c2a197c33a8ea11d463af474d862b2d7220c419288551312028c78dc4130b0205ccb024ebd904e50740c284a92d7e451a30ac471011a3814024844f0862335474d84eb0c2a3a8423e8ebd090220fc41b8857223220ac9d09147294a15f42bd818509520c94751854b0dba1c9c20187709d7b15bc2b88ea3064a1a040518ebc8c2b02342388e050092335474d84eb089e10c42d9952d106620d440c88790f9a20ec3198631228e12041698727030a15342b785710a8a3a8c19292c70146104ca8b90fb15c253b428b86a90c29091e12386df0be12e9e238808d29b611c4046846f1d2a11c40468eb308de35cc33c8f1b174e274c2ff93791d3633540248e04974f11c404682450cf207ec74d847d09d6486472c8ba71c0907ee227855719aa12b42408009000220e441b883b0fda20ac41781fb0866166c2e3961b29d93c6e238844f011a11bc7508effaab2381277dc44f0aae50fc9b04eb388e23aca5e7c0a3179d3bc60b98f7c8dfb17cc33f82e9056e578cacf8c3d18ea1afc67f81e90df93b8638c85812bd20c9ca2d86209dbf12649ed872d0f1e1e54208c4110dd13af620985811d7a1cc4167948f28a11d062d2859f2e891bf617494271d8e5192203c67f05d20adc93d9427068a33fc20384130ff6193423e86fd0e813b6e6598e409d9f023475bc46d1d2d3ace04694c89d4f11bc7504a2789e252bc2878a269b1344644159787228d35460468cb188da38024e2c08d1389324e05794a898ff012422694a7105a33c4a2a817326953106278818504e60ea40a84bcf82fa1034970473986ba059400143af8e720eba599c5810e32250cac584b709da145a381c4ad12890ebe1d7870296331b242534acd8e2a18724e2c46f1c09244e0b9935c91a302eca54462b9d1a4cf474d462982e6498a308c185258916462f989128adb13ec85042ef88da399212dc41900264b62046c08d04b600dc177834f857e5532177c25b011a00dc218928b064a021413f844f09e205e49fc954d2d8654ac20c832d066a509484c846f08c6528c599849f25aa16442c7846b0b9a1ba41b983b52bfa305c6a8853b179e15c481690f90c563c72046c44f04b605e4308802b01260d3c04682ef1dfe15b47548c8b08624a0c19289b709e25b3c9b396631da2127ca2c865f06da11ac1ae815b08fe3efc518461184b60d3c177808d08621844b67434f85de15b4046825b069e3aa42189283064a05e42788ef708de3bf49b393872cc63b4477d849f2b1612b49da4523800e5b221a7c25b02f245dc177808d0ada02ac2188ea91afa3bdc1a7974b1df50bbe12d817926da00dc177808d09e215b4218852326ce598cadd8611093e4a0c1b683251d4e271433c815b11a25f3479386291dbd23467768ecf0c533efc804452384b605e4177808d0a4618a40f6867908de5eccbe68f288c5310c412d9283064a05e49b682890cf211bc76e88d11e39148e12d817922ee02342b684310156148c9198f7d1881148e17784310cf21a1c1308463158e11bc4cb42ef811a096c0bc856d08620bbc94183250a464d9c314867916323e9c6498acd1e352c6663f8acd1d6518a62af948910821fa4314846f23b23c72291c43104b60bbc9418325011a15b433c8523270e3a9c4e28fa71e35271633c855f1b121204bd88ed68a4710c4046825b05de4a0c192817926da0a242b689c5163211bc2918f24963319e42af8481107220dc41d87ed105620bc314846f1e3a3b74777811b095a091401484332dea139a4e2c43104b64a0c33c832502f24db4144803709e215b495494051d4e02dc4e2814f015e32c476d8f1b048a0d740ad8b192c3132c633c855f090236246588f1c9b1319e42af920c996320fc40788390fda21a4b818ed685df096c0bc9177006e0234278856d19624d9cadd80ab26ba0bbc33d8ee11de23adcbe18d8885df15b412d817919624d9c2789663093e0db4218936d05de45da658c25b02f245dc055843104b60d3c046856d188318a4620846f1e4931062378f1d2e963612314c46f1d6902366208f4b04b605e4046936709e215b4218803726da598c30895bb0512127c941836d064a18a46588f5502b63efc7ac86752d3a39b27accf5920130d745184fbf8d161864a1b4f599fe65f2c8064f559e6e3d7447c8f429963429480488f9208918a62af940f0c52425a620cf4b011a096c658802b02f23104144936708624a0c19295bb270e17cc30284f10ada598c24f836d1f7e195c33a8e6d110e166c2108f552e264a947ac4f5580924e3ca0787c520823d54bee90049f7f3d2c046825b196200ac0bc8c4105124d9c2189283064a56ec9c38605009215b47df85392e263d6484981dd0ae22bd42404539a71e157c29c4cb19e96096c0bc808d26ce13c42b6843122ee4db4b3180ab093e4d741b68e6d0cea0984a1286e508c6185c30d8cb104553efe8228cd520813d3e12595d49e973d2c12d8179011a4d9c2b68431006e4db4add82890c224a0c19286792ab23d3c9868ba72232091441b9619205d3d3e8348fa71e9d))) (q (ReplayFast.packedGroup 6 0x2a642b78d7681030034238808d1ab9003630a81fb01020034238844f011a10c401882471cca0f9474b867f092619d474c82f11d26155c25694a72d7220c441a832519e221543e680a3030a14ac88e872705a61934a1492bf08ca4b5c8de92c50a635d8c21744938be60124238844f011a335474982f108fa3a649a3856f1f450f96238844f011a10c42d9865f2a5a2eec41988191caa21e441d8633056e17e424082d3050215bc2b88cff1d320c9434180a32b81091e0188471011a003463580490c0a00742278679048a5e2466a8e971d2617cc1788e99246e30542b786dd1a1610bc41f88371076123c37287a7223220bc27185ef228e447425485af030a0b4c31585311eb201d456b400d848e30e4227843109260c94a078b33048e0f9433a867f0c0a007437e8471011a3a7c977859b0b4a167c006812d1c350036227940f08e2023472b81dd052654c4024811b197200343f580af2232331c8a393a3030a59ba249cb33048e0f9433a8605003a11c40468493187200c433f8c6d1d3e1c6417184130b025dec03d449387ca19d459982470862181400e86fd08e2113c04685210aae12b4a538945105a3974678913b02e60a4c0ee8c4087cb2ccc123867f0be610c4302801d0dfa0124238844f011a33541f283250ae2120441b934708fa395c096829303ba2bd470d43e5806219fc0518939187231b41718d01253a3a7a171c71925de16045f442479666181400e8471089e023421882470cae197c33a8c791d4a0b8c1928571281e3a742bd868f093e1284a2c8e1f110e0db4210835d16c50b8e38c80a31dc2104c2c082b7232a1e543cc8e1f274655ac1ae890d12360ef4487424796660bfc0248605003a11c4227808d086233540188bad09d624541928571090220e441f883710761e9c88c882b105e451c88e80452a5a5294a03818507ca50041a58c7918ee12a425585b10b6a046c6338ea52826123c249842f0b36091c171881b28aa1a4405786ed2891319e341857b17a2276c0398c66922b012466a8031175a181400e8471089e023405191410afa319c6808f591d4a5e4448a4f598ade557a48ac44f0c0a00746338471011a10c42d9952d106620d440c88790f9a20ec3198631228e12041698727030a15bc90b8e211cba119c1ae82b726564be467f836d1229319e34187190d1e24e41938a7c975b11c4227808d086211fc74e8c6d0b6654b45dd88331cae21e431982b70bf247ac16992f9299a4caa599c605003a11c4227808d08622ccc32b865f0cf219d462b8e6b1cda0bc49778e670b4a167cb5c882912260c92599c04908e202342188cd516662eb41928c67089e3cb62b88e8baf6212025d6c04919aa11c40468bad18cf30e47334bad80923354238844f011a2eb461c82451d3e342c41f880f1e592eb633e82f10e324bbc2c085a509e245ec28b8e1b06da1084b884b3388e2113c046843100622ccc1928571090220fc41b880f105654b4bd58e6a9667012466a8471089e0234599868b1a022eb42b786dd0902300441b857d2232399c89a8e9c975b3a94bc48e6c9667012466a8471011a1c642c08bad16663a725d6c5810e325e247338b3382e6444a040c471011a3a2430a81fb16662eb42188081064a19d432f86570c0a0074238808d1d1e1bf47298e8b1d220774149968b25de1f142cd87ed227609cc65c83a92776385a040c471011a3a2404684711666197c33a8e8f0cae1854302801d175a028c6338e910e324bbc20985810b4a167c3cc89cf1052455404084210a2d2eb633c8471011a398a599c1fb00921854227843116662eb433f8f59064a14e4745c5f308e2113c0468e8b05e211f474893472f913d665d68471011a3a24238808d18723a2c33f844f014624e4218840708e2023472981dd05263d542408af5025a385a7aacc670c0a00742a6855d1d221c649778be98b4a167c2108be8975b0124238844f011a10c45d683250a723d2c7444bad811a11c47318e8908e202345d68f4b98723a2a5d6c24508e2113c0468bad090220fc40784f102e64d7414f8a8f1d212eb62a6855d1d2219f438c92ef09e2145c2d2917b08420db4b888e16966707ec30a8605003a11c4227808d08623a3c2d9952d2ab22eec41988351032398c43c87cd107618cc318914709020b4c2938b33064a49847448c671d162eb47484b339d12028c0188e531d160adc2fc932b22824be467f8e1706da0d7448a41fb8c2a181400e8471089e02342188ba71e9638040fd86570cbe19d47038e090dfa1c6463a92ef1bee303c144859b03ba380c2ab84ad128a0c940968df100520d7465c811b02b61fac3f8882b0faa5a524a2c0a3166507ee30a8605003a11c404684311eb217cc33f86fd1bee0a4c4a280a3064a3d542278571090220dc41588390fda0a4c0468471095a07ec219812d0b9233146f84945811a11c4018843126f2380c66a84ad03f600fc4a2823d23213d66018808d08e23114302801d089e10c470385b31df6380c5d68e090ade1b74240883f106e20ec3d3882b105e4a342f792b10b3608f401f94ed2462123c6f89413022a046c03c80a306493d2e238808d1e9619e46fc4f4b889e10c47a583250ae2120441f880f08e20234bd58df89e9711c40468df9048a3d2c238808d1c020a7c238808d03f63d5661c8e029e9711c404684311c02) (q (ReplayFast.packedGroup 6 0x24560468e0288a30234b9689611aa2113c006808d08da3a5c2d9865f2ab211445dd89151ade39542d4929092c30234b968d5100920f94227800d011a11b45b18e652f063a4c1788e9924c220dc88c911d261a2582599c463015a24e226acc7b04490f962378b33009213542188325011a113c5d683e5174e2fa474d847d09d615f48a093a11c3a1eb46598e8c97d302342188bad07ca2e9c02b8e8d2e465d2c70e43e5811a0034218832509aa0f942278bad16664c0c6b98e8d007a028c5f48e9b0afa3af47518d011eb12fa6046800d08620c9426a83e52606113c5d68d7301463a34599804919aa155c33a8cf11e363a8a5d6c08d2e5a2e9e1f284d516c74c0c0064b33801a13541f2930316c5262633e92ee87cb11bc1f2444da54600f4217963728ad0f965998989009213542188325011a00741f2844d174e39a433c8cd51d3611f4275857d1d7a4e8475188371a152e9e226898900922ccc26a8431064a0034046932f174e315c1718e6d0c5619d441b8cd52b46399a5d3c44d00921354046867919aa2e9c41b8d0b175a31f41788c6c975b003499784d508620c9404682e3270e3a7a171c67d05c52e9e26a8431064a00340469119105644748a3930d294a0b4c0c284a9232e4a2472b43e59666262400684d5011a3a34731932f089e2e9c88c883729123d2c30a83e51ea92e9e006808d223a4c3416991971ca52626237898896c7023470249899312113459984d508620c94006808d1c0a16a498a8c391c06155c6fc9489106e20ec415882f091e11342188521095a155cac5843309c6171c36e8bef0b023822599c08d09aa35442368e651d125cb404680490cf233549c38e92933700843e3916124bd25868d98e5492374e8c42541138576044a26ac08d12363a9c48d843109aa0c921a1d67d068513562378b330a4e028c32f85b3089e003404684311c0a54b45dd8833103239643d3883b25220acc240859b2a3e2584746928d0842135449f452788de197c2d9844f001a02346b98e052b0e2eec41a88191cb2549c95687cd10760acc39382d3228e12044cd81850a4e153423384690a8e3a6a599c08d089e11bc55aceff1cd1246e2188325011a246c55a8e0695eb126498a4ab5811a31e4302801d001a10c47678ab515af388c9914ab59d9e02340248c790c0a007400684311d6616a498a94591d1e4cec66a82bb1de23a724e4ce4d1cc63f7c70849458ade382248dc431064a246c4a2895692c300bc0519731126d251600682c10c0a0074218803d264616a4b9880a304ae388c368894492af197c2d9844f0c0a0074006808d0b524c544ab8c571bf251645dd933b057639324abc00d262a16a432f85b3089e181400e808d2ab23114a2c933b057621cc6fb491b88620c94006932308620034017891b05825cc412b80a30b524e9cab589458b661ac44ab85df12c1246e48a800d011a4cbc225891a88a3010c228800d011a16cc32f846d255e380416982dd232e395248dd5591961245604682ee921f13ac97e481b802253ea2fbc5f728291a7e2fa96368b6b562c5f8400d811a11c4006972b086216d41928471011a003434f9387285e390234fc08d001a11c4724865f086216d4192844f1c8215c42408837105654b46fa45b588e20234006846d1c86113c2da8e491bea206c6b1869f0cae19d472582f11c8a313c62682e31c8247b4ba58e0c90370234238800d0b6a39242368e43189e313434f86570cf219d471d8e4b0ddb1c642c084130f2a1ccc01882e300f51a7e0468471001a37d42da8e4908da390c227869f1c8a11f4275857d05e24e8472588370c56390234fc08d08e200346fa804919aa39022dac471011a00342368e43089e16cc32f8df52a5a55645dd8833106a206471d8e3910f21f3441d86310c66451c24082d30a4e4cac7228019223d091e4c3807513910036238844f011a10c4006846f229a4df43d69161223220ac41d949f0952091c8a381850dda11b434f8ea11d363a5475e92890b691a7e23686ed0d3e00349be87ad2232091c88e82d30f5e113c41593910b5e1fb4237801d0046092402b8471011a10c440d85f30cfe193c23e8e930dfa395c0ee82932c4a07dc2cd835d252a386a40dc00d26fa113c8b0883b229a11c4046881b1d4a18ac747481b811a00349be914d08e21bb474e846d1d2e1a7c3d69119048e451c0c2844f1056527c25486830af61c648f286210c3a166c238800d08de45340468ea10d3e0a2415b96251cb51bb6006937d0f5a4464123911d05a6113c41593910b5e458441d846f229a11c4046843108da3e24b4586151b120c9424086571d1e3a342f9864f08ca3a244898e908db709840538492848f0034227937d0f5a20aca4f84a922c220ec238808d048e2e9c7c4846d0c56380c700941d1c111a7e227800d00ae10c42318249011a4cca348c0a711b918ae33a950c8c2b19d434f45b5864a4984751449388c623721f2c67d1d21091e006914d08e20234703400d88da0032113c491156907ee36f86db044d0206a6f915b2b522542006c61508e202340068d6f1ada02040fd8d75048e30e46b84247801a0234238843108c635bc8f68d5f010201246b686150aae5ae466a83250cf219d463f84f11ace35dc54c8d6483f711c4227808d0b66197ca9697891df62eec40c8d671ae2359441d84eb0902) (ReplayFast.packedGroup 6 0x114c006804926d61f1c40c933d270e43624cdc5f30b524c5493282bb0c3e188c37b867d25e91de699784d508c5140663d8501149e31ec01b8501243a56ec64b8b4b05fe1de4477c17101551de62f98037057a4be490e8aaf001a02743bc8245270e0db46338585053e0d744778afd08a631023bcc00d203e33847c8845312ae503c811450198f6325c5a582ff001a10c43bc899b22e231bc0bd846317c209845d3929526da27f430d8acb157214040e68ac09337266c00693871856331a4cdc00d203e3fdc7c8845307fe15da3bccc7b006e325c5a582ff001a266c006877907ca335600687b7270e319c01485d9198f415c7d0941120b5319e0068f6b1e5e50447b74779809217cc006901f18ce114c2d295050d82187433e877893372e9c4cd829f198e403c2ec80291b1d331e0068f471b6631dc3d7937c933701240068ff71b463cec4cd936a98cf1814ad88ce11fee255c9b590230f92486c3db8c671f21325e17f85f308624cbc2d4931518f645a416295a52b5e55bc33e8c7f015601d409d91a1043d31fe0b8936698f72d2c17f847505e1319e0c585552a15314e3f693ee989b3de49b54b4b8c0a044c00689c495ef1b745ee896300ea2b9a4e2c4751e1d203616a828b2a791de600690291fee10042bb45cf8ba617245a54577851a173a295c2f10225124e97a9314884b1de4a4242f1801a10c473082f1014e35ac22b824b084a5c941308492884b00347308d6b0496115c0538e7f1c2a0084a5c87af0f5a4464415911d261a501c1698e510b5e465c71f826111ba31dc1ae842511ae15dc35842f1801a39fc73085f315ee39f42298c4d138a39440358e3f048a1dcc743867d05e23a04a0794a7095a153c6788e2b1062061442a92c50a561194393932c8ee719dc200870b0aca1b74547880d0ee52716229800d00924dac2e787c710322712626c28d1ca201ac14f8e3e95ef00c40068e7f1cc2318c70a8c5318ce394426a8e3f048a2bdc7438c77105a313c00682f1189931de3e887ed25a52bde1228169151e10049138e2891df00c497c836d15ee23ba26ac0310b520aec0f084d524c9319e0188049001a4dac3e287d10fda319cbf38e3e98cf01249b587c710320034997844b1cfa173c4e2d4a7080227122ecc24500924dac16a87c50f8e1fb440c94412a7a1764b524c53806200347308c6305120a3414f8e511c7e078493285a909ab0eb426a4c4f88a639f2626ce81294e39f255ad1971ca1271674382f11d01173e024936b05aa32743e587c7101e206418c85cf280d1f863278d5505e5044e00681131e25101664b95048227271408982c326064db40ba8ab482272714089800d08623bd420280332b4a3b5412287e102f631bcadd8d81252a3b9c011937d0b3644823f0c00d08621014ad28ed500661f846c080ab252a4df490e859b0f5e4ee477347e1801a3bd421895a51daa0914786845306a245b47608f0f1e1a159c0b18089270e1614523807513fd10160068ef51e1e17cc75684051b020084125925f006e1ebc3da87d10fda203c9698a8f1daa3c5c16285a92eed10163db800d080a114c78644059d5a3c3c760815d1e1a124408d8567080a3c5c33e91d907fe1f84a0f87d10e0a000ca43835d058a3b52202c5670236057436e8405189a089a547c677151d313641787e295732ae456583d513f931066668fca97df44fcb258fae940f088c67f85ca9403281450085d7140d2fa647388e30bae23a25d3cba71b7a09146d148d9aa0a187436095a08a4f0f0c46c4113801a149c0898f130512271498093eb1719044e293800d02263c4a1f2c28d053e3fda089c2891bfa323477a8c8f0066024c04783e502f602ac14f81131da92e9e12582492005263e82c828d210d149e144800d0a4e263c7898ab5801a4c142cd89c526024fac7608ead1b023b5408c802126fa09243d787d10fda5f8a4e2c00d1bf9263e00693031e25149e293800d1dea003414f8ed492af4dec10384f3182a1abcbb19504922b0a2c6b24527801a0a246fe8f1326da17ac1f244519bee0a346fc43e59dea0a34773408d85663e2a035d32f03c20aec642806b2ac90036238808d12ae263c00684312646149a046c957011a0f940cd891508a203d4006843118f22b5c753498f88de255c0468451001a113c5d38049122a0f940cd80f5138a2ad474685710cbe263a55ac44f0b52388c94897db18a5271663c8e231d41255e237808d08a2113c48a89c512ae2ad24e2c915011a3acc4e24bad830a21aa5d3c46f08a2003448a83e5033603d40468431188a381c702937f1be237fc5d38ad71bf12e9e2b886671fcd2716228800d122a0f940468ea11cd64dfc70f97051d1d245648a89c5174e11bc1f2808d1d365ae47464ba788de2e9a5b5c4eb16d52e9e2278451138a3af4275800d254624541f2819b01ea02346388ea324c220dc41594a509522dae9cf8d4b16d5271648a89c496c71284414943d08d525862879314922b003498189150cea19e4228896100192456006930307ca113c48a80490a7202345b18e67033602a42f98451001a13c423583ff0b52262474f841b24c224bc41b86472232465c9868e5696c730e42284915801a4c0c006845126fe114400689150cf219d44b0ce6d0b52262248ac08d07ca11442278c39122a157c24088410fd237e46f891d91bfd)))) (q (q (ReplayFast.packedGroup 6 0x12b40188453048a13c40b9951126ba12f43488d01179a251c03a8ad28e6f0e5c06084e30262211415292b9001a05cc278935d0e6e220488c8859228e12b40c290231ede4394a54835d048a00c40b28a8f015e24aeb3b880891031ee440388811e763dd41228a8e8e6f407c7b590d7004e09140b28736910300940b2808690b320ac22994a48263138c1cb800d0262211442c8cc31d823f2c7e784d508a6529c7af8fa090b3211406084e302620214054800d0862216498a85a926fe562c4c486e50b122fbc20d95f1126222ec495892d25ca17ac264905690b300342188f0d1e224c542d484ad0ab6562c4c48589128504c62718397018200342f981311f220a947608fcb004e114c9bc8fcf294e20b43dd8087025a57c2098c00d108a216481181311da9216642284e3072e03040068027054221640248881271e1f143dd9446910301241508027001a43440968453048a319c0ac80870f821ee41ff835d101e1fcc415831b288607e242cc2a1004e3c34788812d0ab63ab40ac80870f7e214e90d91d8908b30e406046919e1a1b7478b45d9ab8e1f22271c00d0bb23ebc1cb80c1210a114c0188d0f01aa10c461c9089095a1a4442286db1ea613c40b9951126ba12f47368d010dba156464f84e30e83031452a46db806204a40be96a7094248c425b87408d234214229882b294a3bd22ecc00d0182421422985f326f24224a078ef4872f030400685d91b7a10c42f9932320060e5c3d6882b210a3e249bc90888bb317640f68085001a10c436d8dd104c22e9c23184530d211de61ae80872ace0f8a39bc087229e2a3a36dc5d903da0214218824304c2118c22b86908bb300342ec97b71b45192e08884bc8bb3030400684310be61764991901f1e765d2c9bc90228c2334c469686ae8bb35eec060452f8a5e4af22b6c0b302de4d420c9c193110114bea4c94688a57156c666440782ca4b9205fc24326d6563c3e380bf00b10bc62a98e8682271edc6fe40c18be6003421882f10182421c699867f080e374c021845702263db45a5852b20424df43d6852f223243649c786111f99044e00680c1080e374c089852b20424df43d787bb055605946834113801a03042038dd30042115c17890870cfe17cc30281131cfe15b4810824926fa1eb49a3847d21b2540498c8fcc8adb0b0c61e93050d7e008433f8d330be6560c2d08fcd1d8e0464ba890d8880f030400682f1210e3c3c69a84071eda4e1c86790d908a6529ca0788351f9a1f34051812902de451c2068d388a57003406082f12606421a203c00d01820bc48438f0f00924fac73f8431004a4c0c9c3902121b20aac2958fcd0146101c82c816506ba077404387c10f721fcc41585d9197114ae012815922364e3a1cbc00d26fa36f2060c475018104c67c89411203d0306060856d072e04c4295452fa52a167c01d85f308fa52fc325873728d24f4a098c4312e4a4e1c33f85f3001a04c498c8d6b1c7e115c9be86110f5904c65c68e2b1ad638fc740802308ae04c2295c43101820e5cb92929505e203542b6800d1a1e36f45d390030046115ca5c8b15182a1eb40c29089223256cc7d793df25890e5e060856d001a4e1c1cb93eb18c639f474084530a9e503c6788e2b030a028c094816f081a073a1cbc0c10ada0bc4302800d0a5642148448c6f08a6503c7d740c188ea03020fed0230db6416a060c56d0be600343bc867f2606216406093191c2a38fc6b5845726fa1eb49a3847d072e3a02060d3030cfe0124006938712ae00dc1618add260a30f40ab859b0e0a07f4060844b08ae10a46ea848f0aaa4e3c429850683fb00346cb8f2f1f2200849be824906ba1ebc3f681fd03b6077496c8fa081830124006898f13fa0d745608dd50aaa4f8c0c5938f0f8a1f1c3e4884f1032215428394070a5e03042d7872728aa5a043264ac1805232f24fecd8f1ede008c098498f9b463cecbc6902292af38546b58e2b2f1a3a0242cc00d08624fac42c8e2b0146101c7288c4f260600349f58e3f03ba385401493871d020d741498e7d294e12442a784ad105a20c43f6884903ee07fc2ef84e290b300349f593871d0221642568e7c8ef30bc42b68605001a3d4c29587791b7a115c4ab8faf02e200346de8021006e4d9c9b695bb20062e9c144903f224a4df24abc02102325d449c390888ef300343bc87b71f5d1de600693872112216425690848c2344649a3914708ca184236dc35d03ba33142ecd65f03ed15b63028475022514062f992f90c3e188c33e95a085e30bc42b68a4f001a14042b6899b204209142f982f1006e0af497c921d1a6a34cc5a5804905fe3db41b6829f06ba29fc1308075013a255c8af8fcd21b2166c9c7913303f115b6178800d0a022d2c024843120b215b4ad2902107ca09148078c9d1ba60ffc6378fcc8adb003482c803705fe17cc7b6898f0ada40842d49315058a55bcad7813b25f219f438f456d80521762178c00d0a0234d45a582ff0862433c22989fd20b21de4810824505e23db436d803b001a34d469980b3270e4364a53940f106a3f343e6816f025235648a3856d26a203bc24e9469030a0e547dd81e9039e2abe033956485e32d2c17f82f10a0200342188d35219e27f482c877920420a84013824508a601240b280870f821ee4407911910562a3c88e933d21be0b4c2c890d893fb) (q (ReplayFast.packedGroup 6 0x102452d8b7b8cf23d4242cc2e3137602fc1638b7b182a11c472f88591c261e6c59f8183141d2b864e88ae093774fac05f89bb16f639bc09696d89883310471e82991fe92f362388e3c96f702fc09689d0937702fc9f582e3182a31042f989bb1e0639bc7b090af1f7a57c409880870f7e44bc90d9793216526ee17180bf27d630542f9879b225e11b45f78325017e4fac33f85f3179a2fccbca858916f611c44dd8e70979b2dec2388e4f1ce6056c4c48bcd0b365e12620c2ab2d75305671e847120212fce2ba857121852fbe2388dfa979b1fc490d84711ce239d40c595be96f711c470942e38f6e0b8a5b7c35d2fbd2d7e2368f06969711b483d49fd88b218aa48cc2ab054a3b42402c67910090d1633f82e9056e0d12376c2ab054a4002060c35d02ca0302171c9fd263e27f401880bf0dda2d2c83b90111cde348c69290af0a460b8c7b090b91a0219dc36e879b06ba0594200891916f628cc19e8b5e969711c45a542e3931219f417185810e32169476f84289697181400e8c5b0a4621667098e7108b2397c71e8245053e0d7461c8e750aae522441c883f0fda203c0fc8a8f0b36262473d46ed93fa00c405f867f014601a44a1879b10b2404469290af1ec21bb41ae90b91a025f7a42cc4710cfe250c3cd803118b638f47098e710dda0d7468088591cf527f64fe8b4b08c2013cacd83e1240216ec2d28483094e2dbc094837104be5d725d7c9bf2eba097c1bb84b896df0f84acd8461009e48042cf847b19922e7424185bb006204ec094975d04be0ddc91b84b8969702fc5698ae1adb239ba569c0bf13a12b2e2388c5a95830a2ca9a4a2988c24b9c95985bb224d27f605f806913fa28a473780bf00d25b64514c46108f6332409349fd80d219fc05f85f313fa52fc09389d093fb11ec4e8c46d0efb11c473947338ace1df2204c35d110228c2176c2ed0e661024570498f875227424abc5f308fa43cc235494788ae35aa4a1c129246212840be87d92ae603ca39bc4bd0e6d22060ee829306ba00a466748598cea1b745bd4845897a1b7452a479b86da1b242d294ec8db7166cb6645e18e0a1c2ca608e868a47450436d440788e235721c9c62528ea51120d2c75314dd03061c980d081230af40b88090817f02fc0d2975b0181069605f93030182003405f867f0be64de40d28e811bfa101c0068e811c7e13c421881732a224d7474392b91cfa12f4bca8e1509c612b436e835d16dd07f62b095f2834b17cc9bc800d017e0bfc06a8431034a1bf4af685e103fa3c447608ed5004e021c3dc87bd105645843e9937d1b0204b47868ead095a114c08d852308691786af88397894251da0fec00d03fa1ee40438d07004e04c40968da283fb012400691191056451c0c2886b02620e5c04387c10fe607f49c78f911f420d740ee8cc503ee17242f084368aef13c4215842700221454a5743979e5e4e3c7b741a58be64de400680bf05fe035433f84310dfa57b41cb857702ca06922bbc00d1e2213c40b9935d2a2210c478684bd2f2a1a442568a54872f10c405f82ff01aa1bf4278817326ba54442f993790cfe00341cb81650aee1eb495c84bd2f2a3dac79d8f6f1eea12b436e937d128e028c6c745778092003488c9147030a21aca5481311e763d1c057879a872f00341cb87b9010e4ae40984397809213c40b9935d017e19fc21891191056451c88e818505a659a4a5496a1002219342d784370896340421592d70455069695c8eac8263009c0128f3a817f02fc09882c5006a55340604131a70e0304098937f017d04c6098800d072e38ac7408e61017e030470a8dfd00924e3c0c587c9243616a44c481a51d0d0e5e098800d1d0204c4060800d09e205cc9ae8e870262003405f8dfd009239842008e7d08a615dc99e8e51106a465c3e6946e817f02fc0604113a5ea5e8a05fc131001a02fc9c38ef51daa0e5c2788dfd02f24e1c7888ed51dea10c408984db1d823ab41ae83ff02b6138c5119251097a3c3439bc4ad1451138e1b686c90e3614721cbc00d1b023c4478680431f12115441a80832ee902fe098800d086217cc02480bf1cc2400c9bc9089072e36f40119085276e5d2c7d790831ea50e5e84492831f5e136c0c5938f1ea61f240ad921b2b7a421205fc131001a4e1c1cb80bf1baa408c8688e810046090c22a8179162a565c0c2905b23260044add40bf80920034271873709b602fa39bc049001a10c484180bfaf1e1cdc05f901e8e6f10c439b930d0f8e20645f094a68e6f00346d9974b1e8d02fe6e89057017e3daa271ce3f1ad639f4011824308aa3e2497894b8872f4e1c006839720463a0401581792b7630ac82d4397a70e00341cb840709b61cdc7c88f3b09c6407a39bc02b2a9a0a240bc95bb270e136c66a44e38ab64b6a203c00d1cfa50447154397801a1edc71f8e7d0f6e00340b984f126ba3a1c024829f08a60914547933d1056201a05fc023017d04c600684310182138c0988845072e13c40b9935d10b217cc278846b001a4c542d4932f26fe123c39b844b1102250c7b7840720b5250e024800d267a20c441a88490f9a4c3467a90609103415c2038f6a90b33c3478884ad1e223c3498a85a92b1626243728f170d2215642008947175e07345f947378be60aec8cb86470c3d0e5e422813109c60e5c060800d08621cdc7868f111daa) (ReplayFast.packedGroup 6 0x109423690c51e0e008c22e82492a024c641924445a70e11121e4c8e7151a2adc0448a0507820eec1e48aad157a558c57444458c56111421293650c0a007400984f903ce1bf433e808f0c2e457c2258deb057a195c1308599090220fc40788ef08da42b46c18ac11b6923be6df81691b1523664ab88d891cb53e4b4248e39fb215444a448d98c3e46acaf4462b8026111431582610cfa10949b284f909ee181400e808f0dfa186430b85992a0a09243f0c8bd0b06129c56c86c907b62a9a37ed15d11de4db22ccc6172a0a22f42c184a70d92166404489ff14b207d4515408fa6ca11ec2f98a4f02ea4b3c1a884a50dc2185caeb808f0b72005c64c408f806e13e427d84f71f5a02cca638ba9011e12ea315c4250c0a007422281e788f617cca5f936527c223647c981e70c55166648888e103ea252a0f3c47b0b7216640f387e0888b109423d85f30cfe0b0c222861e8ad71f1c8b09684888b17cca5f8605003a4f82212c445084a02fc808931f084a15ac222c425002602fc2228dc7004639bc12486fd20ee0a8447288e32161239605f8425088a11d473746fd884a004c05f84451b8e09240118d231cde11d485886fd1882238e7818dc708c62f848f694b91ec21ebc0b294d08bc349fc0434445a63e11122e2cc210f7911162128013088a2e9c13088e3084a398414f80131cfe029c46985f308f611ac6318c5f27c217842e2861911d514be297861c91c7004c21296fd0be611ec009844504c210945d380a708d613e427d8027055611d46998d351e1e421c9f085c50cfa437c547880910161eec8b08087297205942258fbb1ed9171647185f311ce2fa430e85c50d6e291c4724445888a0a242f9847b05fe035433f94bf27c24c12222c5f3225e109453a80131ad63a046fe82490082008c23d85f30cfe52fc17f80d527c21114af1844b1ca25404a5c8b1503ba38ac3d787ad030a1fb488c81f7012e0d741698e15123650a253ac42500265bf41558425049211ec23a8f0f14ea117c8674a75804e17cc33f94bf05fe0354a5c87af0f761fb489d808727c2578c82c81dd1f2d111623d85f3297e4f84235861d0856109c00786c1088a291e2dc95d68c574f8456695d6884b02fc212862b1799109600980bf084a18ac512c4711ad126ee671831a884b18ac2388023084a004c05f845d049237eca5c9161107626ec72f8261014e19e44738c390cfa39d430a8e7a937711c431580bf08ba37ec124802329721ebc3f684250c0a007400986fd1c9e31040ee8c0d03ee166c1ae92951c2523f65c78dff023a37c2315d31f084916462368da6884b10942388ad3002611b46b78e010b223a4c0208c6b08f6181400e85f308ba5a143d69161223220ec04b861505a63a6423593e10cfa530427d84f911f91646020845d2d0a1eb48b091191076025c16985911d1218ac74c49898aae3a224b6c0ad0b0e238247ec7150d5e16e432747fb8dba5e542c18c008ddb11d4843456bae2e38fa212c46d08e2390a1f9c67908b25862171ce7d0dba3a1a009c5f3002611ec02796f305c50e6e2b585711e310d160c5855f0a590cf608d84e485c70f84230846b19924f7a047c37726a1004e17180bf0736004c808808f27d60af405f9077048a42bc7de829f07fe0cf461c8c752166162420d924a867b02fc7de907707fe42bc6928d231e0642c42b387732172255c85985850679023e05f90af1f7a3c0c7378027011e41dc12282a1017e0ffc0af80870f821efc407921b151e0c4c85c82d30b2242cc0c5966a811f02fc69186fd2db1004e00982e3064a0e6c05f808f2002404cb3c8571291221043f4834523b2293c79c4345817e023c60a433d9622062c9358a74811f0b8c009839b017e0d1401582bd011e56ec1f98679057a0a7c19280bf067a30e463a841b17e644fc2c48b10867b0c94302801d017e0cf4212895708362fcc89f858b162110962368d28867b1614af08b2f0cfa0cf489f8b1087e705e45a5434585c60c9400980bf068a1bb414f8e5e868b531412284710cf239c42b8845919c651c2009c605003a0e6c05f867f27d61bf417482b7284e4cac0098cff0ff6193423e951507e62054212877b11fa0d141a0807100ea10a4ac584cf2db611d485d478780024b7220ac37508290e6e4dd82e3017e21641cd90111e0641dc8268fbd07fe091416a878706250e6e05f89bb0736216642c9001051a3fd242cc293053e40f21cdc0bf0be644bc171832513760e6c8008ed31fea405c33c86ab87fe0b540c59552873702fc42c82e3064a26ec1cd8ef31e0a102633c824508b240acb0c439b864a17cc89780bf081245b4b598175259e02cc2c295e100562bf422c86ab107e203c1cd816320f619e4bd5439b948e01cc03a842126a203bc1cd896c881317cc897879b081213c40bc9663064a02fc57e898902b63d447a28a251ec92bf683c904f217a289633c824505aa353a4c4c325017e15c422c898908361624b1f49898cfa26242108a2516f6292a204c3252bc2161405f840908b22bf2204c0bf08122bf623690ba88130c9405f86ab0812058c0ad8f628d5711b4a44907a881300ac05f8409011e2bf458b807506ba2a1c1228f5088130c9405f86ab0cfa21043f488390fda0c94204903d23b23d12355d641083644fc0448a3c881310243558911129e2dee1ae8b7a8813))) (q (ReplayFast.packedGroup 6 0x4f609e8213084a45642ed4237829e0544847881a827b0dec01c8213084a14bc23d85f300261c54a3d813d07e2075a09ec5f307ea04f40c89265290a08dc8df86508e2b00e410984250a5e07640e781910b0514be59f81830a5d1096009873b0eda1c5423d85f30cfa52fc00993bd11be1092462cb8716ba0f0c5df476d8be62f6a2b4c4751cc1050e2f9812302864a7a1fcca4514861d2452043f1a25e160a1d8c43b0a890c463b3876d17850c2e1858a3f140a0c1c510430b86220c2c18489fa862327dc1888a1a86fb34dc1be8c070ed22ed21bec7630ec21d6c5d940538e961d845db4039802600e42e8805286c322f411790f680a7014c009894900710336a0480cd19ae24c2029c37b07f219f4029801300720d84109838b28be0df21c5c1d113ca07621bec3f90cfa160a109c957042500e6009873b00a605bc01c421386f6029a084c55d0ad2084a01cc37b002600e448d805307f219f408480a728be5af41b1c58303a904261fc801306f6042458783f107d6087c05382f18c321222084c013021217cc1bd80391236036c02983f9050a04ae01c80b3258204aa101cc432c3a301c3a68bb2827f1b5caef40e3828a4a7a029c0130e76014a06dc47b0dc1014e1fc8285002600e41bd93bd08f617cc500836306c2036c0298265277e1b84aeb936481b70fe433e8a011116004c1b1837b015a106c1428039277a038c1c28b0f277e04fc52380db01da596cb3781230762477435793b105e104fe071838507f228040098363050a4ef42f983f106fa02ccaeb815281c7004c500803901c6080c8ef40e387f219f4500888b00260d841b1837b015a106c1428039277a11ec2f993bf027e1b8452c80db01c6596c960966f02460e2c43892ff05e3162c45e8a6312da39b2108c5df118904fe33e888b06f611ec2f98211027e11aa108c0130cfa0a149de847b0be61b841b08363015a106c01c80b32bae4b0409194af02a60bcc1c593a3032a161c5318e6d042225b404795ef05e125b62c380ad12da24b418688f294c759fca044a59ab0a0ed434a8a4781661e5a500c0130072246c1fc936506f60a1400993bd08f617cc3709315094a575a359d32f002503fe4cc8b0116722c9c35980fe92b710045d849578e76004a1dec3bd16ea2e4a1dec3bd079e0f0c5c243bd96aa0ef45ad494981da4c5249ac92f12621d3c49a45db97d25a1c2f285db12b5247611b82f30ca12436abd8b7d076e2e62244c91d09120ef41e7890c9237078415d822491b304fc9b2452f918623042ed88b087f3004c39d88df0a5d0fd61fc83f50ca114be23d85f3297e4ef429747db8d821f6a0b5c16b1cfe05a470a416b82d605947b647e18b52004a178ce7f05e23a023cbd5d7029d1afe398857f0f2d19fe66e918318021d4c5d84599940216642f28a628b3329ac2ed8a64888b3e0c71081691d310f1e2228af3078e2d841df8b888b2302eca0642afacb20abc8be8c1f0eb62f12282d4ff2a12488a222c3fb16b22bca212d5d7253d0df609f929e86f74c0c009408fa2023b32009c445017e023c212837b187242cc0098dc72022008c1248f0317c254047de946320ee565cbc7904c86f7111405f808f21620dec05f808f088a3c0c21282bd0026293c7b081690dfa023c22280bf084a293c7b085f3225e42cc0098dc70082096c0b88aa91f790dee22280bf011e42c48268f03088a004c05f808f1b8e010480882930492008c1bd90772b2e4dac40687c50fda5b421bdc445017e023c2f98425225e42cc80882930026371c01182c3260a30f41a8859b0d7e3d84a20836d02d20d743f58a0b223205c4ad98fbc811f4c7c04743559a9a37120f3d2f92f89023e222801306aa2e9c13081e7011e368a1aac4450026079c61a8c33084a4d9416193df2609079e2c884250026079c1a9c2bd0df9079e2228353084a3b54020859120061814ad88013174e3fdc1f282d52a7a195c0f34353888a004c2c88ba704c2023e21280130dfa0af41448445011e0d4c1aa837b06fa03542828d11191a33e4179803f193a2a4c1db8a90811f17cc23d842500261bf415e86e126ca13e427d84f727b6079c04795050cfa18643f085988c2b01045334591884a0bfc06a82c3260a11ec2f9867f297e4f7c9b244458b2202fc21284451872185480b80131b421174bad900104963b4c0209783064a05fc278908326ba3ce480e80210aba2a0ca7a46158b2210942228605003a004c05f975b0c2a30c46dd82450cf235fcbc78db1158250946e288090b36314c6c64615817e164421284451872008c009975b04c213c40bc824908ba185433c94250dfa598c30b8421158d185622e907d1de65404a5c832522c24d7441d86151cd916462f993ff088b02fc22285912ad91c0638083b48b23236422280130b212366212847b088a181400e85f3006e2364280846d19d64f8246cc425088a004c14482bd058611b4803916f1ff619e48878ed8811f023c0f3462b823201049f14445888a004c05f9609088a181400e8425017e17cc315847d040e11ac27988d908da34a483d8f07006e4f6c8af891b0a012446200867b137523662f9847d08d6081c33f82c3297e2362315c445084a004c05f862b1221246e15e844b2b2e4142488c02308da42b483d90c51e0e1174acb950120a20c9401b88ef82e256ea315c0bf088a) (q (ReplayFast.packedGroup 6 0x4c0c30280bf00720f9c06b80810f060fe499192310a2a143c8d6838b043e1864503438ba2ca106c1ce962d00ee0e2a1fcc0bf0072004c981932f0b524c54040860507ce035c4cd80e30c320dec09c8583117a4bd422286a311e6170403a8b2a86f716a401e9725235a087c112839d045e1ad458793a881c7266c98184930d461bc48b285c101c50c0630c9757236222248d0852e81034e1c04041e388fa17cc10f93bf04421b0c37081e30bee3b0a132c6970d461c7a117c37907120992040c039002608bc0409169265e01d499140818c0a02fc01c83e701ae08bc89487e1002617cc98a932f01024c8c389850d0a1e01d41fa83010da61134324846a8103004c11780bf00724cbc98a932300ea562c2c188bd010242ec23690ae845f1f8430280bf00720f9c06b80130be608bc30c821f262a321467f83f906f65694b0043f98e2648c42268379178d0dee0098605017e00e41f380d7045e18643f0803d277e087c445837b0a0211141fa86430b0622f48ba43f1805e222c3738fef074e01e2117c37b0fc2181405f803907ce035c00985f32ed20fd498a86e50d8200f41fc92310a1e281c5e38373290a19fc1f8822e87f31c7c2c188bd0de219fa1f8c67708022ee45de85df15790fae289858687cf0074691432b88e239c206bd38701ad037e40d80df16310c3e1928fbc81af035c33e85f30fc2187206bc0130be60c3c06b422fa0ee157483e40d78026035c15d8485084a00bc1f58039017e17cc1fa83f108364c542d4932f246234045d183f9082e17cc009861d083608bc8e681b90a12106c11b966907ce0caa1fcc02f06c6019c03a846509de206c3708f0108990fc624285f3017e004c01c83eb01ae0fc430e8425005e0fe498a849f1a0210fc06643f9817e00e41fc8417882e11c48598559215d0fe61f584850be602fc009803901ae0fc430e82bb051210940179315265e127c680807307f210fe36986430c7a58dc61243f980264cbc225923100724c5405485f30c3a195c05f820303861424235863f0c8e10fc20083f92a22149c7278e6f1bf639c44dd82d50b9e26f2293c16508e23d821f8c2190c2e10fc1fa867722a20abc40a8526845f0fc41174485802617cc18780130fc200e405f85f3090a4c5430e86e50b0622f41fa822f07e2349a242c3eb0026035c15d87e1084a02a498a932f00ea01cc3728583117a12148e581b50aea0424b5e8ba28aeb423ca7185330275121605f803900260fd43f085f30c3a080c36988150c7a18e4b1b86fb090a1abc36483bc8a67206c5f240d78fc2035a297c5f3123608948dd85e88a4f10044624445888a0a341528e4e888b397c14c903c81c7038c326443fa98a41da212c03908c61aca20bce750aba39ba1fad34921710fc6409863887d72f2400943638382073428d421ba7ca247201cd31f0071084e4ca9693163d023e047821304365ab47e740db9802036c601408b81160d8c3b1876912d10d8e498875b12650d86445915b043d0c16479830512010c46693808b0ec20c42187c5a92b5d023e04797371fa90c06936967f19761dac4b5421b8ac2154c7e642138aea552c2ae8fe08423252c4a885c7129906ae92081ab11ce0c0448342058436157cb1441d792c6259c3a4896483a33014601874d1761073e496894f0eae25520d8c7670eaa25aa0d5c30f060a235201cc0130b5200e20a4c24b0c2900e601c8013006a0b1423d8500828f11ec027813f005e01fc9008205022209620a1cd4508e231f201cc0130b5200e209ec0112c29038e1f482f281b71d24602403992ae109401c847b2932124c0094051926a01443b4875712d501464b1875312cd00e62f9803901c60dec212805122ce084c00985f301b6188a01cd47b06f61094028915b22ce00e41098013028603340eb813c828711140a188bb118e08341e788b68287111445d88c707a622ca09ec0130be6188c8b380db841a1222045c96512c61d7c497405186f600e4109842508f6004c09e821100a20fd406d9273036227bc931838307ce022c084c81b0299036e06d9365028a004c10980510ba2122206dc051002611ec1bd80390426109409e821101b6574c10f93310d3627d40a781530366075c531844481b704f4009847b06f600e41098425042217cc8978363027a4d942f9837b00260aec06d805108f600e410984250422237c0c78149028e04241cc89c102450426009847b06f600e41098425027a084402881b30211014609e80390026073c028861928b901460e7801308f60dec01c8213084a04f410881d10356050c02888f50d764c5212ec8d70a4e23aa0a1d5d3043e4cc4847815480a30dec109801308f600e4212813d0422073c0e881ab239a17cc15d80db26ca44bc0a284f9102609740a18ba300a22334a598655087e194c1b0425d8426109445e825c83a3073c009847b06f600e41098425027a08441f581d1046e13dc2c143eb802611ec1bd80390426109409e821107d606e420b839526ca0524084c19107e211140b5810904b90fc645c96ab116d075e32291972745073e009847b06f600e41098425027a08440e788d903ae17cc1f841cf802611ec1bd80390426109409e821103b2073c21293650a66160a108c41b167e060c45d88b111820fd446383cf116e1a6c10843f58c3224f410f413d827a084c21291570bb5) (ReplayFast.packedGroup 6 0x1b4444586b70f061abc5b88bb10dee0edc5c843a18026022c33a855d0e8e16243a381ab03821c9c06d83a103a21932131c74b0e9e301a0d2cc5911ea1694aee408b834a1ca42ae808a842716a4ae5400f8e8e004c37291512f2a1bac3718d0129da5d94213837706ea1a6400784630972165422441ab8e8e3014b2191af0355022e331819b0e8e004c1d2808b235e259c0e181c9036e073453789eb14f62f041c780fd0c72048627e871b0a1e1b8c5f68c1b018a136409084948117004c33183a504261d1c1fa864707ae1d0c37c96430e7a0dfc1c083730c3a022c37d82c1261e098c0e1851d0ca310842e64647a93a1b94bca8967038648e21fac0130c720e921ebc967039a0aba1d2c74707ea0e940e841c18e8e07020d2c1a5056e0b04144800d2632181400e801307a211c463c8e491d1e39e472d89fd024e20e441d8d750fda458460682490b36550c9188e1e87a3004c32241d18e8e253c19881c183a206aea4e837c834b19d498c855d0c0a00743a3801306fe1944323871b0c7a0704289850f0dc601440e681ab034a11c474783d10dba2ef2028c8c300a2258c0e595630dba22a4079891701863dea0e0d3190e8e0dfc328871b165e253c329956303822dc41eb8a5a8ca71d1c371867e8ca3188431285f90b52539c59788f7039a5d52323c0130c8d0f66029833112aa1d2c4a9405380a60f645da464d91ea1b9c2d286248c932dc40f895f883571d1c0d585f28c8f4c64322c4711d6d190e23690c88c731d1c2c141fd831656cc9ca81fc87eb1d1c1fa8c0507f646bc1fb837d22460d022edc6f90e7a1bec23542f5883644fc5d8426985fe0b5c2ed83f71782459417f826905ae0bd45a745f386fe2cf22edcb4f2c862d0a2b4c35d1469142e16e88031d7d0fd6602964317610fc66af8e0f078b0104bc842138146084c4b343c1a6220fdc14143a5a35e3012109c0a30e8e590c39e91af07ee1a5404583a5068d06e61308ba711cd050e009808b055e029c3a186f90e7a0e041b9861d0d4a1bec987825f08d611fc230975d17525492084c8050bb501360a1804d26ce05fc16285ce817f264c109404d802618e405f802f0212499415d919707de47cc17d9229277e0dd402686c7275602cc1b44109821218e400980bf265e1cec22583f48227301453c852917e104260a181b9017e04240898013235e25840d84305860a284c58083c116190c1618283d7078a2d5a182ca39077e28c20dcc143017e04240898013235e160c0d84113822644a41f84113805e186c35c86e7111617ca084c10926fe044a0d5cb390ea62c4a089c0bf060a044a0a6c50b0279044e08481430e361c4c05f802f0c72004c08991652bce46b4910844515ea1aba089c013028646bc084811312c204f666e867f027a1dac3ac8c1a827b19fc66e8bc10ea22ef2089c1430e361b8a084c143002606ac0e081c702121cac0899519235e1bd40dc4109835606d40e081432a3202fc18291ad021246b430d813d02990c1603a932e846f15a484341ab8286004c8d78587046d02fe05f82bb0b5256d205fc30526fe050c18287130c72004c17b80a7235e00f42d493150b0e126428a850f036239b40d58613017e46b48b295e722ce488422640bf817e07642ebcc9522e506ae0d59740860b18e40538143060a186c2c38583117a253c4a585d712a106ae11781aa860b18e400982f7014e050c8d785870b0606c473688bd060a253a31cc1430c7218f616085a9262a1264918934326125d049918379027e2f1ca4b46398582050c2e7d3152ade1bcc97a41b98b9e07140dc81508b9f06c40da81c102a1154e86e855321c508de45e85830cfd069653581a5147d02fe62a8237242202fa11bc92f060e241a0a1c237028612260bf9366828708dc00985a9262a161c24c92a30c4a18749aa82c10df2579c0a142378b9e08dc8b481c126cd08de00985cf2c8612242f482370b0e4cbc225858303620fd22f9d2572bb108de05381b5038216a4997861d00ea11a411b45e9858232da2e7c5cf0912004c65b82c10b0e16a4997861d08961be415783f59cda0fd400690eb2ab23c5a2edc65d0cee42322e8d197295647ca244c4890b9f0b1465b44898e7612248ac8cb70582459c05385a90bb516860208c4c82870abc0a144898e7632dc16082bb014e1684107820d161e5d9424485c18e02508a2d0ccb70582029c2d485db0b0f1b9498a41b18b0e06c44b1875112cd161e4aa89510e9e253a119c0310465089e2b382268aeb1984afb452f986e388a295c4ed1275149e2758a0c87f30a441fc43e785160f9a1c4c6a507110d868a8836080a71d8c02945098da61f6a280c5210a5513ce36b8b9c85e71154179449389e64eba242c4712e590c7e18f9494817313cc05c44458b421a7a21fc03d238d1096a699706882f189c5ec43f98cb626b21f3c66113e50e2e23496a887131a74592437b8026535a184c01326750c0601a8a5685e700846ad41e388422a2209ccc472391038e23094d481af0e241c282f3141102fe18488fe817302e49d9408188da431201cc3cd16cd004e05f80390c0a0f9c06b80810be6004c33e87e12ed21c64570408180260204071916926ce4c0c8e540e3871630e4009930308fa16a401e80810c0a02fc01c83e701ae038c30c81e306f604e4180438b80264cbc2d4803d262a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24a4787463d8f864a1a31ccdc71ba211cc6e9817f24663604b368db28c4b11cc858461382b653ba307c4731ba517ceb2485cf1b1d176e7cf8caf1c7d173e08d96491ba1158660b955a8aa74044256901e821b0db40868f911f965b7c797410d809250449c7901f1ed61f143e887ed021904162c28105219d1386ac5842887d716045f8436b979627542708bf884c70aa41488e50820b3f3485885012d8d01fe082836b00fd097e23b8e7c84a70a8c1548e3e83a314042a78fca81030744129808103a20fac12f8de90cf2092c13185530ac241c4146910f1e491586919817f2dd5154e6f4845d001a432c81b8f25172a565c236910920e253c487e44959406457a0a5c47b253e193c21e814b003511fe91f8c28810307441f58263013a4574941800d08fe0204959820f07c111fe941800d1a260202213d36f08ce16548fe441d88c2013c0188891146e478c900952508861b54233842b0852163c2d59153090e1abc1d9965087d7074412f8fe907d637a4bac90f487d73fa400690cb08da43f49e390f51f0a15c41ecceaf07e50f461ff82d5189a588c004879e874b08348d189b287434adc3628b9e80a31184054805123cd0dfe018804f08c24b9c9e38ba524010df62388e028623553cb2291d884d33f1cb6442658b0a238c4a7426383a2097c2388e9a84bf11bc0e8420ba1b211d474041d1add24224870866d21ca58ac0e89023048a1674105858102fe4a0c1308adf09e2271c8bd8f6f06da1072105d0e12046167412282a70cda3f3c1ff831b10121fb49f784db1edd074687082a70cda3c440e88fcf02fe4a0c9198dd520b607f6125910e83a300dc0e88a7320b507461ff82a705aa273418c8185101244ec4c795fc839f13c490c41a58e464624950414d8d3210fa06dc2ff01aa0b0495181ce811f18e4029c00f0e8e004c0298109011e036c39481ab0ab205348d781d12f4206920e8c14d0e36004c3a391af0212186c91881d106da2dfc80f835d1ed507460a680130e8e46bc0848587057604f482b908507f609a20d2cb3d210a0a9473e414d80261d1c08481ab034a1d0c37c873d293a1bec1c083730c3a145c2d4930f0842097c2e640db811e004c029800f0416004c846874702120e842008bb10f06300436e90d4811f004c3a380530212023c39483d8811f004c3a380530212003c2a9808f03823a1406d86130ff6435206dc0131a821d1c084915d084e0bd47e9408f80261d1c084826480a7014c9f59319006e2b740ab96c3001e1d1c009808f01b61ca40e840db802637647e981fd1e29014e009874700a646bc007814d01b61ca413185610ab23f2c0078053029a004c3a391af01b61ca413185590e360bfc06a863d0cba259c73e83110be60cc4371813c8623003c155901e84c7004c0e8c65d0355036e0098e8504161c1417f80d50026036c7e9840302be074414482c10c36409c91880270ef23dca0e8c0131a861c6c0e7902705562cc43c18b10839f16a457a935281b70bfc06a80130c7a036c8138783055606c41988b30829b004c3a3814d0e5219741ec41c18026044a06dc0130e8e04f40e785872252028c8138abb04923762029c2ff01aa003c3a3801303a20b0c98c862100a615840478cc30715014e31285a50e8e0dfc02981c111ea036a029c6250b4a1d1c1bf837d00a623d413141d185fe03543a3801303a21ca41f583d10356069436987430df2590c1bf949d03e20e0430e8311065a0e920d2c747183a1d943ae8bc1034a306a1f5c1d10e521d1c00983d107b322f40d543d18cba07421bec74706fe18940298c0b0b4a1d6c47a8c0883a3003c009837d03a2082e2ac90d483a3004c0e886250c422cbc2d485f904150df6009800f1a860bfc06a8747029a07c4a2c90d50dca18842ac837d2c860f620f8d1e92bb90536007812180263a14089c47521b903f680d835d1ed1022e1f0805183c6566a007c00f0e8e044c028808b0c3645749b681c307d5022e01b842f0a1e160a028c1130e8e162408980130e8e003c8d781f100a21ca44b381cd038607240db8bc114de27ac53d838f01fa160c0cd812080a3022c08980130e8e003c8d781f107a21c6c289850f0dc64c54028408b8226004c3a3800f235e073404583d10e36143c37194ed2b36183c23f814c87eb1bdc0a8408b8116029a089c0130e8e07c4045855d0c0a00740d5894f0e52044c1fa842780260274026826115aa3d3c6e182492019044e009855d03e206ac39487470116044c1fac2f50836256c7dc4113802615740f8894f0e8e003c8d783f50e361b8c09e81b50226478ca5443f5802615740f881ab0e5219120ebc00d2989003e0f8855d0e8e004c13285890026157404581f104ca1d1c0078037296218e40bf92831a0209840eb87430df2176c1c0861d2e4e0e969878650801f004c2ae808b03e209943a3800f03ae1be4b21861d0b52050a1d0c747180606ac0e08749034a30020ebc2af039a075a132c747180606ac0e0874922b230020f8c08b0e8e004c084408b811615743a380130cea07c43948589035507c633a808b0e8e004c1d091af0b1215744a78265074a300409e8331066e2cbc56a83d72ac62dc40f886dd205d0f5e2d4931526fe2e8c10f43a58e361d1c37142658aba253c302801d0e8e099409e8331066e2cbc2e78ad52ac61922132c265236a) (q (ReplayFast.packedGroup 6 0x125422f96e4829b00f48af950514ee18b4bb181a5064e132415c81e1029a0c02264c44b04960f241db971c879348d43cc93a32ad646141ca43b7854e0fec1d2c02104960c6c40591612a8652e47864395955a2adc1db8abc84ef035c10d86ae848f0bdc10788e7153a0224a678a0502d2437210dc47b247e1cb4a4c821b0f2908ae08680c704560a9c23b8e6f1ad6251c1258463140649e2115d739021a031c06182a708ee317c7438c631ad639f412585811a92385408e822b059a53c46fe8a4d1d0908ae54685d7133108a658787448297092c99f9542821b19b40638ba704c20e541d28037054e2a3412382c9079209dc13d8279153a1324115822922be04340a58ed5149a409a115d0d71e2e117c5268ac7029643aa114c0c3018e2e9c1308395074a091c1538a8d05920f2413d8277153a13240bf84fd0862066c2c0822b138e16b42c6858f15c608a4265845f158e1084a3944cb9e1a15e4526885b10c216da264cd8105b64ffc6ec435f85aa389a123c0c704c22e9c1d282a7151a00dc1ca82c906be091c1308ba7151a433c22f8ac70c8a0f242ff827704f2052a1afcda31ba60d7c08643f5a31a2ba21f5c45f2b2d091e3868ae9231a54143608246874b031c5d3826104a60b445464395818e2e9c130846317c22b1a1afd18d0e1a2ba2154d02106ba3db2123cb230791031e33680c68223562c25b836b29d9031e06180c70222344a10ac09d020904461f08461009e168c2d58111278e345cacd8499042a549490086d50d4231cc0f186af2eba07240dd81af07ea42aa10ac04f23c626fc5a941118b56168c230804f00620444a92920118e616fcbae959b258204a4992411188c2013c01891e3042a5d744df8428818f00c40618081018e31bc04e928322ba091c08886250e065b92088d58b097a54141048110848f091c1ca950502764624154855306be098e2ce8262872b166c8c6826305520d7e256862485532fec38690211eda09141ae8ad1234a2db2131d0cf203e3dacb2a87f527dd091eac584b706d65412063c0c30102091c063804b04c65ce4a76835f04be0e5425690b91cde16041548b2f0992132c59c967113310e561538b2686bf5cec04080c3048e031c02582632e7253b412f84ad17ea11dc7438581059a2fc41af8bf90bbe137c568807713a90d7eab591852995098eb9c842104be5cec25680fb022a584a07dc4ad072a27545f1915109ae0faa025c0310336562c25e804b085e12f407d96c523c6562c25481ed02224eac10481e104c6193458089990ca20d7a063c2470102094c06383d1074a01dc03a94ed230a133485790110b3a278a266c7032dda407a1e8d58b29d9031e1298247010210841b584b7018e01dc1d240c786d612dc063836b096e094c04083a585a22a3459382450aa5031e1298057231e55cc16880c6872b12b44ea8bf909b22f8a1b5c6992ed5091e040803109c211dc7378a491cf903fe01891a6818f2c844cc8b01018e03fa0e8cacf018e2ab2061c66d0102192406182471b2e3f2c12581d106d6126424f84a102663cbc08e898704c22c3c35a89cf0972279c4ea84c9054e276c4cc851107490dae6cb824b1f9602ac8ae91630cfa04cc797811d130d091e32480c3048e0dac8b181330be622a21b5c0c30155091e04080c303a108ae1308ba715a9074605581d0818719b4061419f8bb2451a061c6490102030c0828d130456067cb73422b87c211840278037278e5534104820f00365d748f189272a4a48048dc419f8b0a1404354828905721a7c1e84105ab360f848ae92b30caa078a061c649006e02041ca819f2b16030c1878fcb1d8212b422994a7179620d421080750f9a04349868f9123f63e82061c19f2b1600dc082849f0942553404480c3084201d432383ff02b628fc7f58598821b1674a7040c3806e067cac581052a9a0224250849f22be191c061820f07fe056c1158feb147d030e8af80372a9a0224250849f2b16123c2d6858f01861734b3886e910fa305c8c940c3a2be08f4038918f2ae20434525824701862d9a086d15f0b3619fc08690af06d6046c26689e68cff3c342298f02820b11cc08243d19e1e0f4482c419f806e067c1cad3f903a3161433f894e833f528c22595050b3600dc0e882a72a9a02240cf830f1f963b04a53882d09e221a4677419f806e5534a51807300ea112ca82819f2f6a191c0ad8089043225ea0cfc69b048a2a3435980890c8e067c0798abd072a572a359cacf130e2a3406280891409191e7b08c671d5907462c2864703a22f9c3598fcb09224b3c79746b38d3e1aa61538b2e8d3f02240b18a5a8d37407c808940f1da9192632480ad08ee35ac336824b11ce1ad47158d6b1cfa152408f88a88c9311dc324970d0d2f11848f3959b01520dfc0f1467f8a0207447e64655841e28a2324c6490ca919f6130927d1591195623b8d6b1cde19b422b8b328c93020432486552b16128423b8e2b1cde39f470a866d08a612b408d8bcb13aa1084b38807717ea2fe42ef8ad08cab00c40408429089611dc7158e6f1bfa503c73e4651896e1a6435486510b59194ea4093608ca35b1425e837702221ba41048b3909b22662326cb2117c60824437464981021614054864703a219b44a74647a19e42c47e694111e1d0416336810480fb467c96b807c8c8b408486e82a30486) (ReplayFast.packedGroup 6 0x1544240883f101e00e413089970af22b540e181c9036e07349b68a05130e29c455e8289062e021409180bd2e420e3c2a8848110764584236816d1e410746a828acf0b361ea42f841238aa2120441d91612a721364b9040398aa216dc01c8481106e44640e88395043205ec8b8936d03921734210849d0bae08f412580df0a6636146db8123007e4daa2ebc289090220fc407831708da3c8416a906c8b9b4db4a15950484331544240883b22c254e42e6972083a315442db8039043210845fe85d702f61274252936d24660a240e8823d0bbe3004ab591550a6507460e883fb1375175ea9c97210aa216dc240883b22c2173612584d9aa8611b47bf42198b6e120441d9161107e1e9ca828be70b364b3ca9c82191bc612446c94219849617c426c80608073457c5e88939038607349b68a4b17420a2424a8997043200e22dbc45908ba377a2a8c5570aa243ba2d0c46d2209154e2d085530a3e02b4040869708c211c47518e8d0cf211642c0855717a1154e2a980ad0a3e16dc7198d732eb23a322e2c5570abe3f6a2a9c0ad0a3e168469d80810b6e35cc7518c710cf2092c22e85811d1a155ca448ad5107609848b08d490aa516de23880ac8b431214056459998e647f22c6ce331ae656cc702457984c2265c47345539ae63a345308e1c8a4b11b4836451f88de02b2280cf0523b23aaa270c2a72e050e86acd83e101ae0e82199d505279a147a0b6c2d9297605b46748ce506661f72266c37505f5132e73d85811ce51326122859d2ecd121e75285811d2d115e70485811c011046208878e879335b46b081331abe046c45443b78aae157c716410d8abe5ada063d37710d5030e5589748815b020406180ad018e3f441db83c9021a344a1dbc0c3010202b4063810d1bae3f4486990250486117c01195011e2504367e8810d076e42d4869855b08ae5ed47b8815b24923c4a22bc3b7216a3f44869845321b61ccc78943b79fa200dc69d8d3d07c21184acd85a30b563c4c869855b02224adc1db84ef278e50347b890e723b24e54ad643b79a7634f425381b982ea575c7f84111809e121c24184bf003504367e88dd70496434c2ad811f08be01843d9921b2b12436c8ec97531ee1031e05687b7015a030c0408dd7018e40941218023021a42d48698f8908aa20d404194b91e2504368128dd718920a240868f1321a6293422f90e72b2e53c482e410da1b6375c81280230486312414480371a7634f4869845f1e262934acb94b90c2a439c82e87af05a611ec2ff929f0fa21fb432784fb25a616e47b88fad25aa4b3a063c0c3015a31241448dd70496434c22f8f13149a439c06380410c2a025c00280210f8a3dc489d817b246609bc82e40c785a60b54917905c815b030c040810d018e02b40dc90b51d064094150824508ea436c8698111095a04b422b8f70837302b485a8fd11bae176c86940ad84361a5c8128dd7048602b474182a104c206e44698661059653c487340c78186043404080c7076e436a22bc2d106ba2a14a878afa876f0edc85a90d308a63a0c812802705423c4ca53882d0f764ae404381651ee10ede7419025076e00c49e3804f08c2566c7b8807f05a205940b98a0e876f40946eb8e830542434c1db92b91ee10ede0b2814c84ef0984469410d818602040868fd104ee0edc1e4d0b521a6114ca078f12876f3a0c7e8869721a6375c08f845f003e5d4478942778186086eb848e82821b030c74190e91a7634f4040821b076e42d4086827721b50ede7418d3b1a7a1984873847b018e436c95185811a9253c47b890d3161205940a68dd723fa566c2dc8c248437030c74190e90102043486d821b216a34f469d82778b0235247b88025054a0594869822904575344416422988a6529c789421b9a7a34ec2c08d491ee23a0c86982a502ca05346eb841d059a05cc509414d84961714683410d8186031e23a8e82818719b408680c70186020411582a7029a05fc9b68229284a166c10c820f0436092c5f08638845305fc91992a3007a0e9413b8ddb186a30cc6c08db30b020b5427889b9256a544424c87110972503495b82f704522d245a383fb0a4a27321d2c17f26da45e401e92310942328c4d4821901ee07246a48015252e04fa13bc17f24660a9c13b8f7520c23c5c86b832785aa052a13bc17f26da0a9c1258277007a05fc91992a322be5414225849904520fec1d28ead0b423d1a114c5812cea01bc27892b5295e503400c8229044655ac9898368829b031c307822b029a031c15386250496115c106c46309290536063860f021a030c11582a7018e053486f87210e1a092c5748b3b041a459c5be8bbf079a05c4536414d854e05340bd9233049611cc787910f20b109de2cd8219041e086e5568a05079a0f6caff41d1a2d6074410d8229157a28141dd83d5156e2c8c57441d1807a06941e4414d829a5c7412582a7064e09dc21083b722ee45740df8219041e07444c343b7838607249b6820f0d6509de2258395054e00f453b81a5076e45ac13b83a4872b0ae491981c322b909dea82869304ee1b2435d942d121909dea8297630c5a129c24381c3036e1e5a0a6c14d048f0ae437e414d829a5c742d585a304960a9c193844b072a1a9426486a704ee091a264c44b076d091e114824715190e56125803d034a0edc91a8799274655ac8c78394864f))) (q (ReplayFast.packedGroup 6 0x1c6424f849928b2221c2cf93db084a1cbc208411380fe044c743857f0aea16f403f81131d0e15d42bf80131bfa39f418a8e6f08f215e48fe83e10252174218ac0131d0a198416d8c630092114c2d98437177620cc728880f10f21e9c26a86371c7e1c9c14f82450bde0c5436c8816822715d403f85bb02ae044c275935d0b6916ee2ba801300fe044c2dd8f1721d60b6c86b97890cc242e423c91fd07c218942ecc381261d16ee2be85bc8383147c86e41138aea004c0e081128b433ab47b097891ed5070603f8575002604a40e0847923fa5d7463983e0838316840e043fd87fa090418945758aea121a0c9c57f08c2183c2dd812910be149c0c9457580fe15d47418e870afe17644418e850c5a5ce4275847902ae318c62f8191223e57ec2a380112746118497584288c5b37f416d865b1cde0124b9c857f0322447c08586350a8917666fe88831d0a0b6c741865b0bb211e42398e7f09d6522c312c04f006211848fe91e72aba47e463995491441183e398804f0afe1184bae92010b76523c25a840a8bb3176474145f388a64a6a2eccdfd1cde39f42ec85dbaf123a122eccdfd2e7239bc6448ebd0896309a2dac16528be3dd22bac57500fe16d423b90d30bb20594a2f8f708bb30a9487385d9216a11e469e8f131a7611d486d93c71ee2009404387c10f72200488c9135001244ac82e92eb2b351766bc48f128ba331ccbae45cd8afe064488f8173256a042c0ea877b0a8916d6441807e8aeb11dc87444cb88e6422a243c40921150f4623680f3801a432203fc7b70102004c01880f307a2121c230959b0e76013c04580e900fe15e42eb8e6d1d2219e47108e4b08b25c42243c0810c0a0f4400e80f3002615d42438e6d1cce315c7318b050b021c6475985570b69121e24385c51d3d121e27e8605003a121c333800d1cf6316c73884cb0e32155c22c81f183e229f45e8448789fa181400e8c791d1e3a942438e790aae12b438c86790b6b16d40f8457581e60f4400696da888f003473c43d181e602040098e8707a2022c07485d70af103a609480e887a33a040098e851cc2198473e8c631cde114c2d99361095a20cc43c85751ca2135471f82450ca6166c1e88bf704ce2b42079c4710102111c07985c51cd903ce04084470ba203cc00985cd07c21cec045859b026219842eb8f1720520b6c15082452a7a0c5c00492dd1011175e68b85810e324d741b181bb230e5d722e6c447010217342e290b88b9b17442e697890b8a3c5a2e8c0130b8a43aa2e6d0d70b8b16042dec719256903ce918812926fe12849e38ca102fa169429180f306f24662223c6ed0102004c22381138af2044c2d0c4750a3e3c3a2bcc03108c2566c1f085a50222129a298d51f0a6216f2223c0812aea0704009812901d211d47879789216103a6230959b07c25d7439d804f093a167c886844701d2154e1c38bae8a3f42c4bc490ce892b17449df4105aab239ba040c4950072020473680d52116147c2bc855327ae0034082907e8af3422c06a8553212a155c9418dc1001a41fc84a845b1dfa01042c08d192ea613c44dc8f5b0932127c659940d22c220ec33584808aa754dc845451f8072125484584e188e239a2058c1770161134e845800d20fd1256269849500720204270846f0a3d14ce0ad95bc8a3f3bd428f907727ae0354082451f9f5e504484244e188de00e426e4495810200e473684d308de13846de851f210a343c06a8ef50082125437e82b909ba16042998d4920ee3d4c94387ad2232025ca6781b7211912562708dbd1dea010428f9085006e400c1568473210e16040bf8093059214cc83b94f1211a400c6de8261174e16748a186590f5e125456f833390d210841994533ae965d4c7a9451f88be4212067c00b019d138694184dd88e6421a26cc00d1cbd134e01c846f0811131e36a8446881311dc73043d988de5ce21d0c00d169508360068dfa833319b418d40b1a4de2ac4058819882db19b427040ad965e2c6c26e84c709a6266459389bf164100e604080ad0a3e00e4106816d04ca4a0c00685c5072b09b41c7d019001a42fc9418409064909b600690bf25060c94bda83d91ecd083601c851f015a05b433c8265001a373422e824b041a0c94bac90be841b05fc9b6828904190996006821988e239da0e8c00d218d05b601c80ad01bb0034b7840398a3e34ec2a9803901ba04169e38d1302f200dcacd84610222041404e91e7009e4db49198209041e0e8400d975d23c6045e49391b92a49037601b959b08c204448f386c5009e344c25380dd26da082410780d92eb9037602780dd01ca2d4a01cc5530072147c0568081022e171433c816c836f4ffc2fd847b09e24864951940d184a14aa0b6c5b7015612048b1883b108245843f4816d1b36377c8ec8d9282db092c0b68060822f19e40bf936d051216dc10c8557090220e441f88372276203c88c81171bde36142c081b714b648cc6db82d526d60c6400483bb04d9045e2db84811076458441b9119107e1e9c0bf936d051208640cd8265017a0e942508261132e018408b81d084cb099402094bb19ce32cca618f4c84cb298475a42199bbe3c741258041149a54f487c82d529e2419a01cc0ad007219e40558264836f09844cb8ad482db58ecbac8123823a3cca01cc0ad0cf202b428f80810aa634ec2d0819b0b6e) (q (ReplayFast.packedGroup 6 0xc403f87471a024a0c0098109020a0b6c0e2820b100e1e2c737420b80fe012c0098747021203ec0188d01020a0b6c94182a5038a202440387ed223244dc89a8d231a4a404400480010a4609140fb835d0b41041685b902721aa09142298af681f7012c03f80fb265e5ef422581210a3e11d408241218e8e161c00981091a86435426a86dd05ee417c16a8b4c81f7012c009807f0e8e0424090809d01220bdc07d41218242082c114ce6f2f1239f2105c1212db20b6c89b87cb10f24f3a047c08f0415071e2be81912cd20eb431441c588022c2c18c82a51c7d044e04e809105ee241c0898f0b05ae3b92089c2db05aa415207dc0fb05b6199448340fba04e42dc615905e8097012c07d908b0226085427041138096134c07dc04b006201fc3a380fb042a1184089867b1a0211c420e8e8c837b11841ac41b1842a1212089c0fb08c2012c69d803100fe1d1c69e8f130cee06c40898d1723ce4a8c869959b1a02126436e940d21ce0b6c5a682f7158608b40f0820f084d06c668980fa8227012c07d8215043503ee07d9283022503ee03f80fb0cf6012c089809d0ae9044e07d804b04c903ee03f8677009642d4018807f0e8e03ec8698d010dba258c869845300621d1c68086dd17ba01cc03a8f1313ce2b9c024978921ce044c600857d039a43845de8229060e548a089cd3d1a76156426b90e11a962faa07dc04b00fe1d1c86d80fb26d21c843858401177e4734601856521a503ee10d804b806201fc3a381bd00960274941821504a603ec25a84dc81f706f4025809d250601fc3a387210062094c0e286710e125b9436e8c18809706f403f83d9009603ec204866f0c0606c438481128363566c1f08461009e4b9c95981e304a2480436b89bf0a6e217a089d59b09320f842d193c700621d1c68092a302261c7428785150a121bdc09e81c7235a5d7410783048227566c24c83e10b46345c01887471a024a8c60c836304b20abc5df82cd23361dac392811281f701fc07d804b07b200c43a381bd1a024a8c337844f0e1219bc3a3800d20f215bc20886dd075e0eec60c91e1172d03ee018807f0e8e34040258669210a1b744b183d9006201fc3a381bd1a02012c3349077210a114c36e8bdd2546019c77a8669210a1b7483b84531a1e3984301874705621c2459c8c1923c20b34974871d03c248eca4c801b05a6042c94d8bf9211a12b423e9088809711bc03f8709009601fc33883d90e8e06f495189650e3a1bdc07d804f278e4acc1f0959b2bb20da41078515060903ee1ec803100fe1d1c680867100962594974840101f611dc3a38e7d05c630045de857d0a1e072c25b40fb80960f64018807f0e8e06f468092a30a9a03ec38e86f1036103ee03f8263009701fc384807f07b200c43a381bd1a024a8c02583e10b36345c3388747054e1004aff823d2eba06ec0e481c70a3646a409e404bae7601fc0de83d900621d1c68084cb0ce2097c27a857d0392137c287842f08ee3a0402580fa89bf19c43a384df183113d633880310e8e340460084df88ee0b8a265c07f07b200c43a381bd1a0219c4153840104be1534951874709961c7427786f30dee1bc4598813d059a071c8e5964d03c214641bb8bd32386108426744cb98322efc26f81c713d112d6337844f801a258c36e9078883b1b7422c8bdc875f044c3958c01038629aa1acd1570b765d72168c459089e39c212cc46117be00c451b804f1122107423c8359027e110cbae84b5096216ec12c8c190bba304c2d592b7248a13d41d742638ce22592129d1571116456c8a894f6837b01fc12992830e8e1c8423781bc838b19bc26541bda506137403f870918de4da494187470ce210045df81bd038a27a460182632b86407a131d15904c6137c60c425388de1024237807f0ce200c43a382531a0211dc17182d1167112de25b86dd13ce2fac2628bf88ba31b742ce8c108b7700c4a4845758e8e1c84006923d12c9132e384896487db2ce42a6876b0eba2cc458983ed167510462b786dd107a27f2089ca6d0386300a03fc11300fe0854265411380fe02748ae8289042a4a0c089857508221814009809108da41ecbe3909f11f2410a208c07f0aea044c941841103bd15d6089807f013a0854637800d0aea004cbde809105ee19e43cd8907122e0b6c07e4575a506037226cc46f218d132e9418113001a2d7a215c2d505b641ba0c9c00d1e0d01fe089807f0326004c2158e6d001a19e42388e091cf63a94748847908c247f41f082db08b2454c5a2442b8226064c009807f0856132c2ba84d8885701fc0c980130856132e26583e0885701fc0898193002610ac006857f0cf215d473885270ac616f473945279cf237ec16d8c5b129e2f445a4807505ee2b5426a82451c7910ae0068031089610ac265847108b239c2265c479011647f42eb8c730af204a4bae442588b243020c9c11300fe132c2dd8e6d0c0615fc2128efd1a32003483f804f08f2425423091fd0326149c22190a9291612c4aae866b08b211b45a2909d05ba11ac82381732f3516ee265811300fe109469d800d08e239dc7028c711d4619e423c846123fa064c74685271d42522c16d955d08b22d122dac47d039d15d623881128997044c03f9141090910962378112882311b408943158996421a089c7b700fe15d40898e6d0c06343c2bf82370d1e) (ReplayFast.packedGroup 6 0x25c04a8cb3030a383c16e9400896f380474b930b1ca911fe23f84b708e2132e74685571d3512de25b82ef08e20adc25a81732ee2132c4a28dfe8997010426587ad2232025c04a82d309c3061426fd32b003252a225ac98923e911fe269847f096913767028e8d1c3a010422d94fc89a70bbc25b84d289af3804721845d00822392269c47109a31174240883b22c2132c02088fd1be9132eb428edb1c1912de059816f25724ce407b849d08d24f6c2388c6a896b26bc22d84811076458423884879c0a53cc70e447fa57211c474a44698bf20adcb6e92f6889f004c0b0442788e2359a20ed2df256e129423f9468882300dcadd82bd0bf247ac97c92fa8813037cb324403807a465c2d482bb03c2285c11043ed88de37321e8c4711ae906e623d803702ea45b496783d10126129423484f7066a0c74a5f864f0b7206e21f3c2ad19e50f46059817508323f0a1e3c01508910ebe341858a874317e4490421388f2506207bc03b257a5d0c10980f6855f0abc7194123ac76047c09143938b520e4a1b1c2c308f217dc48f84a5093a4d549ed86230c3e1a0c97a435989ee3f0a18cc2d302710c567d497911f310a060f48280860f12749d84305abae4b12177c2b70bf200f42d491972ade0c8c9c542cd9be2382408e94128563513c98542af823e3a32132cfc10ff9098e98a85a91a41097e201841084b73c2c0098f0884b33b240098eca828b0ad4a13825b028a4862129c29727d9094615b8282846f2bbc50d808911fd06ee0b18555037508b632d8fb4845713dca3e4215a6ce00bc5cd41bb8316210cad640bf801a39ca007c00f0376003c10a80bf01d2085411b40e988e20bba007c0e90456003c02585810b7a1a1a115c0bf07421bb43db8e6081d303a494180bf03ae004c24340e9802602fc18a83a1017f02fc0278461037603a20d8c013090903a60d880e90d0e003a10dc461009e549427f959a8363086c05f80130361086e05f821b03771184027800f1a2e4f1c8f3959b093e126411581e300961a1c2c0873b0e324d7430b859f0f360d8c0dd83c723fe466c2dd87928457566c24c849f1a2e013c007828508f604fca06421b817e1184027821b002603a62bc83e1025203a42cf91ff08f244348fe421b817e085410d82152e7108a6941814388e2023a05fc00f017e1a1c0a185c50095071614f824506ba24ac18b414382861edc07d4143801e02fc343804b0b8a050a0e0c581256906f625096668287003c05f86870062195c0a18f0f1e2a3c0c6478f0d0b6619fc4398ee709aa3b5412281bd0a623ab43cd835d18ee2aac5b2882d10c6537c9ab85ef09a226c20decc6f08ea37f20a1c0bf02861edc73785db1cf9050e23a81c0817f004c0a180bf037a4a0c04841bd8026037405fc1430026003c02581bd25064ae47378c631bfa3a0c73e8e1508a60a9c05f8e81294e20b43f681c5045238fa05fc58109d6209c6078c890b6a14640d48781059a02fa114d2a30b020a142789473256a1264388923f256e11ac31f844c837b050c00981bd0f6e3a0a0dec7b72e71050e238800f0096050c95c81bc838b16749f741bd80260a9423b88831e2642d48698f7121c20124229802502ca08ac99e414380265c2a090c60d08d5044e0e9807303a903261ae8165019102b60b983b329424ce2048c00d011f11bc73b407f85aa0b6c72d405390ca478c960404b8d1a004c345400f80fe1d1c02580130122013c029860300620854045873b2b3611841f085a50b3e023c68b8d01093202b40078479027e412c16380e30bfa1aba007c0130e8e0424007841d212502b62cf85a50c06343c3578713022611e411a40538122013c02586052b360f84029801d011e12640568479027e08d2056c07f0e8e0244025808f037a566c24c8d170c0a014c00e873b0026022c10a81130e26143c8d78c912bce04f2047c09100960f840098579025203a4bae84790b31014e048804b07c2004c03f874702121184acd873b011608540478d17037a014c23c857d092e0b1c1f283ed165d014e24c859f0b4a004c3a3810902261c4c287861b0c22014c05682a51d01044e3a383630285023e1f0859f0026023c23c857923fa04a4886975c81231edc0898091298a0034089c04b002601fc3a381090122343c83b908d29ca3bd4090932f09aa112c08941218122400c77a87b701223984013804b0026539483b8d0f0c06048429190851ea6114ca03882d0f7653aa090c091046d044e5dd903e820b00345f74091820a012c048801300fe1d1c084800d02262fba082c04b0c0a024400e801300fe1d1c084800d02260414997804d089604842be84711ce215bc29341218e8e161c006811307a20b6c2388c5b1ce2135436e82f716990416025801300fe1d1c0848091001a044c23882d11c7a39c4122856f053e244207dc00d13a1027600688748123012c009807f0e8e042407d8091250602749bf84011e2a323c6fe8ead09aa533c105409d809600c403f87471a0203ec0098109020a00c46808f031daa1a442d9867f048a258c573807512f1024607d804b002601fc3a381090242323c04884d50b0e0bdca678691169902460908f031daa0f9c77389c51bfa0274048412180263c5207dc04b002601fc3a3810901f64a0c0e2812126fe0b6c2d084010452082e152802502ca55820e2c04b01f6)))) (q (q (ReplayFast.packedGroup 6 0x117415782b11e320e6c25a8f21023e120456e88391076055c3e89161171e018476c823d262a4e9c24780ed27e63ac2158c2af08ba00dc15890f11aae440c2b8811f05862b740ab93d121fe11e42fb83631f020084b5191d70f5e45840c284f7270a10443f6883b0bea41bc9308481220e195c4409035262a073c1c985e90e6a28ec258854a85630abc22e8361077a00842608f7f1eee0bbc32f85711e920ac424043bd8082117425b95e1077a0fc225bc45d08f212dc7bb8d4721de0464a83841120c5130601180211e7912de2b883bd808249c48b0883b2fa50d86a10804108ba0d8425b8023077a047c1f8c3f121d912de81883f18cbe14e21ded5072ea241ac52790fc86c30d8401183bd023e351c1b190ee877b5e048eb4361a06633ac1b142af855e0e141b08ec526323c821b0c04106c211e41de9301068b0afc1a243bd88ba3f5c79888e3076f197ca7e43859fca4c64881436186c20afc9808fe31fae3cc4177975f08450d8602083451fc63e54665979108223e921a2d30126320a2415a903327da41b2157d44d171a3f8a087c02300423d0205fd4a302f257f4889943728c2043c00a903a80db11c403680be81230d744c6406d8026024406a81b100da11ec009845d06c211bc63882af1c0a3a6c71997510b1a008c01087c91c8e387442a8345254648c425485a316c50d8622e801309d611bc63882af1c0a3a341b08e330ae212849188307175a48548eb87c92232008c90d88371c8e068c4fe92b702ae3a8c388851c80db035403681b0839f005400c80bb027e10fa036c3b708ba11ec009846f0996381474692b91c3a1374010811d0cea475c7518185039e160495a806d09e211ecb3494a90b8202ec1c2940c876f4504237836188ba004c7028e8d1c3a121c08e802122c2475c41d818513fa589a086c65f02190ce608e932083e31c64341858103e1093eaa1944b13f908365c7857129f10436a7c8b8e817f11b4086824f017e11c4106833908de11c400680411cf239dc7279323261615ac71e433988de11c4006804109d639dc9918a991c7a39ecb429161107627f4738424f88da093c086425589d615f490381d8849f11c406a846f049d06a62be84eb08f24baca0c904b1a36145c258871d0a86540ca4581a90eea1302127c479049e38046228e0509d6145412a8479092e37dc6ff8df50046092419c8df3072e135a19cc1dd228237c41ae82932afa0cbc1d482cd832259a2127c479059a13ac1de824f1d4231e412ad2fd2629093e22e92a309d611e412780a504aa31c47468e330cbe15c424084dd106e0c1c88c904b2616396212ac45d09d611e424b82c10b524dfcb87813306c2095470b8e2d1ca6008408c950684ab16a4160970f15ea4dfc98a92a30a3e15c408f88a70a1e11ac2f483b728b249643698c7d06720332127c4eb08f245042be920703b23874010865f09ba0fc474641d98afa00f416093150b52312c06d945925da0cec19c824f04aa075444781d8877b13ac0208479077a3a847478e49092e116c0118e5b03ba12dc71a811f26ea475c3d7818522761e7405781550752539c13944b79c9211e424b802308b613ac8a0857d1c3e04748eb8185096e151a1dec3bd08f2117426984f51d1a390470b8e2d092e008c08c95071ca513d628c849709ea147e7128fdf1c15146671984f58cbe135e2b884d089a71284918839709d611e497992472786499a1dec65f228213441de8e411c1a00841f843bda282010423c8023077a0fc474684972f22394a1f8c45d0afa13ac23c856f023a475c0c285470a8612c41f884b7a74659a21f8c4eb08f2481c979904b25d61c5c75143bd9c3a125c1f842cd9d2e31ac74a8e89059a0bbc1608e55096e0b7488c8423106e38644fe82630d063a62166c4791c86116c6358041059a135c8a1856f0f5a3a6488c8683096e578c1d09417264d043623680d5021a11c4237820d017e01040068e751cee4c8c71e8023077a0c94ad987c722c25cfc73843bd801a39d47388557001a39e402083bd2f2239ec727866309a502fe23880be821b11b406a846f0219131e2e984e6878b2bd495182c1262a16a42c393550c4646bc2878c08877b1c6434185e90779070636b84c6821b04341e284710382197c75041c18cae13d438c85e90a2a070422e865f1c923a3c74e8e350046047cba843bd882616043ca8799262255a41de45158cbe381a27ac65f2d6912d632f8f22878b11c4166c65f1d2d043608682cd08e238147508e592616446441b85b70a290b36086847105990ede31195cd027e4d520dec5810e3206f2166c3c5096a0b341db9616859b117424084f5091e1284166971909a113d6a3b931509a112d61e284f102e64d74a8884f50a9a51cc95a84990e2652bc25c8015003212d42bb851918da157463e45198932127c27894590d5e11ac21c8c98896b4f6c21084c6859b20dc41d911922c220bc16643c5896e0f1488c932f106e112c25a84808a2b132c240447f8d063b82086c47f08e2145408684f10a322a64b178e328a334fa4718855d1c6d04360868e928a2b14547198e051d36010422e85388a2b0bbc26b84f1153213442c484ff89425d1a1e2ce011d2e390c1e28e5489eb11742408837107644648b0882f096e4ae40b984f109a24d7498a848f059b0b347298dff26163a3a166c2cd0082) (q (ReplayFast.packedGroup 6 0x15f48e993f5171612c4a0e414589624fd2086c24906ba2612074c59b0bbe1012070c06d01c203a4086824f02890c060558133113d093e0868013001a0354237907f1a32117484a824f036e402a127c0410026008c1249685162a45840c2883b13fa39b441390a32b3a0202087c3a52f7104360868c8b1dee11bc77e826b2f1e0d547688ee31d520d74011824905260774acc9542821b0034086810f04aa5652087c00d021a4204020846f20fe5e3c18a838520790436127810d03be11bc087825589125f3a087c45d008219ac85182550a720e947db410d806e093c22e804104c211bc180978f062a0abc0869097201a3d7408790a5049204741ae85572a022a9c4c288d703923ee2086c45d070a41147f990411e86155c08e810c862b5e3c63483550512336c68e93ed19ed0c063358687212a402c04086dd04921d1c6808ae6849f13ac23c846f049e077c18a825504d65f3ca58920684ab42a484a90471fbe3d6a127c4eb08d6035412a978f25260c041c28d1d212e40347ae838b0492093c2bd8e6c870b010416e9791200a108c79b430188ba03548248cf71fe641047a1838b023a1534086425584c2010406a90a91a3219ac343900b04925a1447387ad01564464a49930b25d6411a0efd23305725dca074c06d08da03a400981de834713ec20e40e980da11b477c80e1006e427c237909d01d2426c0d181f1858a1bf20d1c46d00da010422e865f0a723ecc803979111de410a074c06d01c211b4237909d1df2003483d909f0082345406a909101d2410c16e97910846401cbb78f5681d311e420840e180da03a4070414580265b3a074c01329b9038603694d901d201b4070846f08e239ac734937f08062722070c0e108e201040368e671c761174759914322c220ec5ea8e6281c301b4a6c806d01d20034070846f08e2397c7358e6926fe4bcc4e440e1801a029c23784711cbe39ac73492f305ee393407082612b5503a603680e8815b0a4c9ce406d80da11b4056814503e2068a106c2b5131907c6006942525160c9461883ed26460d542d2836d1b4236341ae8d8d08c62f846e48133023626aa0d1c06d015a068a0e8c00d1b99068e0068a24828b00346e540ad815a00dc06a846d00da05140d1834f08de0744157928b026607c410696c31b5508361ae820d2d86377a106c15b023605e44ba41f1ad86364a0e8d28b1905068e05680d508da01b4ba98145828a004c7d841459bca0514a108d910cbe0afc9808d9918ca055c6c18c3b1bba15c408d8459090220e441b8841227644643f481a3034e062c6f081cf1b6a0b7404b800904ea0ee413741cf88f24e1401b94190c0207840e7843f25821a642588b730b2a0c042108440828b37946d3814503a236446cc8d8308de378c6ee865f006e2b740ab8571023611642408839108244ec3f481a3031637849c285f91d7e36d20e8c46f171a378a0a2d3191f6102b603680ad08e2004cb7f40ad80da101c06a806d08da051423780ad08e202940e88d731aea07c46b282dd03a202946ba81f11ac2357c0998d6d0236226cb48865f07921a0c6bb86eb260d07c66b092f31ae2197c2af8d611abe04cc6b683c902361a0ca3c40ad88e207446118d731abe35d46b6865f08b202b46b2820d1ae2155c0f88d770dba1ca41e2850b1ac5083616e847904aa358c01481dd05263afc1ae887b0ffa1fbc75c40ad9ada07446ba8d5f25e60bbc15b85f91ae2358c23f8d770dba1ca4106815709e202b4271873d06ba2c1c5c083dd0e562e0a106cd711aea35dc3948d630bf2357c0b984f1015a138c39e856883a3031c2378471228205f491884a1184635cc2d281b98b3e03dc41491e30945031e0bb80c6828b11c46b7406d88da01b41068145002611bc1c281d125160c940068f670232056c7b38037251613c40bc93f9037231941b6901906ba04cc4ba438580260034b9190c6828b0834036846d08f6004c06a803708de05141c984f127fe05e49fc85fb18ca06e46768384872711ec01b801303da13c49ff81792a9a4fe42fd8335063a28240dc83858b5a3094a8241b9893e22fc28e4145806e11ec0098f2108ba051481982bf18ca4c040ab8fe303723dfc01081192d464754ba891d70f66458416990fd030a486c41d90ef040e4e1427b92610ae206942fd9105034e1a04398911707f60d042a58791221652420dcc013028a40cc15f930103710516009845d1e42010423d802304925a143d787ed028a41b40ee83851fc606e47bf829306ba4fea1c2d301014245c414496391efd0d16183841c855f0db424f97c0841b01b4236820d055e003423783452d8643321a2d28b064a00341a28f091e0a4c8c22d8571023e04347694345a516003401b97232d8605e485f8f670246106422d80212a0e414a157c1930082003486490bb08de116c86382af064a15c45c683b71ec50ac62af94ac855f066c980834507090836036846d01aa00dc23782af05620d3cba9803724165b0c1064363823e4f2a106c45d2faa3b240918f1d041a3b72158c03724160ac4ba9813308ba0d3cba980372d86482c09183631f0e40e4124815b27f205e4aa6832d12dd0d8e905812306c24dcc3d787d123ae0614a838179232610640578f4d2d923ff21b0c02300423cfa18ac4792c650ac60208037241605e456e841918ca0c547f642af806e) (ReplayFast.packedGroup 6 0xbfc12a826100262a7446a868b01561c640bf81bd154227dc15783db152101fe06f824700da0bfc00982f7003a029c108822f049601fc163422f80da0bfc00e80df0422091c00982f7014e4cbc12582c704625d6412c804d0cf24c542d482cb045e2c3c8c2945905f20c22165c06d002608c4125937f05fe029c16583d711a60c0c46d404d802615f42c0868b00990966178825885f3007417c83638c324ad217cc013110e18741f8804d0a1a0be421c843b0a810b2e0368013049619e417f80a711ce0d8c345860d0b0223842ab82cb08d613ac1be42cb88f20df2163d32f262a16a403682ff11aa08bc8c29459081610e49a0421180da0bfc053824700260bdc125826111aa01fc16388d312321142095c2111e3d037e009824700da0bfc06f82cb265e5dbc225867904960dec0958041012e54f43e3916129720084236828d1e910dee009806d06f611b479182d71dd50dee036846d1e323bac758828d02950b2e22e806d048e004c33c837b025611b4165438d95aa2a1c4dd80890c3227fc1ea8ad886f701b412380df0cf2092c236801300da0bfc1658041012e54f43e3828922c231a426094b885973c8c77587f91db108d6036839b042229345ca828d1ff1084676b87f91dd104ae236842a81bf01b417f80a7048e004c17b8211059616a498a932f0496037c35a9185025615242c288e31296254448085c700fe2534118843b2b5104ae165806d048e0bfc05382110026092c06f83dd025508c61188f1e82574c548c285a9007a091c03682ff00260bdc09597630446102a095c06d05fe2c3c35a822f003a04aa06fc013265e19e498a85a9007a0bfc17b88e711aa1a2c03f84112e9a23843c486b10872107c21e838d0036127406f423185ae3ba2108c06d05fe029c123801305ee007410882350b524c54125837b230a08c420583dd80fe0f721f8c95912c6171c4af4231802608c42ca938486f7004c204423580da0bfc053824b04c208d422e88dc846b01b412582ff014e004c17b826111aa11e403f8363060e0dec11a847118890dee036801305fe029c125826105ee235433c807f06c6239c345837b0d624814ab5878111b6235c1e788ea86f7004c20f843d2ac90d8e17f82f711aa04cc44b831506c60bc616b8eba842311e403682ff014e004c123801d059600f42d493150cf2092c1bd868b0afe10248c2806d05fe2c3c1bd80a700260bdc2e082f1081601fc1f884110ac60842208c4711c01102e48189090b8e2412178c06d05fe2c3c35a822f00261a2c053841f04622ca420582f10449102698a85a9007a11e41c684090daa1b44358438daec6088c358956b071a3fbc224440988f217dc99793150b5200f41839469088a10f4204437b80da0bfc053801311ce256411786b5161e46144b185c712be107c118911516522f4c2e08ae480ff11c403f42cb80da004c2388411196109de17f89d30596092c13b4315862a047c08e8f34862b3dec08c8fdc8447107c88685bf04460dd498d424780da0bfc18a824706f5109e5308f1c883b078423c82132cae150c92384b1087d0dee18a842700da007417f824b04c20dec2db83b10946010420e902d206e155c64394f1207110761e482ff053e52ec3da880f0636100420e44a384960bfc76e94bd053e244420ec41d00710ec603682ff08f213ac90c86870cf2239c055857d2926481c975437b884e0dec03683c90b6e115c240883b22c25cf4a5d95e486f701b418a84270cf20bfc130824b006e16dc2518041096a591c2ff95e529760ec43d6915f0852446496a80970b720b4c1bd43b180820bfc01194bb162a1eb48b0846d030a446441d90ef012e5a2468582d30a9a44141bd8731076112d65ca95e48947092c76e8f211e3a008cbac85632dc23b2441c883f10761fb44079161053e5dd4aa189110636002475a8f2b03ee05ec2bf83cd13fd12261e48edd1e3a52f475a824308b604744ee4457af5e15442b190f4884f109c18a444f899a169a220c06d05fe5e3a213c06d05fe0d4a1d2c02112810c56036801d05fe0e942388c710cf2092c0538e05090a109c18a86871d42239c16d8a17120d109e03683a505fe029c24286790847101420ed4f10d0d101617f824b04c2239a1d2c40500da0bfc009840304c2029c238841d25e61174211806d074a109c14f8e48884f01045ca8c870aae3912211c24b002619e447388d32a82185c7478e9d2462155c268441d8026104622e8eb7172a5cba202c01300da0bfc2388679014e100c125826111ce1a2c3a38dff142a37cc2368e0108ae16f21f8c4711bfd0fb62388e0487bb11c465843c985fe195c33d8038878b05e49b38a4f2d650ef616e938903ba506a1dcd1cf14310ede6bc97a51b39051623c84eb08d617d42fb817f0afa4d7439f920702890e9614f8e4087373c7c8349597205d0e4e36686cf0c6d0e2e27881771f890e1638c86830741093e0bf91d3292615f4275847d240e2e2c1278c8885d741b4009906e82c30bac95f40e1883e4caa036c06d01c20e142368dbf071609540b0438b81c201b4227806d01c2367c1c28d7d08da36fc06a8dc308de3704617978f04c2362c6d782f7055e197c16e82931d7e0d7443d8a910ffa17243f79784870b01b40708426862b4a8c23d85ff03c2486427784ed10524adc95d424fa6f217ec23d817f2926))) (q (ReplayFast.packedGroup 6 0x2154158412b848a04aa0e8c1b5024216120dac06d024203d406c8051028b11c4236814500da0414090846f01ea3a4c7178e011d2e3a540c5873b01fa390c0568e5481fb11848f385a50b3e022cacd804f0382038c01882b7022203f43579525137e47fc190833b04a21bdc1d0414588da11c40368461009e11e422184b1020a048423780f503823a542bc85f71f7504860368461009e0704018800f00d2028c03d921f25660e0c1c0821b261e4434bb1842c821f0acc12b804f006207849148101073256dc09a410588c2027c8af81e3294503f620f935f261d0366230804f08f2110c25891fd0382457ca51858f0d8a31cc35784a723fe506407280d926da08242cb40fb85fe108c13b40df82fe093ca4991d324260dc41428b8b036a1ba435f406d88de01b203fc00d218258847b4406d80fe037c0e8800d00fe037c61880fb00da09acb04406d81be01fc07d806d0026373c3338c3105fe3684130824508da372c1aa94251b1a0abc1ae829f155a185c53f40fb81be01fc51240df80fe01b417f800d01be03ec07e81050cf2092c78481df0082414c146953e820b01b403f80df01f6003480c90bf08b60414866825b2b2e52ec82991610bfe20ec9bc90cb07922f52082c45b001a2e5478440fd81be003403f821881f7003403f96f101bf01b4006807f05fe004c06f810501f634ac01b825506aa406c15780fd04860a7c33c942504c22ab4305861703cd03ee08280df00da003403f82ff0cce0954125844110b2550407d41058026003403f887508ba01fc0369323001a04145ca8bcc81bf003403f80130c86037c087936700da003403f82ff08da17ac85d90511e0e5dbc6f38f62821f01fc036824b001a11b480a802308ba250478340fb9da61fe477240df81f601fe00e806d05fe01fc06f8c3f1b0a043c0908ddf028a077c6db85b70cf208446f4855709025e94117421181be01fc0878145024230fc00e8211045f06dc6f64211821e13ac23c806d01be01fc0a2812105fe077c6db8d851bbe5e944fe83f31bde366ca4585c10599051606f807f021e377c0368d851b5605146f483c90aae08446f685b7132e120441f880f158253c46db421181be01b40a283c900fe37a46c282ff0c4e0b6c1308687132e00e454e87470e520fdc5754145824201fc06f810f187e007403682ff08f213ac0a28ded2fae48649ac41458242043c03680df00fe361400e82ff0c4e199c16d868704c2265c1d882f71539048606f807f12f9043e11880df80fe0074117810f002601b417f81212f1e0bdc06f81451b0e3d3c6dc82d504210516090814501be01b417f978f048e36a41db8da508b22f52123c06d04ba0b6c009806d05fe5e3c17b80df048d0976009806d05fe0484bc782f701be35ec6bc82d7048f09141084145806e004c03682ff028a08d605593f8824301b417f976c821f08bc009807f003a01b417f810f02424cbc201844b07a2101c2388d651ae235b42ab97a52911048603f801307a201fc03682ff04c2101cb8a806d05b6199c17f80a70026091414f831711a6239c46a85e710121864b29800900021fb49e2825c821f01b417f80a7002611e497984eb05ee043c98a80df07a2101c16d890708d61a2ca2c857b240d043e00992f300da043c06f8234821f01b4979810f00260bfc17b84eb08f2029c333840705b6241c09088ec845f091c117806d05fe07c2117c247002601fc03682ff08da37941a9822e84b317e49c2424780fe5c0211acd871aea36b47a78cd91b7108c603f9720845f0bfc6d3916f1b6a04ae0ee828b25a1043e08789151ac5043e150828f1b39037e33c806c80ff01b417f824700fe04ac11780df021e16dc11880410cf208d412c82d5051a1dfa12cc01d1a0606da11ac04105fe0bdc343823505aa339c146890704e2313457883bb0112288211ad0751e9a092c1d24231803a3bbc33c8f1d1d6a0a34bac842702963b248b082d710763ca4240824f2979037e095822f00fe091c00e806d05fe5de4055817f26da0a2412582610b6e08c402080df046a54f416a8d031ffa419cbeb94bb20e245842ab883b2d1108d617f86570792035cbeb40df85fe0bdc3438679153a550406f423182fe4db4144801d19363b7477786790ff23ca4beb8489297a48c4b44859b277220e2117c22f00fe091c036801d0b6e5cf433c82350462339c88c8837090211b422b8d5321de081c6f383451efd08c63138230846b01b4292846d051a2934881422f825600dc03f824700da092c2db8679045e010425a8231101a5792118c46d05d508be33c824b1e423b747778f1d0046077414596e12eb220e441d8ec90fda45840fb842700c20d6c75a81152d1d04ae03f824700da08bc2db83ed0256339c3e3911922c220dc2388e8d090e5d64b4484a11c663414265422f80fe1212095c4711cb1037e16a907480ff091c036801d05fe004c17b80df00fe095412582610cf211740958041045e0b6c16a82352eb23ffc7d594bb028a4584839883b17a908be03682ff11aa54f405582892b2104ae036801300fe091c06f82ff04aa19e422e826104960bdc00e812b142a084412c814502fe45e49b68289045e0abc118854d0b0207344dd868b06160f34556423180260b1c16b82311e4d0b1e77682318aae0e32117c35509424a4c07b86d70daa11941e3421180da) (q (ReplayFast.packedGroup 6 0x3fe00680f522f23b047d090a71fa103d60068e831bfa429c72840dd881a465200ec4f1003901b63f684c880d3046c134401d82f2146a006c06d001a01a4007801d01ea0374088847101fd044623d91fd0b72013c23092010062457ca5184f30222081c4df9557028d03fe236800d08de01b4034800f003a004c054837f1d290036237801d0026003410c846f003a004c00690bf003a004c237800d2dde01b4034800f064a15c4237801d002600341ca907e81bb0074036847b23fa16e4230801301fd01a62388068811f013c230847b23fa16e40e092a3184a566a03fc491067901a6034807f00da027c8ae801d002650e406e407f80d206c400e406980da01a400e808f254601fc230804f2b360f8423d9201199212642d18b9f09e5027636e8c9f0e824e9204cc5810421023e00e801300da344c03fc06d001a075c00e8013011d0076238807f027a027400e8099088e0954036800f064a003484090c1084a406c33c8f2c80ff06d40e8847100fd074604c806d013a003c018959b07c2078c083820f2a9a02a203fc00d013201b40da809d001e00741928e792102430421297b50cf201fc9219618813b01b40e893eb027a0272104c683110d0746036809903a2075e04f951283a3074400e800d00da02640eb825710ea041e9e3959b07c25d742d1810683af00740368d132ded074603680a3036a314404c9283013b007404e41b580da0074689800d2ded050e2e6911f03220b349f8810b0a890076006801c811b095c046410fa69a0db424f94ec803b01b404c810f0c0a007409e8143001e197c19281b524d24dfc8f684a108962f340eb8e8b0ae22fcc2af868f217906d6087813d0286197c04c81b5265e0954225806d001e0c941958571090221043f494c508e2476470941b58286043c09e8099036a01b432f803114ba2f34036800f064a0824036800f064a11c472f8e711c2637ec16d8310836b043c09e814300da003c19281d10ae2197c22c81b483a341e4827812b202506d642c806d001e0c942408839107e210489d880f0fd207440da90010f423fd20e8c5011de5050e087806d0132050c0c9d37f0259050e036810f27d604f404c8143159614ba0a1c06d021e026409e81430326197c0e883250b4a181400e82b708fe1b8c3cd80a327d611c471e8e711c262dbc73d41d18b4a167c10e847100da4fac302801d18b639c41688e131052120454c88411cf61fa4926414380da4fac32f84710285064e03693eb29da197c0c985f9056e5b7431186e50e0a143c0e88325014611c47388f591cf5074603693eb08e239c412f8e7a8327197c036879b23ce112c0e883250146064a0a1cc411c7a384c6fd8e4f028600a41ae82dd01e6077443d87fd0b9232d20c9c06d27d6064c41c848108e238f47388e130ade0d7473d8683122d074632f806d23ce112c9f581d1043b01b49f582098ae20caa0e8c4811072064e89d8471028707446fd413d8c0a0074036809908c2013c9e38d172b360f84045873b0382516424c859f19221c4c08b800f015202fe05f81072eba31cca9285530435045e1f0859f0116566c05181072eba0cec1968620820f11840188193022e560408383750b7e086a087c06d0132043c007813d064a050c237907f217e15c413682188287043c09e809900da050c237838f20fd050e0878143027b01b400780f5013211840278d172b360f840e0849f0932078c10492b70d0e02a405f80810e8e106c3718589027a21fc3a185d92a4902fe23c949908d61bfc05f42099a2601b2087c06d0132043c1048229064908460b984f1256a51ccb5894af0e221264abf92b710350826087806d08de42fc22c865f041211c43d28e76841301b478490bf0ae2120441c913b203211c473b93dd1d7e414a087c06d0132566c1f081e3014611840278105278e00c468982572726043c0c993c1043a0cd418e847108de38147468e590cbe116416e8b44832754a4a1984be81e7084475f4099813211b4079809908da08240c94211ab725e12104c471013211b4104800d00da003c739931909b1082604c846d001a1df42368099064a0034036820920f6199c06e8211202a085485d90512f4a0fca108c2db053e553c122812b101254f482887ed0012000415e81f706a20d747b14209801a01b49f584d8840b04a49a180310ada0de46ac8c2d016605bc210933908d1074671e8ebf1c9d06d60f68859258640f416d954e828b2234377412185724574bd6915e81330824036846123ce166c39d812108da051404c8fb31d8a3f947ca866705b6091414f83170bce202400487868133082403681210062022c0a280a90e7606d4236846f013243fc84f8f23206a157c0c58679048a0744add81570f62551a0e8c2eb08560a2ca1d40998cbe08240368461024203d402781c10116051405481d10e76038c0da846d013208142af822f1db2084412282bd07fe0a7c5888a87063e0e744e5422f8abe01b4ad6818b05b61f2c3e4887910aa18ccbce852c84233b640958eea840b40c41228fc9107e0fcc8764099841201b423091e70b4a167c09080f5009e0704018959b0116051405481110d5e06d42368ef9040a426c0c58099106e120422c9090813344649c4809920860b4c15e83b30505082609081b5028a11b42379103213a3f8c87e8f212b5a062c34387c90102) (ReplayFast.packedGroup 6 0x3484544b7801a434a25ac00d2119128e0069084891300348434487801a3432242c00d1a1112060068d0e88ff003473f4471801a436a237c00d219d11b600690de88bb003486c445b801a3a0222cc00d21c9115e0068fce88a300348684447801a3752222c00d1e8d11060068f6e887f00347b9443d801a3db221dc00d1b1d10e60068e14885b00347ba442b801a32aa213c00d1e5d10960068f52884700347b5441b801a435220bc00d21c510460068dd8881b003486e440b801a43aa204c00d2111101e0068fae87ef00347ea43f3801a3f321f8c00d1f950fb600690d687cf003469743dd801a33f21edc00d20ad0f5e0068db287ab003481f43d1801a41621e6c00d20990f26006905a878f00347d043b7801a3b9a1d8c00d20bd0e960068cfa873b003485b439b801a42ca1ccc00d1ec10e560068dc6871f0034808438d801a39ba1c0c00d21610df600690ae86f7003483b4379801a34921bac00d21710dc6006901e86b700346e94353801a376a1a7c00d1b2d0d160068dd0868700346de433d801a408a199c00d20050cae0069028864b00346d1431f801a3e42181c00d1fed0be6006902085e3003479d42eb801a38fa16bc00d204d0b460068cde859b003467042cb801a3982163c00d18c50ac60068eac8517003478a4285801a3b02141c00d1e2109de0068ed484e30034786426d801a3c3a12fc00d1e05096e0068d80848f00346fe4231801a3c4a0e8c00d1e2d06ae0068ef48143010431e92c88107156439481aa8087010c652405d801a017473f8f0f1f9a020c6e980a102f6513411790868143003402e90cf0106374c22f8f0f00823f3473f8f6d250e1eb488c9135210e028412d4083801a01747e68e7f001e028c17f8c6f04b5017600680831c563b047e5805d22c651ac14481d11b2e02ac22f82c3056a0afc7e88fa11f2216747c741d1801a0604a958faf2f124f1c187405d801a3f2c7608f2f00ba3ebc0e880ff1b2d07460068ec11f5e5e24187862703a23e440f1c02b07c2041c107954c83a3198416d8029048a0a7c1ae85e7062e0024942880880bb0034797805d029700d41a7405d801a3f2c0a58d9708be01047c88029049201743d69119012e0b743398fa0829700349f5809f048e3f42041d2b90105023612b87d88107020c006928b02fe4a0c313808d006a4d9c91980930d0e0bdca67828903a236047868ead1dea19840a541d1801a0a240e88041149a025c7a990850f8e0474010916123b50746006817f250636f46eb8db30cc250d451088072c620fec20083cd00722d04a4981912afe55e2046c00d25164a0c5d3808d1b023c347568ef51daa550c09587af0f6a3b9c43487ed101e5e3c0068ef502da3c4a046c00d25064a2c5d3817f011a07440f1845f210a08be10c936c83c700340f141d1801a074422f908521a6407c1568a4c83a300346de8da31bae0a8c0e8408d801a4a0c9458ba7011a08bc1188941172a008479d4231801a3d4c842811d0042475c30a818505a6533ca54801913ad08be006928303c736f46d1812b2f1e36ca046c00d25062e9c130817f0c4e1a1c046917726da0a240e88041149a3d4c84290032116047494386590b3a261c3d78adf03920cca0e8c00d1b7a363c6d18dd705b61984014806d8bce0c5c004806d1011023600686270d0e2b1c32c86612115020e0068e1518c637f473e808303aa02340518d6b0082117c08e8021250e475c3d681852232025c16982dd1ca213840e881b11c7d074600680411cfa117c94387ad2232025c16e8e5105a61ebc4348021023a0754741865903a20b8c2c0823083ab0034730800f1ad603fe125845f074902360068dfd1cfa385404681d501fe35ac020845f250e1eb488c809705a60b7455a41d5801a39f46318e15045e35ac020845f023a008494391d70f5a061488c809705a60b7472881b191a204e2046c00d1bfa39f470a8e3f0052023407f8d6b08be047412491d70c2a061416982dd09be394207fc627011502360068e3f005239f47418659045e35ac020845f023a475c0e8818505c6104c2c0817303a9020e0068e7d1bfa385473797890092114c73092b1106a020c3e69287223a4fdc6b582d31ca2028c0d880ff011a38fa0d8c00d014639bc73e84531bfa012495888330f4e20b489d85b318be078a07fc00d1cc2028c7378e7d08a637f402492b110661e9c43c882d10d216cc3138e8301fe19642ce81b10c624a342f684130b021c9c36c823d0f260d0c382979684bb11e49d6425b801a421c73f8f0f1f9a3db4006948322924c6482c902121b609562ce80f2848f00348a48f910b3a03cca418fa08463003463192b528e61c1424c813907ce38fa117cc511a2503760be80dc84531b740e8421d8a465c8a10cc289149908460068d971e5e3f2c19c8f9083c700346318ad71c7e3854018810f06ba3afc7288385056e06c41718d010cba07cc58141d18492167402f978b0be106d600690cf210e39fc78790b121b64f7422990a720b1051e0068e830be637f207fc747027a051c07f9555001a479c2cd81b50f4a4a0c9ee8f911d823e840798f2e836b003431386851d060b8c32c841681ff00343a386270d0a03fc0188d0127ba3a0c1718659082e4a442e88e3e836300347ea91791d0d051e006830f22f239ba07fc44b01fd04f6006800f1f5d))))) (q (q (q (ReplayFast.packedGroup 6 0x4d7411c8399085a09942d984530cba1b74419885d083a1e9c22285ef056e15fa11cc2ab02e613c49ae951102ca0d745058a33056e1b7477883750e6e11620f7c5871a26043c0188173004e189c2b8816506ba11dc269804904ca16cc4168a2f2a3e099c2e182391e0228b44fc80af03dd161e23b84c88aff07d45814575870a0adc680857506e915de68085758dba2c0a2b8c4770981038627e805d063e05cc27882f102ca028c313803101160e3c2d9845308ee135c9ae832b1a02197436e8bbb14d629a4181864101c1078e0bc819b055e15bc0ad835d07fe078c511456f82f20abc309456d80ba048c1264415a3ee0fa420a45558046010412193368a87150c2aa843a8ad7022404843f98236184a1eac1790336046c0ad8973046e078eb06839e8247048c090c14b038a066c31381ab04e21374330826b0d0e04840ef854b07a9048626e826b04620a9c330862703c6097c2d9845307f20edc09082b92a3e2cd2198c2f7144107160e2819b0c4e0cc417f82db0cc20f5605581df22d20bdc3438906866307140cd862702960d0c05584a303be047c8b182f70a9604cc44d424592ba5a8a0e2c6270336078c0e28661048a08b4bc484ed04d612da122c2db06f209ac2699623100e50d4b0883cc838b1e9425187a50c4e066c0f1848106f609ac22984bf214e58441ea412382460cc4122819b0c4e06ac12d80ab038a19843438404848b09c413b81ab048a198401b88850ad649a415883ff053e056c1ae802924a60c6a2b5c2450cc2344c118825f0b3a16cc22985ed10c6219c43487ed102205b2198c123017d071613086270aa65e3c05582f70a96235205fc0bf03890b4622a8042838b00dc0cd8234817f00dc19882d1017e1434251926905b61984122829f084654f40ad8007038902fe19882d1006e066c31389b7025a05e427895bb2cc612642b4804f08c20f840e08c910b2602fa2b4c55f02565e241e6455f86f615a41ea433185a2344c31386870662128c03684b686630cc42d9978904ca12fc41688330cb21674156886910f2107430486310db21b7438287271cda02042bd878e86630dec03684d285a30cc41998371059a0b44106835501c60bc412e815b067a062cad693952b790cc6689820d86660dc4bc4838e82475b0c0918271006e075c0cd823104b6196408f975302f24fe4aa68133055e4b2a091c1d7024612dcba98371055a0d140cd8133055e108c2a1855f06ba08341ed4123aea619cc01b819b02660abc0bc93f92a9a0cd418e8331065a15ac2b684d90246134412482dd130515b60cd81330cb2157c4d9854307ad15ae17884d7023619644d9455f855a4b0c3fe87ef0b3a3034079843a8123046c04845278cba1b7420e424d849a11fa20ec453083a099228fc5732ba108a6011822880db091433082a300da00042f3406d848a0b6c33082a300d902c627880b0883b20cc3d3928c84cb114ca96424d80c601720ffc15b06ba099475f40f5855a01a2031c519048e066c31380f501520b2cbc4838d0116142c22f92c9023e018a07ac1ff0a32091c0cd80f5014a142c08f824d0b524c549bf82c12e1e1b9409982e31155093628d8659049a142c020851908be066c313841d09ea0b7404b87c7018e4584b518438883b066c15984f1018e1464285811f08be23240cd843902660084454975123ae1a1422d81850af61072126c50b071a5c8c9ec843881eb0bfc0ff81ed048e146416385270a3e066c313805704ae14bc083851b071a19642d984532a5a051c07a8833106a0b8416f92910f4e1f342cd85ed251a1b7c3fb824c83ff0bac28c82470336189c0ff80a905965e241c6808b04d3329c28541ff85d61464123826903fe157a2b4c4530ac5045e07193c7022d158ea9691c127ed07fe01888c90a320b1c31381ff0ac6112c22991ed08520e3424c9459022e1c4c648456383fe0bac46482c70c4e158c38c838509ea0a4c75f939d0ffa062c40c845b2a5a1a3c096838d28b2045a2b1c0310a3213cc1718d010cba158c91893c70b360e34946947f2a59158e1758439021e046c1ae8b6900e626d2134c2470336142c22f80410046047c9ba914d2ea21ebc3d6838d08b61f443f69119270a025c06382dd087213d42fc851b0b3a0ab4134455f848e00c417585190c4e07fc045838d0b66114ca96882d106644ec3d38ebf09ea0adc1c284f305c6340432e81f3166e107cb30932a83ff0bac28c851b1a2619642ce82ad071a114ca96882d106621a43e887ed0f4e1824034928d281e1c1421c82e308b61284b1a40cf855a0d7406781fe86c3130426b8361023a55122aed79109e9155e19992c307a90aa65ca82f101420dc2006c00d0551155600685ce82d700340b543e5801a0f922a9c00d174d04c600681308aa3003434842e3801a0b8a2a6c00d29c9152e00694ce8a93003490740e7801a039a2a3c00d2be1150e00696488a8300348734539801a30d229bc00d1a7914b60068d348a4f003462e4525801a3a1228fc00d18c1146e0068e828a33003473e4517801a3f4a28ac00d195114360068d2c8a1700346b54501801a38aa27ac00d1ca113ce0068e8689df00346a144ed801a34c2270c00d198513760068c8e89b300346eb44d7801a4092269c00d21691346006905c899b003487044cb801a43a2264c00d1fa113060068f70897f) (q (ReplayFast.packedGroup 6 0x26e110931d044902360808136809b114cbe540438136017c021800f014e11d40078627009a007c046932f0806112c2a5913927921f1c08e91612972036c9bf824b0911036e21285491499023659682a514990136007862706860a7429c835b05b619842bb85a9262a100ca2c804d05ee0c241b189068087010c17f80d50136017c046815508ea4c5416085a901b64dfc102849d0a5a4d4c9aa86830c464bd437b86f52701036e98a848f265e112c177818d0082063c0d882ef058216a4220843d088a10ac06d970f05ba195ca9d842c8363007c020811d250e05948eb93c90f5e061416e87d107a2324c065418f831a4cbc22582ef031e04749e482dd07a20f740ec418f887a10ac0ec418da62a0bbc16085a9007a14e41eb835b087651640ec970f0c464bb422383530a1e156414c8165142105560518c5106f22b5cb71408d8086026c02f8475011a11dc26c847108be055426882dd279204740b5415582aa05ae95c84c082ab007c29b811d23ae4f240c282d3036104ee01e839506f22f8423183990852047424c8319279102360518c510421010e218805f08d2026c02f808d08ea10c42318be108ee136423891ed00861302046c13b02aa02342bf415588ee13040a184cd095a16cc2298431007a189c27881732a2212f40aa856309a1055615981652e62294a09dc4770276050e23a84708277028c21886270afa050a04dc05f0c4e026c00782cb014e142c16d8661149a092c09d8687120e285c473413b8596100c14684f481372324163824d09fa189c258845b0a9e08742d482c1262a026c1028263093a1a0c372935509e60b8c2c186230e5246bc604409b843a11a439d850b05de13d416e862708720474285843900424c5427e813b00820bbc22d88c9058e05ac25284f90176120c04d81552d5e4c441c1837307de04dc4d389a30a52260204dc185031a063c04d952f0f8a1f44b0544a5a62a0b042d484fd094a2be2258c24d03aa0bbc27a82dd08d2517c23c82ef262a232416384fd2ec6064427b9385094a1a6425880bb2e3659ba252d31509fa04ec16085a911920b1c01e93552c1e28ec35d85e90d060c8c27982e30e162d42234d32f2686118a1f9c45f042d084e2398e68840b169425292bc81c304749e4405f81c2017c1f940fd842603f202fc0e10b4209a402f800f0b1d017e134847500bd04a6020845f2285017e13485a100be038401d852d05fe0354013812906b601043d583d108ee11c415b85f925f2117c1249143162a1eb40c2911922720b4c18281e92b3d04a609480a325ce0e0413283d9105a11c489d9345040a0f42134c5a108d2003c13482ca88d309342d0805f01c208742d1850b0082157446482c702de02cc07b9339093a4f6c2344307860e11e410993db08d2247a2d1c21d014604a4973838d04ca20b489d8ebf040a13d22d0c0e105f211d4175441d8cae1a0c20e86dd0655017e02f80e107e70fcc2ccc4750a01164e1ec847083ab0874126405f81c2017c00781d503ea163e23a848919020d6a0eac1d50871017e07082ff01aa017c0fa857f08ea10f42c7859906b5163e296843d0c4e049c01883810a6209942d9882d22764d141e882b70f36546a2bfc4750a4f11dc23841f588ea0be202fc0e1049a0bac21c8491005207d4020811d08be092402f87af07ef1f440b58f9c83eb142c051843909220bac3138031043a15e4298838d04ca16cc22988330f4e07cc2b1893f126e13d421095e283e716cc32b868317760b8c27a928d03e617bc15b81f5166e222c57f421d88e6146a0f7c185003e475a070c0e1043a47b422584fd00ba07bc00f82172572101a0f7c0e1043a4ae40f7834e843b47b410e805708c6031e95c80c6843b48c42cd84fd00ba087495c834f278e161c1878265105a44ec9a283c7070a149c1fb421d85fe0354918859b23da112c19282cd063e4f1c3ec8bcf043a0e3c11e833d09ae19643294375823a1552064c2ab0b1a1f043de87f30fa61ce454f8fc70191084623b84d281c3084407084fd00ba0dd421d801f08be085c212437581c2084427e837500b9137e132858f10590dd6012855304ce117c4a095430b260cca133c32506860b6c33082a1062e163c404421181c2099c1ba821109fa0174013843b084e01043d5845f0492450c2228b150f5a061488c913905a6137a108c37501c2099c27e805d0c4e15fc1a78133014a08443d58249023a225c18783c722fe4bcc1c2874308ae0fdc39488ae8aff15fc2ccc0410b2b117c8a185938f5e163e3dd858d804e53aa2bfc57f004e0aac0b280870f82200442b934507ae4bcc1c282b7088e0d4c39485590cba1b743b787710e0a0fec278817309c61dda2bfc39508c62f8413285b3105a20cc89d87a7268a0f5c1c282b706a6197436e85ef083a07cc58e823d11165a621bac37509fa15c402e437581c2099c27e837500b9032601380c88aef11dc26c4459a68a0f5a1bac0270556059423b84d90082117c2f0914284cf13f402e831f05e20c94098845f023a475c9e4818505a611dc16e84d709be0c0a070c0e1001e07be313840701525e24045830e81c3038427e805d03de13f402e8267021e109c01882ab06ba0dd41e38ebf01e61ff42cd881907c209941874375870a0adc2bb83f684cf043c01884f10c4e028c0b9935d01163404155817309e2) (ReplayFast.packedGroup 6 0x8c07f40eb81c602d41618351008602e405a80e305864db40ab93d10bf25b0c082811f0ace4c5c02b8011026604940a383a10e0a03ac2209385229a0e620a3c6270d060ca42c5825113ae26949f8841f13be18bc4ec4125867a0bc49c282d1071d041617c845d229a4e141c040eb8ace047c020849102ba507c28383fb109a214488c9161012e2b6c10040e3817209342b384fd016a09fc021811f0082015c00880a5058e038c16082ef265e4c5427a844b091e0b7404b87c722c220bcb51806109d2139421c823d0952098c07583af2b51038e05c804300820bac01180e309ea03fe16e80970f8e458407bc45f26e9038e02180230172047c05a85f908be4534ba8838d270a116a05cc2ff01aa02d40218041002202e4161931709c24db4071831f05de4cbc98a83c708960b7404b87c722c24a1c213826301da0cec9d340e3816a02e41618351017202d4161936d02ae01740218011084e12440088427023a01041ae80030faa1ecc22f92868173004428040b583aa010c00880b50992047c07180b90ace058c0d093d1030a519c26640e3808602d40ea827f098202e407184d7057e004426484c102b64f4426685370082189c22f82d12d46134c3d681cf2232451426840e38022132410187d50f66117cb5140b98ada11c205ac1d5016a11cca108043006e01042b682f904a602e41e840b586ae0754239804304fe010431380b5057e31940ab93d102f214b421e845d27b20e040e783d108be0b7412240b58022010c02b8133023e01042b682f904a60f4415a800d055a2634031d34d06da1b24a82404d8ada0d6a021c04301fe0134a10850a809b0bfc06a80110c4e1e9428082c700c602d427a82dd01c60e340a3804d0582195c13140e384ae013cbae81250436107cab240b58f4a01ac0794043808603fc00880b5064a142c1a780e307ae0a4c9ce81850316519c22340e3806602e60ba8418816b02d404f916c816b0bfc06a805f05d60b1c10e80b509ea02e41c680e305264e149ce818b08b502e6132882d22763afa05ac21d058e0bfc06a8627016a03f449140b5843a17e415b81d900be0bac0088627071a170c1328453105a20cc399884f0f4e116c0f985f9056e187c2cf859b0c421c1416382ff01aa347c8f581d9040a159c01684fd02c6141c2478429020a1974279870f0d5e02d499a80b901ee14fc29e8535081e57aca478349068209f4557410588a616cc9468bff098614d45fb40ff81fe04140e1850b006a0afc8a48011069e159c2a1813309fa189c23984d905de4c542d483d72ec6088c16e81cd066e0c8498e898b13420f2c4cf41cd8b524c5417793a72ad61b241b485cb2d220ebc4d241c38f4a095c01784fd0c4e11cc28d873b05de16a49d38531071a13d40dad56b009a195c2e5410580ba09343d2812306b503fe021801101fe04cc192850b069e10ec2a180370ace12440ae820303fe11cc3e983d709b21f8c42885f9057a141c97c836d2c060f4c04840ff89fa03fc9f5857900be0bac21c838d0922046c13283f7105903fe00880ff036a041418481c308e613020e1c11b092211cc0ff84d0820b189c082831f078e132489e830e836b017c28d82eb087213d401482dd2c3e1ff43e9938d000e094a07fc4fd27ba03ce1ec851a808715b412682ff0c4e0d6c08293eb036900461b1847501fe004463f8318802303cc021819b04d203fc020800f002231a410c822080230d8c008803707720dd42a7854b0c4e0bdc020800f0aa6098454b92ab0386073404b89f7152a1f140b483bb22760bc4197844486eb0cf4204837508810ee607f8389857a003c37e40f38086003c07f850b18fe0d8c07f800f064a0d0c0798c69057a04ac1eb40f3801e0d0c1928037053e0b6c313843b02d20d740f382f707ae03cc2cd8171077210ba0f3c0370bf20af42a9826103cd010e07f819b0712560c021438981fe066c98c826886c7066c02e808500850aee2fc82bb24ca465c0f0936f07de113a041c62701050c2623984d6845f195c8db80388023004417f8319061208bc1b1821918d10d8e008822f01fe0c640b8936708be0aa2117c01105b60c6407f830928be0bfc0cd808500ba13f4313843b092205a40c884f702e2526c37e814f26ce594c05d8325143a0d7425386c91431004607f8319061208bc0208011044300cca268c6902f656ecbb782890a9644c42ab401186120c6407f822f0336021402e83630922064427b8171029e4d8c9b38011015e47c4add822105121f5c400855686c74c64212422fa6320d0a110c169044103fe1c483190336021402e836308e603fc0bd822e81ff03fc260438983360c64042805d07120bf41fac473097d0e260cd8319010a01741848aa309fa189c13083330aa612fc343859d0cb21c341fa8ade86c70c64184819b010a0d4c02e435788e601721a9c47309b10c660cd80428613066c3db804285eb015c202428d83360bd20dbc9b7036d069601e81a481830aac06042258fb2003a081c17502050886010945281b332b406c407f8ace01fa101c1691f35037605180dc83f70a7c1fe418d8d4a0632088ccad022100e617f803883cb1a9c1c441d983ca4d7a0d8c6cb03f5030601280c0835b144c513418f893e30920b7c3570a09030e0b780c2831b1a745cf4155835a569a080c6e522a22b2206dc5650405))) (q (ReplayFast.packedGroup 6 0x11d41c640f388ea142a036c0f9016a0b6c00280270022189c03683ff01e603f4bda84710cc208b415395530702062c06c845c81fb02ac8b1835a81e70b6c00280270c4e0d4c0b1817501e61a1c330833080db03e404280b5016e03f417c806d08e103f600283530cc2344c0ba936d05120b6c1ff847310ee134a07cc0b5004e004405480050172039412685270c4e48c49e386870cc2547c23b895f0b66134a079c0b3112203b6239978909a5039627e847501e502e62bb850a816b02e405a8005004e0d0c072833301d71cecad240e581ca009c002834309020d542b3816301cf009c008862702ea293c17b854b0ad2287c06c8584817302d405c80e5804e02142b684888173009c1fa40b5817202d401380050686064c24440b9804e11d416540b5804e001400880b50c4e0d0c25f848901524f1c91886870a9a547c32c895e816b009c23a8212808705d4059814f0e0257d2002c04300ae009c00880ab000a1404203821922b9028623984c8800b010c22f80b7023e015c01380110156189c00280b522d200f42d49315049a0b2c24a82db01420bdc21c889b01ca058c45a40b5800a047c02b8011016a0aa42aa8b8d05d502d60028057004e0044055804109120ccc1658023006e48749ba8b8d0249001602b8027002202ac05c80b525921f143e387c92276458490d9375000a07548bb915d02ae0a2489583ff24aa0ae41e840b9823e015c0138011015602d4154855522da0baa05bc4fd0ad902d601383f50911010e00f80270022010c1f984068087010c00f80270022047c22f93752792475c3d782d305b6152c0c287bb10d603fc23b8333232e12fa021c0112dae009c08f845f08ea4f2416d8488804f009c075803d05fe035407380b7008602e404280110a72029405a82c10b524c549bf94590266150c976815f112503ae07380b7036a010a05ac0e7016e02d426c40e7808602e408f80eb01da039c05c811f0086007c013845f26ea1eb44159587003e5d4417f80d525460f741e483cd270a11dc2688af526a903b607381a10085039e01380430172047c00880b705fe035417780e708be4f2416992a708ce007c9ba87ad1056561c2ea91d7030a5d4404280a510d604cc09d854708ee224c29b84cd028204e4975849281cf009c17780ec804f03e402180270172047c07580e7003e004418181290f5e0e5c08240eb85ba03aa07cc0e7004e010c0d087ab03e903ae22f93c881cf02d405c8027023e010c00f80b70022039c05d8133010a029408f801f0a8e4f4422f937511461ebc23187bb01fe0cf497984d681cf00440218085016e029405c8027023e03ac09980e70306224a075c0b505fe035401380430172057c9e8847505f211c4296845d229a0c1c1c040bba3da112c5d691d6816f015c01380eb016e010c05d83d105ba038c1c0873b0a4d02ee12b80110c4e041c05a80bb05ba038c26983790a5d02ee1ee852f09a102de05b82ef016a11c205bc02f04ae0acc91481e10022189c17781072e6202d429b84d301c60b4c17380b7027208ecb2e849901760cfc21480670035039e0ac80e681d711d4021402781d6010c07c802702de06d417f80d50c4e566c230804f07c212740e0859f27b603f4ab2859703d60e1c10d41a188ea0f4207ec2ff01aa03f20b7c027018e03e2013c0f901d606840b78325004e0e520b7c1a1008605bcb7180278086009c05c845304ca503c41688350f761f3423a914708ba061427b926f02ae53a20b7c1a10166081401d82ff01aa010c05c808500220b341c7845304ca158ca07883506060cf43e685f9056e573c27b911d228e0764169818504564cac1d981e928d21abc246842f02de12cc2cd935b2cba10741a041a1a3da04b423140f981d6010c07c81a10af206d623a835a8343010c09880b9010a0044313811702660c942a180a501fe0aac3e0889910020adc22c411785fe0354acd8461009e0f8424c81c127b61c4c08b40f9808602e4042801101f204cc2a180a5028f2f8492e40f9808604c407c81a1028e5b8a0d0c1f5008503e607c8043026202e40a3839902b206841e69345052a5b520d0c3990062043c155835d0ae9051e021801104ca20b4082c7bb01ff151ca7440f981720bc41c7845304ca158c278883106062a6490d832b0ae64932075c0eb008615dc09680ed816a050c02140eb808615dc6898043026200442a3821104ca20b43dd808708ee0aac26b40e381f2099205cc043010a017c00880b9016a13249bf96d68173004421380b901c6010c042805f00220bbc99783c708960b7407040e380220d3c00880b90086021402f8257007a004431382c105de16a439d93a72e620f1c0da830e8173132405ac477008702d4071804300c30b0c1a84043816a038c075932f0086015c23180b900c2159c27e9315091e112c2d482ef05864db40ab93d1006e010431397630446026c0ed801701da0b7404b87c50f92213c89d921b0a0e09bc1e9925481db11141e4928708f21ecc2248849095201fa030c0e30172048c05a80eb265e112c98a82ef01c60b0c9b680430172047c02083d105ba025c3e39161250e018421e823d01da4e9a075c0430172038c05a82c301d603fc1a88041020a008c07b81258f5e1eb43e89119012e0b741018444820b010418182f105ba117c4ae928681ff01042b682f907a2) (q (ReplayFast.packedGroup 6 0x4a60c5855b0a860364a07815b08aa10ea092c3990ade0e3a085c4410ade0cf2082c00d01aa03e610380372a9a4fe418e8335141203d66a580ebaa0a26e4b03857b2501023e006801101d6023c8f693c708960e3407a80ef89d611f490c838a811f03ac06a800d01de023c68940ef80220e342298011071a03bc07ad40f08b503be008800d0a3610e406a838d009200c4163912f1a9617eca76842901de1a04a0e857b104e042c9718185046620d488b87cd2b8903be2cd82c71a96081c08d84f305c615cc3348091095251b496f882505d503b6256809081d703ac00680c7818e5c8a075c0110a360044075845f0a1503ae00880eb0266003406a850b08720b1c05280212d465d443d7845b0fda50141038d4b09ea49745b992df05d6167414b8c0c81d7046c08f8d5e801b0034244800d07e9039e0888d1281c7117c3348228817352640d2400d802202e4071847108fe027c3d2916d013e4574a1c838100920a248bb815727ba0f4417c8005081a10f400684530b3a5e143f587f1229620ac410961f294e10dcb4182d308ba16bc88b846c81c702e400884730a36027c071916d0981038e04f915d2872134c9ee84d10f4a135c0ee82890ace046c014835d04061f5c3e887f3108e114cbc280e903ed01fea5293e700fd03669cb9146817302e423880b90022146c26c845f023e010400285410ace058c9cc84cd0176130424896a3017f1ebc3d9884f0fa2486c2838003079e495205cc0a1004e02fc05c801108e60e0423f845501b202ec21e40d988fa5a8c3d684f72d2d02fe05c80d50022009c08f84730a5a11fc22f8207017604cc21e96a30f5e50143e887ed07a20a6c05f82f9057e06944c8899d0e1211b4340860708422dcc95b40bf8b3a03d205dc47d09ee05d4a028fc48173004405c802700824f44ad981570f8e4584239847f08be31948a182f8817311cc22e40a1800a017e239840c809b0c5408d8d94802303540028011009a11dc26085410a6e046c02f847508e24a8c04784d308a6504402484cd1d7a132c2b986dd012212a45b54091886a20c442484e680bf135c01884c102b2046c29b80050a82021423a84711a26134c024939b099a50149bc8d4b09a217eca768429052a16b436382cf02360d7404880732a3901360088477097e01340028541291a11d41cb8470809b04b40a1401181aa021400280a5002204cc2a1804d08ee13042a0853709b2056422f847527a2228c23884cd08c64a8c27b8d4b16e65032026c011026211dc26c84d7025204143d7402788e60d6a008c57f0aee047c00f80ba800b001405c80a1009a009c02e808500be004439d9789061d0286008804d004e161c02e4027809a009c008800501b2101c16d80a109fa15e4071830e800b00440268005069d028605f80b9009a0014008834f01ce0f1c05080eb02560c7a073c0bf149e0366008804d014102fe02680110b3102e602680270022101a036c56702ea0f140b18a1f0b0a519c29d806c816f48948ce80ee816b23c420a88ec8107060491984eb28ce02cc0cb94af0a760072000c49102ba046c9f18001017101ae8ec8cd10405013603580b5006e021401380110c4e013404182db01b202dc073811b00ea02fc076812480eb45a49b382c5265e16a42f5807500e60bdc10f898b13062eac18689a081db159c16d9789071e198418840d9815604cc2a1921d05ee226a041c0b5010a00140138343084a02dc08d80f906f6159c0ae849104ca20b442787d10a0e000c013837b04ca20c490d83cf034d0136041806b016a04d402680d901da048c092413b898204e6239843c809b02d4042800509b211cc02641358a4202d400280270c4e0d0c2428487084a12fc32c80d906f615342298265105a20cc418884f10f2212431880f90be601fc113856702ba124416f82e1095e1b7436f850706de051207cc123091103663138d13038a0362079c4730911020e03580b5010a009c0088627010604d416d80f9016e039c08d80f322d24d9c99781c50bd601cc2c2812505ee159c4d240f381ce02d401380bf024a1244bc480f2826b02d40428005004e0d0c20480b7020f50441bd40b7816e15e2041c0270022189c041822f0d0e00e43a385730b120a32079c38107320e3c079839a81f302d40028027002202ac0998543088e45dc2ad818b114e055444a4083804e004431384bf08121a1c04086590e8e162404140f382ba00a405cc11b2b9102d607c824d004e004405a800505b602e4054862701e6022c0834125af120e02083c2db07fe1984bc4820b073103e605c8027002202a43138005016a0b6c07c80f38152189c28581330a8610ec44d82f70806154c13340b9816a0b6c01380110152001431380b90d0e1984483808b01e603f6b4d82fb07060dcc09a40f39152046c073d789073102d601380110152001431382cb068612042128477097e022c1bd855f09aa137c199406d82ea02cc527835880d701b405a806b01e6021407580b701ce0be40958a4f07a1039e0b18567037613f407980270c4e03f406c80e7041903f6073833c81e700445c6406b80da02d43138027002202a400280f3049a03f40458107265e01ac9bf844b07a2158c1c04107af1204b41c040fd86b64dfc91883250aa60984150866111ce185c46940f3804e004405480050c4e03cc07cc08b2f12) (ReplayFast.packedGroup 6 0x1674156835d197d019e3348a50809f0b54027400d88e611fa000c0050002003428b406585460774b6095b92805013e18b8807101644648b0977d29710036006800100265ccc264402b88f6013c2308c5125ce110c1f0836b17510036000802b001a019400082071872330427080f480cb019426d800c80cb019402b800d006e08d40328001084e047422b805702660034033974b061d019e01b842709c206dcaa693f9055e0c7c196810c80cb004c032800d00020d3c2648457027a039c1878049095a114ca52882d106620d443487ed101e1f340bc936b078e48cc0b6831e80cb003400081d7069d01361258a808057001428b400d800a000400685168023114c67a400d802600340008586801b1404000c00d00ca00040088a4f006e05d456e82f72ea6001420683b1005612d2008c00d000a0044033804d000a10fc2068411004203dc03fc5670922057405f406780220004032800d27d615e4002834b087e103425a839d02360574248856707fe114c03f80d9034e507c25784ab03121f7c3f18707223220ac417911d280e13a416c80888023000403280372d86004411a402b85aa01b2008c00100ca00ac9f5800d02f200449b395bb07ca0ffc0334065800a00340388065018e0014032800d009a04cc0008525014a104421f804102b2224c2ca82d7265e17ac22583b105325be2044c5b103610196032800d000a01c6292806988ea1032032c00103260034002800100ca13bc48596cb073a149421f815900d20b5c26a852f07624b9425a4069804a056408d80ff05560d743e087bd0fe61f4c03486db000501960068001000a105ca08839d00a3045c028400d80260006000800501de019400682ff017601c40198181010713c40598ab1016d01c605d80050002150400682a700ca0bfc92883fb087e0e7c08d815b02f225c403382b90215019e002843f05fe0bdc1d882d507a9019600280010a82017c00280010a82003415383ff05fe02ec0328689081615cc8db8709051a24bc5898bbf0112143c51f815b24b610fa032c0bb001a0ffc0028001121613bc17f84f102f201c49dd886b1562136c019946b24b6458c04196b3016609ec13c81950af6477c24d80ab09760194033928f23a2034a038c0bb02f20014000800d07fe0bfc21f811b02b625dc45d813300e203f4343830a81df017c2a040bb800202c6002854108ee1492047c04101610006000800d05fe023c055916d01dd023e000803b011e003417f80ef01ce05d404992cf01760ffc2c28143020613ec8c4810502c628f452f926b0e1a27c40c584cc820b0e04a08845c81df023c07285928163090cac78200811f023c0638000811f000407784a1016100e6148953e800300040068039011e04ec23e8515098210ac17f84eb1a964864a8284450522041409980ab0876150c44c9779041e092c44b410585fe0412047c001098204e40008441007200dc00682ff046a062c073819f073100e60478001824a000401c811b001a11c42b384750a365014268812909a6039c26c80410042117c3f2958882530b5488e88530f91049600080390236003417f8135015604c48bb81570252159c092412985fe02ac8ae82890266081c8bb940505920f441ff81a505aa2284456812929c60fa48ce83010786227209ac001007200341ec80e708e60e04a0283d105aa4c343e5880f0cda588a000c039026a11c400084cc826b00e408d800d05fe04d409980ab0b0a229c0a1c55b0ace117209ac039001a04c40738135000250441c04135823611742b3815d024b1244092413180720f62094c89b0112262a01cc0390252003417f93d6807304a4099800d007213ac23e813109b2146c0ac921909a20a3c0a64131801a04a4099803908fa13ac08d82ff015604c433688a88073003417f80ab023613c409a8039028d04d626c851b2b1a133201cc47b023600e4098c11b243211ac31d889b05aa04c201cc0390ce222a2098c47709e904a6094800d05fe04c407384d301d6504426641318236003417f80a90a360dfc0ac84d300924b949cd84d1280a1332094c131001a0bfc0948105001a04c4094802b01ce114c08d839b0cda553414486ab079a0ae40a1412988960bfc054812909d611f4018837f085248646448477071a13d42798291028904a617f80a90896046c018837f0852562c0948135031612b446585611149051616a88ce8263003417f8131028a041607380eb89d611f490c8207136e03ac0828d4b0096035a0a2c02b01ce046c0bc954d051205141cd866d1f1a0f2491981e3067905160bc811b281e19b435583cd2466050e0f1838e82630bfc054813100620dfc0948ebd1a0211dc17f804b05c619b44b1413185fe02a41bf8131026b11dc22d4131a81e04a623b838c824b0ffc386941e820b15ec64489b8811f15c421c400d800a023c00684b48023001425a400d801a023c008810527ad041e278846b0bf648640c7852b247d0416008800d011e180c2408105040e03d2082c011011e102407381068023023c00882ca811f0034047810503ae5d4c0028411023e04cc21f817918ca042e2b782d6820b023c00880050a49023e006808f020a00cc0c0841918ca5aca082c00d011e075c047813301aa003408280370a8655349fc82bf063a0cd4504810b0252049423d93ff0bf6063ca8293c32c0d)))) (q (q (ReplayFast.packedGroup 6 0x14000800f121613bc0088127006202f49f585250a5e0b5c087801782e613c411c935d1a01004600680050a820034002805f003a010402b8005001a242c0088017000205fc94591410afa524c88984b5087e123c24c8021023a009c1ce845523ae4a1c0c287af0f5a1f443f691191056339ca4f9391076212a42d781df0a8a0b5c28480cf0b364e0a013c017000205fc9b682890022524c24f800d000a450421f928b096a007448584ef035219b419383b0803b005c0068001000a007402f4011802200340504011800a003400b80112ea610fa008c027023a003400b8001000a4a2c25a822f004e010402b868708be092c040801101c60ec40ef82d6804f0014000800d002e1edc208401da506104200cc4750a49005e058800d8026003200ac6e522a25412006c015004e1344a02800d0002005401384d10032513463784d9003a01040bd8017099a12fc26c84d704864db414484711a7614dc05992cf267251a48c4826108be450c3b987b50f5a0204407882b0cae3e2418d84d307f616e455c84212705009e00a801d09ae00040068019289a12fc63783eb09b10076000801928be00540068001003205ec91984d118de513425f84d91a7614dc2668ce70f8e00ec40c8f8909a5006600a801708e20034260802b09b2006426b84c1008200dc0008aa3097e0d841218066803300ac00a8001001a0bf425f84d9004205c491984d108be013200bc015000205ac00a800d000214dc69d97d7099a4a2c25f928309b20084ba584d308be092c30a82d529e2134200ac015002e00640138041003a17fc9bc8078803b003400c8001002e009c17f82c926da05fc00e4027801a000400a80d5049e11cc5518488803b11cc17c83d1048619b41af4019801a005400b847d0002007401380b908e60004a02945f00ae000421e811d040e00dc0b88191110649d4559806508da0ed4a71801908020dcc04689c2804f11f48bc92a301bd0076000800d002a005c23e80d5049e02e400e945f00020bf43868057084a047417e842502d25014103817109ee220c93a951122ee25fc73693a329c6072409b83a701b5007617e8488802f000400b82ff001e003400a8539053a5f5c0134017801a00045518016802b01bc0278041003a005403cc47305f2117c8a187af0f6a21a43f6880f02d901be00a806f01e5019e63b87ae8073195c3388080803b00340008171001a013c0378015246603cc020824b0cda00e423983d0802b0034ba9800d00020054027805700de077c2ff803702fe024c14493ff003a0cf420484410736090c1ae845505e6462c3d788690fda05b200ec00d002a17fc9ff800102fe13c4a8884bd009e015c03781df00c601e4044824304c2118c5f08aa5157e0d742568398802b0034027806f000200dc0bf80930592015c22f80150202012c04080d7036e118c0334015806e05fc04982c909e254448bc87470b0202044dc801d093252bc3c087850972005404881af099e118c23d813f036d024600e817f09e25444afe81d319a621c2044c2f12e960e3a03cc4252e960dea037c00d15460002032c7090e1a11b2027c00d0056111c01380012516005cba9843b009e09842a983250b3a00a403283d70bfe0abc9ff835d00a7118c5f08aa4809f0004945801702fe14e491981b707ae2f84b368394805700343db800080230a44027400d80220034044401187b20036000800d08fa13ac2be920700210036015800d099a000402984d32e96130495c808880a700ac006851b011211ec22f8d3b0a6e000402984f102e602dc9a08925243214742fd93c30359014e951847b1a7614dc00092b909e205cc9a0818d098250342fd8053023a122c0f787968057003400084cd09b2146c007802b09a6114ca53883110920244037800f0056134c05180311a7614dc266812d09e205cc2609511097a026434080790b020bb403d409988a612b42658d0101390246006808981ca11c2037c001001e095ca46802b09a6133425680a31a7614dc11284c102ca0264278817309960404a888844801b11dc0064053a54651b43574017801e0d0a008c06f016d003600680110002003c053850b11920b2c163845b0cda005c2c080bb08725c8c6a480fa802f2324000800f0096005a008c473002100ae051802a807700ec02980c309f2068a008c477002101e605185810d02104cb3a82ff01aa05cc08996b12ce64a640978160802311fc008850b0112000495c843908be0b8c020845b09e61564163800105fe035408e802101c60bac95180ed071a475c0c284f10b2252a200bc4f30cd20b8c285804108b61564000807901c6005c1758101180101e61718115023a10e4250803b02fa5d845f580f1098a478c5fc40178a16117c279866905c60104163800101c60bac01e810100ce279c23181bf036611ec492842f1a7e234495b401188b602242798559000200c4051802b1a020b8c1c68669009212b422994a7012220cc41881150f4e2124008848f29da166c2f8823d0fb201e421c8017018a192c0b98a548113116c044850b0002160417f80d5017613fc21c40bb858e0004ba5838d08f602dea3993410bf6063a044c0010b021a04209845b058e028c01580dd071a10e402484ad08a610d441687ed011213d405b97d905d502de05182c705fe035412b80988113523417482eb068e) (q (ReplayFast.packedGroup 6 0x166014835d07fe058c14f805105b6016432b954f2aa620244038189030e207c88c87a307c60f7c89a83930e0e0d341d58009008e20740fb824106dd0166028829f03da01640058007197244d42cd87c51f2644ec024405980520d741ff8163053e01440688059001244d43e2881f0a060f8a02cc35d19721b6c06840198002006202ac00108e612dc007800100aa01041a24055803a014489a87c5227605c49b38389009300041ed8ebf06e1007e0008370803b0004251401ba7b245341784011a6ce0b148b480350bf248b493281e100220aec12c82e5064205042d3801b06ee0152008d3eb0429000e89d87d10006032c00e800b077e09d2002c001003e0d140248423000a014400883db0f560dc423a937f08dd0046000801f0092108c002801108ea11bc9799722803f00045eb80010092108c0c9957680230044000834480230014028806300ca081400084510022112c8f68058802300041b887ab07b617e412484ed0a1a007c020821722861854a8084a30f5a0b4c1f882b7223209441d6801080cb018c9bf805880c7012402fc00108450166000957680af0ea41ed83bd06e1014600680648093003402f80bd010a00040028057068a01241be80510af10126000800500ae0d1402f83f100d20dc4018800d083613b4286804900b20f6c03587b9223220ac04a809725620614169844b00c610a48f393db0932019a035c025017a03fa034c001001a106c276932f0e761354225837d0ac60f6a033c0050bf2056402f8025017a02140c180ff05560d7406487c10f72208c88c8095012e06140ce82d307be0ea4143405985ba44c49a240578082015c002805f004a02f400080670f8e45841f885432d460164225932f04920dc2033c00d0002106c02f808500ae02940028001261611d41ed8057017a00041f881192b6611bc099845125e6051a02fc00d00be0196000841a80bf019416e800107b6001403282d3232e0004033806505a6465c02f804100020dc43de87d322c21f043f9824905560d748a180c103f2112c54f4065800a0194000847508de017c89c87c50f76035400980bd0002128c276802700cf16341b8406580ca112c02f802502910196009805f0002106c52682a1265e0dc2031c6950d460eccbcf869503c9017e0008345000a004c000841b000a000400780a30026022c1be85b3017a4d0c1b8879b06ba0aac02f885d07b60adc2fc8aff03b2170a02fc001001e4d0c1b8835d017a1e6c051801301160df42d984ed0cba0fb402f844b2a5a20b43f68475110211bc1c283da80bf00c417f80d5014601ec8f383730b4a01f43748b790bc62d92029c001096d0136136803d04da014c158816904e21244026803905864c649f5828504b604cc2b3811b00fe117caa193f3047a09243e88277108e16a4642822701d2107c2e989e080a700e4026826d00c200f2027c47504d9013613682710072013401e82b100a60a1408d803703560a2c027827722d20aec055854b00e9014e0b8803d056200dc14593672b7609dc031854b05ee05a41ae8a18809b09b41458053009a0a12029c28b001e00f40d5976f149e09dc09583b6809f159c035404d807a293c2a582f700d900f62398230807309b423a8246803b1f4489d93fc803311cc25b400d8002007423b803d0002146400c8001009a00e40068371068a128c12185ff2ea64ffc157842306ba0984029404d806e000400682b508e65534237403d801a5014000800d007a146400082ff001e0fc430280e706fa11440c591470f96203c3e287ed10d200e40b68370807b128c9ee85188073000401c84770a3100e6006923302e2003491782d3291a000425195db07e204441be866d0d59003623b803d001a00041ed851906e2000400c80010a1a13b4302928325165f5c1a284a30072013201ec00d0002146400c800106e20f6c302803d09465de41c8804f015500f600081d706e20fc4b5984230266150c2b7400d88e600f400083db0a3211bc17e9283094600341a2403d807a11f400084ed0a1a146423792a3020d013e073837c807b00f4302800107e211441ed851908de062c14d954d057e128c01c82d52df50036148800c809b090c1af402b854e066200ec013096d0066239846e802344e490a82d3030a212c962830505021c02006c66d03f900165eb8001802200340008005003a00ac21f804d009e103400c8005001a017c16b801d0822013425a802b087e0044000817b02ce0fac1d8405f801a00140008011003a00ac21f804d009e1034bb78018809f12d420884ef06aa4dfc0de80a70096102c08482f4809b00440068005005610fc48584ef000251342928069007708148a084a1246205f40dc402b800a003400e84110022000405e811d00564c6425a803b05ae023c1ae829f03ce0ec201dc0010056004400e931903e100ae006800500e20034002801d082204740108041002200ac25a803b05ae090c047805907621ebcbc787bb0b1a149201dc005001a0074208802b096a13bc008803d04d616a49978525092a112c1d882d501c100ae008800d000a007420880bd0082242c277800125161494013859505ad009e01e85a9262a0b04a2c809b0c46107c389844c803b0014006890b09de0044000800f27d6149400e843f024e148c034401d800a00340088001001e4fac2928069001a) (ReplayFast.packedGroup 6 0x2a6c0bb960d1126047c010400f801a001c278802f000a00c4023801902be0054007800b00ae00b4020803302320084099855b1126229c2888589262a0e140128029007100560028031008e00bc00c802d00820a9456283ff02be1efc90d922b004100160068007008a00640028049004a4a2c00e4005802600140228019002a00cc020800f0496005c00884010056014440540158082003c125804b002e00443348023002a00fc5734023801a001ca35800b04c2083c91840058026005c02a800d000e00d40128005003a05e4026401d801a001c00984db001a001c00b800b008500160098017004a16740208249003a21b440787f3000a00cca26816d001d007602080250046003400380130f6a4a2c01b804f001e0b2492f94f1003900d6016800d000e007c01e8041006a16046a48033036e0084ba5801c80a34584aa18020806b003401a8006809f0034003800b2ee6024a024c00d0296001a022c01300a5006e0298018800300c400080450032014c0188001008a002402b80070012010400d8133040a4dfc2509155004a46043478249007e23a200dc009005e0104010811f003e00f40a38479121e4c543478025007e0924455915b112d002600d80510036013c004401b800e0124029800709d6244c003801b0093006401e801f008a5f5c018401b803611dc00b801f007a15f4778947328b2097200dc05b000e016400c801b0092014a00dc02100ba11e400e8055002e465c012800b0036517c19c803280bb006424b805280b7001c00880590032016c17480310cba014c17480310016006c97982b7003a0bbcb3080250b6609241558b3506462a2a02dc00b014e071a02cc007008a16d401840578016029202ac4770031014e23b801680a311d400c404f808e01260098030808f189c022800189fa0002022c045002e001c0249463008d0126003808502f20124026c00b27a901260cd805c808f048c017404380364a2c017803302320d740f682af0c0a04cc021889c808b02141ab84730246001a021c00b006600bc0108025002e04cc1fc82ad0ad50106005801a80530a4c0ee8029033603fc3e087bd0f7e20043e9921b04e65b2429983a9015e06143c68150806b00d4005954d27f20afc05540018002013201fc0010aa100f600084dc807300041db403380020ac2018c001051500be0008284805b00041414025800209da010c00104e1007e0008884803b000412f401b8002096a00cc001048d005e0008230802300040e8400f800206aa005c001002e091c02780010022003c00b80a9048e0a140d583ff02be002c0168177010622ea005c0010032004c1458011001e0a1400b824702be06ac15283ff04e20ac4012811b010e1f043de87bf10021f4c90d96032406156c0e882830d1e123c0658739001609dc895802f05760eda00cc001002e52dc123401780020044007800d04da005c14281ab025a000413b82710562046c0f140178002003413697b5000200341368011001e0a14158815b04e2046c0d583ff02420a2c009823101ce097c07584530506156c25681a70fce1f7c3f1880f105620bc01584c70865003600084fd00190046000801704e2006c158811b002208c4009828b009a045c12f85b308a61374297827700620064123888505560d743cd801d085e123ca2c873904121f440e888470a3d00762d2951f16ca26c457f807722aa185c5558b790bca2dda00dc001002208c40098193009900460008011003300049f58231013e11cca89826c802f000414280a3002e09dc00c9149048d00660008285002e09dc9a194b6802f00041428001003208c400d93eb048e004c0f680a30062250c087808b04e2005c158401b80024fac01c401980020064941801080330004136800d801a00f2008c477048d0036000801300990026000803c800f00041364005855a49da001d4312cd100060018005000211ba002c00d0002106c00180050ad9000e00280010a32000c551800680070074008805f0012058c003805100020f6c16e800327d61e9425b825506e1000e00083450a86010401080970f8a1f1c0019161091e0d9c02d40118032007c00393dd00120074028800d0002004412c834500360df200fc00727ba002400e8001084611443158344803b0064030800788e6001c0ba801d00a2000400f800f0066014c9b38049068a20043e592c88067001c0008a4f096d007e0038045003a014400f8a4f099a06ec264401f800212dc003804522da02ac0ba801d00a20d449b38103003e119401983c903760f1a019c175016600cc0008ebf015a30ac40081850f96010c89a8373007e4d448ef80730b2e54841be404582ea02cc028800109ee519c25b8153030a293c9b38056800f007400c8055000e007c8b480690155001e02882db0032015400681ed053e001c055800902c60ffc02f80b506ba0af417b823706ca23ea004c00107e1001e00083f1053e014416d816307fe017c1ae80070fae1f3c40787f31002208c88c954f03f60c4c75f83e307be44d4a0580450cae08fc383834d0012062465c83ab0b3620747c983a506dd001e1ae83ff02c60a7c02882db0002001c02c87eb0fe21fbc88c8821101644d4a05804507c60f7c0fd804703121c1c1a683ab103a0f9c1b7400780520d7414f8ebf0ffe200441087cb07c644d4003850301a1))) (q (ReplayFast.packedGroup 3 0x34003801f007a002c0139459004a006401c82b703b20f04372803f049227b41d18aec8033009401680230022156400e80330082047400d848f001e001401880470032003400391cf02ca0d7439c87d7100205cc197897514560ea40d996688047003400380150b8a003a00ec01b001a1284003401b801a001c00a800f003e00f400d803b0065006e0068007001e51cc00e801b004a02f40068007002a003c0028031005a1604008872906ba13c40b9851d09c646bc51a401d800a00c402381650031006e98a8015800a00c4023801a801f001401880470032014c0068007005e001401880470032057c02b8041001e) (q (ReplayFast.packedGroup 2 0x5c02a80030012002c000800d000e004c00f800501f202aa002c037001a4fe40034003801a001c020800b005a00140188047001e005400d801d0066008c00887290032029c010811d0ab20094b508002804b2554457850f0d7a072c0664019804200740198041023a0014018802d00460044394801b002a) (ReplayFast.packedGroup 0 0x2c00180010026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41831 : (runProg 6 (evenMask 217) (s41831,get4 s41831 0) p41831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h30 h38 h52 h71 h77 h94 h98 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s41831 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,Z7503,(R u1 Z3 1)⟩,⟨Z909,Z5082,Z909,Z909⟩,⟨(R u30 Z1621 30),Z5847,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R u101 Z2745 101),(R Z6895 u71 71),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z192,Z3854,Z7658,Z192⟩,⟨(R Z1091 u69 69),Z5316,(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨(R (R Z2036 u8 8) u39 39),(R Z6110 u71 71),(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨Z2894,(R Z7011 u104 104),Z2894,Z2894⟩⟩,⟨⟨(R u91 Z541 91),(R Z4819 u8 8),Z7836,(R u91 Z541 91)⟩,⟨Z1202,Z5439,Z1202,Z1202⟩,⟨Z2345,Z6438,Z2345,Z2345⟩,⟨(R u121 Z3150 121),(R Z7117 u71 71),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z715,Z4923,Z715,Z715⟩,⟨(R u91 Z1387 91),Z5651,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2477,(R (R Z6740 u71 71) u104 104),Z2477,Z2477⟩,⟨Z3301,Z7281,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3602,(R Z7540 u104 104),(R u1 Z37 1)⟩,⟨Z932,Z5111,Z932,Z932⟩,⟨(R u98 Z1752 98),Z5954,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2803 u102 102),Z6916,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z393,(R Z4740 u8 8),Z7677,Z393⟩,⟨Z1107,Z5338,Z1107,Z1107⟩,⟨(R u98 Z2161 98),Z6174,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 Z2938 121),Z7034,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z588,(R Z4843 u8 8),Z588,Z588⟩,⟨Z1233,Z5477,Z1233,Z1233⟩,⟨Z2382,Z6492,Z2382,Z2382⟩,⟨(R Z3208 u94 94),(R Z7160 u71 71),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R Z798 u8 8),Z4968,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1427 91),Z5713,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2574,Z6797,Z2574,Z2574⟩,⟨Z3321,(R Z7415 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3696,(R Z7571 u108 108),(R u1 Z89 1)⟩,⟨Z1000,Z5145,Z1000,Z1000⟩,⟨(R Z1812 u97 97),Z6021,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2839,(R Z6952 u108 108),Z2839,Z2839⟩⟩,⟨⟨Z463,(R Z4762 u8 8),(R Z7780 u108 108),Z463⟩,⟨Z1134,Z5375,Z1134,Z1134⟩,⟨Z2224,(R Z6318 u104 104),Z2224,Z2224⟩,⟨(R u121 Z2978 121),(R (R Z7074 u71 71) u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u77 Z650 77),(R Z4874 u8 8),(R u77 Z650 77),(R u77 Z650 77)⟩,⟨Z1249,Z5517,Z1249,Z1249⟩,⟨Z2429,(R Z6622 u104 104),Z2429,Z2429⟩,⟨Z3260,Z7213,Z3260,Z3260⟩⟩,⟨⟨Z817,Z5009,Z817,Z817⟩,⟨(R u30 Z1506 30),Z5749,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R Z2644 u116 116),Z6826,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3378,Z7455,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3787,(R Z7611 u104 104),(R Z166 u8 8)⟩,⟨(R Z1038 u116 116),Z5177,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u98 Z1848 98),(R Z6071 u104 104),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u52 Z2866 52),(R Z6974 u104 104),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z496,(R Z4792 u8 8),(R Z7809 u104 104),Z496⟩,⟨Z1168,Z5405,Z1168,Z1168⟩,⟨Z2243,(R Z6372 u104 104),Z2243,Z2243⟩,⟨Z3075,(R Z7094 u71 71),Z3075,Z3075⟩⟩,⟨⟨Z686,(R Z4895 u8 8),Z686,Z686⟩,⟨Z1347,Z5606,Z1347,Z1347⟩,⟨Z2445,Z6716,Z2445,Z2445⟩,⟨Z3278,(R Z7257 u104 104),Z3278,Z3278⟩⟩,⟨⟨(R u65 Z862 65),Z5042,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u30 Z1525 30),Z5789,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u52 Z2663 52),Z6869,(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3470,Z7474,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3546,Z7507,(R u1 Z10 1)⟩,⟨Z916,Z5086,Z916,Z916⟩,⟨Z1641,Z5851,Z1641,Z1641⟩,⟨(R Z2775 u53 53),(R Z6900 u71 71),(R Z2775 u53 53),(R Z2775 u53 53)⟩⟩,⟨⟨Z287,Z3868,(R Z7662 u104 104),Z287⟩,⟨Z1095,Z5321,Z1095,Z1095⟩,⟨(R u121 Z2102 121),(R Z6122 u71 71),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2909 u104 104),(R Z7016 u108 108),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4823 u8 8),Z7846,(R u91 Z550 91)⟩,⟨Z1208,Z5443,Z1208,Z1208⟩,⟨Z2356,(R Z6461 u104 104),Z2356,Z2356⟩,⟨(R u30 Z3173 30),(R Z7142 u71 71),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z732,Z4949,Z732,Z732⟩,⟨(R u91 Z1391 91),Z5661,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6747 u71 71),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3307,Z7291,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R Z7545 u104 104),(R u1 Z43 1)⟩,⟨(R u27 Z954 27),Z5119,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5974,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2811,Z6937,Z2811,Z2811⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),(R Z4747 u8 8),Z7685,(R (R Z403 u71 71) u104 104)⟩,⟨Z1111,Z5346,Z1111,Z1111⟩,⟨Z2170,(R Z6202 u104 104),Z2170,Z2170⟩,⟨(R u121 Z2942 121),(R Z7041 u71 71),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z602,(R Z4848 u8 8),Z602,Z602⟩,⟨Z1237,Z5487,Z1237,Z1237⟩,⟨Z2401,Z6580,Z2401,Z2401⟩,⟨Z3219,(R Z7170 u71 71),Z3219,Z3219⟩⟩,⟨⟨Z804,Z4980,Z804,Z804⟩,⟨Z1447,Z5722,Z1447,Z1447⟩,⟨(R u98 Z2586 98),Z6801,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3337,Z7420,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3727,Z7576,(R u1 Z101 1)⟩,⟨(R u52 Z1005 52),Z5152,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R Z1817 u97 97),Z6042,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2849,Z6957,Z2849,Z2849⟩⟩,⟨⟨Z480,(R Z4772 u8 8),Z7785,Z480⟩,⟨(R Z1143 u94 94),Z5379,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2229,Z6326,Z2229,Z2229⟩,⟨(R u121 Z2982 121),(R Z7079 u71 71),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u77 Z660 77),(R Z4882 u8 8),(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1253,Z5568,Z1253,Z1253⟩,⟨Z2433,(R Z6636 u108 108),Z2433,Z2433⟩,⟨Z3265,Z7221,Z3265,Z3265⟩⟩,⟨⟨Z821,Z5017,Z821,Z821⟩,⟨(R u30 Z1510 30),Z5761,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u52 Z2651 52),(R Z6849 u108 108),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3386,Z7460,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z176,Z3811,(R Z7616 u108 108),Z176⟩,⟨Z1042,Z5184,Z1042,Z1042⟩,⟨(R u101 Z1901 101),Z6078,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u52 Z2870 52),Z6979,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z500,(R Z4796 u8 8),(R Z7816 u104 104),Z500⟩,⟨Z1178,Z5413,Z1178,Z1178⟩,⟨Z2249,Z6379,Z2249,Z2249⟩,⟨(R (R Z3102 u108 108) u116 116),(R (R Z7100 u71 71) u108 108),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u30 Z690 30),(R Z4901 u8 8),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R Z1356 u94 94),Z5614,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2449,Z6722,Z2449,Z2449⟩,⟨Z3282,Z7263,Z3282,Z3282⟩⟩,⟨⟨(R u65 Z875 65),Z5052,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u91 Z1584 91),Z5799,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2667 52),Z6875,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3475,Z7480,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3551,(R Z7531 u104 104),(R u65 Z21 65)⟩,⟨Z923,Z5095,Z923,Z923⟩,⟨Z1651,Z5857,Z1651,Z1651⟩,⟨Z2786,Z6905,Z2786,Z2786⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z3891,(R Z7667 u108 108),(R (R Z297 u69 69) u102 102)⟩,⟨Z1099,Z5327,Z1099,Z1099⟩,⟨Z2130,(R (R Z6142 u71 71) u108 108),Z2130,Z2130⟩,⟨(R u57 Z2929 57),(R Z7021 u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4831 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1219,Z5457,Z1219,Z1219⟩,⟨Z2368,(R Z6466 u108 108),Z2368,Z2368⟩,⟨Z3187,(R (R Z7147 u71 71) u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u77 Z754 77),Z4956,(R u77 Z754 77),(R u77 Z754 77)⟩,⟨(R u27 Z1403 27),Z5689,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u121 Z2519 121),Z6758,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3312,(R Z7403 u104 104),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3647,Z7552,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u91 Z971 91),Z5123,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1765,Z5996,Z1765,Z1765⟩,⟨(R (R Z2827 u39 39) u53 53),Z6941,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4752 u8 8),(R Z7770 u104 104),(R u65 Z434 65)⟩,⟨(R u30 Z1115 30),Z5353,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2207,Z6224,Z2207,Z2207⟩,⟨(R u57 Z2949 57),(R Z7047 u71 71),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z612,(R Z4856 u8 8),Z612,Z612⟩,⟨Z1241,Z5491,Z1241,Z1241⟩,⟨Z2411,(R (R Z6604 u104 104) u108 108),Z2411,Z2411⟩,⟨Z3245,Z7196,Z3245,Z3245⟩⟩,⟨⟨Z809,Z4986,Z809,Z809⟩,⟨(R u77 Z1489 77),Z5734,(R u77 Z1489 77),(R u77 Z1489 77)⟩,⟨(R u52 Z2597 52),Z6809,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3353,(R Z7427 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3745,Z7599,(R u65 Z129 65)⟩,⟨Z1018,Z5165,Z1018,Z1018⟩,⟨Z1825,Z6050,Z1825,Z1825⟩,⟨Z2856,(R Z6963 u104 104),Z2856,Z2856⟩⟩,⟨⟨Z484,(R Z4783 u8 8),(R (R Z7798 u104 104) u108 108),Z484⟩,⟨(R Z1147 u94 94),Z5393,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2233,Z6341,Z2233,Z2233⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7083 u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),(R Z4886 u8 8),(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5584,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2437,Z6662,Z2437,Z2437⟩,⟨Z3270,Z7229,Z3270,Z3270⟩⟩,⟨⟨Z825,Z5026,Z825,Z825⟩,⟨(R u30 Z1514 30),Z5770,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u52 Z2655 52),(R (R Z6856 u104 104) u108 108),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3413,(R Z7465 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z184,Z3818,Z7624,Z184⟩,⟨(R (R Z1066 u5 5) u53 53),Z5204,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u38 (R u37 Z1909 37) 38),Z6092,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨Z2874,(R Z7002 u108 108),Z2874,Z2874⟩⟩,⟨⟨Z507,(R Z4802 u8 8),(R Z7821 u108 108),Z507⟩,⟨Z1189,Z5427,Z1189,Z1189⟩,⟨(R u101 (R u77 Z2311 77) 101),Z6394,(R u101 (R u77 Z2311 77) 101),(R u101 (R u77 Z2311 77) 101)⟩,⟨(R u121 Z3132 121),(R Z7106 u71 71),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u77 Z699 77),Z4906,(R u77 Z699 77),(R u77 Z699 77)⟩,⟨(R u91 Z1378 91),Z5634,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2453,Z6726,Z2453,Z2453⟩,⟨Z3289,(R Z7269 u104 104),Z3289,Z3289⟩⟩,⟨⟨Z894,Z5066,Z894,Z894⟩,⟨(R u91 Z1591 91),Z5819,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2673 52),(R Z6884 u71 71),(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3493,Z7488,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3575,Z7536,(R u65 Z31 65)⟩,⟨Z927,Z5102,Z927,Z927⟩,⟨(R Z1655 u94 94),Z5869,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2794,Z6911,Z2794,Z2794⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R Z4736 u8 8),(R Z7672 u108 108),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u30 Z1103 30),Z5334,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u98 Z2148 98),(R Z6158 u71 71),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2933 121),Z7026,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z576,(R Z4835 u8 8),Z576,Z576⟩,⟨(R Z1225 u8 8),Z5468,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2377 u102 102),Z6484,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3198,(R (R Z7152 u71 71) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R Z775 u71 71),Z4962,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u91 Z1423 91),Z5703,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2537 u97 97),Z6787,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3316,Z7408,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3690,Z7564,(R u65 Z69 65)⟩,⟨(R u91 Z982 91),Z5134,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1797,Z6006,Z1797,Z1797⟩,⟨Z2834,Z6946,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z447 65),(R Z4756 u8 8),(R Z7775 u104 104),(R u65 Z447 65)⟩,⟨Z1127,Z5363,Z1127,Z1127⟩,⟨(R Z2219 u108 108),Z6298,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2974 121),(R Z7068 u71 71),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4864 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1245,Z5503,Z1245,Z1245⟩,⟨Z2416,(R Z6612 u104 104),Z2416,Z2416⟩,⟨Z3253,Z7206,Z3253,Z3253⟩⟩,⟨⟨Z813,Z5003,Z813,Z813⟩,⟨(R u30 Z1502 30),Z5739,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2632,Z6816,Z2632,Z2632⟩,⟨Z3372,Z7432,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3757,(R Z7606 u104 104),(R Z162 u8 8)⟩,⟨Z1029,Z5172,Z1029,Z1029⟩,⟨(R u52 Z1835 52),Z6066,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2860 52),Z6968,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z489,(R Z4787 u8 8),(R Z7803 u104 104),Z489⟩,⟨Z1154,Z5401,Z1154,Z1154⟩,⟨Z2239,Z6354,Z2239,Z2239⟩,⟨Z3052,(R Z7089 u71 71),Z3052,Z3052⟩⟩,⟨⟨Z682,(R Z4890 u8 8),Z682,Z682⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5596,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2441,Z6701,Z2441,Z2441⟩,⟨Z3274,Z7233,Z3274,Z3274⟩⟩,⟨⟨Z829,Z5037,Z829,Z829⟩,⟨(R u30 Z1518 30),Z5779,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u52 Z2659 52),(R Z6861 u104 104),(R u52 Z2659 52),(R u52 Z2659 52)⟩,⟨Z3433,(R Z7469 u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z188,Z3824,(R Z7653 u108 108),Z188⟩,⟨Z1073,Z5294,Z1073,Z1073⟩,⟨(R u101 Z1995 101),Z6096,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u52 Z2878 52),Z7007,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z511,(R Z4810 u8 8),(R Z7830 u108 108),Z511⟩,⟨(R Z1198 u71 71),Z5434,(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨(R u101 (R u77 Z2320 77) 101),(R Z6418 u104 104),(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,⟨(R u121 Z3142 121),(R Z7112 u71 71),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u77 Z706 77),Z4915,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u91 Z1382 91),Z5644,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2461,(R Z6734 u71 71),Z2461,Z2461⟩,⟨Z3293,(R Z7275 u108 108),Z3293,Z3293⟩⟩,⟨⟨Z905,Z5075,Z905,Z905⟩,⟨(R u91 Z1598 91),Z5832,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2736 101),(R Z6889 u71 71),(R u101 Z2736 101),(R u101 Z2736 101)⟩,⟨Z3517,(R Z7494 u108 108),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3525,(R Z7504 u104 104),(R u1 Z5 1)⟩,⟨Z911,Z5083,Z911,Z911⟩,⟨(R u30 Z1622 30),Z5848,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u101 Z2746 101),(R Z6896 u71 71),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z193,Z3861,Z7659,Z193⟩,⟨(R Z1092 u69 69),Z5317,(R Z1092 u69 69),(R Z1092 u69 69)⟩,⟨(R u121 Z2093 121),(R Z6112 u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2900,(R Z7013 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R u91 Z544 91),(R Z4820 u8 8),Z7840,(R u91 Z544 91)⟩,⟨Z1203,Z5440,Z1203,Z1203⟩,⟨(R u38 Z2346 38),Z6440,(R u38 Z2346 38),(R u38 Z2346 38)⟩,⟨Z3155,(R (R Z7137 u71 71) u104 104),Z3155,Z3155⟩⟩,⟨⟨(R Z723 u94 94),Z4938,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u91 Z1388 91),Z5652,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6742 u71 71),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3303,Z7282,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3603,(R Z7541 u104 104),(R u1 Z38 1)⟩,⟨Z933,Z5116,Z933,Z933⟩,⟨(R u98 Z1753 98),Z5956,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R Z2804 u102 102),Z6932,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z396,(R Z4741 u8 8),Z7679,Z396⟩,⟨Z1108,Z5341,Z1108,Z1108⟩,⟨Z2162,Z6176,Z2162,Z2162⟩,⟨(R u121 Z2939 121),Z7035,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z589,(R Z4845 u8 8),Z589,Z589⟩,⟨Z1234,Z5478,Z1234,Z1234⟩,⟨Z2388,(R Z6570 u104 104),Z2388,Z2388⟩,⟨(R Z3209 u94 94),(R Z7161 u71 71),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z799 u8 8),Z4971,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1428 91),Z5714,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u98 Z2577 98),(R Z6798 u104 104),(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3323,(R Z7416 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,Z7572,(R u1 Z92 1)⟩,⟨Z1001,Z5146,Z1001,Z1001⟩,⟨(R Z1813 u97 97),(R Z6030 u71 71),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2840,Z6953,Z2840,Z2840⟩⟩,⟨⟨Z471,(R Z4764 u8 8),(R Z7781 u108 108),Z471⟩,⟨Z1137,Z5376,Z1137,Z1137⟩,⟨Z2226,(R Z6320 u104 104),Z2226,Z2226⟩,⟨(R u121 Z2979 121),(R (R Z7075 u71 71) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u77 Z651 77),(R Z4876 u8 8),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1250,Z5538,Z1250,Z1250⟩,⟨Z2430,(R Z6624 u104 104),Z2430,Z2430⟩,⟨Z3262,Z7215,Z3262,Z3262⟩⟩,⟨⟨Z818,Z5010,Z818,Z818⟩,⟨(R u30 Z1507 30),Z5750,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R Z2645 u116 116),Z6827,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3382,Z7456,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3794,(R Z7612 u108 108),(R Z167 u8 8)⟩,⟨(R Z1039 u116 116),Z5179,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z6072 u104 104),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2867,(R Z6975 u108 108),Z2867,Z2867⟩⟩,⟨⟨Z497,(R Z4793 u8 8),(R Z7810 u104 104),Z497⟩,⟨Z1170,Z5408,Z1170,Z1170⟩,⟨Z2244,(R Z6374 u108 108),Z2244,Z2244⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z7095 u71 71),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R u30 Z687 30),(R Z4898 u8 8),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨Z1353,Z5610,Z1353,Z1353⟩,⟨Z2446,Z6717,Z2446,Z2446⟩,⟨Z3279,Z7259,Z3279,Z3279⟩⟩,⟨⟨(R u65 Z866 65),Z5043,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u30 Z1526 30),Z5792,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u52 Z2664 52),Z6871,(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3471,Z7476,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3547,Z7509,(R u1 Z15 1)⟩,⟨Z918,Z5089,Z918,Z918⟩,⟨Z1642,Z5852,Z1642,Z1642⟩,⟨Z2780,Z6902,Z2780,Z2780⟩⟩,⟨⟨(R Z294 u69 69),Z3875,(R Z7664 u104 104),(R Z294 u69 69)⟩,⟨Z1096,Z5322,Z1096,Z1096⟩,⟨(R u121 Z2106 121),(R Z6124 u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z7017 u108 108),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4824 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1210,Z5447,Z1210,Z1210⟩,⟨Z2358,(R Z6462 u104 104),Z2358,Z2358⟩,⟨(R u30 Z3174 30),(R Z7143 u71 71),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z733,Z4952,Z733,Z733⟩,⟨(R u91 Z1393 91),Z5674,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6752,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3308,Z7398,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R Z7546 u108 108),(R u65 Z62 65)⟩,⟨(R u91 Z964 91),Z5120,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5978,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2813,(R Z6938 u104 104),Z2813,Z2813⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),(R Z4748 u8 8),Z7686,(R (R Z404 u71 71) u104 104)⟩,⟨(R u30 Z1112 30),Z5347,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2172,(R Z6204 u104 104),Z2172,Z2172⟩,⟨(R u121 Z2943 121),(R Z7044 u71 71),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z603,(R Z4851 u8 8),Z603,Z603⟩,⟨Z1238,Z5488,Z1238,Z1238⟩,⟨(R (R Z2403 u39 39) u45 45),Z6596,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3234,(R Z7171 u71 71),Z3234,Z3234⟩⟩,⟨⟨Z806,Z4981,Z806,Z806⟩,⟨(R Z1473 u13 13),Z5725,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u98 Z2587 98),Z6803,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3341,Z7421,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3729,Z7577,(R u65 Z116 65)⟩,⟨(R u52 Z1008 52),Z5153,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1818,Z6044,Z1818,Z1818⟩,⟨Z2853,Z6958,Z2853,Z2853⟩⟩,⟨⟨Z481,(R Z4776 u8 8),Z7788,Z481⟩,⟨Z1144,Z5380,Z1144,Z1144⟩,⟨Z2230,Z6328,Z2230,Z2230⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7080 u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u77 Z663 77),(R Z4883 u8 8),(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5574,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2434,(R Z6642 u108 108),Z2434,Z2434⟩,⟨Z3266,Z7222,Z3266,Z3266⟩⟩,⟨⟨Z822,Z5018,Z822,Z822⟩,⟨(R u30 Z1511 30),Z5764,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u52 Z2652 52),Z6850,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3388,(R (R Z7461 u104 104) u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z177,Z3813,Z7618,Z177⟩,⟨Z1044,Z5187,Z1044,Z1044⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z6080,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,⟨(R u52 Z2871 52),Z6980,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z501,(R Z4797 u8 8),(R Z7817 u104 104),Z501⟩,⟨Z1181,Z5414,Z1181,Z1181⟩,⟨(R u101 Z2304 101),Z6380,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R (R Z3103 u108 108) u116 116),(R Z7101 u71 71),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R u30 Z691 30),(R Z4902 u8 8),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1357,Z5618,Z1357,Z1357⟩,⟨Z2450,(R Z6723 u104 104),Z2450,Z2450⟩,⟨Z3283,(R (R Z7265 u104 104) u108 108),Z3283,Z3283⟩⟩,⟨⟨Z878,Z5053,Z878,Z878⟩,⟨(R u91 Z1585 91),Z5811,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2668 52),Z6877,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3488,Z7482,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R Z7532 u108 108),(R u65 Z22 65)⟩,⟨Z924,Z5098,Z924,Z924⟩,⟨Z1652,Z5858,Z1652,Z1652⟩,⟨Z2788,Z6908,Z2788,Z2788⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z4733 u8 8),(R Z7668 u108 108),(R (R Z298 u69 69) u102 102)⟩,⟨(R u30 Z1100 30),Z5328,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2133,(R (R Z6144 u71 71) u108 108),Z2133,Z2133⟩,⟨(R u121 Z2930 121),Z7022,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z560,(R Z4832 u8 8),Z560,Z560⟩,⟨(R Z1222 u8 8),Z5460,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2371,Z6470,Z2371,Z2371⟩,⟨Z3192,(R (R Z7149 u71 71) u104 104),Z3192,Z3192⟩⟩,⟨⟨Z760,Z4957,Z760,Z760⟩,⟨(R u27 Z1404 27),Z5691,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2523 121),Z6761,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3313,(R Z7404 u108 108),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,Z7554,(R u65 Z66 65)⟩,⟨(R u91 Z977 91),Z5124,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z5998 u104 104),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R (R Z2829 u39 39) u53 53),Z6943,(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),(R Z4753 u8 8),(R Z7771 u104 104),(R u77 (R u65 Z437 65) 77)⟩,⟨Z1122,Z5354,Z1122,Z1122⟩,⟨Z2209,Z6225,Z2209,Z2209⟩,⟨(R u57 Z2950 57),(R Z7048 u71 71),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4857 u8 8),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1242,Z5493,Z1242,Z1242⟩,⟨Z2412,(R Z6606 u104 104),Z2412,Z2412⟩,⟨Z3246,Z7199,Z3246,Z3246⟩⟩,⟨⟨Z810,Z4987,Z810,Z810⟩,⟨(R u77 Z1493 77),Z5735,(R u77 Z1493 77),(R u77 Z1493 77)⟩,⟨(R u52 Z2600 52),(R Z6810 u104 104),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3355,Z7428,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3749,Z7602,(R u65 Z130 65)⟩,⟨Z1021,Z5167,Z1021,Z1021⟩,⟨(R u52 Z1826 52),Z6052,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2857,(R Z6964 u108 108),Z2857,Z2857⟩⟩,⟨⟨Z485,(R Z4784 u8 8),(R (R Z7800 u104 104) u108 108),Z485⟩,⟨Z1148,Z5394,Z1148,Z1148⟩,⟨Z2234,Z6342,Z2234,Z2234⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7086 u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),(R Z4887 u8 8),(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5587,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2438,Z6664,Z2438,Z2438⟩,⟨Z3271,(R Z7230 u104 104),Z3271,Z3271⟩⟩,⟨⟨Z826,Z5029,Z826,Z826⟩,⟨(R u30 Z1515 30),Z5771,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u52 Z2656 52),(R Z6857 u104 104),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3415,(R Z7466 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z185,Z3820,Z7625,Z185⟩,⟨(R (R Z1067 u5 5) u53 53),Z5214,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u38 (R u37 Z1913 37) 38),Z6093,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2875,Z7003,Z2875,Z2875⟩⟩,⟨⟨Z508,(R Z4806 u8 8),(R Z7822 u108 108),Z508⟩,⟨(R Z1195 u71 71),Z5431,(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨(R u101 Z2313 101),Z6398,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3136 121),(R Z7109 u71 71),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u77 Z701 77),Z4907,(R u77 Z701 77),(R u77 Z701 77)⟩,⟨(R u91 Z1379 91),Z5635,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2454,Z6728,Z2454,Z2454⟩,⟨Z3290,(R Z7270 u104 104),Z3290,Z3290⟩⟩,⟨⟨Z896,Z5071,Z896,Z896⟩,⟨(R u91 Z1592 91),Z5820,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2729 101),(R Z6886 u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3495,Z7489,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3579,Z7537,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z929,Z5104,Z929,Z929⟩,⟨(R Z1656 u94 94),Z5870,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2797,Z6912,Z2797,Z2797⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R Z4737 u8 8),Z7673,(R (R Z326 u5 5) u39 39)⟩,⟨(R u30 Z1104 30),Z5335,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2150,(R Z6160 u71 71),Z2150,Z2150⟩,⟨(R u121 Z2934 121),Z7028,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z578,(R Z4836 u8 8),Z578,Z578⟩,⟨(R Z1227 u8 8),Z5469,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2379 u102 102),Z6485,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3201,(R (R Z7153 u71 71) u108 108),Z3201,Z3201⟩⟩,⟨⟨Z777,Z4963,Z777,Z777⟩,⟨(R u91 Z1424 91),Z5708,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2541,Z6790,Z2541,Z2541⟩,⟨Z3317,Z7409,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3691,Z7565,(R u98 (R u65 Z70 65) 98)⟩,⟨Z985,Z5139,Z985,Z985⟩,⟨Z1799,Z6008,Z1799,Z1799⟩,⟨Z2836,Z6947,Z2836,Z2836⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),(R Z4757 u8 8),(R Z7776 u108 108),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1128,Z5366,Z1128,Z1128⟩,⟨(R Z2220 u108 108),Z6302,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2975 121),(R Z7069 u71 71),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4865 u8 8),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1246,Z5504,Z1246,Z1246⟩,⟨Z2417,(R Z6618 u104 104),Z2417,Z2417⟩,⟨Z3257,(R Z7207 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z814,Z5005,Z814,Z814⟩,⟨(R u30 Z1503 30),Z5744,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2639,Z6820,Z2639,Z2639⟩,⟨Z3373,Z7433,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3760,(R Z7607 u104 104),(R Z163 u8 8)⟩,⟨Z1032,Z5174,Z1032,Z1032⟩,⟨Z1836,Z6068,Z1836,Z1836⟩,⟨Z2863,Z6969,Z2863,Z2863⟩⟩,⟨⟨Z491,(R Z4788 u8 8),(R Z7805 u104 104),Z491⟩,⟨Z1158,Z5402,Z1158,Z1158⟩,⟨Z2240,Z6356,Z2240,Z2240⟩,⟨(R u52 Z3066 52),(R Z7090 u71 71),(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩,⟨⟨(R u30 Z683 30),(R Z4891 u8 8),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨Z1307,Z5601,Z1307,Z1307⟩,⟨Z2442,Z6702,Z2442,Z2442⟩,⟨Z3275,Z7235,Z3275,Z3275⟩⟩,⟨⟨Z830,Z5038,Z830,Z830⟩,⟨(R u30 Z1519 30),Z5780,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u52 Z2660 52),(R Z6862 u104 104),(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3437,(R Z7471 u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z189,Z3825,Z7654,Z189⟩,⟨Z1077,Z5309,Z1077,Z1077⟩,⟨(R u101 Z1996 101),Z6098,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2879,Z7008,Z2879,Z2879⟩⟩,⟨⟨Z512,(R Z4813 u8 8),(R Z7831 u108 108),Z512⟩,⟨(R Z1199 u71 71),Z5435,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u101 (R u77 Z2322 77) 101),(R Z6419 u104 104),(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,⟨(R u121 Z3143 121),(R Z7113 u71 71),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z708,Z4917,Z708,Z708⟩,⟨(R u91 Z1383 91),Z5647,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2464,(R Z6735 u71 71),Z2464,Z2464⟩,⟨Z3294,(R Z7276 u108 108),Z3294,Z3294⟩⟩,⟨⟨Z906,Z5077,Z906,Z906⟩,⟨Z1606,Z5833,Z1606,Z1606⟩,⟨(R u101 Z2738 101),(R Z6892 u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3519,Z7495,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3539,(R Z7505 u108 108),(R u1 Z6 1)⟩,⟨Z913,Z5084,Z913,Z913⟩,⟨Z1626,Z5849,Z1626,Z1626⟩,⟨Z2753,(R Z6898 u71 71),Z2753,Z2753⟩⟩,⟨⟨Z247,Z3863,(R (R Z7660 u104 104) u108 108),Z247⟩,⟨(R Z1093 u69 69),Z5319,(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨(R u121 Z2096 121),(R Z6114 u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7014 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4821 u8 8),Z7841,(R u91 Z546 91)⟩,⟨Z1205,Z5441,Z1205,Z1205⟩,⟨Z2348,Z6441,Z2348,Z2348⟩,⟨Z3158,(R (R Z7138 u71 71) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z724,Z4939,Z724,Z724⟩,⟨(R u91 Z1389 91),Z5656,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6745 u71 71),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3305,Z7284,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3604,(R Z7543 u104 104),(R u1 Z40 1)⟩,⟨Z934,Z5117,Z934,Z934⟩,⟨(R u98 Z1754 98),(R Z5958 u71 71),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2805 u102 102),Z6933,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),(R Z4743 u8 8),Z7680,(R (R Z401 u71 71) u104 104)⟩,⟨(R u30 Z1109 30),Z5342,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u98 Z2163 98),Z6178,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 Z2940 121),Z7036,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z593,(R Z4846 u8 8),Z593,Z593⟩,⟨Z1235,Z5481,Z1235,Z1235⟩,⟨Z2389,(R Z6572 u104 104),Z2389,Z2389⟩,⟨(R Z3210 u94 94),(R Z7164 u71 71),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R Z801 u8 8),Z4972,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1429 91),Z5718,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u98 Z2584 98),(R Z6799 u108 108),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3325,Z7417,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3725,Z7573,(R u1 Z99 1)⟩,⟨(R u52 Z1002 52),Z5147,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R Z1814 u97 97),(R Z6032 u71 71),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2841,Z6954,Z2841,Z2841⟩⟩,⟨⟨Z472,(R Z4765 u8 8),Z7782,Z472⟩,⟨Z1140,Z5377,Z1140,Z1140⟩,⟨Z2227,(R Z6322 u108 108),Z2227,Z2227⟩,⟨(R u121 Z2980 121),(R Z7076 u71 71),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u77 Z654 77),(R Z4879 u8 8),(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1251,Z5547,Z1251,Z1251⟩,⟨Z2431,(R Z6628 u104 104),Z2431,Z2431⟩,⟨Z3263,Z7218,Z3263,Z3263⟩⟩,⟨⟨Z819,Z5013,Z819,Z819⟩,⟨(R u30 Z1508 30),Z5751,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u52 Z2648 52),Z6828,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3384,Z7458,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z172,Z3799,(R Z7613 u108 108),Z172⟩,⟨(R Z1040 u116 116),Z5180,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1895 101),(R Z6074 u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2868,Z6976,Z2868,Z2868⟩⟩,⟨⟨Z498,(R Z4794 u8 8),(R Z7811 u104 104),Z498⟩,⟨Z1175,Z5409,Z1175,Z1175⟩,⟨Z2245,Z6377,Z2245,Z2245⟩,⟨(R Z3100 u116 116),(R Z7098 u71 71),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u30 Z688 30),(R Z4899 u8 8),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R Z1354 u94 94),Z5612,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2447,Z6718,Z2447,Z2447⟩,⟨Z3280,Z7260,Z3280,Z3280⟩⟩,⟨⟨(R u65 Z868 65),Z5047,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u27 Z1570 27),Z5793,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2665 52),Z6872,(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3472,Z7477,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3548,Z7510,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z920,Z5091,Z920,Z920⟩,⟨Z1649,Z5853,Z1649,Z1649⟩,⟨Z2783,Z6903,Z2783,Z2783⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z3883,(R Z7665 u104 104),(R (R Z295 u69 69) u102 102)⟩,⟨(R u30 Z1097 30),Z5323,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R Z2112 u97 97),(R (R Z6138 u71 71) u104 104),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z7019 u108 108),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4826 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1212,Z5450,Z1212,Z1212⟩,⟨Z2361,(R Z6463 u104 104),Z2361,Z2361⟩,⟨(R u30 Z3178 30),(R (R (R Z7145 u71 71) u104 104) u108 108),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨(R u77 Z751 77),Z4953,(R u77 Z751 77),(R u77 Z751 77)⟩,⟨(R u27 Z1397 27),Z5675,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2488,Z6755,Z2488,Z2488⟩,⟨Z3310,Z7399,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R Z7549 u108 108),(R u65 Z63 65)⟩,⟨(R u91 Z967 91),Z5121,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5982,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2815,(R Z6939 u108 108),Z2815,Z2815⟩⟩,⟨⟨(R Z405 u104 104),(R Z4749 u8 8),Z7687,(R Z405 u104 104)⟩,⟨(R u30 Z1113 30),Z5348,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2175,Z6210,Z2175,Z2175⟩,⟨(R u121 Z2944 121),(R (R Z7045 u71 71) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z605,(R Z4852 u8 8),Z605,Z605⟩,⟨Z1239,Z5489,Z1239,Z1239⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R Z6602 u104 104) u108 108),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3239,Z7188,Z3239,Z3239⟩⟩,⟨⟨Z807,Z4982,Z807,Z807⟩,⟨(R u77 Z1487 77),Z5727,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R Z2589 u116 116),Z6804,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3351,Z7425,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3742,(R Z7597 u104 104),(R u65 Z117 65)⟩,⟨Z1010,Z5154,Z1010,Z1010⟩,⟨Z1823,Z6046,Z1823,Z1823⟩,⟨Z2854,Z6959,Z2854,Z2854⟩⟩,⟨⟨Z482,(R Z4777 u8 8),Z7794,Z482⟩,⟨(R Z1145 u94 94),Z5381,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2231,Z6338,Z2231,Z2231⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7081 u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),(R Z4884 u8 8),(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5581,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2435,Z6654,Z2435,Z2435⟩,⟨Z3268,Z7224,Z3268,Z3268⟩⟩,⟨⟨Z823,Z5021,Z823,Z823⟩,⟨(R u30 Z1512 30),Z5765,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u52 Z2653 52),Z6853,(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3390,(R Z7462 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z178,Z3816,Z7620,Z178⟩,⟨(R Z1063 u5 5),Z5188,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R u38 (R u37 Z1907 37) 38),Z6084,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨(R u52 Z2872 52),Z6981,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z504,(R Z4799 u8 8),(R Z7818 u108 108),Z504⟩,⟨Z1183,Z5416,Z1183,Z1183⟩,⟨(R u101 Z2307 101),Z6392,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3105,(R Z7102 u71 71),Z3105,Z3105⟩⟩,⟨⟨(R Z693 u13 13),(R Z4903 u8 8),(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R Z1358 u94 94),Z5628,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2451,(R Z6724 u108 108),Z2451,Z2451⟩,⟨Z3284,(R Z7266 u104 104),Z3284,Z3284⟩⟩,⟨⟨Z883,Z5055,Z883,Z883⟩,⟨(R u91 Z1586 91),Z5813,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2670 52),Z6881,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3489,Z7486,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,Z7533,(R u65 Z25 65)⟩,⟨Z925,Z5099,Z925,Z925⟩,⟨(R Z1653 u94 94),Z5860,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2790,(R Z6909 u104 104),Z2790,Z2790⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R Z4734 u8 8),(R Z7670 u108 108),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1101,Z5329,Z1101,Z1101⟩,⟨(R Z2139 u34 34),(R Z6146 u71 71),(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨(R u121 Z2931 121),Z7024,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z565,(R Z4833 u8 8),Z565,Z565⟩,⟨Z1223,Z5462,Z1223,Z1223⟩,⟨Z2374,Z6472,Z2374,Z2374⟩,⟨Z3195,(R (R Z7150 u71 71) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u77 Z763 77),Z4959,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u91 Z1421 91),Z5695,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2525 121),Z6762,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3314,Z7405,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,Z7555,(R u65 Z67 65)⟩,⟨(R u91 Z979 91),Z5126,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z6000 u104 104),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R (R Z2830 u39 39) u53 53),Z6944,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4754 u8 8),(R Z7773 u104 104),(R u65 Z441 65)⟩,⟨Z1124,Z5357,Z1124,Z1124⟩,⟨Z2214,Z6294,Z2214,Z2214⟩,⟨(R u57 Z2956 57),(R Z7050 u71 71),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4858 u8 8),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1243,Z5499,Z1243,Z1243⟩,⟨Z2413,(R Z6608 u104 104),Z2413,Z2413⟩,⟨Z3247,Z7200,Z3247,Z3247⟩⟩,⟨⟨Z811,Z4988,Z811,Z811⟩,⟨(R Z1495 u94 94),Z5736,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u52 Z2604 52),Z6812,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3357,Z7429,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3754,Z7603,(R Z139 u71 71)⟩,⟨Z1026,Z5169,Z1026,Z1026⟩,⟨Z1827,Z6054,Z1827,Z1827⟩,⟨Z2858,Z6965,Z2858,Z2858⟩⟩,⟨⟨Z486,(R Z4785 u8 8),(R (R Z7801 u104 104) u108 108),Z486⟩,⟨Z1151,Z5399,Z1151,Z1151⟩,⟨Z2235,Z6344,Z2235,Z2235⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7087 u71 71) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),(R Z4888 u8 8),(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5591,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2439,Z6665,Z2439,Z2439⟩,⟨Z3272,(R Z7231 u108 108),Z3272,Z3272⟩⟩,⟨⟨Z827,Z5032,Z827,Z827⟩,⟨(R u30 Z1516 30),Z5775,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u52 Z2657 52),(R Z6858 u104 104),(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3417,(R Z7467 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z186,Z3821,Z7630,Z186⟩,⟨(R (R Z1068 u5 5) u53 53),Z5215,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R u38 (R u37 Z1914 37) 38),Z6094,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R u52 Z2876 52),Z7004,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z509,(R Z4807 u8 8),(R Z7824 u108 108),Z509⟩,⟨Z1196,Z5432,Z1196,Z1196⟩,⟨(R u101 Z2316 101),Z6402,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3137 121),(R (R Z7110 u71 71) u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u77 Z702 77),Z4908,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u91 Z1380 91),Z5636,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2455,Z6729,Z2455,Z2455⟩,⟨Z3291,(R Z7271 u104 104),Z3291,Z3291⟩⟩,⟨⟨Z898,Z5072,Z898,Z898⟩,⟨(R u91 Z1596 91),Z5824,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2732 101),(R Z6887 u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3496,Z7492,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3593,Z7538,Z35⟩,⟨Z930,Z5106,Z930,Z930⟩,⟨Z1657,Z5871,Z1657,Z1657⟩,⟨(R Z2800 u102 102),Z6914,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z390,(R Z4738 u8 8),Z7675,Z390⟩,⟨Z1105,Z5336,Z1105,Z1105⟩,⟨(R u98 Z2152 98),(R Z6162 u71 71),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 Z2935 121),Z7029,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z580,(R Z4838 u8 8),Z580,Z580⟩,⟨Z1230,Z5470,Z1230,Z1230⟩,⟨(R Z2380 u102 102),Z6488,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R Z3206 u94 94),(R (R Z7155 u71 71) u108 108),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z783,Z4964,Z783,Z783⟩,⟨(R u91 Z1425 91),Z5709,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u52 Z2554 52),Z6793,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3319,Z7411,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3692,Z7569,(R u98 (R u65 Z71 65) 98)⟩,⟨Z989,Z5141,Z989,Z989⟩,⟨Z1801,Z6018,Z1801,Z1801⟩,⟨Z2837,Z6950,Z2837,Z2837⟩⟩,⟨⟨Z459,(R Z4759 u8 8),(R Z7777 u108 108),Z459⟩,⟨Z1131,Z5369,Z1131,Z1131⟩,⟨(R Z2221 u108 108),Z6304,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2976 121),(R Z7070 u71 71),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u77 Z647 77),(R Z4869 u8 8),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1247,Z5505,Z1247,Z1247⟩,⟨Z2425,(R Z6620 u104 104),Z2425,Z2425⟩,⟨Z3258,Z7209,Z3258,Z3258⟩⟩,⟨⟨Z815,Z5007,Z815,Z815⟩,⟨(R u30 Z1504 30),Z5747,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R Z2641 u116 116),(R Z6821 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3375,(R Z7453 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3762,(R Z7609 u104 104),(R Z164 u8 8)⟩,⟨Z1036,Z5175,Z1036,Z1036⟩,⟨(R u52 Z1837 52),(R Z6069 u104 104),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2864 52),Z6970,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z492,(R Z4789 u8 8),(R Z7806 u104 104),Z492⟩,⟨Z1164,Z5403,Z1164,Z1164⟩,⟨Z2241,Z6366,Z2241,Z2241⟩,⟨(R u52 Z3069 52),(R Z7092 u71 71),(R u52 Z3069 52),(R u52 Z3069 52)⟩⟩,⟨⟨Z684,(R Z4892 u8 8),Z684,Z684⟩,⟨(R u30 Z1324 30),Z5604,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2443,(R Z6713 u71 71),Z2443,Z2443⟩,⟨Z3276,Z7236,Z3276,Z3276⟩⟩,⟨⟨(R u1 Z836 1),Z5039,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u30 Z1520 30),Z5783,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u52 Z2661 52),(R Z6863 u108 108),(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3451,(R Z7472 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z190,Z3835,Z7655,Z190⟩,⟨Z1079,Z5313,Z1079,Z1079⟩,⟨(R u101 Z1998 101),Z6100,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2887,(R (R Z7009 u104 104) u108 108),Z2887,Z2887⟩⟩,⟨⟨(R u27 Z518 27),(R Z4814 u8 8),Z7834,(R u27 Z518 27)⟩,⟨(R Z1200 u71 71),Z5436,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2329,(R Z6420 u104 104),Z2329,Z2329⟩,⟨(R u121 Z3144 121),(R Z7115 u71 71),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z710,Z4918,Z710,Z710⟩,⟨(R u91 Z1384 91),Z5648,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2465,(R Z6736 u71 71),Z2465,Z2465⟩,⟨Z3297,Z7278,Z3297,Z3297⟩⟩,⟨⟨Z907,Z5078,Z907,Z907⟩,⟨(R u30 Z1617 30),Z5839,(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨(R u101 Z2740 101),(R (R Z6893 u71 71) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3521,Z7498,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3545,Z7506,(R u1 Z9 1)⟩,⟨Z914,Z5085,Z914,Z914⟩,⟨Z1640,Z5850,Z1640,Z1640⟩,⟨Z2764,(R Z6899 u71 71),Z2764,Z2764⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3866,(R Z7661 u104 104),(R (R Z268 u5 5) u8 8)⟩,⟨(R Z1094 u69 69),Z5320,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R u121 Z2100 121),(R Z6118 u71 71),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7015 u104 104),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4822 u8 8),Z7842,(R u91 Z548 91)⟩,⟨Z1206,Z5442,Z1206,Z1206⟩,⟨(R Z2352 u45 45),Z6442,(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨(R u30 Z3168 30),(R Z7139 u71 71),(R u30 Z3168 30),(R u30 Z3168 30)⟩⟩,⟨⟨Z729,Z4948,Z729,Z729⟩,⟨(R u91 Z1390 91),Z5659,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2485 u104 104),(R Z6746 u71 71),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3306,Z7290,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R Z7544 u104 104),(R u1 Z41 1)⟩,⟨Z935,Z5118,Z935,Z935⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5970,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2806,Z6934,Z2806,Z2806⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R Z4744 u8 8),Z7681,(R (R Z402 u71 71) u104 104)⟩,⟨(R u30 Z1110 30),Z5345,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R Z2166 u108 108),Z6186,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2941 121),(R Z7039 u71 71),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z596,(R Z4847 u8 8),Z596,Z596⟩,⟨Z1236,Z5484,Z1236,Z1236⟩,⟨Z2392,(R Z6574 u108 108),Z2392,Z2392⟩,⟨Z3211,(R Z7165 u71 71),Z3211,Z3211⟩⟩,⟨⟨(R Z803 u8 8),Z4978,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1430 91),Z5720,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2585,Z6800,Z2585,Z2585⟩,⟨Z3326,Z7418,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3726,Z7575,(R u1 Z100 1)⟩,⟨(R u52 Z1004 52),Z5150,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R Z1815 u97 97),Z6034,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2842,Z6956,Z2842,Z2842⟩⟩,⟨⟨Z475,(R Z4766 u8 8),Z7784,Z475⟩,⟨(R Z1142 u94 94),Z5378,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2228,(R Z6324 u108 108),Z2228,Z2228⟩,⟨(R u121 Z2981 121),(R Z7077 u71 71),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u77 Z657 77),(R Z4880 u8 8),(R u77 Z657 77),(R u77 Z657 77)⟩,⟨Z1252,Z5562,Z1252,Z1252⟩,⟨Z2432,(R Z6632 u108 108),Z2432,Z2432⟩,⟨Z3264,(R Z7219 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z820,Z5014,Z820,Z820⟩,⟨(R u30 Z1509 30),Z5752,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u52 Z2649 52),(R Z6848 u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3385,Z7459,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z174,Z3800,(R Z7615 u108 108),Z174⟩,⟨(R Z1041 u116 116),Z5183,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1896 101),(R Z6076 u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2869,Z6977,Z2869,Z2869⟩⟩,⟨⟨Z499,(R Z4795 u8 8),(R Z7815 u104 104),Z499⟩,⟨Z1176,Z5412,Z1176,Z1176⟩,⟨Z2248,Z6378,Z2248,Z2248⟩,⟨(R Z3101 u108 108),(R (R Z7099 u71 71) u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z689,(R Z4900 u8 8),Z689,Z689⟩,⟨(R Z1355 u94 94),Z5613,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2448,Z6719,Z2448,Z2448⟩,⟨Z3281,Z7262,Z3281,Z3281⟩⟩,⟨⟨(R u65 Z872 65),Z5051,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1580 91),Z5798,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2666 52),Z6873,(R u52 Z2666 52),(R u52 Z2666 52)⟩,⟨Z3473,Z7478,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3550,Z7511,(R u65 Z19 65)⟩,⟨Z922,Z5093,Z922,Z922⟩,⟨Z1650,Z5854,Z1650,Z1650⟩,⟨Z2784,Z6904,Z2784,Z2784⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3890,(R Z7666 u104 104),(R (R Z296 u69 69) u102 102)⟩,⟨Z1098,Z5325,Z1098,Z1098⟩,⟨Z2117,(R (R Z6140 u71 71) u104 104),Z2117,Z2117⟩,⟨(R u57 Z2917 57),(R Z7020 u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4827 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1214,Z5452,Z1214,Z1214⟩,⟨Z2367,(R Z6464 u104 104),Z2367,Z2367⟩,⟨Z3186,(R (R Z7146 u71 71) u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u77 Z753 77),Z4955,(R u77 Z753 77),(R u77 Z753 77)⟩,⟨(R u27 Z1400 27),Z5677,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u121 Z2516 121),(R Z6756 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3311,Z7402,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,(R Z7550 u108 108),(R u65 Z64 65)⟩,⟨(R u91 Z970 91),Z5122,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5984,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2824,Z6940,Z2824,Z2824⟩⟩,⟨⟨Z406,(R Z4750 u8 8),(R (R Z7769 u104 104) u108 108),Z406⟩,⟨Z1114,Z5352,Z1114,Z1114⟩,⟨Z2179,Z6222,Z2179,Z2179⟩,⟨(R u121 Z2945 121),(R (R Z7046 u71 71) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z608,(R Z4855 u8 8),Z608,Z608⟩,⟨Z1240,Z5490,Z1240,Z1240⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z6603 u104 104) u108 108),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3240,(R Z7194 u104 104),Z3240,Z3240⟩⟩,⟨⟨Z808,Z4984,Z808,Z808⟩,⟨Z1488,Z5729,Z1488,Z1488⟩,⟨Z2594,Z6806,Z2594,Z2594⟩,⟨Z3352,(R Z7426 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3743,(R Z7598 u108 108),(R u65 Z118 65)⟩,⟨Z1016,Z5161,Z1016,Z1016⟩,⟨(R u52 Z1824 52),Z6048,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2855,Z6962,Z2855,Z2855⟩⟩,⟨⟨Z483,(R Z4782 u8 8),(R (R Z7797 u104 104) u108 108),Z483⟩,⟨(R Z1146 u94 94),Z5386,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2232,Z6340,Z2232,Z2232⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7082 u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),(R Z4885 u8 8),(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5583,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2436,Z6656,Z2436,Z2436⟩,⟨Z3269,Z7225,Z3269,Z3269⟩⟩,⟨⟨Z824,Z5022,Z824,Z824⟩,⟨(R u30 Z1513 30),Z5769,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u52 Z2654 52),Z6854,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3412,(R Z7463 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z180,Z3817,Z7621,Z180⟩,⟨(R (R Z1065 u5 5) u53 53),Z5189,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u38 (R u37 Z1908 37) 38),Z6090,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2873,(R Z7001 u104 104),Z2873,Z2873⟩⟩,⟨⟨Z506,(R Z4800 u8 8),(R Z7820 u108 108),Z506⟩,⟨Z1187,Z5420,Z1187,Z1187⟩,⟨(R u101 Z2310 101),Z6393,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3106 57),(R Z7104 u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u77 Z698 77),Z4905,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨(R u27 Z1377 27),Z5629,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2452,Z6725,Z2452,Z2452⟩,⟨Z3285,(R Z7267 u104 104),Z3285,Z3285⟩⟩,⟨⟨Z887,Z5065,Z887,Z887⟩,⟨(R u91 Z1590 91),Z5817,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2672 52),Z6882,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3491,Z7487,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,Z7534,(R u65 Z26 65)⟩,⟨Z926,Z5100,Z926,Z926⟩,⟨(R Z1654 u94 94),Z5863,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2792,(R Z6910 u108 108),Z2792,Z2792⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R Z4735 u8 8),(R Z7671 u108 108),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1102,Z5333,Z1102,Z1102⟩,⟨(R Z2143 u34 34),(R Z6148 u71 71),(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨(R u121 Z2932 121),Z7025,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z574,(R Z4834 u8 8),Z574,Z574⟩,⟨(R Z1224 u8 8),Z5466,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2376 u102 102),Z6482,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3196,(R (R Z7151 u71 71) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u77 Z766 77),Z4960,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u91 Z1422 91),Z5702,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2529 121),(R Z6785 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3315,Z7406,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3689,Z7558,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u91 Z980 91),Z5131,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6002 u108 108),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R Z2831 u39 39),Z6945,(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),(R Z4755 u8 8),(R Z7774 u104 104),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1125,Z5359,Z1125,Z1125⟩,⟨(R Z2217 u108 108),Z6296,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2973 121),(R Z7052 u71 71),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4863 u8 8),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1244,Z5500,Z1244,Z1244⟩,⟨Z2415,(R Z6610 u104 104),Z2415,Z2415⟩,⟨Z3251,Z7203,Z3251,Z3251⟩⟩,⟨⟨Z812,Z4991,Z812,Z812⟩,⟨(R u30 Z1501 30),Z5737,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2620,Z6815,Z2620,Z2620⟩,⟨Z3359,Z7431,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3756,(R (R Z7605 u104 104) u108 108),Z141⟩,⟨Z1027,Z5171,Z1027,Z1027⟩,⟨(R u52 Z1828 52),Z6056,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2859,Z6966,Z2859,Z2859⟩⟩,⟨⟨Z488,(R Z4786 u8 8),(R (R Z7802 u104 104) u108 108),Z488⟩,⟨Z1152,Z5400,Z1152,Z1152⟩,⟨Z2236,Z6350,Z2236,Z2236⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7088 u71 71) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z671,(R Z4889 u8 8),Z671,Z671⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5594,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2440,Z6668,Z2440,Z2440⟩,⟨Z3273,Z7232,Z3273,Z3273⟩⟩,⟨⟨Z828,Z5033,Z828,Z828⟩,⟨(R u30 Z1517 30),Z5776,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u52 Z2658 52),(R Z6860 u104 104),(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3418,(R Z7468 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z187,Z3823,(R Z7652 u104 104),Z187⟩,⟨Z1070,Z5221,Z1070,Z1070⟩,⟨(R u38 (R u37 Z1915 37) 38),Z6095,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R u52 Z2877 52),Z7006,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z510,(R Z4809 u8 8),(R Z7826 u108 108),Z510⟩,⟨(R Z1197 u71 71),Z5433,(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨(R u101 (R u77 Z2317 77) 101),Z6404,(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,⟨(R u121 Z3138 121),(R (R Z7111 u71 71) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u77 Z704 77),Z4910,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u91 Z1381 91),Z5643,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2458,Z6730,Z2458,Z2458⟩,⟨Z3292,(R Z7272 u108 108),Z3292,Z3292⟩⟩,⟨⟨Z904,Z5074,Z904,Z904⟩,⟨(R u91 Z1597 91),Z5828,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2734 101),(R Z6888 u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3508,(R Z7493 u104 104),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3599,(R (R Z7539 u104 104) u108 108),(R u1 Z36 1)⟩,⟨Z931,Z5108,Z931,Z931⟩,⟨(R Z1658 u94 94),Z5872,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2802 u102 102),Z6915,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z391,(R Z4739 u8 8),Z7676,Z391⟩,⟨(R u30 Z1106 30),Z5337,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u98 Z2160 98),(R Z6166 u71 71),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2936 121),Z7030,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z583,(R Z4842 u8 8),Z583,Z583⟩,⟨Z1232,Z5474,Z1232,Z1232⟩,⟨(R Z2381 u102 102),Z6490,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R Z3207 u94 94),(R (R Z7156 u71 71) u108 108),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z789,Z4966,Z789,Z789⟩,⟨(R u91 Z1426 91),Z5710,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u98 Z2573 98),Z6794,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3320,Z7414,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3694,(R Z7570 u104 104),Z88⟩,⟨Z990,Z5144,Z990,Z990⟩,⟨Z1811,Z6020,Z1811,Z1811⟩,⟨Z2838,(R Z6951 u104 104),Z2838,Z2838⟩⟩,⟨⟨Z462,(R Z4760 u8 8),(R Z7779 u108 108),Z462⟩,⟨Z1133,Z5374,Z1133,Z1133⟩,⟨Z2222,Z6316,Z2222,Z2222⟩,⟨(R u121 Z2977 121),(R Z7073 u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u77 Z648 77),(R Z4871 u8 8),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1248,Z5507,Z1248,Z1248⟩,⟨Z2426,(R Z6621 u104 104),Z2426,Z2426⟩,⟨Z3259,Z7212,Z3259,Z3259⟩⟩,⟨⟨Z816,Z5008,Z816,Z816⟩,⟨(R u30 Z1505 30),Z5748,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R Z2642 u116 116),Z6823,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3376,(R Z7454 u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z165,Z3763,(R Z7610 u104 104),Z165⟩,⟨(R Z1037 u116 116),Z5176,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u52 Z1838 52),(R Z6070 u104 104),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2865 52),Z6973,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z495,(R Z4791 u8 8),(R Z7807 u104 104),Z495⟩,⟨Z1167,Z5404,Z1167,Z1167⟩,⟨Z2242,(R Z6370 u104 104),Z2242,Z2242⟩,⟨(R u52 Z3072 52),(R Z7093 u71 71),(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨(R u30 Z685 30),(R Z4894 u8 8),(R u30 Z685 30),(R u30 Z685 30)⟩,⟨Z1331,Z5605,Z1331,Z1331⟩,⟨Z2444,Z6714,Z2444,Z2444⟩,⟨Z3277,Z7237,Z3277,Z3277⟩⟩,⟨⟨(R u65 Z859 65),Z5041,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u30 Z1521 30),Z5784,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u52 Z2662 52),(R Z6866 u108 108),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3469,(R Z7473 u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z191,Z3841,Z7657,Z191⟩,⟨(R Z1089 u69 69),Z5314,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨(R (R Z2009 u71 71) u104 104),(R Z6104 u71 71),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2889,(R Z7010 u104 104),Z2889,Z2889⟩⟩,⟨⟨(R u27 Z522 27),(R Z4815 u8 8),Z7835,(R u27 Z522 27)⟩,⟨Z1201,Z5438,Z1201,Z1201⟩,⟨Z2342,Z6426,Z2342,Z2342⟩,⟨(R u121 Z3149 121),(R Z7116 u71 71),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z712,Z4919,Z712,Z712⟩,⟨(R u91 Z1385 91),Z5649,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2471,(R Z6739 u71 71),Z2471,Z2471⟩,⟨Z3299,Z7280,Z3299,Z3299⟩⟩,⟨⟨Z908,Z5081,Z908,Z908⟩,⟨(R u30 Z1620 30),Z5843,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u101 Z2742 101),(R (R Z6894 u71 71) u108 108),(R u101 Z2742 101),(R u101 Z2742 101)⟩,⟨Z3522,Z7499,Z3522,Z3522⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41831 ok41831)
