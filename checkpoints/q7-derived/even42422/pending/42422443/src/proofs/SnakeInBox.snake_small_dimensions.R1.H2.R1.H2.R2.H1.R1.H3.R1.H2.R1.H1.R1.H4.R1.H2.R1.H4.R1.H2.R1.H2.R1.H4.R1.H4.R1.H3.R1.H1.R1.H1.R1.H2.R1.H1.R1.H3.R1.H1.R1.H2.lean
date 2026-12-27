import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s19510 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371954881531346681884) (lf 57349) (lf 57349)) (node (lf 7315365933) (lf 8117234002149041668108) (lf 7315365933) (lf 7315365933)) (lf 14967038103) (lf 70926621089857)) (node (node (lf 1206988891270258692) (lf 963862686750916648) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1564857) (lf 1212436) (lf 1564857) (lf 1564857)) (lf 15101321425) (lf 3473717)) (node (node (lf 10268893321) (lf 1144050653250650156) (lf 10268893321) (lf 10268893321)) (node (lf 8523341883) (lf 129757136912476) (lf 8523341883) (lf 8523341883)) (lf 69826438291503) (lf 3441009)) (node (node (lf 88253503491431971867082756) (lf 8412724220483030745172) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 745551) (lf 122059750096976) (lf 745551) (lf 745551)) (lf 16980598971) (lf 7895963154052764991516))) (node (node (node (lf 872488965) (lf 9297915704756752678942) (lf 872488965) (lf 872488965)) (node (lf 3154436111) (lf 6493992581253686394892) (lf 3154436111) (lf 3154436111)) (lf 1117015867253227720) (lf 3514795)) (node (node (lf 14026907785) (lf 95665028186156) (lf 14026907785) (lf 14026907785)) (node (lf 12953526441) (lf 1261594) (lf 12953526441) (lf 12953526441)) (lf 64328745918533) (lf 3178821)) (node (node (lf 102265051635858) (lf 9150611976940543574062) (lf 102265051635858) (lf 102265051635858)) (node (lf 11806492703664705601592) (lf 114360215797796) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 70926084186161) (lf 3219847)) (node (node (lf 3154452519) (lf 9372081021903331885156) (lf 3154452519) (lf 3154452519)) (node (lf 7449747535) (lf 140753327095916) (lf 7449747535) (lf 7449747535)) (lf 141304224768237) (lf 1026906483658686492))) (node (node (node (lf 1006706695) (lf 1134993975838375966) (lf 1006706695) (lf 1006706695)) (node (lf 1450033) (lf 8781587004781436207116) (lf 1450033) (lf 1450033)) (lf 68725718605853) (lf 3326223)) (node (node (lf 14161240211) (lf 1135012667535654956) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026797) (lf 108863462883376) (lf 35738222026797) (lf 35738222026797)) (lf 61029808365639) (lf 3342673)) (node (node (lf 103914386137229) (lf 9298194943326812946490) (lf 103914386137229) (lf 103914386137229)) (node (lf 680003) (lf 122057602613296) (lf 680003) (lf 680003)) (lf 2007157) (lf 1008889885857513496)) (node (node (lf 26940786647049) (lf 103363220307976) (lf 26940786647049) (lf 26940786647049)) (lf 1843409) (lf 70927023726687) (lf 6862999529118679597084))) (node (node (node (lf 9740205152082650513412) (lf 9150422822457658785832) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12953460911) (lf 122055320911886) (lf 12953460911) (lf 12953460911)) (lf 69825364418591) (lf 3408169)) (node (node (lf 2080579607) (lf 1144031961552699436) (lf 2080579607) (lf 2080579607)) (node (lf 95509714816837451367415836) (lf 122058944790596) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1941613) (lf 3375461)) (node (node (lf 122606218043535) (lf 1135012667536048192) (lf 122606218043535) (lf 122606218043535)) (node (lf 126458200129735) (lf 122058944790596) (lf 126458200129735) (lf 126458200129735)) (lf 16443416757) (lf 1143997876692451352)) (node (node (lf 792726454291169416) (lf 108860778528776) (lf 792726454291169416) (lf 792726454291169416)) (lf 102762974726246480931749908) (lf 70927023841393) (lf 9150485866255372320796)))) (node (node (node (node (lf 286727) (lf 1035913683719208988) (lf 286727) (lf 286727)) (node (lf 33538393350157) (lf 90169349013516) (lf 33538393350157) (lf 33538393350157)) (lf 15101255893) (lf 141304358969537)) (node (node (lf 1216014782356905990) (lf 9298167911833444024360) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1564823) (lf 107762072190996) (lf 1564823) (lf 1564823)) (lf 17248821469) (lf 3522871)) (node (node (lf 828746454143238280) (lf 9297996778346138517550) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575611) (lf 129757271130206) (lf 12953575611) (lf 12953575611)) (lf 140203773452463) (lf 3391859)) (node (node (lf 125905424130211) (lf 1135023662652325972) (lf 125905424130211) (lf 125905424130211)) (node (lf 1712325) (lf 8781713142954398154832) (lf 1712325) (lf 1712325)) (lf 68727732019293) (lf 756690506821730332))) (node (node (node (lf 1409392645) (lf 1026907583170314270) (lf 1409392645) (lf 1409392645)) (node (lf 61026049777679) (lf 8117360102938608271372) (lf 61026049777679) (lf 61026049777679)) (lf 6376104027) (lf 3211529)) (node (node (lf 114358739894408) (lf 864790088797028396) (lf 114358739894408) (lf 114358739894408)) (node (lf 16711622825) (lf 96767358402586) (lf 16711622825) (lf 16711622825)) (lf 13134604253569890156580) (lf 3342661)) (node (node (lf 51129237069845) (lf 9298276001523035996206) (lf 51129237069845) (lf 51129237069845)) (node (lf 141300197744817) (lf 9445723847825856102436) (lf 141300197744817) (lf 141300197744817)) (lf 13577380161132323012656) (lf 3441021)) (node (node (lf 11745435815) (lf 1144050653250650224) (lf 11745435815) (lf 11745435815)) (lf 5302181903) (lf 141304224719069) (lf 1134992876326191132))) (node (node (node (lf 9597689991) (lf 954855485616783400) (lf 9597689991) (lf 9597689991)) (node (lf 35737416622121) (lf 8707854071681992327180) (lf 35737416622121) (lf 35737416622121)) (lf 68725718556701) (lf 3522841)) (node (node (lf 83418980840616371656237060) (lf 1135017065582231596) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 33539064504349) (lf 1441840) (lf 33539064504349) (lf 33539064504349)) (lf 131407143526599) (lf 3490133)) (node (node (lf 990895282651873420) (lf 9298276008120105762874) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11953940565910847266882) (lf 107764756545596) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 8389566565) (lf 9297942723055982067736)) (node (node (lf 10920724719606218145828) (lf 122054918258696) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 6107619411) (lf 141304358985967) (lf 7379535384781250838556))) (node (node (node (lf 92919001325703) (lf 9298023796645367906344) (lf 92919001325703) (lf 92919001325703)) (node (lf 11363716799950966136868) (lf 103363622961166) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 140202699579551) (lf 3162411)) (node (node (lf 10671562903) (lf 1135030259721961516) (lf 10671562903) (lf 10671562903)) (node (lf 106115557138589) (lf 140750642741316) (lf 106115557138589) (lf 106115557138589)) (lf 68727060930605) (lf 3359079)) (node (node (lf 999903581552459926) (lf 8412670170690432434248) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1646665) (lf 114362497499206) (lf 1646665) (lf 1646665)) (lf 206716307144760) (lf 6862900449926877265948)) (node (node (lf 1342104577880981538) (lf 8707854069482969071624) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 14832804037) (lf 70927023808609) (lf 8412670146501176623132)))) (node (node (node (node (lf 9518817198302440767492) (lf 1134992876326748188) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 59926403915789) (lf 108861046964236) (lf 59926403915789) (lf 59926403915789)) (lf 16711868569) (lf 141303956119745)) (node (node (lf 95668115988614) (lf 1116985074618597416) (lf 95668115988614) (lf 95668115988614)) (node (lf 3825639465) (lf 120956211920916) (lf 3825639465) (lf 3825639465)) (lf 6913040483) (lf 3506491)) (node (node (lf 10404224882845128286226) (lf 8265096203806836424750) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12819325103) (lf 1949806) (lf 12819325103) (lf 12819325103)) (lf 139654017630382) (lf 3539315)) (node (node (lf 125906229436549) (lf 9372081013107238862932) (lf 125906229436549) (lf 125906229436549)) (node (lf 1810629) (lf 129757136912476) (lf 1810629) (lf 1810629)) (lf 70926889361469) (lf 783712100156801052))) (node (node (node (lf 4630814725) (lf 1144001175226777630) (lf 4630814725) (lf 4630814725)) (node (lf 105015240155279) (lf 103363488743436) (lf 105015240155279) (lf 105015240155279)) (lf 8255168603) (lf 3195149)) (node (node (lf 114361021595784) (lf 1026922976333217836) (lf 114361021595784) (lf 114361021595784)) (node (lf 11585104751533025091610) (lf 129752707727386) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 134705543946405) (lf 3162443)) (node (node (lf 33537050976269) (lf 1008905280094470196) (lf 33537050976269) (lf 33537050976269)) (node (lf 141300197695665) (lf 8117450194722365145136) (lf 141300197695665) (lf 141300197695665)) (lf 1666398940121808978) (lf 3359103)) (node (node (lf 15503515811) (lf 8190984947447971807240) (lf 15503515811) (lf 15503515811)) (lf 1712209) (lf 139104664527037) (lf 7822203199355556839452))) (node (node (node (lf 10134610055) (lf 1134999473395957800) (lf 10134610055) (lf 10134610055)) (node (lf 62125695672361) (lf 9445732841830971326476) (lf 62125695672361) (lf 62125695672361)) (lf 12839492374438441811996) (lf 3490077)) (node (node (lf 117110136316053) (lf 116555749425196) (lf 117110136316053) (lf 117110136316053)) (node (lf 35738221977645) (lf 120958896275516) (lf 35738221977645) (lf 35738221977645)) (lf 127008761233574) (lf 3473751)) (node (node (lf 34636696870927) (lf 900825486107148352) (lf 34636696870927) (lf 34636696870927)) (node (lf 15369576645) (lf 122058407919676) (lf 15369576645) (lf 15369576645)) (lf 16980582645) (lf 864774698855563288)) (node (node (lf 97318121824421) (lf 140746616209416) (lf 97318121824421) (lf 97318121824421)) (lf 117661972979858) (lf 140204578824383) (lf 837755300114546716))) (node (node (node (lf 11342651529) (lf 9150485872852442087464) (lf 11342651529) (lf 11342651529)) (node (lf 103915996881045) (lf 130851414065166) (lf 103915996881045) (lf 103915996881045)) (lf 1144037465621446814) (lf 3326251)) (node (node (lf 14429642899) (lf 1135032458745249836) (lf 14429642899) (lf 14429642899)) (node (lf 1135012671898730676) (lf 130855172161606) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 13429788191944845590572) (lf 3178861)) (node (node (lf 303139) (lf 9298167929425630068808) (lf 303139) (lf 303139)) (node (lf 44535120437257) (lf 120959567364166) (lf 44535120437257) (lf 44535120437257)) (lf 140754200461496) (lf 711654510547943452)) (node (node (lf 3288703013) (lf 129751499767816) (lf 3288703013) (lf 3288703013)) (lf 9003002017000365523092) (lf 70927023611969) (lf 9371900838335818137628)))) (node (node (node (node (lf 1204359) (lf 9372080982320913285148) (lf 1204359) (lf 1204359)) (node (lf 4228259887) (lf 1146892) (lf 4228259887) (lf 4228259887)) (lf 16711852185) (lf 1157563659344150720)) (node (node (lf 11879440521) (lf 9372062974519473537064) (lf 11879440521) (lf 11879440521)) (node (lf 12953526453) (lf 103364428267546) (lf 12953526453) (lf 12953526453)) (lf 15504007331) (lf 3350935)) (node (node (lf 102815008776339) (lf 8412724199592309817390) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325167) (lf 8707655926492527198244) (lf 17114325167) (lf 17114325167)) (lf 70926084202577) (lf 3424633)) (node (node (lf 8412526037914533249156) (lf 1144037459111051360) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1810573) (lf 129757271130206) (lf 1810573) (lf 1810573)) (lf 114852675792889672658288700) (lf 900805692213264412))) (node (node (node (lf 11074117765) (lf 9150539910550412492830) (lf 11074117765) (lf 11074117765)) (node (lf 855780697969049742) (lf 9445615748240659480588) (lf 855780697969049742) (lf 855780697969049742)) (lf 53332555817045) (lf 3326221)) (node (node (lf 10403094675) (lf 1144016568389681196) (lf 10403094675) (lf 10403094675)) (node (lf 137451705696443) (lf 1343524) (lf 137451705696443) (lf 137451705696443)) (lf 1099004218327990436) (lf 3211601)) (node (node (lf 10478164998020038606868) (lf 9298113878533520130106) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1153027620231119024) (lf 8117504237917893689392) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 2056419) (lf 3473791)) (node (node (lf 8486285992611741450374) (lf 81372987424776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1513271052884099144) (lf 9445872513899808129212) (lf 783712104586002460))) (node (node (node (lf 13356032135) (lf 9297942731852075089960) (lf 13356032135) (lf 13356032135)) (node (lf 11216124835161333678124) (lf 81373390077966) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 69825498701915) (lf 3195173)) (node (node (lf 7822230220957885309074) (lf 1008923970718318636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 68723570810925) (lf 130854501072956) (lf 68723570810925) (lf 68723570810925)) (lf 893035) (lf 3162463)) (node (node (lf 122606218076311) (lf 9150593972437638709312) (lf 122606218076311) (lf 122606218076311)) (node (lf 56630687899719) (lf 9445669822222513602628) (lf 56630687899719) (lf 56630687899719)) (lf 16980549845) (lf 9150593950447406153752)) (node (node (lf 97318121808009) (lf 103363220307976) (lf 97318121808009) (lf 97318121808009)) (lf 51132995510293) (lf 1153061709118423230) (lf 7822320292945868685340))) (node (node (node (lf 1155085) (lf 954855487496159272) (lf 1155085) (lf 1155085)) (node (lf 1098981675520925860) (lf 107762072190996) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 70925010329693) (lf 3211569)) (node (node (lf 7895918115861830975622) (lf 136347495825452) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564735) (lf 129756331606096) (lf 1564735) (lf 1564735)) (lf 62129856929895) (lf 3211631)) (node (node (lf 124255955353763) (lf 1144024264971518024) (lf 124255955353763) (lf 124255955353763)) (node (lf 13490512009) (lf 8781713137456840015942) (lf 13490512009) (lf 13490512009)) (lf 8389615675) (lf 6420223628153316507676)) (node (node (lf 4094009381) (lf 78074720927756) (lf 4094009381) (lf 4094009381)) (lf 1540278906820018198) (lf 70926889525345) (lf 8412724189696705167388))))) (node (node (node (node (node (lf 286725) (lf 1026906484464451612) (lf 286725) (lf 286725)) (node (lf 7315234829) (lf 81373255860236) (lf 7315234829) (lf 7315234829)) (lf 14430036119) (lf 70926620958785)) (node (node (lf 1286285) (lf 8412724196293774934056) (lf 1286285) (lf 1286285)) (node (lf 1515687) (lf 129752305074196) (lf 1515687) (lf 1515687)) (lf 17248821471) (lf 3359031)) (node (node (lf 10268876937) (lf 1144052852273938476) (lf 10268876937) (lf 10268876937)) (node (lf 4228243487) (lf 130856648556636) (lf 4228243487) (lf 4228243487)) (lf 110621361578709332567834702) (lf 3457393)) (node (node (lf 88255274378863047984037892) (lf 9298185950421209350228) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 876623) (lf 129756331606096) (lf 876623) (lf 876623)) (lf 17114816699) (lf 8264898035527627112476))) (node (node (node (lf 1409359877) (lf 954849988058644510) (lf 1409359877) (lf 1409359877)) (node (lf 7449468967) (lf 7231862344203410636812) (lf 7449468967) (lf 7449468967)) (lf 1117015867253227672) (lf 3547567)) (node (node (lf 14027202701) (lf 1116988373152940076) (lf 14027202701) (lf 14027202701)) (node (lf 12953526425) (lf 129752707727386) (lf 12953526425) (lf 12953526425)) (lf 59930162274341) (lf 3195205)) (node (node (lf 102265185853586) (lf 9298185929530488422446) (lf 102265185853586) (lf 102265185853586)) (node (lf 11806492703664705568816) (lf 8781587017975575740452) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 62129722499121) (lf 3375485)) (node (node (lf 6912548903) (lf 9298276032309361573990) (lf 6912548903) (lf 6912548903)) (lf 5436465167) (lf 141304224768221) (lf 1035913683047645212))) (node (node (node (lf 4764803079) (lf 9372080983420424912926) (lf 4764803079) (lf 4764803079)) (node (lf 26941189365801) (lf 9445669791436188024844) (lf 26941189365801) (lf 26941189365801)) (lf 68725987057749) (lf 3277077)) (node (node (lf 945840594210685075) (lf 1144019866924613676) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 35738222026781) (lf 114361021104176) (lf 35738222026781) (lf 35738222026781)) (lf 1612349146651181094) (lf 3375445)) (node (node (lf 846763051944411276) (lf 1116994970223247418) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 811075) (lf 129754184122416) (lf 811075) (lf 811075)) (lf 8389599349) (lf 1116976278525018136)) (node (node (lf 31338833158153) (lf 107761266884616) (lf 31338833158153) (lf 31338833158153)) (lf 15101206729) (lf 14093889002893577404478) (lf 7084360458003596869660))) (node (node (node (lf 9740205152083657170950) (lf 9297996775047603634216) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12953460905) (lf 1163278) (lf 12953460905) (lf 12953460905)) (lf 105784551419033653416149022) (lf 3424553)) (node (node (lf 5838675991) (lf 1026943867054456876) (lf 5838675991) (lf 5838675991)) (node (lf 106115557187765) (lf 1605700) (lf 106115557187765) (lf 106115557187765)) (lf 68726792478821) (lf 3391845)) (node (node (lf 122608365592719) (lf 1144019866925006912) (lf 122608365592719) (lf 122608365592719)) (node (lf 117661167575174) (lf 9445732872617296904260) (lf 117661167575174) (lf 117661167575174)) (lf 2039929) (lf 9298275989428408090648)) (node (node (lf 828759099802173576) (lf 114358336749576) (lf 828759099802173576) (lf 828759099802173576)) (lf 14832804051) (lf 70927023841377) (lf 9298059818845317169180)))) (node (node (node (node (lf 548871) (lf 9150620974244193681436) (lf 548871) (lf 548871)) (node (lf 59927477755949) (lf 96766418878476) (lf 59927477755949) (lf 59927477755949)) (lf 14430150809) (lf 141304358772929)) (node (node (lf 1216014783430647814) (lf 9371954888128416448552) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1368215) (lf 9445615752638705991700) (lf 1368215) (lf 1368215)) (lf 17248821457) (lf 3359035)) (node (node (lf 1269787) (lf 7379562416274619760686) (lf 1269787) (lf 1269787)) (node (lf 12953575599) (lf 130856782774366) (lf 12953575599) (lf 12953575599)) (lf 17047609574) (lf 3424627)) (node (node (lf 125906229436579) (lf 1144030862041284692) (lf 125906229436579) (lf 125906229436579)) (node (lf 1810641) (lf 8707863122861712195676) (lf 1810641) (lf 1810641)) (lf 68727732019261) (lf 9150341751067296202780))) (node (node (node (lf 2483134469) (lf 86868935147550) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943850287122137102) (lf 96766418878476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 6241869907) (lf 3227913)) (node (node (lf 936845489046913160) (lf 864793387331960876) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1531963) (lf 107762474844186) (lf 1531963) (lf 1531963)) (lf 130307497681061) (lf 3162439)) (node (node (lf 33537051025421) (lf 9372080992216517935150) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557171377) (lf 129753378816036) (lf 106115557171377) (lf 106115557171377)) (lf 1007733) (lf 3473789)) (node (node (lf 11342766215) (lf 1144052852273938544) (lf 11342766215) (lf 11342766215)) (lf 7449862223) (lf 141304224719037) (lf 1144000075715149852))) (node (node (node (lf 10134560903) (lf 1026913080728453160) (lf 10134560903) (lf 10134560903)) (node (lf 62125695688745) (lf 8781641047976964751372) (lf 62125695688745) (lf 62125695688745)) (lf 12839366271999406669852) (lf 3162395)) (node (node (lf 99516071190675) (lf 963886874261880876) (lf 99516071190675) (lf 99516071190675)) (node (lf 33539064438813) (lf 129754184122416) (lf 33539064438813) (lf 33539064438813)) (lf 131407143297191) (lf 3359063)) (node (node (lf 990895282651824268) (lf 9372062984415078187066) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 11953868501719538221060) (lf 108864268189756) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 8389566549) (lf 9371729699350954491928)) (node (node (lf 10920688686960707141640) (lf 1114120) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 14430150867) (lf 141304358887647) (lf 7822257242551085383708))) (node (node (node (lf 110511187370119) (lf 9371810772940340330536) (lf 110511187370119) (lf 110511187370119)) (node (lf 11363716797751741415444) (lf 114358739402766) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 139653010940118) (lf 3195179)) (node (node (lf 10268893319) (lf 1144037459110920236) (lf 10268893319) (lf 10268893319)) (node (lf 139101174472885) (lf 114362497499206) (lf 139101174472885) (lf 139101174472885)) (lf 68726792429613) (lf 3408231)) (node (node (lf 999903581552459918) (lf 9298113886230101524552) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 44535120453701) (lf 8707800060372300988486) (lf 44535120453701) (lf 44535120453701)) (lf 206716776947768) (lf 7822131141761518780444)) (node (node (lf 1342130966160048162) (lf 9445723832432693313544) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 14295802005) (lf 70927023808577) (lf 954848890426392604)))) (node (node (node (node (lf 1106053) (lf 1144000075715706908) (lf 1106053) (lf 1106053)) (node (lf 59927477723149) (lf 114358605185036) (lf 59927477723149) (lf 59927477723149)) (lf 15101239497) (lf 1157564759124410592)) (node (node (lf 9597722761) (lf 1134999473396514856) (lf 9597722761) (lf 9597722761)) (node (lf 4362543145) (lf 129752305074196) (lf 4362543145) (lf 4362543145)) (lf 7181492323) (lf 3522875)) (node (node (lf 10404368998033204142098) (lf 9150539919346505515054) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12819325087) (lf 2097280) (lf 12819325087) (lf 12819325087)) (lf 70926084202605) (lf 3252619)) (node (node (lf 810740302977712260) (lf 9298185957018279116896) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1941701) (lf 130856648556636) (lf 1941701) (lf 1941701)) (lf 68727329366109) (lf 810733698323677212))) (node (node (node (lf 10000343173) (lf 783713204097630238) (lf 10000343173) (lf 10000343173)) (node (lf 131404458762415) (lf 107761535320076) (lf 131404458762415) (lf 131404458762415)) (lf 6376087579) (lf 3244301)) (node (node (lf 1204243) (lf 102262098051116) (lf 1204243) (lf 1204243)) (node (lf 138001528627387) (lf 107763145932836) (lf 138001528627387) (lf 138001528627387)) (lf 1099008066820260036) (lf 3195211)) (node (node (lf 51129237020685) (lf 9298059835337991585850) (lf 51129237020685) (lf 51129237020685)) (node (lf 869299194305118384) (lf 107763951239216) (lf 869299194305118384) (lf 869299194305118384)) (lf 2056437) (lf 3383707)) (node (node (lf 11745419399) (lf 76974940848136) (lf 11745419399) (lf 11745419399)) (lf 62128917192777) (lf 9445872513900345131228) (lf 7895990175650529263644))) (node (node (node (lf 11208351879) (lf 1144006672784916520) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446957) (lf 129751768203276) (lf 62126769446957) (lf 62126769446957)) (lf 1135030266232471708) (lf 3408159)) (node (node (lf 117110136348821) (lf 1117009263874179116) (lf 117110136348821) (lf 117110136348821)) (node (lf 35738221977629) (lf 122058407919676) (lf 35738221977629) (lf 35738221977629)) (lf 130857387475110) (lf 3490139)) (node (node (lf 52228882915343) (lf 9298059838636526469184) (lf 52228882915343) (lf 52228882915343)) (node (lf 15369674949) (lf 129754989428796) (lf 15369674949) (lf 15369674949)) (lf 16712114405) (lf 9298023787849274884120)) (node (node (lf 92919941079177) (lf 8117306057544056471560) (lf 92919941079177) (lf 92919941079177)) (lf 1744981) (lf 140203773386943) (lf 9150422815860589019164))) (node (node (node (lf 13490135177) (lf 9298059825442386935848) (lf 13490135177) (lf 13490135177)) (node (lf 134702859460773) (lf 84672327663636) (lf 134702859460773) (lf 134702859460773)) (lf 139652943757470) (lf 3391789)) (node (node (lf 10671546503) (lf 126451354222636) (lf 10671546503) (lf 10671546503)) (node (lf 1135012671898730652) (lf 120960238452816) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 16980484325) (lf 3195245)) (node (node (lf 11208532131) (lf 9298185943824139583560) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 8707863110767084290118) (lf 13490512069) (lf 13490512069)) (lf 2056315) (lf 9150296715071022415900)) (node (node (lf 4094042157) (lf 140746616209416) (lf 4094042157) (lf 4094042157)) (lf 1761367) (lf 70926889590897) (lf 8265105201110486532124)))) (node (node (node (node (lf 1335431) (lf 756691601769955358) (lf 1335431) (lf 1335431)) (node (lf 3288719375) (lf 129751768203276) (lf 3288719375) (lf 3288719375)) (lf 15101141145) (lf 3162371)) (node (node (lf 14026924169) (lf 9372080988917983051816) (lf 14026924169) (lf 14026924169)) (node (lf 12416622761) (lf 107762474844186) (lf 12416622761) (lf 12416622761)) (lf 126459139874978) (lf 3440961)) (node (node (lf 837756402579759250) (lf 1008901981559586862) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114325151) (lf 8117450188125295378468) (lf 17114325151) (lf 17114325151)) (lf 70926084202545) (lf 3449251)) (node (node (lf 1026919682161262724) (lf 9298276029010826690656) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1941645) (lf 140752387571806) (lf 1941645) (lf 1941645)) (lf 114852675792889672121417788) (lf 954848888547016732))) (node (node (node (lf 11074183301) (lf 9298113863140357341214) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176731410598) (lf 8117459182130410602508) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 68725987057755) (lf 3162383)) (node (node (lf 14161191059) (lf 900825483422728236) (lf 14161191059) (lf 14161191059)) (node (lf 137451571470490) (lf 129753378816036) (lf 137451571470490) (lf 137451571470490)) (lf 9003074083391570215076) (lf 3244369)) (node (node (lf 103914386186389) (lf 9371900854828492554298) (lf 103914386186389) (lf 103914386186389)) (node (lf 1153027620096901296) (lf 114361021104176) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 2056403) (lf 3506559)) (node (node (lf 1384489) (lf 84671522357256) (lf 1384489) (lf 1384489)) (lf 1513271053890756686) (lf 9335178535360133824700) (lf 9150368772665060474908))) (node (node (node (lf 1122313) (lf 7822257249148155150376) (lf 1122313) (lf 1122313)) (node (lf 11216124835161333661736) (lf 96766553096206) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 69825498701911) (lf 3227941)) (node (node (lf 7822230218758660702340) (lf 1026938369496236076) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 68723570745373) (lf 140750105870396) (lf 68723570745373) (lf 68723570745373)) (lf 7449960547) (lf 3277151)) (node (node (lf 105014032031887) (lf 9298167925027583557696) (lf 105014032031887) (lf 105014032031887)) (node (lf 98530627489893313900199942) (lf 120959433146436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16980549813) (lf 9298167903037351002136)) (node (node (lf 101716168319113) (lf 8191237149027105013768) (lf 101716168319113) (lf 101716168319113)) (lf 12544308438262509879364) (lf 1153061708313116862) (lf 8265042150715703230492))) (node (node (node (lf 147336437276676) (lf 9150539916047970631720) (lf 147336437276676) (lf 147336437276676)) (node (lf 1098981675520925844) (lf 108861583835156) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 70925010329681) (lf 3244337)) (node (node (lf 1253401) (lf 138546787516460) (lf 1253401) (lf 1253401)) (node (lf 8523358271) (lf 130855843250256) (lf 8523358271) (lf 8523358271)) (lf 69826572574823) (lf 3285391)) (node (node (lf 1351717) (lf 9298276015816687157320) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 9445795924111591833670) (lf 14027399365) (lf 14027399365)) (lf 8523833435) (lf 6862945485923151052828)) (node (node (lf 3020201997) (lf 8117206980551277395980) (lf 3020201997) (lf 3020201997)) (lf 14967038163) (lf 70926889525313) (lf 1008892085954936860))))) (node (node (node (node (node (lf 548869) (lf 9150611967044938924060) (lf 548869) (lf 548869)) (node (lf 26941055082509) (lf 84671790792716) (lf 26941055082509) (lf 26941055082509)) (lf 122609976631495) (lf 70926084087873)) (node (node (lf 1171471) (lf 1008898683024703528) (lf 1171471) (lf 1171471)) (node (lf 1515671) (lf 130851816718356) (lf 1515671) (lf 1515671)) (lf 141302345490641) (lf 3408183)) (node (node (lf 12416393365) (lf 8412553062806469427246) (lf 12416393365) (lf 12416393365)) (node (lf 8523341871) (lf 140752253354076) (lf 8523341871) (lf 8523341871)) (lf 110620845065368920025317422) (lf 3482023)) (node (node (lf 88255274414894044026257412) (lf 9150621005030519259220) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 876635) (lf 130855843250256) (lf 876635) (lf 876635)) (lf 139654890217658) (lf 8412471988117571960860))) (node (node (node (lf 2483101701) (lf 963857187447603230) (lf 2483101701) (lf 2483101701)) (node (lf 4228243471) (lf 8117306059743079727116) (lf 4228243471) (lf 4228243471)) (lf 1117015867253129368) (lf 3383707)) (node (node (lf 14027202697) (lf 1135002771930857516) (lf 14027202697) (lf 14027202697)) (node (lf 16711688377) (lf 130852219371546) (lf 16711688377) (lf 16711688377)) (lf 64328208785445) (lf 3227973)) (node (node (lf 1286173) (lf 9298194936729743179822) (lf 1286173) (lf 1286173)) (node (lf 106115691421873) (lf 8191345250811324891172) (lf 106115691421873) (lf 106115691421873)) (lf 70926083956785) (lf 3391869)) (node (node (lf 6912598055) (lf 9372081023002843512934) (lf 6912598055) (lf 6912598055)) (lf 6375989319) (lf 141304224768189) (lf 85769423519772))) (node (node (node (lf 1543626759) (lf 837761893560320040) (lf 1543626759) (lf 1543626759)) (node (lf 35737416622125) (lf 8191345237617185357836) (lf 35737416622125) (lf 35737416622125)) (lf 53332555767837) (lf 3375385)) (node (node (lf 1220629) (lf 1026930672914726956) (lf 1220629) (lf 1220629)) (node (lf 68723839311931) (lf 120958090969136) (lf 68723839311931) (lf 68723839311931)) (lf 1612345298024710182) (lf 3391829)) (node (node (lf 990878240020267148) (lf 1135009369001164858) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 130853695766576) (lf 1613893) (lf 1613893)) (lf 8121131109) (lf 8264925054926368129048)) (node (node (lf 31339370061833) (lf 108860778528776) (lf 31339370061833) (lf 31339370061833)) (lf 5839167571) (lf 14093889002893577273406) (lf 9297969746852769595420))) (node (node (node (lf 9740205152083657170948) (lf 7379562412976084877352) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 105564995961000) (lf 129751902421006) (lf 105564995961000) (lf 105564995961000)) (lf 105785658228184424664121374) (lf 3457321)) (node (node (lf 5838725143) (lf 123152819290156) (lf 5838725143) (lf 5838725143)) (node (lf 106115557187741) (lf 129755526299716) (lf 106115557187741) (lf 106115557187741)) (lf 68727060930661) (lf 3457381)) (node (node (lf 855771350710796430) (lf 9298276011418640646208) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 126457260597382) (lf 129755526299716) (lf 126457260597382) (lf 126457260597382)) (lf 206716776947828) (lf 711654505984540700)) (node (node (lf 828759099802157192) (lf 8191345235418162102280) (lf 828759099802157192) (lf 828759099802157192)) (lf 14295916693) (lf 70927023841345) (lf 9371846795140289593372)))) (node (node (node (node (lf 286739) (lf 9298194926834138529820) (lf 286739) (lf 286739)) (node (lf 59926672416781) (lf 103363488743436) (lf 59926672416781) (lf 59926672416781)) (lf 15101255833) (lf 141304224751809)) (node (node (lf 1216014783430770703) (lf 9298185926231953539112) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 104465954029718) (lf 114359142055956) (lf 104465954029718) (lf 104465954029718)) (lf 1153045214564942032) (lf 3391803)) (node (node (lf 32437673631771) (lf 900815590502498350) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953575583) (lf 140752387571806) (lf 12953575583) (lf 12953575583)) (lf 16040902830) (lf 3473779)) (node (node (lf 125906229469349) (lf 9298276022413756923988) (lf 125906229469349) (lf 125906229469349)) (node (lf 1941713) (lf 8781650099156684619868) (lf 1941713) (lf 1941713)) (lf 70926889492573) (lf 9297915703657241051164))) (node (node (node (lf 4630618117) (lf 1116979577059901470) (lf 4630618117) (lf 4630618117)) (node (lf 97318524477583) (lf 8707655913298387664908) (lf 97318524477583) (lf 97318524477583)) (lf 8255152219) (lf 3326217)) (node (node (lf 114361021612172) (lf 954865381221548076) (lf 114361021612172) (lf 114361021612172)) (node (lf 4094124059) (lf 114359544709146) (lf 4094124059) (lf 4094124059)) (lf 125909316706469) (lf 3211591)) (node (node (lf 51129237069837) (lf 7084387492795500675124) (lf 51129237069837) (lf 51129237069837)) (node (lf 141300197728441) (lf 103365904662576) (lf 141300197728441) (lf 141300197728441)) (lf 1007699) (lf 3506557)) (node (node (lf 15503532199) (lf 9372081032898448162936) (lf 15503532199) (lf 15503532199)) (lf 6375989263) (lf 141304224653533) (lf 6862972507520915324956))) (node (node (node (lf 11208302727) (lf 92366493286440) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446959) (lf 9445723834631716569100) (lf 62126769446959) (lf 62126769446959)) (lf 12839492374438441861148) (lf 3195163)) (node (node (lf 99516339658901) (lf 1008922871206674476) (lf 99516339658901) (lf 99516339658901)) (node (lf 68723570860077) (lf 130853695766576) (lf 68723570860077) (lf 68723570860077)) (lf 130857387704518) (lf 3408215)) (node (node (lf 1302559) (lf 9372080998813587701818) (lf 1302559) (lf 1302559)) (node (lf 11953940559313576148996) (lf 114361826410556) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8389566517) (lf 8264952076524132401176)) (node (node (lf 10920724715757726105608) (lf 129751499767816) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 14295916691) (lf 141304358887615) (lf 8264979100320919928860))) (node (node (node (lf 10268778629) (lf 8265042157312772997160) (lf 10268778629) (lf 10268778629)) (node (lf 103916265447589) (lf 120955809267726) (lf 103916265447589) (lf 103916265447589)) (lf 123160269340830) (lf 3244331)) (node (node (lf 14429659287) (lf 125351842578476) (lf 14429659287) (lf 14429659287)) (node (lf 139101174472861) (lf 120959567364166) (lf 139101174472861) (lf 139101174472861)) (lf 13429734148749317144620) (lf 3457383)) (node (node (lf 999903581552427150) (lf 1008916275210747976) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 40136939708425) (lf 8781587036667273412678) (lf 40136939708425) (lf 40136939708425)) (lf 16712114361) (lf 7895918118056491204636)) (node (node (lf 1342130966965370924) (lf 122054918258696) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 16443416725) (lf 70927023743073) (lf 9150539909450900865052)))) (node (node (node (node (lf 1204357) (lf 9298275991627431346204) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307602444) (lf 120955675049996) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 15101239449) (lf 1157564759124213952)) (node (node (lf 11879440525) (lf 1144006672785473576) (lf 11879440525) (lf 11879440525)) (node (lf 3825541145) (lf 90170288537626) (lf 3825541145) (lf 3825541145)) (lf 15504023779) (lf 3277117)) (node (node (lf 10404369013426501156891) (lf 9298113871936450363438) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 17114325179) (lf 130857722298476) (lf 17114325179) (lf 17114325179)) (lf 62129856946257) (lf 3375481)) (node (node (lf 1026919682362613922) (lf 1117015860944175200) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1613965) (lf 140752253354076) (lf 1613965) (lf 1613965)) (lf 68726792364093) (lf 837755296490553372))) (node (node (node (lf 11074084997) (lf 9297942726354516951070) (lf 11074084997) (lf 11074084997)) (node (lf 131403519221903) (lf 8707745985290935238668) (lf 131403519221903) (lf 131403519221903)) (lf 104576584825608357357961242) (lf 3260685)) (node (node (lf 1812111379) (lf 1116994970222805036) (lf 1812111379) (lf 1812111379)) (node (lf 138001394393243) (lf 120957285662756) (lf 138001394393243) (lf 138001394393243)) (lf 1099008066820260004) (lf 3342667)) (node (node (lf 51131384569877) (lf 954865383100809274) (lf 51131384569877) (lf 51131384569877)) (node (lf 1153027620231151800) (lf 8707746005082144538672) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 2007267) (lf 3408255)) (node (node (lf 15503581351) (lf 9445363544462503018504) (lf 15503581351) (lf 15503581351)) (lf 12396716473473078771784) (lf 9445872513900345131196) (lf 8264925057125391384604))) (node (node (node (lf 13355835527) (lf 7822203205952626606120) (lf 13355835527) (lf 13355835527)) (node (lf 62126769446953) (lf 130851279847436) (lf 62126769446953) (lf 62126769446953)) (lf 1826911) (lf 3440927)) (node (node (lf 6641530511650192507012) (lf 1135023662652096556) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35738221912093) (lf 1540156) (lf 35738221912093) (lf 35738221912093)) (lf 7449976939) (lf 3178845)) (node (node (lf 10551960982613777399830) (lf 9371846814931498893376) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1026937276696404100) (lf 140750105870396) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16712114357) (lf 9371810764144247308312)) (node (node (lf 97318121824393) (lf 7231916385199915925512) (lf 97318121824393) (lf 97318121824393)) (lf 51132995625029) (lf 1153061709118554334) (lf 9297996768450533867548))) (node (node (node (lf 13490266249) (lf 8265096200508301541416) (lf 13490266249) (lf 13490266249)) (node (lf 134702322458773) (lf 96766955749396) (lf 134702322458773) (lf 134702322458773)) (lf 1843297) (lf 3440943)) (node (node (lf 14429708439) (lf 1117019159478976556) (lf 14429708439) (lf 14429708439)) (node (lf 1135011022429913244) (lf 122059750096976) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 16913375460) (lf 3244397)) (node (node (lf 15235063971) (lf 1117002666804641864) (lf 15235063971) (lf 15235063971)) (node (lf 110514274869385) (lf 129755660517446) (lf 110514274869385) (lf 110514274869385)) (lf 8523849851) (lf 9371657643955939688476)) (node (node (lf 3288702989) (lf 8781713103371979554824) (lf 3288702989) (lf 3288702989)) (lf 1540282755446358086) (lf 70926889590881) (lf 963856089681149980)))) (node (node (node (node (lf 1335443) (lf 756691606333358110) (lf 1335443) (lf 1335443)) (node (lf 7449485359) (lf 130851279847436) (lf 7449485359) (lf 7449485359)) (lf 16711950489) (lf 3252619)) (node (node (lf 14027202703) (lf 900815587817930796) (lf 14027202703) (lf 14027202703)) (node (lf 12416622745) (lf 114359544709146) (lf 12416622745) (lf 12416622745)) (lf 1876069) (lf 3522881)) (node (node (lf 86871888846994) (lf 9150593962542034059310) (lf 86871888846994) (lf 86871888846994)) (node (lf 1581121) (lf 108862657576996) (lf 1581121) (lf 1581121)) (lf 62129856716849) (lf 3473785)) (node (node (lf 1026919682362613892) (lf 9372081019704308629600) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5436465223) (lf 9445795937305731367006) (lf 5436465223) (lf 5436465223)) (lf 114852565098911132447113276) (lf 963856087935975452))) (node (node (node (lf 13221798021) (lf 9298194927933650157598) (lf 13221798021) (lf 13221798021)) (node (lf 1071953480082833550) (lf 108861046964236) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 68725718605909) (lf 3211535)) (node (node (lf 10403111059) (lf 105560632983596) (lf 10403111059) (lf 10403111059)) (node (lf 1548349) (lf 140748495257636) (lf 1548349) (lf 1548349)) (lf 1099008066820014244) (lf 3260753)) (node (node (lf 121506572230805) (lf 9150611983537613340730) (lf 121506572230805) (lf 121506572230805)) (node (lf 565315) (lf 120958090969136) (lf 565315) (lf 565315)) (lf 1859795) (lf 3539327)) (node (node (lf 22542605918217) (lf 8191047997842755108872) (lf 22542605918217) (lf 22542605918217)) (lf 1513271053890756680) (lf 9445872510601273245884) (lf 9297942725255005323292))) (node (node (node (lf 40134926082057) (lf 8412553059507934543912) (lf 40134926082057) (lf 40134926082057)) (node (lf 106114751783081) (lf 107761669537806) (lf 106114751783081) (lf 106114751783081)) (lf 53332690001951) (lf 3309861)) (node (node (lf 7822230220957683957892) (lf 1117010363385823276) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 95507501207548606221221916) (lf 114362363281476) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 8255299691) (lf 3318163)) (node (node (lf 122606218076303) (lf 9371954901322555981888) (lf 122606218076303) (lf 122606218076303)) (node (lf 98531217785703672605851654) (lf 8707854102468317904964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16443547861) (lf 1116976278525575192)) (node (node (lf 101716705222793) (lf 107761266884616) (lf 101716705222793) (lf 101716705222793)) (lf 12544308438262509879316) (lf 2105473) (lf 8412616103305648078876))) (node (node (node (lf 147337511018500) (lf 9298113868637915480104) (lf 147337511018500) (lf 147337511018500)) (node (lf 1098979476296204436) (lf 120956211920916) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 70925010313297) (lf 3309873)) (node (node (lf 1261038683667218452) (lf 139646433361964) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4228341807) (lf 122060555403356) (lf 4228341807) (lf 4228341807)) (lf 62129856897071) (lf 3309935)) (node (node (lf 29140078370853) (lf 9372062992111659581512) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490495625) (lf 120960238452816) (lf 13490495625) (lf 13490495625)) (lf 8523833403) (lf 7379454319987958022172)) (node (node (lf 7315234853) (lf 81373255860236) (lf 7315234853) (lf 7315234853)) (lf 14430134471) (lf 70926889394241) (lf 9150593952646429409308))))) (node (node (node (node (node (lf 155655) (lf 9298185919634883772444) (lf 155655) (lf 155655)) (node (lf 59926672416805) (lf 84671790792716) (lf 59926672416805) (lf 59926672416805)) (lf 999917328870719638) (lf 141304359002305)) (node (node (lf 1215997190170861574) (lf 9150593959243499175976) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1564839) (lf 103364025614356) (lf 1564839) (lf 1564839)) (lf 15101305041) (lf 3424567)) (node (node (lf 12416393353) (lf 837765195719196718) (lf 12416393353) (lf 12416393353)) (node (lf 8523341855) (lf 1818718) (lf 8523341855) (lf 8523341855)) (lf 110621361578709332567638062) (lf 3359091)) (node (node (lf 99517145063587) (lf 1117009263874408532) (lf 99517145063587) (lf 99517145063587)) (node (lf 1486246157188972610) (lf 140751448047696) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 2072701) (lf 8486258964412544385052))) (node (node (node (lf 4630585349) (lf 1008893184392396830) (lf 4630585349) (lf 4630585349)) (node (lf 7449468943) (lf 90169349013516) (lf 7449468943) (lf 7449468943)) (lf 1117015867118911640) (lf 3178761)) (node (node (lf 96766553849992) (lf 837768490630152236) (lf 96766553849992) (lf 96766553849992)) (node (lf 12416524441) (lf 140747824168986) (lf 12416524441) (lf 12416524441)) (lf 13134604257418382426148) (lf 3260741)) (node (node (lf 15944730714125) (lf 1135002771931398190) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197744829) (lf 8707854084876131860516) (lf 141300197744829) (lf 141300197744829)) (lf 13577380161132323242032) (lf 3416479)) (node (node (lf 11342766243) (lf 1135043453861691504) (lf 11342766243) (lf 11342766243)) (lf 7449731143) (lf 139105067180221) (lf 1116978477548273692))) (node (node (node (lf 4764852231) (lf 900812289283031080) (lf 4764852231) (lf 4764852231)) (node (lf 62125695688749) (lf 120955675049996) (lf 62125695688749) (lf 62125695688749)) (lf 68725987057693) (lf 3490073)) (node (node (lf 46730922074131) (lf 109958679560236) (lf 46730922074131) (lf 46730922074131)) (node (lf 33539064504365) (lf 122057602613296) (lf 33539064504365) (lf 33539064504365)) (lf 1612349146650951718) (lf 3424597)) (node (node (lf 990895282651873428) (lf 1144016568390123578) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 55531042054213) (lf 140749300564016) (lf 55531042054213) (lf 55531042054213)) (lf 8121131093) (lf 9150368770466037219352)) (node (node (lf 89462576903014139050622984) (lf 120955406614536) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 6107603027) (lf 14093889002892771967038) (lf 7084387479601361141788))) (node (node (node (lf 10268778631) (lf 864783494948585512) (lf 10268778631) (lf 10268778631)) (node (lf 1482805) (lf 8117306060842591354894) (lf 1482805) (lf 1482805)) (lf 140202833862815) (lf 3506473)) (node (node (lf 10268893331) (lf 1117015860944044076) (lf 10268893331) (lf 10268893331)) (node (lf 139101174472891) (lf 130855037943876) (lf 139101174472891) (lf 139101174472891)) (lf 62129722662957) (lf 3539301)) (node (node (lf 999886538786652302) (lf 8265096218100487585864) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 126458200121478) (lf 130855037943876) (lf 126458200121478) (lf 126458200121478)) (lf 1693423836756607032) (lf 6420178592157042720796)) (node (node (lf 3959808045) (lf 120955406614536) (lf 3959808045) (lf 3959808045)) (lf 117112149942421) (lf 70927023808625) (lf 8265096193911231774748)))) (node (node (node (node (lf 548899) (lf 1116978477548830748) (lf 548899) (lf 548899)) (node (lf 33538124849165) (lf 107761535320076) (lf 33538124849165) (lf 33538124849165)) (lf 14430052505) (lf 141304224555201)) (node (node (lf 11745353871) (lf 9298194933431208296488) (lf 11745353871) (lf 11745353871)) (node (lf 4362543157) (lf 9445669795834234535956) (lf 4362543157) (lf 4362543157)) (lf 1859683) (lf 3440955)) (node (node (lf 50031738724379) (lf 9298059828740921819182) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114341567) (lf 1933420) (lf 17114341567) (lf 17114341567)) (lf 17047609518) (lf 3506547)) (node (node (lf 125905424130181) (lf 9372062998708729348180) (lf 125905424130181) (lf 125905424130181)) (node (lf 1712269) (lf 9445732885811436437596) (lf 1712269) (lf 1712269)) (lf 70926889492541) (lf 9371702679952213475356))) (node (node (node (lf 4630683653) (lf 1134993975837818910) (lf 4630683653) (lf 4630683653)) (node (lf 131403519221927) (lf 8117414146134136815628) (lf 131403519221927) (lf 131403519221927)) (lf 6241869851) (lf 3178765)) (node (node (lf 114361021612168) (lf 963872580610506796) (lf 114361021612168) (lf 114361021612168)) (node (lf 8254890043) (lf 122056126218266) (lf 8254890043) (lf 8254890043)) (lf 134706081079461) (lf 3227975)) (node (node (lf 51131384569883) (lf 9297996781644673400884) (lf 51131384569883) (lf 51131384569883)) (node (lf 141300197728433) (lf 8707709976285125509168) (lf 141300197728433) (lf 141300197728433)) (lf 811091) (lf 3539325)) (node (node (lf 11745419427) (lf 76974940848136) (lf 11745419427) (lf 11745419427)) (lf 7449731087) (lf 141304224653501) (lf 7379481341585722294300))) (node (node (node (lf 13355786375) (lf 1116985074618040360) (lf 13355786375) (lf 13355786375)) (node (lf 35737416605737) (lf 122055186694156) (lf 35737416605737) (lf 35737416605737)) (lf 12839492372788973043740) (lf 3326235)) (node (node (lf 99516071190661) (lf 1026937269984591916) (lf 99516071190661) (lf 99516071190661)) (node (lf 68723570860061) (lf 107764756545596) (lf 68723570860061) (lf 68723570860061)) (lf 130857387704486) (lf 3424599)) (node (node (lf 52228882915351) (lf 8265042170506912530496) (lf 52228882915351) (lf 52228882915351)) (node (lf 11953940565910645915652) (lf 120958896275516) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7852564565) (lf 9150395792063801491480)) (node (node (lf 10920724719606218145800) (lf 130851011411976) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 14430134419) (lf 140204578824415) (lf 8412553052910864777244))) (node (node (node (lf 110511187370117) (lf 900812291967615016) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716973625493) (lf 8781650056275731136526) (lf 101716973625493) (lf 101716973625493)) (lf 139653010940062) (lf 3309867)) (node (node (lf 10671546515) (lf 1117018059967332396) (lf 10671546515) (lf 10671546515)) (node (lf 139100905971869) (lf 1622086) (lf 139100905971869) (lf 139100905971869)) (lf 13429788193594314407980) (lf 3539303)) (node (node (lf 1335331) (lf 9150593976835685220424) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 9445669823322025230406) (lf 44535120453641) (lf 44535120453641)) (lf 17249018041) (lf 8264852999531353325596)) (node (node (lf 1342130966965354530) (lf 9445732839631948070920) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 134704470204565) (lf 70927023743041) (lf 9298113862040845713436)))) (node (node (node (node (lf 1335429) (lf 9372062967922403770396) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 122055186694156) (lf 1433647) (lf 1433647)) (lf 14295834777) (lf 1157564758855778496)) (node (node (lf 14026924173) (lf 9298275998224501112872) (lf 14026924173) (lf 14026924173)) (node (lf 8120639529) (lf 96767358402586) (lf 8120639529) (lf 8120639529)) (lf 15369789603) (lf 3309885)) (node (node (lf 10404369013426366930962) (lf 963865985285799982) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12819226783) (lf 140753327095916) (lf 12819226783) (lf 12819226783)) (lf 62129856946225) (lf 3408249)) (node (node (lf 1026913085091496068) (lf 1135030259722092640) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1941725) (lf 9445795936206219739228) (lf 1941725) (lf 1941725)) (lf 114852675792889672658419772) (lf 864776894657429532))) (node (node (node (lf 13221568645) (lf 954849989938020382) (lf 13221568645) (lf 13221568645)) (node (lf 131404458745999) (lf 8781532961585907662860) (lf 131404458745999) (lf 131404458745999)) (lf 1810525) (lf 3293453)) (node (node (lf 10134659219) (lf 1135009369000722476) (lf 10134659219) (lf 10134659219)) (node (lf 104466222637210) (lf 122056797306916) (lf 104466222637210) (lf 104466222637210)) (lf 1062975421309026468) (lf 3178833)) (node (node (lf 51131384569869) (lf 9150539925943575281722) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231151792) (lf 108863462883376) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 2007251) (lf 3441023)) (node (node (lf 15503515783) (lf 81372987424776) (lf 15503515783) (lf 15503515783)) (lf 1513262256791076936) (lf 9445872513900345000124) (lf 8412499009715336232988))) (node (node (node (lf 13355901063) (lf 783718701655769128) (lf 13355901063) (lf 13355901063)) (node (lf 11216124826914795126824) (lf 140746884644876) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 53332690034775) (lf 3490079)) (node (node (lf 7822122132367603810436) (lf 1144030862041055276) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 33538661785629) (lf 129754989428796) (lf 33538661785629) (lf 33538661785629)) (lf 8255283307) (lf 3277149)) (node (node (lf 87421577519247) (lf 1008911877164236864) (lf 87421577519247) (lf 87421577519247)) (node (lf 1630279) (lf 114362363281476) (lf 1630279) (lf 1630279)) (lf 16980549861) (lf 1008889886931681304)) (node (node (lf 101716705222821) (lf 96766150443016) (lf 101716705222821) (lf 101716705222821)) (lf 64327672045637) (lf 1153061709118554302) (lf 9371783744745506291740))) (node (node (node (lf 7379454317793297612932) (lf 8486457129393218813992) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 846777897163456660) (lf 103364025614356) (lf 846777897163456660) (lf 846777897163456660)) (lf 53332690051153) (lf 3457327)) (node (node (lf 14429642887) (lf 1135033558256893996) (lf 14429642887) (lf 14429642887)) (node (lf 1135012671898681500) (lf 1704016) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 1957999) (lf 3309933)) (node (node (lf 15235080355) (lf 1135017065582559304) (lf 15235080355) (lf 15235080355)) (node (lf 14027399367) (lf 130855172161606) (lf 14027399367) (lf 14027399367)) (lf 8389615707) (lf 756690502258327580)) (node (node (lf 7315267629) (lf 9445804897225986129928) (lf 7315267629) (lf 7315267629)) (lf 1540282755446358038) (lf 70926889590849) (lf 9371909845535072895004)))) (node (node (node (node (lf 89070240841860) (lf 9150341752166807830558) (lf 89070240841860) (lf 89070240841860)) (node (lf 61026184060943) (lf 140746884644876) (lf 61026184060943) (lf 61026184060943)) (lf 16711753881) (lf 3318163)) (node (node (lf 11879424137) (lf 954858784151683116) (lf 11879424137) (lf 11879424137)) (node (lf 16711622837) (lf 120956614574106) (lf 16711622837) (lf 16711622837)) (lf 59930162520133) (lf 3547567)) (node (node (lf 102265185861787) (lf 9298167915131978907694) (lf 102265185861787) (lf 102265185861787)) (node (lf 70922862567473) (lf 8117504231320823922724) (lf 70922862567473) (lf 70922862567473)) (lf 70926084186193) (lf 3187075)) (node (node (lf 1368103) (lf 9298276031209849946212) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 130857722298476) (lf 6376005711) (lf 6376005711)) (lf 114852675792886373586534460) (lf 1008892084880769052))) (node (node (node (lf 1105927) (lf 1116979577060458526) (lf 1105927) (lf 1105927)) (node (lf 1071961176731410574) (lf 114358605185036) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 51133398294557) (lf 3244303)) (node (node (lf 14161207443) (lf 1116998268757737516) (lf 14161207443) (lf 14161207443)) (node (lf 35738222026805) (lf 107763951239216) (lf 35738222026805) (lf 35738222026805)) (lf 1892455) (lf 3293521)) (node (node (lf 103914386186381) (lf 9150620990736868098106) (lf 103914386186381) (lf 103914386186381)) (node (lf 581699) (lf 8707854091473201627184) (lf 581699) (lf 581699)) (lf 137455329886418) (lf 7516741676)) (node (node (lf 26940786663433) (lf 96766150443016) (lf 26940786663433) (lf 26940786663433)) (lf 1712329) (lf 2089087) (lf 9371729701549977747484))) (node (node (node (lf 9740205143286557491204) (lf 837761897184313384) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879702697) (lf 120955809267726) (lf 11879702697) (lf 11879702697)) (lf 69825498701855) (lf 3375401)) (node (node (lf 7822230220957885309060) (lf 1135024762163740716) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 95509714830349899919622172) (lf 120959433146436) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 909419) (lf 3514795)) (node (node (lf 122608365592731) (lf 1116998268758130752) (lf 122608365592731) (lf 122608365592731)) (node (lf 127008023060679) (lf 9445723865418042146884) (lf 127008023060679) (lf 127008023060679)) (lf 16443547829) (lf 1134990677303492632)) (node (node (lf 6789194545579406164104) (lf 8781532959386884407304) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12544308434414017740820) (lf 70927023841401) (lf 900805694897848348))) (node (node (node (lf 147337511141389) (lf 9371900844932887904296) (lf 147337511141389) (lf 147337511141389)) (node (lf 1396149973103722518) (lf 122055723565076) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 15101321437) (lf 3424565)) (node (node (lf 10268893333) (lf 1135043453861691436) (lf 10268893333) (lf 10268893333)) (node (lf 4228341791) (lf 1802332) (lf 4228341791) (lf 4228341791)) (lf 69826572574767) (lf 3342703)) (node (node (lf 55528357437477) (lf 9372081006510169096264) (lf 55528357437477) (lf 55528357437477)) (node (lf 936859236700815496) (lf 9445723872015111913552) (lf 936859236700815496) (lf 936859236700815496)) (lf 17114833147) (lf 7822176177757792567324)) (node (node (lf 4094009357) (lf 6493920523659648335884) (lf 4094009357) (lf 4094009357)) (lf 14967038151) (lf 70926621089889) (lf 9298167905236374257692))))))
set_option maxRecDepth 524288 in
private def p19510 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a643164b6f96d62db635c863100f52dae1b783b894d31654226419d808616aa0cac19d002e065218fc1570519019618f806514d231cc5b48a69873a0e7c2918b72935f1c542b2468984fe1a7c344431f80ca29a4241831f0b9626bc5b54a9d95e604bc54e4b6b98f60c7a57dc01d01b52b6e600856494d329a41ce8af90a422e1a534ca6916d614945bd4a698a42148c5b749af811e143a18fc06515f60c7c5b583a116f10c7e28b852316d90196032831f15de0ea45344065863e2bbc1d28b5118e20194092831f15de0e9c04b8c7715b2283424089ae941b283454ccad1025a2a62032c31f15de019456d4c558c5218c6390863095b70e945a8406598e2025c18f8a0d15de31c418f8c7700ca2d4a37bc3d3084d01962408c55041a01fc1c186370dba1bdc27782410b0e019456d858d15a127661b689d898ab0e9c56c4c478b2a13ba58bc897111217a444d4a7195260f645b2466998d619a22c8c5cd046e143a18fcaef063e1642502c56f020a108a2c8c3a5160d0c7e6388aef074e0ea418f8481071616445318125135e025c46049af82ba047c2378c6518b523064608137025e2812460ca1502562a7a2c8ca71160604dc50e431f863e2bbc1d48a62863f31c404b8aef075226bc5328c77135e311c6388a1b041231e450d82091602090462a8337097a2c5c18f8591118126be1058c4718e22bbc1d48c7718fa26bc63cc15d18f131f61c189f91892297a4d7c09b135e31562428c7a935f0e0c62a89c7189226ba63dc5cb08dd31e60a487a498ab082c1208337097a31e462a8a1f063e230263cc58f0b2a2c12623cc7115de0e9c1d48c4714e3025c5384c4795de0e9c5cf8c7715de0e9c63c820b188d31e61d385951605311e52a8383188d31de1c58c7098eb004c63a47098e1214c263ac01b0325195e36f865695f70e9c1ce8afa98e70e945c04c7195de0e7457b40658b960192637c5cf0a7d31b61e189508de71bcc39086b880cb185430982a50666058c237406380ca00040314c6b8e3e1a82367c71b0d9d31662e58c5898d3004c00d819698cf03ec06b4c658ba611ba631c5350a7216ea630c5cb0a1d16062c082b898bf0a8c199447988f2113262ecbcd0de1316e2c182b88d2b1bec34a46398d3218e2629c3b118a53166241846e98af024402480b098ab00846264c53848202c2628c0b90239313e010807c989b0e0c62545ab804201822d2c5a50b5614fa625cc4500f931262ca8213026e311e2778bb100fd31165d884ee8cfb1b7433e4c17805a305a621c1a31745310636e86f6987f00f41aa4beb862a2faa61ec03706fa0d5261dc5750bc213fc2e14c39819a30de14e827a986b282c0968ac48d6b1ad41c34c338d461ae2618c02d185f01f4616c3b7185718e434c86c098530c4c15b4c0580fa18cc030862b8e2618aa398cc050e61309e39086f28e331c6c38c8566984b10342394c23821a0ac2610c28505020592399c7330e61307e219815302250a261448338983b305403e4c1b8c7a1a8e39086a29833044c325862e982f01ec1a58c158c721a64354463f8d5e1c4c31f4b3b8db21c7c35b467f8e3619fa345c7330d1526ee09689ba966f2cec59b836b166508e6185823889a306b426843f981ca0f141fc42398352097411c4b898a4a148428d8b8898270ffc23642a7854e01c40844c11861a0ce25f8c2a117e1303e143828103c5303615485709773072413f8bb90cbd2eb60728bac8bab15fc2ea46c58e4e1b12605ca11141e0dac5094c0985d60a64603c55b04f53016399871497ff0a5c5ff4c0397f6073a332c7050cc9300638d871897ff073c5fec56917f71994382871c82d70a6413d416782ce0a240b54bf9825228125fbc5390b651a7602d80a88c47188c34e4bf5888a2bfa5f9c20315052fc6187833897df125425946d18da21bb638286ec97db154c26882830ae11c1e2aa829f0ae1189631287070a61134624a84d097d7160c2ec46838c4a1a0c13f469b8d36198e38d86628dd31ccc37447038e0a1c0a5f4c55f04f92f9e0968a7c8c8f13f41ac84c68c4318843234be58b0614fa5f1c10300ed2c660fd81fd1459288658c820314412f8637487330c892f7e2bf85d897bb05fc0e44bdb8dd21ccc32f46cb8406136427746438e661b2a11fc57f0bad08f611e8287047d16f60b981b88b731bec32144bd8b7a14cc2dc42bb8b020aea25bc1b10932133a19dc4b70a6a12f219bc33b05020cda5ecc55d09652f5e18785d897ab0a9c0f146f586620ca414646a587fe0d8a33bc6f50ceb1c4c352422b845609fc33a871b0d0d134e18285c704561ce4382867683cb06b426941e183c20a0c0f24bd3836a2f4624a84ce979f00ac102807d04ae18c43908678979b1c7c334461d80fa18cc30e86a506992f2e31a86d78df61b5a5e4c33d09460d32337c33d094600c41a6461f8c3e19ba32ec6dd0cb919ae390866a978f087c0454bb3976619aa5e2c03103820db45e1c04300c12f0626f821d03d52efe15183388d9b0fdc29886cd0e4e1c22355c71f0d552ef628b84ec977713642764bb98e661a0a5dbc04701152ed6317863b8e3e18ea325c71f0c9519363268bb38e4218f25d8c6f70dba18da32dc6330e26196a5d7c4430a9616625d6c3c507ed2eae0d6828c975306240c7801e974f06b42674ba58922129a5d1c4910985) (ReplayFast.packedGroup 6 0x355e1b8802700bd3556016807c9aa70e8c0454d51894628ca003c64b0c760eb40034d4f8c621ae41dc4cab805a32aa6a6c0f1003d352e2b0827c944f289c2518a529a9315d467f85991a8f1b7439a4d4587460ee26a1c7a50f4213943d44d4198021c0269fc68b0e4534f60168c1d069534ee1ce83b89a7301040304d378076035230ec33d0c392aa655485231559339e01d8ce701ad34d6203835f084d34ce66786a500aa029a16fc4d507421a12147c523077509ae17082df051e09aa698c20d0a2e13ba697c14d08d934b60998d151a572f2c2254d2988062eaa693c429073e0e1a692c04706b9348e101807c9a430ffc0894c45988a020268fc04706b534762ca844e816b10bc05a4d1b98560eea68cc02100821c7c04485ab00be0c0c070824303421c2268bc4d903dd3456014813300f5344e021835a9a2330cc1a54d0f805a01ea271c33d005a0f64099807b0c5e18cc31a86850cea1b5c271834e9a1b0de403b841106c51a6e2a28564835f007c0d7828c86471a6c1914305860a170a685c0130036066a684c21d03d9341e1b583b69a0b0cf41b8861c9a0715f41584d018a9611242cc4cff8aea170a67ecadf0b1a2b92190cb0f1626163457f42fb8bca0bec19042ef85de30e267dc3830d760ee25e4c5230d8d19061d183b90c82022a23cc42908f118a631986310cea2f24314834c99f300ac108807c99ef172c2884b7399de1b1a314c0430c521ab402f806106ba0a545b94ccb9876310a1ebc04308520f5a340c6650d010fbe6658c5087cf0fbc1f34cd18cd618c426c820300fa000c6688120821f19ac31884d904060e1c03f807d021e000c0f746418c821b02316c62d0d8133d62c6894499e7172c2384cf18b02048a0c1c171030533be35786ba99db30ac03e4ceb805201f266bc00919ad306e60d834c99d305746284ce7816e0a32672c00900c108ae17e822a99c70e9c64c4ce1892a14fa66fc4d90d09337602383a90111319e20183628d9b009c1a586cd00bd0f5e216842b004e0db41ad805f01c60f5a366c3d318cd0f5e1a5834d06b60d741eb84910d99336e26c838699b3172c2854cd789b207dc0f54cd58436334e26c81ea99a30aac0f74caf824232bc08e4ccf809e0de43524bc7875e2f1a334c6690699333636986d499970c4c0904c8b805e322a664c6dd0b2d331e60f8bb3176d33160d8849902f12ef625184d51779330e083810105190eae1d58684998305840b1828c997f04f405c8120997b062c00f45318d2614c265dc1730519315e11b8c569973137c0f54cb780a2014c146431f82b60c7a5b9c1a316e6310a65ac10501fe0a32046cbb301191c4e081871297c700cc5f14cb3806a01dc0ec80ac9963016414643fb87f60f425dac089176a01ea657c3130b0132b6020805e9957328c03d4c15982a2daa654c5b90c69329e102807c994b061c00f4ca3982a0d32650c35d042e327e25f850c993b07ec60fc4df02e2307a64dc4df0d09326626f8386992f02ec1e84c93803a065a31fc2050382324c0ce40df86ba18fc5db40d981be005406c46eb989e31542d546d98922068c261854f0dd61b642534c95862216025e2c205178a324e62a8c4e992304cc1ec8c16991f1a8c315873b8e76313a385c6370c5e187c31d870a991b00240454c8b87b20d2a644c62f0101321e25386e50d0d321610d8bb699070ebc113871e99031aa431c807a98ff100c07c473b805a0db40ce817f0699195e32b873b0b8915662ac85b68227172c23540b5816a04a408940f381de03cc00f4c7d8aba0fc2271c4e3089d31e60b881ea98ef163429084ee98e7102c1b14c7187fe0d82635c21b18d618f40454c6b8cd6136410d8387001e07aa5dccbb9069931961b6834a98b707ac33886b498771b8c3754c1f844e07aa60cc173003d0456217811487cf0f9c29f473d8d261cf25f3c133005202025bdc38508992dbe25684b10a7d2dae1ec834e896b125425a46238c4614c2393c02100f51c1621987048e4b01040444721841a313a38fc04101151c6e02a80908e2702e406b471188de0c562c1831505711c3e10f8bb6800f054c60f80070111077600e80d483ab07540ee828c8e1b0104317863b01151c2e045800903d51c260108b7a8c3b00b430e47058052306236fc39d16dd1b1e1ce8b6a809b0cf4026469f824e2f9a1a5c33d06950d3e19e834e86930cf41a4434d867a0d321aec33f06b90d6e19f835a8d271a7c34946498d3e1922358c71b0d6109fe38d827e8d331c6c36346718d3219c2327c6990c9d190634c8640870f1c841c346598e42196221ac6df08691b2636f86c88ca31b7c32846e58e0a1b92371c7270e111b7639387248db31c9c371468d8e4e1a32339c7270ce51a5e36e86968d5f1c4c35746858e3e1a12008c71f00211b4e38f86d88a631c4429846b38e1e14c2358c70b0a611a1e3868530886b1b4c21a43878d660e1a342c6b1070d09fe343827e8c371a1413f40118c3600425dbc3a9176d1bee1828c3a8db71bec36d4c19824e02d460c808097b7132c0dc4bb98d4618a2116c22d0b791bf636e86fc970f011c19f86290c7a1ab402f80610112022c1ad80e3060606845bd404d805a0844251861c8097012c026828c96f716ac02f8b79852a2ee25b9cbdb039119de33b84ec96db0dac0168b6d07712dbe0108b6e8c5b)) (q (ReplayFast.packedGroup 6 0xffc0b183670996281463b859516aa120c0894a05969e2a442c78051172a0a342418a048c47010c3114e2789b207dc2774e2580aa0ffc1b34da184161654684c4d509dd050601c814104e20374337c01d0335031e06380108c470e7401386b90d6e1aec35186ab0c5635e41a68d751a2601842a781a3078a135a17dc5230cdd0b1626a81f7043a342434284ef04b236842838579058a0f1c31182fa9c4709bc0cc4577893e12840138523067a2f241ce8d930d721adc61386a3070e1aac2778d79078e15dc6658d74974b2a7c05846e1974a2e8c37486e09c4310bc16f4e1f8a7a12ca70ec4a31571386e3358cd28acf2fec2b34e1983b6074c14642f3863a0bca67dc13b024103a6074828c823303bc08c467789b207f463c466f8cde00c425182070cea33ec33b4b9f8a3a2e7a189c4df0625041e024837906ca132c1b18403006a041c03b81db17560c7c70a4e17803a064a0b1c1631c2b08dc38d4e13840e310426c8e13177707dc5dd4e138c3e19740c1824b18f1315e16f86b6820f041c661831f18ad2ef610e81f71779384662084f08c371a3430d4c5d817204ec69b4bbd997231745de4313843a141208cc313023205a24f1cb6906da278a204c8e508122342539ca731431383e1b889ca953f024c50c4a738126272c1b88af68d3f1a7c5398133153d29ce34f8a72997b064465e4c93802a324a54cc1d704de0652460c07911822a6253ec14b1bde052253bca7d026e04cc53b4a7d95a204c453e4b1d83f62c724dec42f085226f24f7c47708fa27ba706c02d1c1733b41dc49d193a211f44e34e0994f6322c576440187420e7457840ff88ce11a4211405180a2058420080b701fe03e2703c47708fa2c32702caff02662a02701c36b15dd32e60b88cb89c030e9c6894dff846a31826f8c1fb15712c860fd8b2095f70e7c219868480c709c457d819501f606ec03143ab8852137c1d5445183ae37c2226c44d08a20e041a383b69bfb03bc0748d36952b2ad40968a949bf70dac1dc4df986d634ea6fbc0b9027600ec13880dc9beb30ac6be4df38d72361a360c6710d8137c613681949bdf02e40914ded8abe09e26f5c0f5051930ce1a68c331ba9371e2c384f4810307fc04042c98baa371a046c22701190b0e16482c297730dc45dc4d0d809e343268fc3a91a3d36ee2f98dba9acb12046b24c91867a32425b5c02f16d5191e0d286469b1f00d46c74d2587523492650c3011941340e1808d028cef19dc1a64de982c60c640484db785d636da075c29d01d50bbe2ad82ee8aa7154c6064de789be07ba6f2c3b918660d326f1c0e902d9118e21484629bc32cec232471380661c4a6d7c0351b5d2e9e24a8ba69bbf0de45f14d918076364260ac02d182a34526eec47d0775305e19e8c169bb70e741b78d74977b081c5de4dd9998601da66bc6b70c761ae4335821b19ae36326ebc0cb003d37561cf8477076d04f609e86cc9ae301546b84dd3874214541dc4dd1867e10a41d286849b9f10a42274d5f88960e7c36b8d5e9b9b322c07e4d1f86da347a6e5c4290755372605c811a9833016460c435386a612cc1cb83f09b8f176c5f5830f05e537162bc85988a9315242bc84e50b2d36fe2a48dbe941b23045064bad88ba2eb26e1c56101a230da6e0c2970acd36fe2758579059a165a2b5c2970ad50c8e180832295b72b6c3944dbd80e2078a0c2c171030936ee2a185669b7306840e44db7853236d62ad82789b6703340a14db183fa286a6d7c1d9032d36b62bc82b09b570c4428741e9979a192c0f681e9070a003408b4da98ace369e2cc865b8dba1c5a046c3af011a307a0c2c07d0cb60612650c57d0b890a6e14d855f031a09f2191c57d08be1712149c2930646072214fc29f0aaa09e2170c3a91941020609582ad01020b8434ac6950c69369633181c88017002c0454da3840602026d0c25705260962653c171178116a60158ca68b4716a42d14d9f8806132c1464d0989be34222d1c5a30a7d364e021836f1b261b1a13bc29d04ed367600d84b706c9366e28286ff8ce21bfa6ccc04f06c9365e24a84cc9b2b0e8c02083b91b2718b40304d9184e2064a674c13b19d1363e0e9817303252f2e5e5807e9b1b086c0454d8b895e12ac29f4d899a3634526c3c477073e0eea6c2c03706a9360e02a84c906c936061d08515077535de1d48d769aff0e841dc4d7d83ea01f226ec4d509ba321a650c0470c761aac650808a9af7065c0ca817504e614fa6bcc02706e20d2a26bc49109ae30ec5d14d778d5618ec0238d1f01120fcc6974d7580860d726b9c20d00f931361068c4c9ae30dcc3524d6f80aa1a926b6c5af09e934ae695807e845708ac0f74cb180ae32c2145c28b03c52e0e5c1836b16e935ae0988ad69acb0ddc6b24d6980860db402f4017803a005c06d4afb80762bec0cd4d6797fa07226b2c3ff0841358e04a8a5287bb0f141ee4d61861a35626afc6bd076d35761868169050a0cd2616cc2d00f5356e02a83629ab30a8c19a4d57868e2d926a5c371076d24b61d0851d077122ae38a8566833300ec06d801d033122a61d48d1e8f270e8c1db42d5841e0202169c5470acd0b2616a82d7059624b215fc2d305861e4c15f879685870b4c16182c91151229e10181ff16a50b4e3ca88a705a622aa5dcc0271772355a075c0d11a95039e07580e7003d) (q (ReplayFast.packedGroup 6 0x7ba324c64901f905660ac828c915304442864709874229ba114c02d00fa18cc33a834d0c621ae431786ab0c7634f468882290f251b8e31d86ab04511b462408c128d9b25b42fd894e8d2f085c63c458f83fe163c1c6849e8c532c040968aa28b5707ec593458f94c6359c2c78ad484530204114458f95ee16ac2c781d91be116ae0168125027601ec550862f0c62001c35c8b070f26333c23a8d7715dd163e0198df104e2364400e810301a9127e1358b0e88f307ec55e444d9b8e1132218c1fb16550fb64dd89c6852714646bf426b80c6029409ec063013204f2117c1d90333013c6ef413d95ee0664031805b005a0cf4120813d02f600d40ec807d0c3a34f47048a630c5e18e4250849f162213646cf83a3191218ec3558b130d6a30c410b8221078e08a45778c61160e10c437183791a1a198438b81cb0aca21c209ec13d033306647064163897e058a114cd25115233745db81a517461b445d641e9861e143a088c22f02210666031809900c606640528af68333080c0318709006a076430e849d005a01f431b861f032e05bc669821714c6367c3868b1282a304ec628413d9c3a1872088c2330519018e03189ca81032edc27e8d2480c70fb404e802d040601f41f680630c6619d41c582c480c700b4101807d009a018c120802d14c618a4577406384061c241f6802d00fa18cc3158d3d07a6187424e80630076031431a86d70cea18dc34b849f094201341d8824115aa298c11480410b5606641338081154202e409e86cd15fe04941ea859504d6177423c87071aca2c1a040c07d0c5e192c31b86970c3e04ac08881e9055a02040a881a105ba163c149413d817204f2384c04d15710fb657b89cb04061c241f68d668e0b08b466043ed9a1200b403e86330c5618bc32586370c3e090467683ed1a7a0f4c682849d16222bbc116871b1c1e2a0438281d7032a0a641324705829a0c7c6608aa10e0a2c1a116c05503a2132c1164e0f829a00ec54c806315aa044455080b918320c7a6b3c07901511c261018ced042e1c2453182351621342670e8d04822304ac1568d17001a0442386c32f04c918a611486288e1300b41d187090e1a01f2676c51519d9311614b8d66970b147c64746a78b1a34222dcc6a70b720322380c55f186d19fe36b844e8a27155c2d942af8a262e12135c4d9188a14a4380867f04d60abc3584e0d89c2229a62bcc571ba518a601686289b3f147c6884d098a263422314c3a90c5108a61148c4e9a230e8c7054229875e010431786330c7618ac044808b0452017a30cc6190c2a15bc2e68ce599620d8c6cf836489df135428a84ee89db135428a84ec991b089c385c70b00f932261d18c1b80fa18dc317861f0c763234669471f9a220ee2384c041005a0e8c320871f09ce306a114c0e1060608a438443ed805a33920f4c2ad025607a46444087842e05340434105820a0fb42134c5d84e23172704c5150742382a701ce23051937d60958ad69a3b0f642148d1c9b9704cc2c68c4499e70db40ce40c7818e017a546ca8d17021c14556406580ca2bda5f0c175003d2bee2418cf280cb2b240328a918a462c3a398c7310b8501965f080651c1d27861d08afa820f0dac1b889e080cb01945878107005a35cc31b8ab91c3a384a083cbe106d2372c0248365097e01940168b0f1ae618c435c86370dfa18bc03c833d199e2c1c1cf83bb020e2c4426a82df08b2140a083cccf160e041c5488aa09b97380c5f04ced87423832647cced1a75044e35c86bb191e044a672c39d0c51049e549812715612f860328be100f202c262dc29905192f865648be100ca00b458785231ae618c435c83b9073e30ee6678b0697c32b24032802d161e148c6b986310d7234ec5774ba59bea34ea57dc4d50a092bc61f9814d08c52a4626c8afa94e709bc06c46d9843a137c0b88c5a877b11f41de46b398862f846e644dd855a1e5226dc4db09b9188e66d86b88bb7181c11f458b9b8609ec2ad845280cb019457b457789aa372a21ac33d0d560f5c342440189aa0e9c34243fb861e176a0ccc05f00c203ec0dd819887070f941fd4065953e29cc0328ba485f711dc1da8d270d71082e21a86b280cb01945644163842e14420a0c4cb06cd044e021839d004e1ae435b86bb0d461aac3158d79069a35d436c806080cb019458782fb1571019658789cb00ca05044968b110732148c1dc839f077a11d457f8b0708fa0ffc0898b128283272c58780650d721afc35b867d0dfa0e640a0820b0282009c351834d093e12846bc8523067a058a162caff19162a020b1c66b184e389c66d843d058a2c0a0a0c6a31af2309c291840107060e7c013834d093a0f4c0fb8e2715fe2c1c6458a810282058a200c6a31af2148c613833d1c4e336c21e8afe84170e84588406580ca2f2457740658d721afc35b8c270cd61a8c33e86fd07320194200820b004e0d3424f84a10b1635e2105c401004e1ae4351834d093a35e41e98b030416322c0a08a8480cb0e6401386b90d460d3424e8d7907a6309c291833d09ee15dc7048aed028213647138065087a0e1a2c5c523067a0b12105c0270d721a8c1a6849f094235e435b86ab184e148c5788ad90c46364c6898d75041613bc1e28c430b1630ea2bbc0270d721a8c1a684d903ee15da1fdc0bb07f506066728180940b06ec6c9416380aa) (ReplayFast.packedGroup 6 0x2d2c4ec8ca28bdf07fc4d98a07147a0ab41b687c888af1e9c3d287990f3e1ddc3c885ef036e115a421cb491466210c5dcc1ff0f292aae0cb817b048202a41cd83950966318c5558107820e2b8a555c7e10fc61fcc3be4a9d853a09e437a817304f6032c0678c39023203ec6dd81971b8e12746d78121003e00fc5558ad5153a2ee44e54daf813e36ba555caab16b604bc5a44dc7872a36ba6ddc0a31b5f04845064d77861a35da6cfc07304c20dfc0548c190e361bd46b04d9b87a2161429f4cbb861e316a4d0c5e90bea26822b3cd610dea05cc65d41c7852e159c0e34d7f861606d462d4d77824205926b7c30d1b922832628c0cd0211222e61e81088287048c0a147f78bbe222a3b7c27b0a6e030a3b6c7cd0fa617a43eb4695900e1f3c16687a0836f06c40db4119853a0c2408c869504f106de0db81aa82330c2414e8d590ede1db42c08315051a1fdc08c47f39826150c3f947f78906184c208846a8fe72fec2b2477589d22d4a3b7c69518711db66b7830918a20ada230c76d0ede1fcc23088008edf117c22e87f68edb1dbc3b6845b0ee935be14e830904f61a5629982b885bb0b7434a807e9ad71e7c3d484430f3532ee14e827b0212157c6d74119861232ec0b681190666014c04c801f007604226a0ccbd1bd906ae0678dd6834f06ac0d34cc98af20c0467f873503ee3322182c57d0e6608741824d2f885211dc55346f19c421bc2696c63b1a5e0222651c49f14612f760138ca3189d2c861d18cd7051d069e0d3801e8d2f1a5c2874b19867a0eaa553c3d91a5919ee1b5826a8cb32fac18d816702da03bc0904181804a19e433d86590c560602510cab9167a07044f3499d89462d6a421c2ad153520d6420883509fe210a497c57d0b85238627f85c30a521ce6381873885b70b6c5aa46e3982e32ac5b686310dc61ae439d47119bde054438842f182660bc23e2cb211b01138e21483ad09c51b8e371862e846f08dc04847c1879a04822f7c3b30ad6350429442b18af2165c69f82b08b3f06841218bdc8b37166c295859e85b70ab455342d7861a05b2165c5ef13390b1e16582c705b20b5c3ea42cb85961f0416d892e85970b3416587c491b31efc125881290632c645104827904a2364413846111d52096470882508b620c2470c45d08be23826b2c51d1b252f0e01281c117852e7e01b8375009e01da597c1c1157115b60ff8b2e855f147c15741058ada04124f1c523173d041e08389e299c70cfc6714ca783e2329a0bac4ab02e91f0e04b87c287df02e41f74b87852e36ea26bc3a9170d128625084d698d707dc63546cd8d9a25c26a2c15d18b1037e02385cb0a1e142c10b84bf01bd278628a89e088030cfc2004d3186ee35ba597c20303ea2cba114c36b04513476016836b191d126e6398d8482eb05d4264849a8c5b0ee43168cac9a2313546984c8d84063232684c50b04790c6618c85d69a0f08141068b26917f179c2f788be990300b4640834e8c9b054c05a864d19b9332e09a8d1c818f008c0634c1b841a086c60d4b7b94fa047a3e3c02d067a10bc3e340818c7a1ab435c80808f8f1a14317807a810302046a247c3812a019236cc07f0c6e18d462086d716f613c2168c1f10db10b0e2488cca8583204c40785e90ff50afe15f82c305a21f0416087c285a30b4416387c699f700ec138819a99a3386c31e46719c0a286203dc12d00f5193e1e780f101850036327867100192dce5b98dda985b18c4101807f024a3342087c6311a4600140874c0580aa0d925d8c4bf06251b7e496851d0d72382c335861580062f0227ec099093d13e604c806489db021405644b7876202c221ac36b093d0f2611a850c85e300a461642b5842233e45d884ec83a30dc4135413d80aa07440eb813c83bb02e415a8cfa827b330412f4063812a02644e58063018a04f450c8af7079207fc56a81dd05270e4c58741dd86de008428a8dd31a0e1b7c35d8ab9024a18ac0ee413d80c6031457b836f14320f24571813d161e0e5c57f8113086a0a4c6ea847516262c1c1c18df103fe2b541388d6d0b5e0cbc25784ab05e22f9430a445789fa1e8a1e4c02106de010c1d3833f180a01f4705862f0c6618c4355862b0d72376c700805f076e13e407182950d0a03f41e484570c8a190c1fb41e583ca365c25b81969a0f08447044ced817205220eec02104e200ec021819d00be06ec07d81dd1b21018e04a80628b170a742c5406395ee2864676836b0132018c1b58b0f15023244682c39715fd33b650c809913960dbc0108cb9161e080c7044cb987262b8a644cdf11431097e12f809098f3300434d4c31817233ea609c29703912ac655882ad16a52e8e05c8cd08de31bc427642d580560b52595c4df1b3632e2590c6f309d919a6018866919712c7623b8a16858b18cc33a82c495af346c03e4ad396420dac58e4abd9bea2a8a0afc3770da21a940af8cb094df35ac54149ef83ae0744146458f95ae04dc580449f893e163c4f5ca8119222bfa24fc397093d26ee1d880a88e770e746834435873a352c089c39d005a1ae435b86bb0c621a8c315873b02260d341a584350a9e0f5426d458f8b1e127c53189bb014a27aa003c12d000d27ae1cb8af7005a01f431886b904522bfc6ea8c3b15dd26ee24f838d1acd253e4f789e508f627aa08bcb5508f62b4a006c117001a)))) (q (q (ReplayFast.packedGroup 6 0x15243d246118c222cb234ac7bf0f7617a43da42dd965a127414f81f709ea2d4a14fc29f053a155413d879110021ddc0c381ab00d2078a104c083025e36cc09581431976004c08c8209165a0b7414f8695031a184442187908d2b1f3c3db81e70f410b765968dc3053a0b743db87a1048636f43c242dd9bda063416e861183ea28c216ec7a90f361eac3ca87910f4e1ddc2a585df060a1c546e04209810604bc6d9812b02321a5414e8ded031a04ac041812f1b6606c41868cbb00260c7413383370fb21844208847108c2293c5578b4104120ab416e47d980260cdc0bd8dc3023204ac041812f1b661f6c0a182ef0fb10b363e98815059a1e9a3ecc7310fb220543c682d30f511f662ee87d90fc2210e3bb880184961e923f0c2cd04861dea398c7ad0f7a0b343c842ef8a8e152c40a412f873204ba169c2431085051e14b82d2825f04ac0d8830d05f2050c65d80130232370c14e81470ab60bbc6da817b073612f42dd85dd0c1e18342b9812f0e621a6c3f0876b0f621fc43f687eb0efe0c8c0d082970496369439b473190021ed43f387fd0ff61e0c2a384ff0e6237023f0c1470ab60bbc14e8db5073616ec2b9853b097a183430781b10bba05ec604812b061a0be40a18cbb0026046434d812f0fc221d4269c773102e1eec407878b064613fc0d0824b0e6e23842698663076202140e5805b015d21d62a387688fc31154230840702061c6c1c780ae8ed3159438a871d0e66199465087bf0f1e23640d08c128d371da43eb87d308be171439b8c010d3615ac3e7818d0ef5051e0098337028e040c009839507361f823f2c065015d1f861c780af0f862b8a13bc7cd15361ffa0a3c29d0106051c095814300260464084807304ee177414e810900b609ec2af85550a820e6c0bd8dc3072a0a9c0e6877b0ef2079c3bb41cd839a1f843f68805102a1eec3d3834709d6090c59a41cd8aca0a5c38e87170cca1b740e681a10f6e1eb43de8dbf0f21051e06681468b5b0a9c649408383620c340a180130232047c09180cd00320244041814b06ff0e2c0564367868e2b8a097c29d1b7904ae0d8830d0232049408f801302560cdc244812e825704940d8830d028632ec00981191b860cdc1b38dc906fe283422985ad0a1e27143f2820102562a943b78a96825708040958a0b0ede28723f2cb2d03ee2b643b7c517043a228224cc499088a111c4c14499930211244c9437f873204640d8830d024a0d9c6e4812e86cf004c19b8cbb18120a7413d85550c250d4623d8b20858321d4224888883630a7400983328287004c14e830b0665004e160829d140e1dbc0098143081e04646e18073077e042405481ab07320e6c1ca8329036212646628cbb0dea09d425e8d9a86530d9c1bf42c1940e286c1948119012a1f92035c30d02d1004e08c82c104c6050c035840f140e1dbc4d98a1b06520efc6348351002635dc236837f00b232ec54e40138286098c1608c6906a20efc0098a070ede02546cf4a9d881e35dc2f742c18286107c20789b314360ca46db82c1077e01ac02c805301520e541bf42c199761bd423582c11ac211845cd41b3861606cc62d476f853a032c3b74a9b859a1e7a0a0c05902812a2622b85f30bbe204a543c5f510210d862f983609437050c039829d18a1281e08c8a07019603340904a11943213f45714a07853a050c2c5c07302110ca60a18125140e0ca42c5867086530ca4092811901960482503c329024a050c08c829d00e6025408480cb1aee3722194c329073204ba4ecc12b1535162e20d858a82e705cc0cb49c5957a286a4d9c41b0285210e0d08c449007068460982970a8e2ff23f9c06313891df650e80631421159e1d784d5191909e65438a3102662d3a0a1c1191b8609e42ad855f028609dc06780cd06aa1df465f83990652159a3edc79b0f960b343f7456784c6159c55c477d84f2157c6e1814304ee033c1aa80cd0196156c08c82631572159c090812e8eeb289c519456789ea159c3be88030f421a543ba88068efb1df43d4879b0f4a13946ab477d82fe1e243bf84e71aad159e3be87dd02fe1e620a1c2790abe09d40a142af82662a220a1c119053a0a9c0848c930ace027c0a1811d06521f9213ccc39055e0a743ed838b04f60e4408c80cb019e09e43f98107183232ec13083990a1e02a46ce805503551fce65f826107320ca43e4c7c90f32079c3d747db853a040c13d432994322a840958ad4855f0a7413d810306520aba3ecc7d9059a1f4c3d6876d0ef51f663bb87910f4e1db60d087f288af204440a85e710310b0616083610bf217844004361902a17fc3ff42db8fb21f8c22187da855f0a741318d5906160c3c08c827b187235846e480cf04f209042b8884301460e6c1ca850f055e04be56a8aa1025e2bfa157c17b08ae041c6ce819717de0d8420682af0eda1e545aa820117410abe16d82c1055e2ac2421c29d1ab2046413d8c391ac237246b787e59542286456a82ad1771115e3ef877d0f5e1f843f281a10bce210a194c29d04f20ca44f7829d04f609e437a817308ae014c0d54457853a09ec0818119053a09ec0658c39024235dc54e84570de9210e3f0877d0ad62fec60944579872098422b86110c12104423885ef88c22c1a22bc29d04f209ec06780cb183205cc0cf85dd1872090455580a30712122c42184570bde) (ReplayFast.packedGroup 6 0x139445888290c2223b2272c4e515fd18b645b882f11f618460868aa889cb139422488d08c1f291c5018a330ce20f643cd460d95fe14f424682d381422862104c94503ce249a0bfc17f04120b4c49081e712790b4e2a182d3110621744d085458aca0f6e32d8dc485a7150c14b85690e2e1b743068919120a268408c42099306267c44689230a8e18320bfc4eb02fe25ec44b8929131a090c1a38b3082ff05fc42c81e710c505fe2a2817f052e0b4c2b48915121e0d1c1ed41cd8c1e082427587ff102a20643c685e902fe0732307c785100a201c3db85430c1b06841218bfe8b8b0c0422f45ad823234042ba88b886cf152c2248579052e177c6d440c9809a01a400982e9053a03242d6888b00f219c41b342af855e2b7a1b3c7990f420d9c3cd45ad83e616b458745bb80e2098c0f045ad8026032403482e905d6350c009807905c630c416e452f816213e405640c983e6004c06482710861032629781f3053a03ec133888b04062a4c0148a710191162e01480c88a5f01a40f984a984062e42218c20308610f6e38e87170dca1b14254852f07b515062bc812f1a7e0462243c82715f9096e065855500260b8c175829d0672316c304805304b5103e197870684fb05cc13e437b8486121a026c41f00990ca618084fb1a9106060fe8a48809b004c026832f08360da403481f3053a01cc084827103020ca455c82bd05d60b8c20d840f018a162c5c88b9506d226744f38373072a0dec0128b71148e2e145be432980260a74084806904e20cbc0f980fb063a07f45c8431d93a62c9c5948203144a0e54051809516362c7c53380270a3e15b20c0c01304c60c94120801305d60ba4041853d058205fc14e810904e207cc62d8abb033e05fc27384eb134e1514622404d883607cc00982e905d60a740268073021209c40c0853d063a077c160824304a20ca419c830b12361ee422389268653004c1938c5a863b106c041853d00e6103c0fa831d01620dec3ba418180260a74039810904e20314026840f08360da403481f305c60bac15e8181063a15042c581e11442213442884e517210c760398395071e06dc05780530651096e6cd81770355060618e82671976316c1868327030215041ca838f015e1f0c0fb8b5c830311c44138b8b171e279459285210382060412d45998b32247c22289148b33112422389108b1723c446788b111de238c46d85790a8e0f742fa85990d921cb2037c8a31afe23d2026c06f00260bac20d806903e60ba414e858b1572013402d810901962cf429e808302fe0b042d5c1a703bd162e009829d04e2162a026c41b0b5616b4026406f853a033c03781088b5b0ec40328073015d16ae2d5807313a916ae61e89d6809b0da42d58083167e2ce4026838f145116ae2518b428adb0e8c3164499893208442d5449984062c9a041c499010514f66b5856d0a7a23a22b6c449088e2332160c56d0582111c221877e8adb21f444484450f1915066838a49040e2892160c2c10f0514f622288d48a6f0c2c0d7452b9b622822243c77b080f079c3bc4069802615b429582e905c60a740348015003a032c244847f04e6047c061853704fa0a9c0cb4273861a0b5c04c833880d314ac206852b00d20c3c2b6829d0c160ce413981d5197601b40b9853c80d315b4295829d00d21224243827306720c341858399080d09ce0098273053a07cc295856d0722155420d84871572150402d8241064a316c02581d5033e0d8c04f8a1118162b8c5698b830946212c5ff88ee80d3004c175852b082a15b4171829d1b3601a429ec10304f901a629c853d006a01a22b6c52b0732121c05880130a560a7408482e3197e0e64243847f00d60c94054854984c202440298c5a8a57004c17482eb053a114c068810900260ba4175845301d600d429581d383a605ca295c01305d20bac22980d107c632ec07582e30b0a14ac2d681208a5700d400980c300d335ec01a80691949134e1868c5a88bf351c2e24407815a019c04842dd95420b7457f43338c9e030c1e684208647309424642dd825a2862167c39b016103260998d15195203220f9c01305d613d20d8c3cd07e1050e08f864e8107201c3f484430ff1004e14e801301060a1c199412f85fe308a095c7190e5104661678dc48107020c0978db3025606c418682f9028632ec00981191b860a740f98db502f6152420382dd0a5608242b685dd0b761a6c1918773102e201422f818d09a50c8e6e185bb0a561a6c10485470ed61fc43f48323031a1cdc3bf85c7980215aa2ddc7e70a8e1ff2203c60d066d0b7600981f30a9230242ad8083025e36cc09581b1061a0be40a18cbb02320b742b685dd0b76115423081030162029c38d838b071a101a2ddc29d1b6a05ec08185650e2a1ccc0f187690f5a1f5c3e884ff0b8d101e203853b0b7515b600983368a93183c19b42dd8256020c0978db30232050c14fc7d30f76079c3d342098a8a153c3f641f3810604bc6d9812b028632ec00981190412127416e873103e60cdc27a85dd053e1524275856d145915263d587a509fe1bec27287390a4d0a7e3ea81e70f5107ce08c81430256020c0978db3002632ec10482dd03e6082408c812b010604bc6d980131976050c16e87310f521eac14f82cd0bbe1e9437d8c790e6d0b7659682dd0c221ea43d587950f221e9c2ef83050e46)) (q (ReplayFast.packedGroup 6 0xbc06580cf053a046a041c013009a00bc081808304e207cc1c4838d067507ce13881af03a70e6c0d9c395067506be05480c90161046e18581b3035d02be20780af071e029a083c411005e034412d40c9864a1522041c01305d60b8c174804d0abe107c01780d104e2020c208810301960c346bb8c5b1ab6014c075808f023614f40648107065e02541318bed037205dc618806b070614fc23585cf042a018c0f981d307260ecc1b787ff13ee16344fa4215842a0ecc57542158f9a079c3da41f380c6074c1b7836b13bd074e59181fb1481041e0588395020d046e00982e9005e0bac068845301d62df400982e305d200bc0658d77011e013413882eb01a2114c081841f0822356c0758aed0abe020c0e9811b081e0b3a0e9c1d307660dbc3cf81fd13a5074e3f184e90f31046e4f4836f0f9103ae00982e305d200bc0658d77061a1044068809d04b5020e20880c5057a0abc3ef87eb0ff620443e887f50a9615e41e283dd0d861b24321872d175a16743b88c3109c201ac25a845510120d641fa402f809a004c17482e305d60af414e8be90536064420c841d0822114c084805b00ce103c0b9802f00f20e6c1ca80a10126343423581f306722fb417c830d0616142c0758ac50236020c40484610f72074c409411b97122e5c2918b7e8107046c041824311e6239441288fd03a714045c64083903a2214440808310bd046e483891b1066245c041c10d010503ae14e841d08322fa40bd829b083e14f406482c1023603ac0e941f38abe0c9c62d8bef1a1216f20e9c3390616166412181a1168e072c3308673042a079c67a411b8832107414d82c1083e032415780eb84a22cda017c29d002601345f4829b08321074208810900ce103c0b982e905d6114c17182bd005e1c1c2ee80eb05b607cc08d81d283e71fac3fd881310221f440f987f485b71e6c3cf87a90f3a1e543d581f38aea2ebc22d85c483a705fc3c1878f0ef61e343c083010af213a42cd845b08bd05fe1288b3c82370a6c29e82c102fe0aba075c06d01d6046a0bfc251159105ce1878609067100be026829b053a2fa40c8810902e634340098419083a026c20782e905d603ec133802f0a1e35fc285402f88a612740bf82a705b600bc51481d303e500be0178b6b07b216e216dc45313fe280429e82c104a20abe3f587fb08862042153c4530ce107ce51d89fb0e1e292a0e9c49d0c7a1a8c5b58a4682ff12743388d0f0c5e18cc31d867502fe2dac53a8a5914f61c3c542417f94be2b14581870f15d905ce009804d053a2fa414d841f08321074208810900ce103c17482eb08a60b8c056852f1ab612ac38383270c12316c2358173011e047c03685ee82e716f428784cc82370abc50740eb997a1c1c06086090b0a2dba036c69f06462852034c3270e0d01360268419009a03440758013053a01a4192810900da316a041c0e508ba055432a86530d9e1a341fb852d025d01b601a81d280d3013406880eb00d207cc14e82a70816042420a806d02e6020c08d817f197628a452481f718b60c342388827148905fe65d8b01158a083462d830d08e2121a08dc0830026013406882a701d60a74084806d02e6324c20a840b07a601a407d84d319760ba41718267023611c40bf858b0d3e118453f417f997611c4174832308c2285a041c013009a034415380eb053a04240368173197631a46498073082a102c2b0806903e60ba417183950142024c1f88d770f820d8c239853718b60c9c0418ac514ea296c54b8ac10c9a2b1a041c08316022c1457e8af306a2297a041c08303ee05fc5518129150505fe1bd84610d2a2e72041c82716122c3457a8a6108fa2c82026c083002605fc067804d06aa09c40f981cd961e2ae42518ae28193073416d40838192004c174817f019e0e3c18e804d06aa0bac14e808309ca040c20681071ab60d8c05783251961081e186830f08e5032618e804d02fe033c1aa801304e2032403481f305d20b8c17584eb040e294c6188a5705ba16344034207865e28ac5298ab91466081c22388cf08921e82275c17f019e004c138804d06aa03240f984eb1446354451a44eb83e60324009817f04e2289a272c7dd12d211244b9431d80d207cc580817f020613ac064806903e60c743e18a14863b03240348a1509ca004c0bf8271009a01a40f980fb071e02bc197860d118a155418e460d80d22df4275806906e2279a2aac1fd118913ae026817f019e0d540348b5a89cb01340bf80cf06aa004c138806903e613945ae899d1635139658084a31569111e46488d5068e23c2222c325168d0c8e5fc89fc84fb07dc41841cd839a11242228970839b25ac223896682ff05fc0f98b0e82ff0a74084888b054e0324026806903e6004c17482e305d60af413e84e5061a0c3c1858327064a1c1c0bf81cd041307dc51541cd81420c8c246417f80b607340bf808309d6139c10444e584fa0a74084806d054e07f455c817318b509f614e810900da222c15380c900d2004c17482eb09ca09f42aa8339061a0c3c307832381420c8c2374555813e19c46a1427d85d20bac1978327090614f413e8c5b02e6184c59e8b5b1572172c5de8b9289cb0a7408480c900d2004c17482eb09ca183213ec55504fa316a272c013064e0cbc14e81091116032403482e905c60bac30780a1012605b408f8d430c5a) (q (ReplayFast.packedGroup 6 0x2b240f8882e80e300bc00982eb09fe13ec0388147125235fc4d14071809a004c175829d03e62494447818d035201c40ef41f39afe2eac42c417f8d161ccc12d414f815e01a430585dd082a00bc00982e305d60af40bf814f0e2a1a2c39981f3089226ac12d894483e7262c49a857d1a063284097810b08aa01ac41b417f934e11244c3414f8026105417581070bba1592083c5470a862622057c013057a0ba42ee832f064e0bac171802f082a182c0418107101e1e9440988110af2053c38a80ae829f0c04345873303ce340c65085c30f72042c22a84f700d608ec3b8819f0352053c3c482970d05041e00982bd05d60b8c174802f082a17743058083020e1e9c3d487ab0a8615e4180817f0e2a1ccc2e186fb09f61e446bf87a282ff15943d34107820e004c15e82eb05c60ba401784150bba182c041817f102a1fbc40c82ef135e15f4180873303ce170c3de84fb1afe20320bfc57909d2165c17785430fd9041e00982bd05d60b8c174802f082a177430580830e521cac6008703020e04ac0f98b8703ce1eec6bf817e83e7004c2ee8415005e0ba41758815028e1fba0bfc251170e13a4405881709f6149a095c7a7170e1ea2083c7230e660a7400982bd05d60b8c174802f082a1774193860b010604ac08387ab0eee0c0467f8bab09f61e8a095c78d10322eac180857d0b8613ec40641078e461ccc00982bd05d60b8c174802f082a17743058083020e1e3c203830119fe35fc27d8786820f1c8c399829d00260af417582e305d200bc20a85dd064e182c0418bab020e202c40b830109f633fa083c729180202be2a1856481071e543e887d50fae1f2c3e984e90aea0bbc56d859680d31774017801305d20b8c17582bd00d206cc04180af0fa21f543e9877b09d2041c5c340af810606cc2ee8415005e004c17482eb057a04ac40787eb102202bc3c4412b810606cc0348013065e0ba40958d7f091205fc203412b810606cc30585dd082a00bc00982e905d60af4095878b0f0e1dfc3c7878d0a8e0ca2095c0830c16177420a802f00260ba417582bd03e60bbc3f6812b0fdd07ce0f98dc10e2a1c5c39986dd1b8a203440c84fb060224ba0f9c80b102a0ca440b408380d2004c2ee82bd010607cc10a854b05ae15e46e287290e4630043458733025e0b6c30585dd005e004c15e82f9107e06bc4d442f98bba370216dc25100260cbc2448ac485af07cc10a808300d2182c009832f0bba00bc17182bd05ae35fc2448ac504a2090c48342d78a960b5c4a589471b8213a408342d78a9615d468087290e5630043818dc1127e250c27d825109d2149a10ac1f3010601a430580130bba00bc17182eb042a25144a4894d0583094414b81470e2a1c7437486650e060b044848d7f1282068c27d84c7039e14a41b7841b12650b0612884ff0342149c0fe8c12842b07cc04180690c16004c2ee802f05d60854345873304b626b40a3871d0cca0b04164c1e712550b06017801305d6182c4d689ab00d20944026829d1afe26940d18c1302f62fa406780cb0235096e00982eb057a0c042be812f1a0632842e1810b08aa01ac41a88411afe13ec41e421583e6020c0348013064e1774017804d05d60a7432f8715028e269c128821517d204240bd805b18b6067c0e54215805e004c1758069053a033c065811b03ce24a20f9c0830c16004c2ee8415005e0b8c17582bd03e624e44c8898d021a1c542b5410d8afa1a2c399812f1a063284086883a83e7020c30585dd082a00bc00982e3057a07cc49b89351276150c5c385751b4d07ce04180690c16177420a802f00260af42bc812b130e263c274859b0e461a2c399812f1a06328408688388257004c2ee82bd052e150c0958dc4810706cc30585dd082a00bc00982e305d60af4041887b10fe21e442d887d0602150c6a484fb09fe21dc6bf88548367004c197804d053a063414d80cf019601c42d5408380d2004c01782e305d60af404141af9a063284086c10b08aa01aa041c60b0bba120c0d7808302160434035881f1042151c2a241af90c6218442f84e90a961594083c65b0b35020e04188991136151c2bc8adb1a01020e681857d0d1e1a4c600872f1a02225c2a3856480d3004c2ee8415005e013417482e305d60af4034829b0912020c33880c881d7152c2d640c98f4e1e6c3d487950eee02be2a383db1b81020e14e80690906004c0268be90212157c17482e307360e54049806705ae32f408f8e1f018501a6009804d04e2074c009832f0206122c058402f883a004c0178103015e004c017804d0106125c0d5805300d2316a041c29d005e032400982eb01a2020c0f980eb0b320ba429e810304e201342af810718b6077c18682c1048605dc0d7838d106105de1cd83950975041e0648287020d0326026841f0822356c00982eb010600bc06880eb05d214f42af827108a60b8c1928c5b00a6032404a809d035605dc618806b070614fc23585cf0efa06060fd8a9481d7004c175804d0abe00bc06880cb08220ba4229841f05c60a740c0830d1aee03ac62d8d5b00a606ac0bb8c3100d60e0c29f846b02e6173c576806316050606009802f020606041c6839b035d060600982e9009a00bc13882eb01a2114c20881f308da2bf42af84b50a1a06cc0c088270c120b220d9c04d002600bc13881b2830312640c08a2483e7) (ReplayFast.packedGroup 6 0x9c4026818b025201a417482eb018605946bb80c10b0a049a061ccbd023e01b406183e308a5049e2af8ce10095041e033829d002601bc138804d05d20b8c19c830d197a041c086c3cd021a030a038c29d002601bc038840b009a04a40348067197a0b8c0578191031609c42af82e9079a030c08683390132047c0b68ccf0096125429f846b0b9e079208dc0cb0ffa0d843fd40cb819620542fc880e821b0c3408f4071853a004c037827102f604a4034802f009a0ba4171807300ce1084038830d028632f2083c069005e004c138807300ce013417482e3197a03160a1842080e302bc02d82e90672316c120819f00e21ff43f3878310061ed2038c2e905c60a7c17482eb05c603ac03880cb038e03143bb40cb8bfe2a1a038c2e905d61ef43bc810700e103160f387d50ef60684038c5f5038d01be026829d02062fa2025cc5b009606e2034c04d00d206342dd406980de0e5c14e810d00d2103408480cb0ce201c2037c10d00e201bc08d80c5095204cc5f9411b80260b8c174829d021a0424034847f04e6047c038806f018a080c0934119892e06aa086c01304e201bc6f880c4819f060429540c580e201bc034804d00260b8c14e80c5081a042450c80cb813e02841cc8339040e1232062c2711572074c6d88c31072e0b72038c071053a01a4057407180de004c17480710ef2031420d87ae818b004c17582e90f7a0b8c3d68579005e1eec2a18069057a0a7406787170dba03141208339061e1efc0fb85df0b2d031620a801305d21ec401787bb05d61ef42a180cf0e2e1b74362871d0cca1c54321829705c61eb42bc8069009a157c15e829d020e2ffc0e4805b02f6042420680c50f660f1431283df091e0d141b684bb07f213843b385970196177c3df410785d60ba43de819f19761efc2ef844518b501c60378069082a00bc00982e905c60bac14e807081d70bbc2a187ee80e301c419c830f01d6090c3c5878d0ef61e3c0838543060a26ba075cb4701d6041e08385df03ce1f5a041c5e1102d01c615e8241064a020c038810783ce1f52038c07101d7079c3e9407180e2079c3bd407180e22e1a041c80f10221e2408380cf00e3150c38e87170e061b740f387d10be613a404185970a4e15cc27b85d680df01a4017801305d20b8c175829d00de1e9c3d487950eee0a5c05787910f4a04ac0388714815f0c2c130833880e31ccc37d82fd03421eac341840d01961e74072876480df004c175806f11f601bc01788f900de004c17188b300e201bc42685790a96004c15e80af025e1a3c60080cf852e15a2057c013057a02bc1b388fc815f01a4009829d019620aa038c069082a00bc00982e3057a0a7442488d3115a0a5c2bc80af11ae177c03880cf025e340c411810b025a0c340b28a1f012a0ce2067c5c70d1d02be20a801305c622b403482bd053a32ec20680cb033e232c41182ff025e039430d4071882a004c17188ad005e234c2a181190b8e1ca2037c069082a00bc00982e905c60af414e80af00e201bc42488d3115a2e1c2a185f30cb60462037c29d00260af417182e9005e105403480af00e201342a5806f061e32ec2068339033e090406580cf0be603ac5c382970e3a1c5c33286c50dba072408c817b115e2fa406283dc81d721142a0881a819f01bc65d819f0a9600bc026801305c60af414e884f116a23742bc83c5105a04bc34786930cc61a64358872f091e167427080cf17d204240bd805b0395033e2af80c504e20f841a284ba81970c3c23382730bb201ac0ee810880df152c017801305c60af406588b5120217841808d4909fe13ec03740cb8be603ac394872318021a2c3998b8710a621142ba81af025e206a057c415005e004c17182eb10a223fc46a88b7052e151c05789030bce05fc45540af80260bac20a88d5005e23fc2a3829700d20a741878cbb081a0ce40cf88df04822ffc2b4805b0e2a042420d86e9019e032c0db88c9023623dc32388a480e310dc224884911a622b45c385f30af21c543458733025e208c1868339035e235c233848d013a1962034c1b300d202bc0388449029e182c0098327065e177420a802f05c60af462d819f028e016c0d384e9039e077c086885b126e2e1c14b8c02821b07cc2a1898f021a340c4c2868d1afe1cd437d891283e715e42cb82b10e520c04600898f170e21fa0efc12d14160e6c56541cf84a2091c43d887f10b621542a18d7f199213ec43b41a79092235c46988ad170e0a5c2ba854306021c5438e87170e66199436e85c3039e145c2cb414780260c9c62d860b065e06cc03480af00e211240a78415053a042406780cb023606dc28881471092227c46b824b09fe2d120a3c44915920944123885482530134081829a821b0c0427d8d030e7a33fa038c013064e105402682eb00e2043443e829b019e032c0d38c5a821b004c15e82eb082a1774057807105c624e43058991021a1c54017856b131901c60a7860b0026177401782e305d601c445b8949129a06cc160886280e3053c3058013064e00bc1758071135a151c62d802f00260bac4d68903009a0a740cf81290536042444d805b04a22ffa094c01305d6240c14e80cf0196046c1644071829e02bc034860b00260c9c19785dd057a0c042be817f0e2a01c42e187350d1a340c097810b0252004c175832f150209c4241806b1572))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc6f2871f1b9a0f5432286e90c86310c58c83f6827f2b9457384d51c4236840fb821d03da389c5508acf04b20aac2c3813f05e5049e1ce83b116022b7c56280651792335c52f410d87260e6c5778289021a2b2427081c1024d04365648aef09c20e6c093804306de28640868ae2824f010c1b78adf142a2b1417c81f517ba049c31786310dd6081c69e41138042009c507410d85f207d45ee81130c5e1bac69e854f0d5606fc08641c1804a0dbc16f81c10c4e18ac6c986ab0d7614946ed8dd5162612fc66c8b0685132bbc18e833306520c941444329804a2b9c1948abe851300946fc8d930d721adc35d81c10d461aac3158acd0512338a199c02516062b14194c1c11ac90c762708aef15fe0c740138ae2863b2b8c18e832596220c8e28e8ac8863b0e741b78df91b26379438f8b730d6e1aec2a783d909221aac31584a71a260a5c37380e3052a1922185c13714d10c1628f83bc809b089c0268c1e816b05340ae80b5154108862fa887281c307d410d408980820e8c35b86bb0c7618ac04580891a7232b4112822101c22de2180c3b100c62bba17fc0990fe6273a17ec153075a04b45da42f983ea355216fc36f1785042608482de85df30d455042db86ea356a16bc3771ab50b2606e841701a90b061ce873b19de0d72158c30f054a182419a42af83521432153c0a314310a7e1b689ca847308e4287429d84c62fc214dc43b0d090a2e142828a852f009c6b440c3867e030a0b9c2a502e50a4618785da85130e041eb411386da044a06fc3a901bd09ee26a84a084f300a46e54273873a2db2134c55d06a5099e090806c82fb0a440be425d82a62a8212dc29906120b8c19a41e9861607a211dc30b04760a0c19c424380420dbc627863109ad00be0178ade847b0ea40d841c78542071a10dc51d1c15085628e8dfa84170dac1d486e31a1d081e2a781bf0d561ae408642018aae12ca0fdc285051107ce02781e786f232ca0f2c5d10a1d077e141827b1b1d074e0e981df11d6179c47341df8bda17fc48041d391f223f42f488e4839f0a1c2e684ce83970eb42148c6a826329e40988a0e826b29dc13c89fd026a28520e3c30b039505f62a6817d04d21a040e341cb84ba0ce20e3c2431b7106e66a7807e827336b409c86510d2106de65b80908367142c0da850e834f148c2c6847d034d06c6106821b18361364001800103d62ecc6c641838062060a0a3c47708520e7c11a814708ca0534048803f06ba33bc6ea41478db6051a0d7c02d1ae506ae1d18ad6834f31340c041a1932a265c2fb8956833f0de42648d98830b346c2d441819ae630ac147416d850a0a040b6417f83ea18720bbc5230746335c1dc414f88ee10a46af41478d7a37520a1c22703fa331a095c4d50746080c113870b000600040268cd2825302e4616412786de18fa08cc4310a55016602c84cb06c9043649686e11bb5042621d8d10820f0dac1d0851d00620cf410e8ca709be2cac16886690cda187c33584c1094a19d435f86f906960ed428383c7087211642bd820a81ef13641008c4681d707d430a8d7c81cf169c29f40d18afe16dc1cb85b4819f0a942b840cb81ee3532009c0e7002503261d085191bb9031606b80db04e20522061c4df074e1ad2057c22700e300ac0fd870a80df12743784069993a2ecc641406788761002029c02100fa3154679404d9766354a025c371004e01041d184e7077219042b68d950d6e068414a863b0b3e022432f830301c21a0a017c47d15b9004e14e8013009a012c0848271005e074c058838906760e34058402f80e2014c1318013065e012c14e810904e20344033802f009a127417482e305d60af40348b2903f60324061806e80d3004c025829d021209c40388053065e034403482e905d611e429e407180a6004c025829d021209c4068806700d200bc026849d05d20bac061811b00de060429e406f84ce0fb40108ab503f60612029c01300960a740848271009a074c009832500960bac174804d0abe00bc034829d02120344138806f00e2030c057853d18b6019c067838d0152014c1c981ab092e12e2061c04b053a042400982e3186102be06582af06c21ff2038c32f03a6287a037c01300ce012c14e810904e201340e98a1480cf012c034801305d20bac14e845301a20422025c06f009a062c0c88067003e01cc009804b064e0a7417582e305d201340178069065e01c40378271031606342af83330182030c29c8127015e023c08f40af847a184c2e580ae81870ccc060832f018602b41c683890965030e29f811f065e023c2b9810b0bba0af430985c906a6030c27082a7018a03ac2b287170dba165c3ea87a903ce1ef2062c7ed102a1f4c3dd82ef05fa0ac2061cb0f15922c440fb876e815f05b408f4071809a157c14e806700e22fa408c817680e3004c0338399072a01342af8271197a06c4009827105d20b8c033804d197a01cc049804b064e01a401782eb0842193c08f816d08d2184a025c069005e013400982e905c60a74037827100e6019c025809f067232f4186810d0189012e083809900260c94171806f053a02bc0388271009a062c094806905d20bac061804b092a04ac22983e9072e2f62097c02d183a0d3a095c18b009601b409080c1023e049c0b685cf199e365a061c1070132004c19282e300de0a74057806700e2) (ReplayFast.packedGroup 6 0xac2d481810c6e18bc6208b1102122bfa033c4d50a460e740c08d731896019c317406585260032030c6a70de60322006c00d0086018433d8ae280c3008c012800d008602040328abf00c2148c0fa82bd073a0cfc69d8e0b03721ae400180290cd6309c713810f19b6334c68b8441043204e2032c20309c20ec40328d1d0452148c52d4081810201841ce80c30cf602645678a5d01c22b9c06b851f15d203dc109863101c604c403f40f7808e0e7431e86ad0d7233745db835d06b60edc22e8217097e33dc57040e3821e04a455040d784260e7406b40e18cf602640958a5c81870e740618acf157e084c29180d79a7606e435c812513b22e8c09840c389c20ec403280c30a462cb452d82130451030e1018d1c81030e744e189c106d619ec0168213137e148c705400d80460ec402180d7001a030c572400d95c6010c1b580d7001a13f404040df9c0e2c12040c36b0046020424f836b072e271c64889b7005a0f2411a84bf0a1e16fc0a389c91bfe33a44e88aa10e7630ac03d40d7961e008c012800d0086272c030839715c6035c56481f50a4a1874589849d1ad9035e016839d174a1c7c1398ac507a6049417781330e2629d2028c0bf1b150036571800d004a010c06b80508187273427c843481030dac01183b105fe127a028cb0f096e02041cb805106d627aa028cac9005a0dac0fa8ba505f2149430e8d3d045218c424e83d30d722bfc5318b130286164402885cb020638640d98e02810300b41b5839d16220384564400d804a008c00680c301be283c4e18ab3159e04c404c82d514ba18bc318863b0d562edc10b80610102349464f8ae681bf037c061cae3001a00941d88a190186038c27c8a6f04162992071c39714ee0dac1628d0e801b0094011800d01c6283c4e18ab3159e0264015820f14ba01f431780f715ce018417040f78046270c04c8a5d008e0132071c00d01bf010c06bc36b09fa00e2021c025143100360068025076202b41cb810c801b00940618ab900660ec4056804915aa07e40218061076202b4024803315aa07e400680b9003e042c06f810301ae04dc50c40d795c633141d880ad1432305c1e9850b0a1a035c18a808f14f9037e1ce80df1592041c58840df941e2afc573802b043500360248aa1141a0524156800d0f321e5403a8c29056e0c441848777046e1e443cb82491599010e1d880ad073a28545628b0115be010c68e836b0c3a2c0c292849d160a13d42c8858101be02e4091801f011e331428640df954223040a484dc818712dc012c025013e00e2012c39915920e6c0128aef0746011c57f8c850c7a309c5878523164231ac21d8e2680d30f642254025804a298a031c6b90d6e19ac31d8bc100122f1a030c36b15c5017e23e8b1280872b1455a8adf194e1b0410a40398046272a012c0230126272a006c4df085e0ab400680c280472bbc021839d06de008c01c802500d2018c58880611432084467c8e0b0dd630bc31b862f0c66147c0de81c30c3e18ec355862b1626344c02f80e301ee298c07e8cdd0b96037a07bc241010a03da030caef0072018c0d18a630732018458841a3812a008a0a1cdd5160d018e577803900d2008c1d880630286298a072c49d1c2101a6587839700d1037e22e8b0680d3065c01c8aef00d20394531806189ee0e741b78aff00c20edc6ea847d160e037c58940e580d200e40bd802315de32240d14069807203945318b1100d228620d2cb1d1429068e1ce836f079212fc6ed86ad0d5e18c435d8c4f076e285458e847d1bfe287a0cbc39b161d03960118301162101860128043073a0dbc19f86b90d6e1aec31d86ab0c562edc66e8ddb1a2601840d2830301ca070c13f86890caa1bbc2618493070e349c21781548073008c5778039034607041c88241073a0dbc19f8a1915fe00840cb82031a46136470582430c5e1a146e8851f14c610bc5838b131a8a2a820cbc197036d07061498038836f1b1c35d862b0d6e18ec1ce836f076228645888021191e018c68c8a6283470e5401c41978a2a2c420bbc60717bd058e23b82f081fb010c31d86ab1aa6058c6ed403995c600e401180fd027f28640e88b0e81fb00e40118aef06de0ec407e8063024f127c50c40fd82260e5c1b78b11143203f425f83c9093d03f6021836f1bb60b0435686310d461c9c5fa834a818f33040db403987322b8c5778023073600e40638b110a2a2c3a063c02704820dbc587851f15fe2c4c04a8a630112375406f8b0680732ae41208ae3004e28141b7839d0d8e1adc3558d130d7618ac5b9803900860cfc0138de50e3e0a5c6c9849d052a038c0d18197039205bc3338621018e03f2011cac900462a44577813f024e286209fc36f00422e92011c3970045049e1cc80238046016c25b410d80ca2b9207bc17103fa1364115867680472bbc08683951592049c1ce836f067e04fc0e0802700462b9453c852317921ae4613817709b203dc66d8a5d05f62b3c2178ae119d22a820e0ca9109ee010c1ce836f067e364c3638b73038a1ae435b86bb184e1a8c355862b1a26017c07181c115ca336c7138bbb085a10ac2c982c283831acc6f2413f824e0cfc4f186c70d721afc35b8c270cd619f40e08027027d07064f1812706de0e7436386b70d56344c02186bb0c56017c07186bf0cfa1ae4351866b184e364c0e28b73067e)) (q (ReplayFast.packedGroup 6 0x4d40248b4d006205ec054823501261c6c2878315057e0444063833482230a140b480bd0241038601884f5025a065415d8263057d035606a8287050208cc0b1871b063e01a206ac031016e038406a826f196232f206ac031007602dc06a82c900b232d2070c031016e00ec0248393022e2a640348177183203841b480a9147e13f45ab40ff807619bc0ac40498062044425780ff0092058c05481df198607ca0b0c70103cd044607f80490221034601884f518d206542ad8c37015232cc0b085cb01a10586285835f08e5044601884f502c231a40ca855b186e079c05440b78076006400e80b713de064c137828d02222f6a0bbc03b183203e20b1c03101e605860ec80a881f30a346588403196a03e20acc03b1a6e342c06e840b05920d8a0abc3ff08e504b608b812d0179054e20986a4827b02e454c815901f904e609c8cab16c62d7c545839f02c504e65288a39149a26d40138c32825f075c6588ba8818325c42f9896e817b005400e80bd0182064c0cd8d8b03ae27bc08881e4825b13d408b8c0703ae324a08bccaf09e903fe018822f01fd03ce11980f2821b04341cf814f076e1ae4351834915bd043650b8cab15c103fe02480a881e7143c187826481c3017c119802480bf37ac65883628093017c506814900d20124049c031046a143c18a871b063608b4120817b027a173c6ff816108ce09946ac82b1197603fc2ac813901262d52024c05f006205240348a0d046a143c18a871b063601540bd8169050a03bc02480e1057e031c6ae40e1997a301c27a40c78bba090415f82630c0e0ac4049c2c7059a1ea43bb876d0f21012611a871b0a1e0c6c0b480f51ab60da45a88ad108ee10a40244069846a1c6c287831b006208b403485cf018e038454c406980760c6c0b480f31bfa062c0c384f502ee099202fc031046a143c18a871b063608b404c80850726057418f815703ae09941988d59056232ec2468bdf032a12740868117007602e406a8039012604941e9894f025a0e7c02f842900d23334225412d936204b44ed4117826a052c09c80df04ed024e018822d046a1c6c18f81d704ca0cc4287831b1ab2055c65d815d072600ec05c80d5007204941e9811701262bfa096c1ff025d045e08b86a91af22d8208bc6390e4e285a086c2350e36143c18d815d17be08b404c839316a22d5408b813913960e7c08683b7185604b209cc1350296046a096c03b0172035401c812507a6053c3938a2e821b0dc45a440f7862a36ac15c4081965e2b22018c39b15ee0e5c0184049846a1c6c287814d0b7e0122018c031157101261cf8de1076d00c657f8049006202a2024c0490062272a024c00d01020124049c42908ee0e7c03486db0d7a352c65c4081801a2864024808108fa2c1c6ff8b12810308d4287871b00562c1c0ae846907260b7403d8d5b0c6a18c41b486d70d722b8c0868caa80d308d4040871a809302c4018caf7157200c4049800d199e32e450c800d009204e42d482050c6e18d4318865d0dae1ae45508b071a0a10cc09684771baa01a46958a81068e03dc0cc414786d2375209cc03102630264564407d87222bfa024c031072e00341c98ccf001a01245718a1915fe2c1c2148477154e0de4540807d1b3104a60bc8032806300c457b410f86f20d8a018c39b072e00c2071c4890c3100c60188a62806700cc071407d806601f2018c10f199e2bfc0188ab880fb331407140319972043c50c80310746013c1bc8d9906c633141f98b071be211dc214807d154e18bc54086d30066118c071825c821f030c0068b68821b1274226410994d62e0455681531519041e0a0828c81fb33c427a40f78376060a040c14d011e0204232407b80f62a82075c53b0a660fc2071c0b9003d036e4ca83c312e900e601d80db19da00e2070c3831b15030e0218af6807b02e401e827101862f842568d0a81b30acc2c240d78c6219ac07540c983ea1b7a061c1dd07ce37da05aca4b072228da059c47d0a3e06aa040c5bf0a1d01fe6938df280df14946ee406789b20a6c36540658a3e11ec0d5405f94da02644f3404780b61f92021c357001900e65398ce6804b0c6c287402384821f92008c233198500365778025001a008c01c801100520e4c1c88a1903b20e745878aff008e136402f863d0d722edc10b804318c22c1c23b8dd108521b54185870d15a9010e589851f0085017e31880e31a2a2a02023c00d00720e4c5878025004600a450c812b162100a604c8a628023008c01c8099004a003450c806f14c60e441ce8ab915fe2c3c0158cf9042218bc023833f02e21364014801080870e7402f83ba805302cc19f863b179a1a1466e81ef085e053415581231541008e01183b1004a02b2011cac900ca019c021800d073a008c0fa852313960e44040807f15fe2a040148ceb1b12069c31784771626192c58380b518b101fe1be80490a4607d408183eb17c630f40c6849d01b2049403f863718822eea040c00d0046010c033806513960e44024839d15fe020455c802b0b5206040d3862f08ea11dc3258b0716262a0405a8c7a8103010c006837d0a46019c1f58be3187a06ec2688ab9179e085c286406f87260032033cac900ca148c02181f5004600344e5833f07220df40408ab91622135457f8067189200a456a8a8102060fac62e8c3f00de2a82040c39d067e) (q (ReplayFast.packedGroup 6 0x337c3178da2819b053457d40c3873e030a065c1330b1a2f9c13c8635070a19fa063c4bd03ba16ca061c3a30e1102f6027810e800b00145644049885211dc05e4005800a2b8c02483990a5d02d61f78de318b90126587800500922d6c57b8b07073e148c6c386b9085207dc39f8cda80932bfc57b8b0708520cf41cf85230c46361a01cccb518b9001601c800515ee010c5ba4039872a0e440028a53000a2e4457b80b1000a2c1c54880ad08ee0e7c0c28abb018636245414005872a2bdc0028039008628f201cc391007200145234039815a2c1c57b8477009202c41ba8523073e361c35f86b70cfa1b4c062803905b6085c12b81bb173e103447240498162001457b8b07018e02b41c8839f034a0a3c35f86fd06ea301425f8523068a012418980b4818f02b423b83750a460e7c6028d870d7e1adc33e86d3018a085c0da81f706ea301416d825703762e7c2058c3f00922f42002c391160e2bdc57f8523073e11dc2148d8703021ae40028cda818b356c578871a81870dd4602804f17c601241f58ba7187902fe2d28618817b04dc5e5830a81770eb40d840b9865a0c9c6724049809e0df41b184030092102c5cf813d1c3101261be8059187a012409e801c80d301a4165895a816f009c1b88de48157004c58840a981ae1be203fc4df00fd024e26f8ca70dfe141a03bc75500ba21aa03ac8f90bd622f200bc551002d01ce4ba89790bbe25da036c9510bfa25da034c5fb022d014616c817c807700ec062403989c209f2018c5631511004e061801315dd00961bc80e280270e5c01c80510026013c087803102ea0ff4012405f809e0de402c8dd880a300c4009803900a2013c279837900b200741b183fd1b16174406c4051802600c4024c28105060de403b402589ea16c407340138736004c05840158bf2053a009c03100260e6c024803902ea005427a84510b62169c29f840502820094658828d02a602fc1e840158062004c1cd803909e60144012803101c200540c680b705ee02f40a24049806200e40098175009213d422885b10b4e14fc202814108da33040544049806200e4009804900a30cac13080a90e0a1c6a024c031004a038400a818f031227bc07780cb08d9007e58b85e30bea226200ac031004a04bc07040138072004c2d7839b002a2f7c09e80250155005600a82ce802f1c1c6068194802b143c1cd80c68027005c018803902ea13d4257801504da062c0c8804905c607a40098cb1003e0144034805f067101a619780cf091a2f5c29d8269084603c469a88a880a306cc2c28051051901261cd80490161017e2e485cd1b1632c400f80bf079e041a024c03109ea00540c6839b01c100561cd8015016100be4cc89970bca255a00ac031007213d400b839b002a075c012812f13de32c405e80bf01de05146c5825f05ea0bdc2c18238802b00e427a849d002e0e4c1cd80f3002a0f4c63e83cb02820384195832f003a0da43388111005e043200ac0310072005407984f5095e127400b83930736017c1b480e106560cbc067848d00e601a408e806d02360122039c073028203a4211407381ea0d7c4544069828a0b94091405f80b200e4079839b003a0cac070401d9962319c1464017807200c40ba80170b62169c2798cfb003a14fc1fe83e507a1005e1cd80b100be0da4018803909ea01a4092827100760e6c01280b7183204bc65a8d91002e0f4c039402f80ea00bc65581a5021101d606f810916b101ce24e8393073628640698cab16ad017e01c839b09ea02c402c80310736009405b812f1b22006c1b180e10656017c14680ed18fd01a6018803904e201cc17a8093007605d427a8069095e06cc60c80bb17c901ce01c803104e213cc07f4069807200c413882f700d201cc03a4069807200c413882f705ea0c2405b832b00d2059c07c409384e200ec62e80b9027605446fb83ef0592102c02f8d5b02d900e61cd803880ef330c027803500ee0d8c0c480cb1c3101d600a803b01ba0b2469b805917aa064c00d8c72809304e40244015802a385a039cc0f0542033202fc05900bd00e603a8093007201cc02c80ad027a330a03ac1350072024c056804f00ea0d8c6cc803103b604f4694414f8bfe18144b2414992f617fc4bb41358062024c01a804f026904f60688e14826b0de403b412d834204b44cd860112b504b62fd85f90be6256208bc5e10bf2257207ecb170fee221a06ac15b046d034e0698c1716c2053c5ad40d3949e053c52340cd851603340f140d186360c5c28740cd97560aba049c039016101265218b7f151e30545ac4039806205d401280930292052c05c803b183200e406980cd04ea09bc6588d4109ea03f409e8deb192e14fc2d08707091a108a01cc031012605240a580b9004a034409781990126052c0a480d1009204940548031007602e4012812f18320e4c11a871b04ca0c7c151803907a60352088cadd021332ac50940d595ba12746408a1881a300c40498149029600ec05c8c19004a2a640ca80fd03b20c7c0544093804a034404940258466058c012871a81a3035402480310222013c04c8161006204440ec8099169a13d40968c07184228fc06881ff02110446018811109ea12bc0c6816b01c104466038c0903ae038613280c7846a02a2049c0d500922d3401880e1095e024c0ef8cc3006202640f9409381aa) (ReplayFast.packedGroup 6 0xddc4eb81af0c5e18ec01c86a5071600fc00189e7137208341ec89f30a42032a01cc03913ad0026022804300122d9455f8ccf006d0026024804500860e2c0044049808a010c03c84ec808b003416989ca8087003405289ca807b13641018c4a807302ec4f6400995fe2c3c56481f505f206c426c86370c5e0eb4620861f0c762c1c63b8cd516260024001403781762b8201acb0f15de08f4564402b8ba60f04068846e805319e412b4003890a172c630808708dd00061d782270ace080c00180010115009609d80b48047098411d400f84ba003a009c38d002500160028af88023001456e400f800a2e02006c00515ed002e5618005876200140098b110016004400780230019003e0078131001500460078a9f0017298c007800b010a003402783b1004a01e41bc8cb30206333c0158011160e2a046978afe804b0ec40218005010a0e6c056400b9572002c1d180050762004c01e8b108017002c0078a19013e0c8c012400b8052010c008800b006a009419e807f15fd00d6008800b067a0e8c1d8800500262b1c57e8ab71616087c04981f105a202340268063085e10b4183804500de195c0aa4011872e0012005c3b107460014009801115ce2b7c5708d8700161ada012c3b101560016587800f00560ec427c8a63000a0e8c0d88005010a01e41d880ad000a0034012802b005a09ac1b4800f009e01e404283b11966076401a8ccf02022c1c0958b1106c6016402f819f06ca3434206820300ca2c4c37a81cf0c2d0096564800d000a00ac1358369005a387455c8cf90c5e084415a800f07462c4405e8059199e100c583806516261bd40128aff009210a40038060804b02f41fe819f0b460092002c02914320ec4025800480572b8c008c3b10072004c00880670053003c667800c802300e406a80110052003a008c0890086003c1d88039002601f401581d9001a0dd4027805906c62e7c03d849d0962080c008840d086e01e4589832108fa1b644748671018e0b72008c00f00221c32015c07d0086003c01c800d157200ac1088cf9016618dc30f84d916260dd40278363006e01c404a40898762010c01c800d0026229c03e808915a9025634b8ab88113003c0248c3a80e3173420181d500bd00e61c880390019012e04f800e80730e4c01c8b0e8087003c04f8a18807300e40218aff00962c42030ccf90c6e187c620862f042213640b880711a2e337c278822500c1012e0258039012a022423b812b14c102261018088812b003c01c804b013e030c58e8d810d6e285c00589f881131454007804f06ea1f1424e8d8507a610241b1407b809e0dd424d404b8072003c04c8043876213840024039999e003a011c0a90045003e00783950071003e0078ae280470e8428e804b0191003e4e580430762008c007404b86d22ec460240438086272a01ccc530071010e02183b10155010e007802706e2138419e83a10a3a24b405b871f0d721afc37e866b194e153c26f8043078e0e1a021c21d09b60e1c28385050af6124464340399396003e5648043012a00e41cb813f001d010e01c839901bd00e601c809514c60ec40218013161e003c0138aff00860dc4025817b001a01ec0448dd50f262c1c23a8d2080f72c4c044830480970e8c01383711c3a0d346198de50d42147c0068b070c762c4c1ff80cd0e49010e531800f00722bfc0cb8b110746009c1b8833d0a2a374c62b871f016e1ae421e8c27009613ba01cc00f01ba2864069804306e20ec4009849f03a2003402a8c91046a009c1a28a83161230cc06281cd1a1e01ec11680390b1d010e1d880dd001e004c50c804303a22dd41d8800f01ba286406983710026127c11a81d1004e0d1438d8e25029a0574265862900f63304655862f0c96127455081cd022a114455840d383a2034a06ec0df01ba003c50c8aff161e2c441b880270742038407281430d720cf4351834b087e3262070c00d1c4a038c073815d0e3613d407082311ada08fc0ab40e787422a8426f87c681cb0dc41d0833d1a1e305c31786310d72352c21c8c9a81c70dc424e8bd319561c6c0ae82dc81c305745bd871b192a13d206fc00f06e2049a06ec00f03a22862045ccd10115034e1d880131721003e571807d01a6003c59940d3801e034a06cc05d1109034e1ca84b6815f14d45fb406787620012030c59301a5003e00789ca807b137c057400b8c76089c00583aa801f2b8c06f809515c600f406f800d05260dcc6ad83f3180a35c41ab8061029a003c58e8a171b022cec0714061897e145438d821713c21bf435f8d87160d003e28a84d5074200841018d231896018431b862f0c62164c2c48c410dfa187c35c83bb1b0e019c0078343068207ac6f386b10d0e088c39b86ed19421314281403d96222b8c070803d001a036404a8a1881b335c4010823501b201ec0628b0681b335c45838021046a031467c8d1501ba2ae201ec03d0762004c6b1403d846a036404a83b1002600f40628d710762004c5cc403d804210dc3938d1500f62a0c072803d0b1d031623b839f0c5e18c436986b9028e0312072c119189d036602180d881c70e7c23b846281b30ec406c40e195c6037e1ca89ba81bb0dcc540803d07d613641018d2315aa30fc31b859501c903660098b7481ab0ec40098b0e81a716246d68343068214c201cc0d5007102d605a8150819f)))) (q (q (ReplayFast.packedGroup 6 0x114034850f013900b600f8051000e00b402e802f00c100b602885dd012e0a8c034802d01321d1c3a485df0e95014601c85dd08ce0f04246402f8786002a00fc5dd012e0a8c14c8007003e00bc02e805100ae01b60a485f90bea25d2028c06900a2247c04c899680a3177404b8299054600bc02e806900a22474005809901b501462f985dd012e0a64034893112360144472402f80d200bc3ad87450e9a01443a0402f80d200bc3b185ff0ebd00be2fa87470e9e01443a1401f800e007c017806d00af010c1df805680db001c438822110d900be01c85dd061a025c151809100fa0da40058389005e01bc5f585d9186203ac213402f86d205a42348424800f001c0064025854a025a003c08d0156001c0548013078200944b080390bba0c82012c3bf009e00bc1c4806d00ce092403b85090116009203bc91b0bfa249a017c0811109001e05580a9005e107401783c3009e01dc04285e512f2001c3b040ab811a1774052c1e9014902a6033808d0026148458740998496019a046c38d0782001404c88fb11ca17f42f188bd011a23f2053c04f00ce01041c4851b15722d9c52a8bc516ed00fe01c8041009e0e242ee8a190226000467e803e810b1d7c4bb805d112501de1e1804f014e02a403b85e1010902a64a985e112a9029e636875100ba219a052c2a500f5028e2898194803f007c07e40a1807204941334075917e01d204fc1f5143100be04f802f0bfa17c44d5409f805e258c2f1896080bf003c02f409d801e0266033805f8a42028a01fc05f15ca00fc574406b80220032032c5f30eb100ee048802300d601fa01ac04f0019002e02180568003120450c800b006a00041c589ea806b0db40268aee80170e34033838b05f218cc33a8027009a2bbc587836d000638744f5806703ea2f7424e8d3d07a60be4319862b15de0a5c0ce80fb0376324c01d4005806a00140fb800a806b010401a4053877e014c03380650132219412888ba81330954129884680cb0efc029806712a221bc12788c680a7013c04e81a9013202841c48041009e0e341df83c1013a027c0dd861700ce02945878a1900ca2b8c273850900a6022c57740a580ce28640bf8ae2814302841c68b0e8147146c58a40a180820e341df809f00ce1484589406d80da1b3204fc035118d02761df809d12a224340338245118d02761df809d1216019c12388ba813b02741df806704a6227204ec24d00cd01b603686050bf2254a04dc1ad01330aa402d40858ea60174434408190ce17f4449407381b21d5a02dc05b00e501c602d80708067021401940798086286202fc0790712002a02bc05b010100d602f8056800300d4000409780be304204ac2d70001024e02f8c5e8123017c0fd408f80be2efa046c05f02e5022e602800081131c6c00040879bd20002042cd830001020e2c880008103017c058407f8122000203ec05f066d01ee02f833880f3017c599400b80be002a039c05f03c501c602f81e080df05740004069811e000202ac0550001019e02f8ac880cb2c4428b8b0e80c7020402fc05f001900c601884570106203a030c07300c225fc2f3897a80c317842f9897c802b04b400a80610bfa17d44af4061802a258430189a6805f01a4017405f813a000202bcb0f04060822027c0010136272a026cd310001012e02d82410676078459781cd109500a60fa821d01ae00a2024cc5505f100b60168760808b225444885df1125010e0068041812e000201fc521007900d60ae8710805b1d7c2ef875c80030004531402b807e2d92000c00d071e0002012caef06da2b8a000c0011431000e1b6834c8003000c0078001162100461c48ae2801f0e34006400780ba2252000c001161d000e00183890019000e5718003006a00440428025000e003a012c0450055001e0088043005a001c1c58025154201240208aff05fa2c1a024c02d067a271c1f689c9137a0eb40674025808600441c5802d067a000c57f8b07075a10a40128ad5026e033a012cb0708520eb40858085057a009470e8061157100de2b786f68023010c0428d67000f0044003801315c9004601a8043000e333c00880a5006e2afa019c0b9017d001e003800f80262c3a003c0350006010c0078049009600cc0d7862f199e2bfc5508007160d00ce10681af0c6e187c027803302de3352025c00f15910126042807906fd003e270803506f201640cf804f00060664667804303b20cec70e8129014a02140b3800f040620a2023c58d007900d60098043006a010c0238ae3010a127c14f8aee808f0294006404395c6004c0248a19071e011c021800c80932864051800c80570ddc352802b00ae0594368404589020e0c1bb83ff02be31c42358105099231ba001c0130005010e05089ca80072b8c0018b0e807f0db45ba4003950201240018043007e01e402d8085008a10dc60a8c91093a38741b4836d15de029c352801907fe120401586d119ca11ac61084510b9e052c07b81208093000c0218079010a1a72021c03f001a1204001804500860ddc1c782a71a65010e0218aee808b0e2c57f404386da322c35086ab1a3e0fcc1d480411a5900fe5408b07007200fc2718afe807f003401c800314322bfc051804103962b2201cc38b0019000e4e5800d0072000c052803480730b4c00640098ade109a001c043008a012400489dd13e2) (ReplayFast.packedGroup 4 0xbac00785dd0016025c01282a1000a06542ab85b30afe0042005c0670016004c01a800d07120014025401f80ea230c480860111f9005601c85dd000e16cc2bf80a500230f040e9400b806a00340338063002a007c005805f0022214c01185c11621008e0208a1900522c2a008c041013d002e005804100020042010c039000e1774057401f8bba001c11f85d5010e015400580670afe0c641488015014e2cbc42b884d048a219a00dc04919e500560388034800f001c00a82a10bba01ec00c8034802b00340278389000e0f041df8053002a026c045801b00722bb41b68ade8037013c1df80070782005404d808b00ce0e240208053071a00ac290858d1432044c01e4019850e0a0402d4007806a006400380150782002a00cc01b0032003400f848108dd006e0068035000e1774187808f00360f040118021005e00c402e80c08063001c44485f3110d00be032875a8047001c03680230bfe17e444b805d0ec5008e003806d010a17d4448805d0eb90086039896c80370efc0064019803e003401080670bba0fec01a80070046022400c80a7165e011200cc01f001a1774010807d004601fc00d801907f601040038c751b22096c17480a1006100860098021005b00e457f402180f200d40338b0f00421484023401f806a001c00f8051005a)) (q (ReplayFast.packedGroup 3 0x46245800c8017020c6724009812a0ff42458032800b0014589400795aa2c3c0208a1903ea00b409b8c4f000218d436b8595160e332c6e78a8107a6014c1b4836d15de01640418cb500120072002c039000a00342ee8007071a12f2002c039001e002c00385dd002a156c2d980050afe004c00b8011003d0056006804f000e003c2ee803f000a002c00981950022005c00c8bdf003d004e006800f000e00841c482008023003c2ee800700160bb417582e7001a004400980230aae0f04002811f08de074c00a855318ea00ea011cd0b032a071c03f40138072001c175800f001617742bf829d0145004601c800d000e) (q (ReplayFast.packedGroup 2 0x2c1c1b686ab001a00b41d28dd104f635d2002c00515dd00060218000800b019c002800d09c2010c00a8013005a004450c872100d62c1c3178635067a10a436b8577162200240038ad503d204dc2ca800b012600dc227400d801e2c3a004c0090019001e003800c800300040064015809a0032009c3770019) (ReplayFast.packedGroup 1 0x3500d6000403c802700ce003401687210c5e18cc33a80050036000c63281bf07aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19510 : (runProg 6 (evenMask 217) (s19510,get4 s19510 0) p19510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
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
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h38 h52 h72 h80 h85 h86 h102 h108 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6333 u16 16) u52 52) u80 80) u116 116)
  have u89 := (R (R (R (R Z6334 u16 16) u52 52) u80 80) u116 116)
  have u59 := (R (R (R (R Z6335 u16 16) u52 52) u80 80) u116 116)
  have u123 := (R (R (R (R Z6336 u16 16) u52 52) u80 80) u116 116)
  have u21 := (R (R (R (R (R Z7419 u16 16) u52 52) u80 80) u85 85) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s19510 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5177,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1104 21),Z6911,(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u108 Z2203 108),Z3282⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R Z5393 u120 120),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1379 91),(R (R (R (R Z7198 u16 16) u52 52) u80 80) u116 116),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u108 Z2466 108),Z3568⟩,⟨⟨(R u108 Z600 108),(R Z5507 u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1566 27),(R (R Z7476 u16 16) u80 80),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2824,Z3828⟩,⟨⟨Z904,Z5796,Z904,Z904⟩,⟨(R u37 Z1879 37),(R (R Z7808 u52 52) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z3138 121),Z5080⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5206,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1160 21),Z6947,(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u108 Z2270 108),Z3337⟩,⟨⟨(R u72 Z392 72),(R (R Z5427 u86 86) u120 120),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u91 Z1425 91),(R (R (R (R Z7303 u16 16) u52 52) u80 80) u116 116),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2558,Z3632⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5574,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R Z1629 u16 16),(R (R Z7542 u52 52) u116 116),(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2874,Z3868⟩,⟨⟨(R u27 Z941 27),Z5862,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1961 37),(R (R Z7850 u52 52) u116 116),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z3186,(R Z5096 u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5308 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1201,Z7014,Z1201,Z1201⟩,Z2339,Z3390⟩,⟨⟨(R u65 Z450 65),(R Z5462 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1502,(R (R Z7425 u16 16) u80 80),Z1502,Z1502⟩,Z2606,Z3696⟩,⟨⟨Z714,Z5700,Z714,Z714⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7678 u52 52) u116 116),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2946,(R Z4959 u86 86)⟩,⟨⟨Z1001,(R (R Z6782 u16 16) u80 80),Z1001,Z1001⟩,(R u102 (R u72 Z2052 72) 102),Z3219,Z5115⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5360,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u72 Z1235 72),(R (R Z7077 u16 16) u80 80),(R u72 Z1235 72),(R u72 Z1235 72)⟩,Z2401,Z3509⟩,⟨⟨(R u27 Z518 27),(R Z5487 u86 86),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1525,(R (R Z7448 u16 16) u80 80),Z1525,Z1525⟩,Z2753,Z3775⟩,⟨⟨Z768,(R Z5748 u120 120),Z768,Z768⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7759 u52 52) u116 116),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u121 Z2982 121),(R Z5053 u120 120)⟩,⟨⟨(R Z1038 u116 116),(R (R Z6852 u52 52) u116 116),(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z2142,Z3266,Z5154⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5183 u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1109,(R (R Z6932 u16 16) u80 80),Z1109,Z1109⟩,(R u108 Z2250 108),Z3297⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z5401,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1388 91),(R (R Z7253 u52 52) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u108 Z2473 108),Z3579⟩,⟨⟨(R Z612 u80 80),Z5530,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1580 91),(R (R Z7480 u16 16) u80 80),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2850,Z3835⟩,⟨⟨Z913,(R Z5812 u120 120),Z913,Z913⟩,⟨(R u102 (R u101 Z1932 101) 102),Z7815,(R u102 (R u101 Z1932 101) 102),(R u102 (R u101 Z1932 101) 102)⟩,Z3166,(R Z5084 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5216 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1167,Z6976,Z1167,Z1167⟩,(R u37 Z2278 37),Z3352⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z5432 u86 86),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u91 Z1429 91),(R (R Z7339 u52 52) u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2565 u52 52),Z3641⟩,⟨⟨Z678,Z5584,Z678,Z678⟩,⟨Z1641,Z7556,Z1641,Z1641⟩,(R Z2884 u52 52),Z3876⟩,⟨⟨(R u91 Z967 91),(R Z5870 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u37 Z1971 37),Z3196,(R Z5100 u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5318 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1206,Z7024,Z1206,Z1206⟩,Z2348,Z3439⟩,⟨⟨Z485,(R Z5471 u86 86),Z485,Z485⟩,⟨Z1506,(R (R (R (R Z7430 u16 16) u52 52) u80 80) u116 116),Z1506,Z1506⟩,Z2632,Z3713⟩,⟨⟨(R Z721 u80 80),Z5705,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1733 u38 38),(R (R Z7693 u52 52) u116 116),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u57 Z2951 57),Z4977⟩,⟨⟨(R Z1011 u52 52),(R (R Z6788 u16 16) u80 80),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u57 Z2076 57),Z3239,Z5128⟩⟩,⟨⟨⟨Z175,Z5371,Z175,Z175⟩,⟨(R Z1329 u25 25),(R (R Z7124 u52 52) u116 116),(R Z1329 u25 25),(R Z1329 u25 25)⟩,Z2427,Z3517⟩,⟨⟨(R u91 Z544 91),(R Z5492 u86 86),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1538,(R (R Z7452 u16 16) u80 80),Z1538,Z1538⟩,Z2768,Z3784⟩,⟨⟨(R Z773 u80 80),Z5755,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1818,(R (R Z7772 u52 52) u116 116),Z1818,Z1818⟩,(R (R (R Z3076 u44 44) u52 52) u59 59),Z5061⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z6871,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R u108 Z2154 108),Z3270,Z5159⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z5188 u120 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1114,(R (R Z6937 u16 16) u80 80),Z1114,Z1114⟩,(R u108 Z2259 108),Z3309⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z5412 u120 120),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u27 Z1396 27),(R (R Z7279 u52 52) u116 116),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u57 Z2490 57),Z3595⟩,⟨⟨(R Z639 u5 5),Z5552,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1590 91),(R (R (R (R Z7484 u16 16) u52 52) u80 80) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z2857 u103 103) u120 120),Z3841⟩,⟨⟨Z929,Z5816,Z929,Z929⟩,⟨(R u102 (R u101 Z1936 101) 102),(R (R Z7837 u52 52) u116 116),(R u102 (R u101 Z1936 101) 102),(R u102 (R u101 Z1936 101) 102)⟩,Z3174,(R Z5088 u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5221 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1182,(R (R Z6988 u52 52) u116 116),Z1182,Z1182⟩,(R u37 Z2290 37),Z3373⟩,⟨⟨(R (R u72 Z405 72) u80 80),(R Z5448 u86 86),(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨(R Z1470 u25 25),(R (R Z7392 u52 52) u116 116),(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2587,Z3661⟩,⟨⟨Z688,(R Z5634 u120 120),Z688,Z688⟩,⟨Z1650,Z7646,Z1650,Z1650⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z3880⟩,⟨⟨(R u91 Z977 91),Z6726,(R u91 Z977 91),(R u91 Z977 91)⟩,Z2011,Z3202,Z5106⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5325 u86 86),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1214,Z7030,Z1214,Z1214⟩,(R Z2355 u38 38),Z3456⟩,⟨⟨Z501,(R (R Z5477 u86 86) u120 120),Z501,Z501⟩,⟨Z1511,(R (R Z7438 u16 16) u80 80),Z1511,Z1511⟩,(R (R Z2644 u116 116) u123 123),Z3721⟩,⟨⟨Z738,(R Z5713 u120 120),Z738,Z738⟩,⟨(R u102 Z1750 102),(R (R Z7723 u52 52) u116 116),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u121 Z2973 121),(R Z5008 u120 120)⟩,⟨⟨Z1016,(R (R Z6792 u16 16) u80 80),Z1016,Z1016⟩,(R (R Z2112 u97 97) u109 109),Z3252,(R Z5134 u120 120)⟩⟩,⟨⟨⟨(R u72 Z184 72),Z5379,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1350,(R (R Z7168 u52 52) u116 116),Z1350,Z1350⟩,(R Z2433 u103 103),Z3525⟩,⟨⟨(R u91 Z554 91),(R Z5497 u86 86),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1548 u86 86),(R (R Z7459 u16 16) u80 80),(R Z1548 u86 86),(R Z1548 u86 86)⟩,(R Z2778 u38 38),Z3810⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5772,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1831,(R (R Z7783 u52 52) u116 116),Z1831,Z1831⟩,(R (R Z3100 u116 116) u123 123),(R Z5069 u120 120)⟩,⟨⟨(R u21 Z1096 21),(R (R Z6878 u52 52) u116 116),(R u21 Z1096 21),(R u21 Z1096 21)⟩,Z2168,Z3274,Z5164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5192,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1150 21),(R (R (R (R Z6942 u16 16) u52 52) u80 80) u116 116),(R u21 Z1150 21),(R u21 Z1150 21)⟩,(R u108 Z2265 108),(R Z3316 u120 120)⟩,⟨⟨(R u72 Z385 72),Z5416,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u91 Z1421 91),(R (R Z7296 u16 16) u80 80),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u121 Z2529 121),Z3613⟩,⟨⟨Z656,Z5566,Z656,Z656⟩,⟨(R u91 Z1597 91),Z7509,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2867,Z3860⟩,⟨⟨Z933,(R Z5849 u120 120),Z933,Z933⟩,⟨(R u102 (R u101 Z1940 101) 102),(R (R Z7843 u52 52) u116 116),(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,Z3181,(R Z5092 u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5282,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1195 u85 85),Z7000,(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2330,Z3380⟩,⟨⟨(R u65 Z437 65),(R Z5453 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R (R (R Z7407 u16 16) u52 52) u80 80) u116 116),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R Z2591 u116 116),Z3690⟩,⟨⟨(R Z694 u16 16),Z5678,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1657 u80 80),Z7661,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u121 Z2939 121),Z3884⟩,⟨⟨Z985,(R (R Z6760 u52 52) u116 116),Z985,Z985⟩,(R (R Z2034 u8 8) u38 38),Z3208,(R Z5111 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5338,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1225 u8 8),(R (R Z7038 u16 16) u80 80),(R Z1225 u8 8),(R Z1225 u8 8)⟩,Z2385,Z3489⟩,⟨⟨Z508,(R Z5481 u86 86),Z508,Z508⟩,⟨Z1518,(R (R Z7442 u16 16) u80 80),Z1518,Z1518⟩,(R u37 (R u21 Z2710 21) 37),Z3750⟩,⟨⟨Z763,Z5735,Z763,Z763⟩,⟨Z1773,Z7747,Z1773,Z1773⟩,(R u121 Z2978 121),Z5039⟩,⟨⟨Z1027,(R (R Z6835 u52 52) u116 116),Z1027,Z1027⟩,Z2135,(R Z3260 u123 123),Z5148⟩⟩,⟨⟨⟨Z247,(R Z5386 u120 120),Z247,Z247⟩,⟨(R Z1355 u89 89),(R (R Z7192 u16 16) u80 80),(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2438,Z3546⟩,⟨⟨Z560,(R (R Z5503 u86 86) u120 120),Z560,Z560⟩,⟨Z1553,(R (R Z7465 u16 16) u80 80),Z1553,Z1553⟩,Z2807,Z3820⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R Z5785 u120 120),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u108 Z1853 108),Z7794,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z3112 57),Z5074⟩,⟨⟨(R u21 Z1100 21),(R (R Z6886 u16 16) u80 80),(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R (R Z2194 u44 44) u59 59),Z3278,Z5172⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5179 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1105 21),(R (R Z6913 u52 52) u116 116),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u108 Z2205 108),Z3283⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z5397,(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨(R u91 Z1380 91),(R (R Z7199 u16 16) u80 80),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u108 Z2467 108),Z3572⟩,⟨⟨(R u108 Z606 108),(R Z5508 u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1570 27),(R (R Z7477 u16 16) u80 80),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2827,Z3829⟩,⟨⟨Z906,Z5805,Z906,Z906⟩,⟨(R u37 Z1880 37),(R (R Z7812 u52 52) u116 116),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z3144 121),Z5081⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5213 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1161 21),Z6949,(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u108 Z2272 108),Z3339⟩,⟨⟨(R u72 Z395 72),(R Z5428 u86 86),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u91 Z1426 91),(R (R Z7304 u16 16) u80 80),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2560,Z3633⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5575,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R Z1631 u16 16),Z7544,(R Z1631 u16 16),(R Z1631 u16 16)⟩,Z2875,Z3873⟩,⟨⟨(R u27 Z945 27),Z5866,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u37 Z1962 37),Z3187,(R Z5097 u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5312,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1202,Z7015,Z1202,Z1202⟩,Z2341,Z3417⟩,⟨⟨(R Z455 u89 89),(R Z5463 u86 86),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1503,(R (R Z7426 u16 16) u80 80),Z1503,Z1503⟩,(R (R Z2616 u52 52) u59 59),Z3707⟩,⟨⟨(R Z718 u80 80),(R Z5702 u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7682 u52 52) u116 116),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u57 Z2947 57),(R Z4963 u86 86)⟩,⟨⟨Z1003,(R (R Z6783 u16 16) u80 80),Z1003,Z1003⟩,(R u72 Z2055 72),(R Z3233 u59 59),Z5116⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5361,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u72 Z1244 72),(R (R (R (R Z7078 u16 16) u52 52) u80 80) u116 116),(R u72 Z1244 72),(R u72 Z1244 72)⟩,Z2404,Z3510⟩,⟨⟨(R u27 Z522 27),(R Z5488 u86 86),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1527,(R (R (R (R Z7449 u16 16) u52 52) u80 80) u116 116),Z1527,Z1527⟩,Z2758,Z3776⟩,⟨⟨Z770,(R Z5749 u120 120),Z770,Z770⟩,⟨(R (R Z1813 u97 97) u103 103),Z7762,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z3052,Z5054⟩,⟨⟨(R Z1040 u116 116),(R (R Z6859 u52 52) u116 116),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u108 Z2144 108),Z3267,Z5155⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5184,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1110,(R (R Z6934 u16 16) u80 80),Z1110,Z1110⟩,(R u108 Z2253 108),Z3300⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z5402,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1390 91),Z7256,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u108 Z2478 108),Z3589⟩,⟨⟨Z618,Z5532,Z618,Z618⟩,⟨(R u91 Z1584 91),(R (R Z7481 u16 16) u80 80),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R (R Z2853 u103 103) u117 117) u120 120),Z3837⟩,⟨⟨Z918,(R Z5813 u120 120),Z918,Z918⟩,⟨(R u102 (R u101 Z1933 101) 102),Z7834,(R u102 (R u101 Z1933 101) 102),(R u102 (R u101 Z1933 101) 102)⟩,Z3167,Z5085⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5218 u86 86) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1173,(R (R Z6978 u52 52) u116 116),Z1173,Z1173⟩,(R u37 Z2281 37),Z3353⟩,⟨⟨(R u72 Z402 72),(R Z5443 u86 86),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1447,(R (R Z7358 u52 52) u116 116),Z1447,Z1447⟩,Z2574,Z3642⟩,⟨⟨Z679,Z5586,Z679,Z679⟩,⟨Z1643,(R (R Z7561 u52 52) u116 116),Z1643,Z1643⟩,(R u57 Z2915 57),Z3877⟩,⟨⟨(R u91 Z970 91),(R Z5871 u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u37 Z1972 37),Z3197,(R Z5101 u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5321 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1208,Z7025,Z1208,Z1208⟩,(R Z2351 u38 38),Z3441⟩,⟨⟨Z488,(R Z5473 u86 86),Z488,Z488⟩,⟨Z1508,(R (R Z7431 u16 16) u80 80),Z1508,Z1508⟩,Z2639,Z3716⟩,⟨⟨(R Z723 u80 80),Z5706,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R Z1734 u38 38),(R (R Z7701 u52 52) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u57 Z2952 57),Z4978⟩,⟨⟨(R Z1012 u52 52),(R (R (R (R Z6789 u16 16) u52 52) u80 80) u116 116),(R Z1012 u52 52),(R Z1012 u52 52)⟩,(R u121 Z2093 121),Z3245,Z5129⟩⟩,⟨⟨⟨Z176,Z5372,Z176,Z176⟩,⟨(R Z1331 u25 25),(R (R Z7148 u52 52) u116 116),(R Z1331 u25 25),(R Z1331 u25 25)⟩,(R (R Z2429 u103 103) u109 109),Z3519⟩,⟨⟨(R u91 Z546 91),(R Z5493 u86 86),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1539,(R (R Z7453 u16 16) u80 80),Z1539,Z1539⟩,Z2771,Z3786⟩,⟨⟨(R Z774 u80 80),Z5759,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1819,Z7773,Z1819,Z1819⟩,(R (R (R Z3077 u44 44) u52 52) u59 59),Z5064⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z6873,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u108 Z2158 108),Z3271,(R Z5161 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5189 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1115,(R (R Z6938 u16 16) u80 80),Z1115,Z1115⟩,(R u108 Z2260 108),(R Z3311 u120 120)⟩,⟨⟨(R u72 Z380 72),(R Z5413 u120 120),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u27 Z1399 27),(R (R Z7287 u52 52) u116 116),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u57 Z2499 57),Z3596⟩,⟨⟨(R Z640 u5 5),Z5556,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1591 91),(R (R (R (R Z7485 u16 16) u52 52) u80 80) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2861,Z3854⟩,⟨⟨(R Z930 u86 86),Z5841,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u102 (R u101 Z1937 101) 102),(R (R Z7838 u52 52) u116 116),(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,Z3175,(R Z5089 u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5231 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1183,(R (R Z6997 u52 52) u116 116),Z1183,Z1183⟩,(R u37 Z2291 37),Z3375⟩,⟨⟨Z406,(R (R Z5450 u86 86) u120 120),Z406,Z406⟩,⟨Z1477,(R (R Z7401 u16 16) u80 80),Z1477,Z1477⟩,(R Z2588 u116 116),Z3663⟩,⟨⟨Z689,Z5670,Z689,Z689⟩,⟨(R Z1653 u80 80),(R (R Z7648 u52 52) u116 116),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u121 Z2931 121),Z3881⟩,⟨⟨(R u91 Z979 91),(R (R Z6727 u52 52) u116 116),(R u91 Z979 91),(R u91 Z979 91)⟩,Z2028,Z3205,Z5107⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5326 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1216,(R (R Z7031 u52 52) u116 116),Z1216,Z1216⟩,(R Z2378 u109 109),Z3462⟩,⟨⟨Z504,(R Z5478 u86 86),Z504,Z504⟩,⟨Z1512,(R (R Z7439 u16 16) u80 80),Z1512,Z1512⟩,(R (R Z2645 u116 116) u123 123),Z3739⟩,⟨⟨Z739,Z5715,Z739,Z739⟩,⟨(R u102 Z1755 102),(R (R Z7727 u52 52) u116 116),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u121 Z2974 121),Z5010⟩,⟨⟨Z1018,Z6800,Z1018,Z1018⟩,Z2117,Z3257,Z5135⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5380,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1351,(R (R Z7173 u16 16) u80 80),Z1351,Z1351⟩,(R (R Z2434 u103 103) u109 109),Z3528⟩,⟨⟨(R u91 Z555 91),(R (R Z5499 u86 86) u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1550 u86 86),(R (R Z7462 u16 16) u80 80),(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u102 Z2796 102),Z3811⟩,⟨⟨(R u65 Z859 65),Z5777,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u108 Z1846 108),Z7788,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z3105,Z5070⟩,⟨⟨(R u21 Z1097 21),(R (R Z6880 u52 52) u116 116),(R u21 Z1097 21),(R u21 Z1097 21)⟩,Z2170,Z3275,Z5165⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5193 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1151 21),(R (R Z6943 u16 16) u80 80),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u108 Z2267 108),Z3317⟩,⟨⟨(R u72 Z386 72),Z5417,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1422 91),(R (R Z7297 u16 16) u80 80),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R (R Z2537 u97 97) u117 117),Z3616⟩,⟨⟨(R Z665 u69 69),(R Z5568 u120 120),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1598 91),Z7525,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2868,Z3861⟩,⟨⟨(R Z934 u86 86),Z5850,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u102 (R u101 Z1941 101) 102),(R (R Z7845 u52 52) u116 116),(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,Z3182,(R Z5093 u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5283,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1196 u85 85),Z7003,(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2332,Z3382⟩,⟨⟨(R u65 Z441 65),(R Z5454 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7408 u16 16) u80 80),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,Z2592,Z3691⟩,⟨⟨Z703,Z5679,Z703,Z703⟩,⟨(R Z1658 u80 80),(R (R Z7663 u52 52) u116 116),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u121 Z2940 121),Z3885⟩,⟨⟨Z989,(R (R Z6764 u16 16) u80 80),Z989,Z989⟩,(R (R Z2035 u8 8) u38 38),Z3209,Z5112⟩⟩,⟨⟨⟨Z141,Z5354,Z141,Z141⟩,⟨(R Z1227 u8 8),(R (R Z7070 u16 16) u80 80),(R Z1227 u8 8),(R Z1227 u8 8)⟩,Z2388,Z3491⟩,⟨⟨Z509,(R Z5482 u86 86),Z509,Z509⟩,⟨Z1520,(R (R Z7443 u16 16) u80 80),Z1520,Z1520⟩,(R u37 Z2712 37),Z3754⟩,⟨⟨Z764,Z5736,Z764,Z764⟩,⟨Z1787,(R (R Z7755 u52 52) u116 116),Z1787,Z1787⟩,(R u121 Z2979 121),Z5040⟩,⟨⟨Z1029,Z6843,Z1029,Z1029⟩,(R Z2138 u44 44),(R Z3262 u123 123),Z5150⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5387,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1356 u89 89),(R (R Z7193 u16 16) u80 80),(R Z1356 u89 89),(R Z1356 u89 89)⟩,Z2443,Z3547⟩,⟨⟨Z565,(R (R Z5504 u86 86) u120 120),Z565,Z565⟩,⟨(R u27 Z1560 27),(R (R Z7466 u16 16) u80 80),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2811,Z3823⟩,⟨⟨Z883,Z5786,Z883,Z883⟩,⟨(R u108 Z1855 108),Z7795,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u57 Z3117 57),Z5076⟩,⟨⟨(R u21 Z1101 21),Z6895,(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u108 Z2197 108),Z3279,(R Z5174 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5180,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1107,(R (R Z6917 u16 16) u80 80),Z1107,Z1107⟩,Z2207,Z3284⟩,⟨⟨Z300,(R Z5399 u120 120),Z300,Z300⟩,⟨(R u91 Z1381 91),(R (R Z7200 u16 16) u80 80),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2469,Z3574⟩,⟨⟨(R u108 Z607 108),Z5526,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1571 27),(R (R Z7478 u16 16) u80 80),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2829,Z3830⟩,⟨⟨Z908,Z5808,Z908,Z908⟩,⟨(R u37 Z1885 37),(R (R Z7813 u52 52) u116 116),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R (R Z3155 u109 109) u117 117),Z5082⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5214 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1162 21),Z6953,(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u108 Z2274 108),Z3341⟩,⟨⟨(R u72 Z398 72),(R Z5429 u86 86),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u91 Z1427 91),(R (R Z7305 u16 16) u80 80),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2561,Z3635⟩,⟨⟨Z671,Z5579,Z671,Z671⟩,⟨Z1634,Z7552,Z1634,Z1634⟩,Z2879,Z3874⟩,⟨⟨(R u27 Z954 27),Z5868,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u37 Z1969 37),Z3188,(R (R Z5098 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5315 u86 86),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1203,Z7022,Z1203,Z1203⟩,Z2342,Z3432⟩,⟨⟨Z459,(R Z5467 u86 86),Z459,Z459⟩,⟨Z1504,(R (R Z7428 u16 16) u80 80),Z1504,Z1504⟩,(R (R Z2618 u52 52) u59 59),Z3708⟩,⟨⟨(R Z719 u80 80),(R Z5703 u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1712,(R (R Z7683 u52 52) u116 116),Z1712,Z1712⟩,(R u57 Z2948 57),Z4972⟩,⟨⟨Z1006,(R (R Z6784 u16 16) u80 80),Z1006,Z1006⟩,(R u57 Z2067 57),(R Z3234 u59 59),Z5125⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5363,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1249 u86 86) u120 120),(R (R Z7079 u16 16) u80 80),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,Z2406,Z3512⟩,⟨⟨(R u27 Z531 27),(R (R Z5490 u86 86) u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1529,(R (R Z7450 u16 16) u80 80),Z1529,Z1529⟩,Z2764,Z3780⟩,⟨⟨(R Z771 u80 80),Z5750,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7763 u52 52) u116 116),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R (R (R Z3073 u44 44) u52 52) u59 59),(R Z5058 u86 86)⟩,⟨⟨(R Z1041 u116 116),Z6869,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u108 Z2147 108),Z3268,Z5156⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5185,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1111,(R (R Z6935 u16 16) u80 80),Z1111,Z1111⟩,(R u108 Z2256 108),Z3303⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z5406,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7268 u52 52) u116 116),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R Z2485 u80 80),Z3591⟩,⟨⟨Z621,(R Z5547 u120 120),Z621,Z621⟩,⟨(R u91 Z1585 91),(R (R Z7482 u16 16) u80 80),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R (R Z2855 u103 103) u117 117) u120 120),Z3839⟩,⟨⟨Z924,Z5814,Z924,Z924⟩,⟨(R u102 (R u101 Z1934 101) 102),Z7835,(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,Z3172,Z5086⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5219 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1180,Z6979,Z1180,Z1180⟩,(R u37 Z2284 37),Z3359⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R Z5445 u86 86),(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R u21 Z1455 21),(R (R Z7373 u52 52) u116 116),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2577,Z3644⟩,⟨⟨Z680,Z5587,Z680,Z680⟩,⟨Z1645,(R (R Z7639 u52 52) u116 116),Z1645,Z1645⟩,(R u57 Z2924 57),Z3878⟩,⟨⟨(R u91 Z971 91),Z5872,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u37 Z1973 37),Z3198,Z5103⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5323 u86 86) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1210,Z7026,Z1210,Z1210⟩,(R Z2353 u38 38),Z3443⟩,⟨⟨Z497,(R Z5474 u86 86),Z497,Z497⟩,⟨Z1509,(R (R Z7432 u16 16) u80 80),Z1509,Z1509⟩,(R (R Z2641 u116 116) u123 123),Z3718⟩,⟨⟨Z724,Z5707,Z724,Z724⟩,⟨(R Z1735 u38 38),(R (R Z7708 u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u57 Z2953 57),Z4984⟩,⟨⟨(R Z1013 u52 52),(R (R Z6790 u16 16) u80 80),(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u121 Z2100 121),Z3246,Z5131⟩⟩,⟨⟨⟨(R u72 Z178 72),Z5375,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1344,(R (R Z7159 u52 52) u116 116),Z1344,Z1344⟩,(R (R Z2430 u103 103) u109 109),Z3521⟩,⟨⟨(R u91 Z548 91),(R (R Z5495 u86 86) u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1542,(R (R Z7455 u16 16) u80 80),Z1542,Z1542⟩,(R Z2776 u38 38),Z3789⟩,⟨⟨(R Z775 u80 80),(R Z5770 u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1822,Z7774,Z1822,Z1822⟩,(R u108 Z3094 108),Z5065⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z6874 u52 52) u116 116),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u108 Z2159 108),Z3272,Z5162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5190,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1121,(R (R Z6940 u16 16) u80 80),Z1121,Z1121⟩,(R u108 Z2262 108),(R Z3314 u120 120)⟩,⟨⟨(R u72 Z382 72),(R Z5414 u120 120),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u27 Z1402 27),(R (R Z7293 u16 16) u80 80),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u121 Z2516 121),Z3602⟩,⟨⟨(R Z642 u5 5),Z5557,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1592 91),(R (R Z7486 u16 16) u80 80),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2862,Z3858⟩,⟨⟨(R Z931 u86 86),(R Z5847 u120 120),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u102 (R u101 Z1938 101) 102),(R (R Z7839 u52 52) u116 116),(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,Z3178,(R Z5090 u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5233,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1184,Z6998,Z1184,Z1184⟩,Z2299,Z3376⟩,⟨⟨(R u1 Z411 1),(R Z5451 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1483,(R (R Z7405 u16 16) u80 80),Z1483,Z1483⟩,(R Z2589 u116 116),Z3670⟩,⟨⟨Z690,(R Z5676 u120 120),Z690,Z690⟩,⟨(R Z1655 u80 80),Z7649,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u121 Z2932 121),Z3882⟩,⟨⟨(R u91 Z980 91),Z6730,(R u91 Z980 91),(R u91 Z980 91)⟩,(R Z2032 u38 38),Z3206,Z5108⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5331,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1219,(R (R Z7032 u52 52) u116 116),Z1219,Z1219⟩,Z2382,Z3463⟩,⟨⟨Z506,(R Z5479 u86 86),Z506,Z506⟩,⟨Z1514,(R (R (R (R Z7440 u16 16) u52 52) u80 80) u116 116),Z1514,Z1514⟩,(R u37 Z2703 37),Z3742⟩,⟨⟨(R Z747 u16 16),Z5716,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1762 u97 97),(R (R Z7729 u52 52) u116 116),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u121 Z2976 121),Z5011⟩,⟨⟨Z1021,Z6819,Z1021,Z1021⟩,Z2122,(R Z3258 u123 123),Z5136⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5383,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1353,(R (R Z7190 u16 16) u80 80),Z1353,Z1353⟩,Z2435,Z3539⟩,⟨⟨(R u91 Z557 91),(R Z5500 u86 86),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1551 u86 86),(R (R Z7463 u16 16) u80 80),(R Z1551 u86 86),(R Z1551 u86 86)⟩,(R (R (R Z2801 u86 86) u117 117) u120 120),Z3813⟩,⟨⟨(R u65 Z866 65),(R Z5783 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1848,(R (R Z7791 u52 52) u116 116),Z1848,Z1848⟩,(R u57 Z3106 57),Z5072⟩,⟨⟨(R u21 Z1098 21),Z6881,(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R (R Z2191 u44 44) u59 59),Z3276,(R Z5168 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5204 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1152 21),(R (R Z6944 u16 16) u80 80),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u108 Z2268 108),Z3322⟩,⟨⟨(R u72 Z389 72),(R Z5421 u86 86),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u91 Z1423 91),(R (R Z7299 u16 16) u80 80),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2541,Z3619⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5569,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1606,(R (R Z7535 u52 52) u116 116),Z1606,Z1606⟩,Z2869,Z3862⟩,⟨⟨(R Z935 u86 86),Z5852,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u37 Z1959 37),Z7847,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z3183,(R Z5094 u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5305,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1197 u85 85),(R (R Z7005 u52 52) u116 116),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2335,Z3384⟩,⟨⟨(R u65 Z443 65),(R (R Z5460 u86 86) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1500,(R (R Z7410 u16 16) u80 80),Z1500,Z1500⟩,(R Z2593 u116 116),Z3692⟩,⟨⟨Z704,Z5695,Z704,Z704⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7674 u52 52) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z2942 121),Z3886⟩,⟨⟨Z992,Z6774,Z992,Z992⟩,(R (R Z2037 u8 8) u38 38),Z3210,Z5113⟩⟩,⟨⟨⟨Z161,Z5357,Z161,Z161⟩,⟨Z1232,(R (R Z7072 u16 16) u80 80),Z1232,Z1232⟩,Z2389,Z3495⟩,⟨⟨Z510,(R Z5485 u86 86),Z510,Z510⟩,⟨Z1521,(R (R Z7445 u16 16) u80 80),Z1521,Z1521⟩,(R u37 Z2714 37),Z3756⟩,⟨⟨Z765,Z5737,Z765,Z765⟩,⟨Z1788,Z7756,Z1788,Z1788⟩,(R u121 Z2980 121),(R Z5051 u120 120)⟩,⟨⟨Z1032,(R (R Z6844 u52 52) u116 116),Z1032,Z1032⟩,(R Z2140 u44 44),Z3264,Z5151⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z5388,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1357 u89 89),(R (R Z7196 u16 16) u80 80),(R Z1357 u89 89),(R Z1357 u89 89)⟩,Z2449,Z3550⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5505 u86 86) u120 120),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1564 27),(R (R Z7474 u16 16) u80 80),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2813,Z3824⟩,⟨⟨Z894,Z5787,Z894,Z894⟩,⟨(R u108 Z1859 108),(R (R Z7804 u52 52) u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z3118 57),Z5078⟩,⟨⟨(R u21 Z1102 21),(R (R Z6902 u16 16) u80 80),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u108 Z2198 108),Z3280,Z5175⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5181,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1108,(R (R Z6928 u52 52) u116 116),Z1108,Z1108⟩,(R Z2222 u123 123),Z3294⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z5400,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1387 91),(R (R Z7244 u52 52) u116 116),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u108 Z2472 108),Z3575⟩,⟨⟨(R u108 Z611 108),(R Z5528 u120 120),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1572 27),(R (R (R (R Z7479 u16 16) u52 52) u80 80) u116 116),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2830,Z3833⟩,⟨⟨Z911,(R Z5811 u120 120),Z911,Z911⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7814 u52 52) u116 116),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z3158,Z5083⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5215 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1164 21),(R (R Z6955 u52 52) u116 116),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u108 Z2275 108),Z3351⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R Z5431 u86 86),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u91 Z1428 91),(R (R Z7306 u16 16) u80 80),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2563 u52 52),Z3637⟩,⟨⟨Z676,(R Z5582 u120 120),Z676,Z676⟩,⟨Z1636,Z7554,Z1636,Z1636⟩,(R Z2881 u52 52),Z3875⟩,⟨⟨(R u91 Z964 91),(R Z5869 u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u37 Z1970 37),Z3193,(R Z5099 u86 86)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5317 u86 86),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1205,(R (R Z7023 u52 52) u116 116),Z1205,Z1205⟩,Z2345,Z3437⟩,⟨⟨Z463,(R (R Z5469 u86 86) u120 120),Z463,Z463⟩,⟨Z1505,(R (R Z7429 u16 16) u80 80),Z1505,Z1505⟩,(R (R Z2619 u52 52) u59 59),Z3710⟩,⟨⟨(R Z720 u80 80),(R Z5704 u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1726,(R (R Z7684 u52 52) u116 116),Z1726,Z1726⟩,(R u57 Z2949 57),Z4976⟩,⟨⟨Z1010,(R (R Z6787 u16 16) u80 80),Z1010,Z1010⟩,(R u57 Z2070 57),(R Z3236 u59 59),Z5127⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z5369 u120 120),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1307,Z7089,Z1307,Z1307⟩,Z2418,Z3514⟩,⟨⟨(R u91 Z541 91),(R Z5491 u86 86),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1530,(R (R Z7451 u16 16) u80 80),Z1530,Z1530⟩,Z2766,Z3783⟩,⟨⟨(R Z772 u80 80),Z5754,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7764 u52 52) u116 116),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R (R Z3074 u52 52) u59 59),Z5059⟩,⟨⟨(R u21 Z1044 21),(R (R Z6870 u52 52) u116 116),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2152,Z3269,Z5158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5187 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1112,(R (R Z6936 u16 16) u80 80),Z1112,Z1112⟩,(R u108 Z2258 108),Z3306⟩,⟨⟨(R u72 Z334 72),Z5410,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1395 27),Z7271,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2488,Z3593⟩,⟨⟨Z628,Z5549,Z628,Z628⟩,⟨(R u91 Z1586 91),(R (R (R (R Z7483 u16 16) u52 52) u80 80) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R (R Z2856 u103 103) u117 117) u120 120),Z3840⟩,⟨⟨Z925,Z5815,Z925,Z925⟩,⟨(R u102 (R u101 Z1935 101) 102),Z7836,(R u102 (R u101 Z1935 101) 102),(R u102 (R u101 Z1935 101) 102)⟩,Z3173,Z5087⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5220 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1181,Z6986,Z1181,Z1181⟩,(R u37 Z2285 37),Z3372⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R Z5446 u86 86),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u21 Z1456 21),(R (R Z7388 u52 52) u116 116),(R u21 Z1456 21),(R u21 Z1456 21)⟩,Z2585,Z3645⟩,⟨⟨Z681,Z5596,Z681,Z681⟩,⟨Z1647,Z7640,Z1647,Z1647⟩,(R u57 Z2926 57),Z3879⟩,⟨⟨(R u91 Z973 91),(R (R Z6716 u16 16) u80 80),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u37 Z1974 37),Z3199,Z5105⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5324 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1212,(R (R Z7027 u52 52) u116 116),Z1212,Z1212⟩,(R Z2354 u38 38),Z3449⟩,⟨⟨Z499,(R Z5475 u86 86),Z499,Z499⟩,⟨Z1510,(R (R Z7434 u16 16) u80 80),Z1510,Z1510⟩,(R (R Z2642 u116 116) u123 123),Z3719⟩,⟨⟨Z737,Z5710,Z737,Z737⟩,⟨(R Z1737 u38 38),(R (R Z7719 u52 52) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u57 Z2954 57),Z4988⟩,⟨⟨(R Z1014 u52 52),(R (R Z6791 u16 16) u80 80),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u121 Z2106 121),Z3251,Z5132⟩⟩,⟨⟨⟨Z182,(R Z5378 u120 120),Z182,Z182⟩,⟨Z1347,Z7165,Z1347,Z1347⟩,(R (R Z2432 u103 103) u109 109),Z3524⟩,⟨⟨(R u91 Z550 91),(R Z5496 u86 86),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1545,(R (R (R (R Z7457 u16 16) u52 52) u80 80) u116 116),Z1545,Z1545⟩,(R Z2777 u38 38),Z3792⟩,⟨⟨Z830,Z5771,Z830,Z830⟩,⟨Z1825,Z7775,Z1825,Z1825⟩,(R u108 Z3097 108),Z5066⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z6877,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,Z2163,Z3273,Z5163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5191,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1148,(R (R Z6941 u16 16) u80 80),Z1148,Z1148⟩,(R u108 Z2264 108),(R Z3315 u120 120)⟩,⟨⟨(R u72 Z383 72),Z5415,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u27 Z1403 27),(R (R Z7295 u16 16) u80 80),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u121 Z2523 121),Z3603⟩,⟨⟨(R Z643 u5 5),(R Z5562 u120 120),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1596 91),(R (R Z7487 u16 16) u80 80),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2863,Z3859⟩,⟨⟨(R Z932 u86 86),(R Z5848 u120 120),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u102 (R u101 Z1939 101) 102),Z7841,(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,Z3180,(R Z5091 u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5281 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1194,Z6999,Z1194,Z1194⟩,Z2329,Z3378⟩,⟨⟨(R u65 Z434 65),(R Z5452 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7406 u16 16) u80 80),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,(R Z2590 u116 116),Z3689⟩,⟨⟨Z691,Z5677,Z691,Z691⟩,⟨(R Z1656 u80 80),(R (R Z7656 u52 52) u116 116),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u121 Z2933 121),Z3883⟩,⟨⟨(R u91 Z982 91),(R (R Z6749 u16 16) u80 80),(R u91 Z982 91),(R u91 Z982 91)⟩,(R (R Z2033 u8 8) u38 38),Z3207,Z5109⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5336 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1224 u8 8),(R (R Z7033 u52 52) u116 116),(R Z1224 u8 8),(R Z1224 u8 8)⟩,Z2383,Z3465⟩,⟨⟨Z507,(R Z5480 u86 86),Z507,Z507⟩,⟨Z1517,(R (R Z7441 u16 16) u80 80),Z1517,Z1517⟩,(R u37 Z2708 37),Z3746⟩,⟨⟨Z761,(R Z5734 u120 120),Z761,Z761⟩,⟨Z1765,(R (R Z7744 u52 52) u116 116),Z1765,Z1765⟩,(R u121 Z2977 121),(R Z5038 u120 120)⟩,⟨⟨Z1026,(R (R Z6825 u52 52) u116 116),Z1026,Z1026⟩,Z2134,(R Z3259 u123 123),Z5137⟩⟩,⟨⟨⟨Z191,Z5385,Z191,Z191⟩,⟨(R Z1354 u89 89),(R (R Z7191 u16 16) u80 80),(R Z1354 u89 89),(R Z1354 u89 89)⟩,Z2437,Z3540⟩,⟨⟨(R u91 Z558 91),(R Z5501 u86 86),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1552 u86 86),(R (R (R (R Z7464 u16 16) u52 52) u80 80) u116 116),(R Z1552 u86 86),(R Z1552 u86 86)⟩,Z2806,Z3816⟩,⟨⟨(R u65 Z872 65),(R Z5784 u120 120),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u108 Z1849 108),(R (R Z7792 u52 52) u116 116),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u57 Z3111 57),(R Z5073 u86 86)⟩,⟨⟨(R u21 Z1099 21),Z6883,(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R (R Z2193 u44 44) u59 59),Z3277,Z5171⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5205,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1158,(R (R Z6945 u16 16) u80 80),Z1158,Z1158⟩,(R u108 Z2269 108),Z3326⟩,⟨⟨(R u72 Z391 72),(R Z5422 u86 86),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u91 Z1424 91),(R (R Z7301 u16 16) u80 80),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2547,Z3620⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5570,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1621,Z7540,Z1621,Z1621⟩,Z2873,Z3866⟩,⟨⟨Z936,Z5860,Z936,Z936⟩,⟨(R u37 Z1960 37),(R (R Z7849 u52 52) u116 116),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z3184,(R Z5095 u86 86)⟩⟩,⟨⟨⟨Z88,(R Z5307 u120 120),Z88,Z88⟩,⟨(R Z1198 u85 85),(R (R Z7012 u52 52) u116 116),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2336,Z3385⟩,⟨⟨(R u65 Z447 65),(R Z5461 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1501,(R (R Z7424 u16 16) u80 80),Z1501,Z1501⟩,Z2594,Z3694⟩,⟨⟨Z705,Z5699,Z705,Z705⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7675,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z4355 u86 86) u120 120)⟩,⟨⟨Z995,(R (R Z6781 u16 16) u80 80),Z995,Z995⟩,(R u102 (R u72 Z2050 72) 102),Z3211,Z5114⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5359 u120 120),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u72 Z1233 72),(R (R Z7076 u16 16) u80 80),(R u72 Z1233 72),(R u72 Z1233 72)⟩,Z2392,Z3508⟩,⟨⟨Z511,(R Z5486 u86 86),Z511,Z511⟩,⟨Z1524,(R (R Z7447 u16 16) u80 80),Z1524,Z1524⟩,(R u37 (R u21 Z2716 21) 37),Z3763⟩,⟨⟨Z766,(R Z5747 u120 120),Z766,Z766⟩,⟨Z1799,Z7758,Z1799,Z1799⟩,(R u121 Z2981 121),(R Z5052 u120 120)⟩,⟨⟨Z1036,Z6846,Z1036,Z1036⟩,(R Z2141 u44 44),Z3265,(R Z5153 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z5389,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7197 u16 16) u80 80),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u108 Z2462 108),Z3566⟩,⟨⟨(R u108 Z595 108),(R Z5506 u86 86),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1565 27),(R (R (R (R Z7475 u16 16) u52 52) u80 80) u116 116),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2815,Z3825⟩,⟨⟨Z896,Z5788,Z896,Z896⟩,⟨(R Z1867 u116 116),Z7807,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u121 Z3132 121),Z5079⟩,⟨⟨(R u21 Z1103 21),Z6905,(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u108 Z2201 108),Z3281,Z5176⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19510 ok19510)
