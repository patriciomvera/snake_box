import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s36844 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140204578824383) (lf 882790194058133530) (lf 57349)) (node (lf 122606352326811) (lf 1026927928699289640) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570860077) (lf 9298059835337991585850) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701855) (lf 999873890375745544) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 13490266249) (lf 3326223) (lf 96761721258020) (lf 13490266249)) (node (lf 1368103) (lf 1117002671837872200) (lf 1368103) (lf 1368103)) (node (lf 35738222010401) (lf 1112510063635562508) (lf 35738222010401) (lf 35738222010401)) (node (lf 131407277777063) (lf 8560081960708442816524) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 86321931657349) (lf 3293509) (lf 8560172059089269456956) (lf 86321931657349)) (node (lf 103915728511117) (lf 9371702679952213475356) (lf 103915728511117) (lf 103915728511117)) (node (lf 15570903236) (lf 12616958003) (lf 15570903236) (lf 15570903236)) (node (lf 8523735087) (lf 8191147080333092323342) (lf 8523735087) (lf 8523735087))) (node (node (lf 981886983818403986) (lf 3187075) (lf 140753461313646) (lf 981886983818403986)) (node (lf 516153) (lf 7084333437505344225310) (lf 516153) (lf 516153)) (node (lf 134705007206549) (lf 8190993954647226564616) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298276040562678857908) (lf 792714903646765076) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1335443) (lf 70927023611969) (lf 127553684439066) (lf 1335443)) (node (lf 53330676293663) (lf 1135014320024813612) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557187741) (lf 9150620998433449492552) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843297) (lf 8560289124092278980616) (lf 1843297) (lf 1843297))) (node (node (lf 9961593097067773902854) (lf 3326235) (lf 130849266253860) (lf 9961593097067773902854)) (node (lf 26940786663433) (lf 1135030264486920288) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197728433) (lf 882803943187972116) (lf 141300197728433) (lf 141300197728433)) (node (lf 57731273269289) (lf 990868890010124300) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 5838675991) (lf 3375445) (lf 1044942872669372484) (lf 5838675991)) (node (lf 131404458762415) (lf 9297942725255005323292) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925325) (lf 1071964475467087940) (lf 1925325) (lf 1925325)) (node (lf 1056873) (lf 1071934784022298638) (lf 1056873) (lf 1056873))) (node (node (lf 33537319477261) (lf 878300893584719896) (lf 33537319477261) (lf 33537319477261)) (node (lf 1368215) (lf 8265042157312772997160) (lf 1368215) (lf 1368215)) (node (lf 135254830145686) (lf 693629114774667272) (lf 135254830145686) (lf 135254830145686)) (node (lf 141303956185273) (lf 9932685332) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 13221568645) (lf 141304358772929) (lf 7231916398394055458848) (lf 13221568645)) (node (lf 12953329823) (lf 900827139937992756) (lf 12953329823) (lf 12953329823)) (node (lf 139100905971869) (lf 806225706286743560) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345474209) (lf 666609716033650700) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 792721504878035080) (lf 3457321) (lf 1153049056546455588) (lf 792721504878035080)) (node (lf 128104984289417) (lf 6346391613663047041048) (lf 128104984289417) (lf 128104984289417)) (node (lf 1728707) (lf 98416626106394) (lf 1728707) (lf 1728707)) (node (lf 128108608430249) (lf 666610815545278478) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 31338296188949) (lf 3342685) (lf 9445804930211334963268) (lf 31338296188949)) (node (lf 4362477609) (lf 8486403079600620503068) (lf 4362477609) (lf 4362477609)) (node (lf 7449731143) (lf 127555362160720) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 693635708891643924) (lf 2007251) (lf 2007251))) (node (node (lf 121508719730843) (lf 878307490923020316) (lf 121508719730843) (lf 121508719730843)) (node (lf 12416622761) (lf 8412616112101741101100) (lf 12416622761) (lf 12416622761)) (node (lf 16846119067) (lf 74772159692808) (lf 16846119067) (lf 16846119067)) (node (lf 9372081034554964132026) (lf 8560280123490093989908) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 747680011046158471) (lf 3547567) (lf 990879885126402080) (lf 747680011046158471)) (node (lf 1368227) (lf 1135014320964337722) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 1071955126732570632) (lf 4228243487) (lf 4228243487)) (node (lf 7852564549) (lf 720652911562194956) (lf 7852564549) (lf 7852564549))) (node (node (lf 14161240211) (lf 3359035) (lf 990888681219424304) (lf 14161240211)) (node (lf 128655344107682) (lf 7379409283991684235292) (lf 128655344107682) (lf 128655344107682)) (node (lf 98531217785703672605851654) (lf 16576544804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846282987) (lf 9445453619753585475598) (lf 16846282987) (lf 16846282987))) (node (node (lf 828750302635278484) (lf 3309933) (lf 15570108496) (lf 828750302635278484)) (node (lf 1466531) (lf 9298185919634883772444) (lf 1466531) (lf 1466531)) (node (lf 8043744303020015894674) (lf 630578717038575624) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566565) (lf 8191075026037589147668) (lf 8389566565) (lf 8389566565))) (node (node (lf 8117414157133615890572) (lf 954870333990141982) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 138001528627387) (lf 9150620983040286703660) (lf 138001528627387) (lf 138001528627387)) (node (lf 123709890928845) (lf 103363220307976) (lf 123709890928845) (lf 123709890928845)) (node (lf 139104664395965) (lf 10335059994) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 286727) (lf 9445881518900173848766) (lf 8560172040397571784730) (lf 286727)) (node (lf 7010483411371519295630) (lf 878297596391964716) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723839311925) (lf 9298276008120105762874) (lf 68723839311925) (lf 68723839311925)) (node (lf 105784551419033653416149022) (lf 999873890375827464) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 122891) (lf 3227925) (lf 1071953475719790628) (lf 122891)) (node (lf 11342766243) (lf 1026937276360065108) (lf 11342766243) (lf 11342766243)) (node (lf 70922862469153) (lf 1153019920293822476) (lf 70922862469153) (lf 70922862469153)) (node (lf 1108013067185963174) (lf 8117414146134136815628) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 117108257235077) (lf 3227975) (lf 1071960072789737532) (lf 117108257235077)) (node (lf 34637904994319) (lf 8264916049926136627228) (lf 34637904994319) (lf 34637904994319)) (node (lf 15570903176) (lf 990895284127760444) (lf 15570903176) (lf 15570903176)) (node (lf 1144045712696983758) (lf 8560136005003482988558) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 18143888236557) (lf 3539325) (lf 8781695136252470034526) (lf 18143888236557)) (node (lf 93696104730989123072213014) (lf 9298194927933650157598) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1098999269653364884) (lf 5903624711100845686792) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 974935) (lf 8560081965106489327636) (lf 974935) (lf 974935)))) (node (node (node (lf 872488965) (lf 8658067553) (lf 8560289133987883630618) (lf 872488965)) (node (lf 53330676293657) (lf 878307492130979886) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021045) (lf 9298194957620464107604) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332689952801) (lf 639588115316588556) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 11745353871) (lf 3277089) (lf 122052099571748) (lf 11745353871)) (node (lf 57727649128485) (lf 1135032463510175844) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197630113) (lf 81371846983700) (lf 141300197630113) (lf 141300197630113)) (node (lf 66527500738633) (lf 122055186694156) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10268893319) (lf 3359063) (lf 1044942872669454404) (lf 10268893319)) (node (lf 16040452239) (lf 7896044218846057807900) (lf 16040452239) (lf 16040452239)) (node (lf 1794243) (lf 1466438) (lf 1794243) (lf 1794243)) (node (lf 1056817) (lf 1044913185855504398) (lf 1056817) (lf 1056817))) (node (node (lf 51129237020685) (lf 954870333587488792) (lf 51129237020685) (lf 51129237020685)) (node (lf 1515577) (lf 9371846801737359360040) (lf 1515577) (lf 1515577)) (node (lf 8255152219) (lf 8559982879317617229832) (lf 8255152219) (lf 8255152219)) (node (lf 1153058410315186360) (lf 1153002877057810452) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 882786900221427845) (lf 141303956119745) (lf 103364830920736) (lf 882786900221427845)) (node (lf 12953329821) (lf 1035935128759353396) (lf 12953329821) (lf 12953329821)) (node (lf 9298023808194401697948) (lf 98415417786376) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140752589652128) (lf 8559955859918876213260) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 96767761825928) (lf 3457327) (lf 103365904662576) (lf 96767761825928)) (node (lf 1044931881915957384) (lf 9150341748868272947224) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 11953940565910847266882) (lf 16577151002) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 136904835670185) (lf 693632410356760590) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10330428900450345598996) (lf 3342687) (lf 130849266335814) (lf 10330428900450345598996)) (node (lf 12953460911) (lf 8265096193911231774748) (lf 12953460911) (lf 12953460911)) (node (lf 7449731087) (lf 14765416540) (lf 7449731087) (lf 7449731087)) (node (lf 2056419) (lf 693635711173345300) (lf 2056419) (lf 2056419))) (node (node (lf 103914654638221) (lf 1008913529384468508) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526425) (lf 8412670155297269645356) (lf 12953526425) (lf 12953526425)) (node (lf 53332555767837) (lf 1071931485487136776) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067549) (lf 720660605190799386) (lf 8658067549) (lf 8658067549)))) (node (node (node (lf 9740205143286557491204) (lf 3227913) (lf 1153009474127659040) (lf 9740205143286557491204)) (node (lf 29139809902627) (lf 963877535526600768) (lf 29139809902627) (lf 29139809902627)) (node (lf 12953575599) (lf 1112470481216372748) (lf 12953575599) (lf 12953575599)) (node (lf 128108474425541) (lf 8560009903114404757516) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 29139004497941) (lf 3309885) (lf 120958090969136) (lf 29139004497941)) (node (lf 26941055082509) (lf 9150296715071022415900) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453701) (lf 2023460) (lf 44535120453701) (lf 44535120453701)) (node (lf 876645) (lf 78070023487502) (lf 876645) (lf 876645))) (node (node (lf 1269787) (lf 3482023) (lf 1153042459476590672) (lf 1269787)) (node (lf 31339638464533) (lf 9298275991627431346204) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327672045637) (lf 76974940848136) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852564533) (lf 792714901499183124) (lf 7852564533) (lf 7852564533))) (node (node (lf 52229017165851) (lf 1116999920575774750) (lf 52229017165851) (lf 52229017165851)) (node (lf 12819325083) (lf 7822320302841473335342) (lf 12819325083) (lf 12819325083)) (node (lf 139103053717661) (lf 8781496930589865377800) (lf 139103053717661) (lf 139103053717661)) (node (lf 1139548161054572732) (lf 1071941381091786778) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658083965) (lf 10335420442) (lf 77978150488493595035746308)) (node (lf 8191210140627843072142) (lf 878307491996762156) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570810925) (lf 9298167925027583557696) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862815) (lf 122054918258696) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1206988890263601156) (lf 3408153) (lf 990895278289027108) (lf 1206988890263601156)) (node (lf 11745419427) (lf 1144030866671910996) (lf 11745419427) (lf 11745419427)) (node (lf 96718788228421268019740704) (lf 135799215783950) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66527500755045) (lf 8117450174931155845132) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 6641530511650192507012) (lf 3195211) (lf 127555966140476) (lf 6641530511650192507012)) (node (lf 11142328850567662002214) (lf 9297933718055750565916) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 647179) (lf 107764152664132) (lf 647179) (lf 647179)) (node (lf 1144045712428351662) (lf 8560172033800502018062) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 33537051025429) (lf 3441023) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515671) (lf 8412490009113151242280) (lf 1515671) (lf 1515671)) (node (lf 1761367) (lf 666607517010395144) (lf 1761367) (lf 1761367)) (node (lf 2023639) (lf 103364025614356) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1409392645) (lf 8658034753) (lf 882793492458536992) (lf 1409392645)) (node (lf 10625756967207516225560) (lf 1008913530592428078) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115557138605) (lf 9298185957018279116896) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010313249) (lf 8190993956846249820172) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 11879440525) (lf 3178789) (lf 14764703780) (lf 11879440525)) (node (lf 57727649128457) (lf 1144040762276560998) (lf 57727649128457) (lf 57727649128457)) (node (lf 9445602264933595480224) (lf 990890334245060628) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8121032745) (lf 8560280119092047478796) (lf 8121032745) (lf 8121032745))) (node (node (lf 10671546503) (lf 3490135) (lf 127556503011396) (lf 10671546503)) (node (lf 1450033) (lf 9297996768450533867548) (lf 1450033) (lf 1450033)) (node (lf 14832738501) (lf 122057803939910) (lf 14832738501) (lf 14832738501)) (node (lf 958547) (lf 122055320911886) (lf 958547) (lf 958547))) (node (node (lf 88521223397517) (lf 1116999920173121560) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120639541) (lf 8486529186987256873000) (lf 8120639541) (lf 8120639541)) (node (lf 14967087323) (lf 720650712538939400) (lf 14967087323) (lf 14967087323)) (node (lf 8523833403) (lf 1044916484390387732) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1543626759) (lf 1157564759124213952) (lf 107762877497376) (lf 1543626759)) (node (lf 15100813465) (lf 878307492936286266) (lf 15100813465) (lf 15100813465)) (node (lf 1564735) (lf 98415418064904) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 7231817308207136849932) (lf 15369789603) (lf 15369789603))) (node (node (lf 1812111379) (lf 3424565) (lf 8117450194722365145136) (lf 1812111379)) (node (lf 11745468579) (lf 9150395792063801491480) (lf 11745468579) (lf 11745468579)) (node (lf 8412670172896167502018) (lf 882793492458659872) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9150634525732254580904) (lf 84671925010446) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 84122774184073) (lf 3359079) (lf 15570108486) (lf 84122774184073)) (node (lf 12953460905) (lf 9371900838335818137628) (lf 12953460905) (lf 12953460905)) (node (lf 130856783569038) (lf 15972810803) (lf 130856783569038) (lf 130856783569038)) (node (lf 1859763) (lf 8191048004439824875540) (lf 1859763) (lf 1859763))) (node (node (lf 121506572181645) (lf 1135014318951071772) (lf 121506572181645) (lf 121506572181645)) (node (lf 16711622809) (lf 9371900847131911159852) (lf 16711622809) (lf 16711622809)) (node (lf 12839366271999406669852) (lf 792708306576998408) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389369917) (lf 720660608143589402) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 9740205152083657170948) (lf 3244301) (lf 130852622024736) (lf 9740205152083657170948)) (node (lf 55528357437477) (lf 1116999922857476160) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325087) (lf 882803942651101196) (lf 12819325087) (lf 12819325087)) (node (lf 127558718603460) (lf 9395535884) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 83417800140907063963435012) (lf 3440961) (lf 140749300564016) (lf 83417800140907063963435012)) (node (lf 3288702989) (lf 6420223628153316507676) (lf 3288702989) (lf 3288702989)) (node (lf 44535120453641) (lf 1112496871911751728) (lf 44535120453641) (lf 44535120453641)) (node (lf 1024101) (lf 999877188910350350) (lf 1024101) (lf 1024101))) (node (node (lf 85232590831888008332066826) (lf 3252619) (lf 122060555403356) (lf 85232590831888008332066826)) (node (lf 93091568007182266614972436) (lf 7084306415907579953182) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12544308438262509879316) (lf 9445363544462503018504) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712114389) (lf 81369229459476) (lf 16712114389) (lf 16712114389))) (node (node (lf 17044242358287) (lf 878297596123529256) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548349) (lf 9150485876150976970798) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811278492) (lf 8117450172732132589576) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 115457138711704186634616894) (lf 96767358402586) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1597573) (lf 70927023808609) (lf 1071941381092147226) (lf 1597573)) (node (lf 35736342749213) (lf 1008913530458210348) (lf 35736342749213) (lf 35736342749213)) (node (lf 95509714816837451367415836) (lf 9150548940839411433544) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9371954918371161194654) (lf 8191345235418162102280) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 11611119757) (lf 3522841) (lf 999906875724562468) (lf 11611119757)) (node (lf 15503515783) (lf 1135024766928781398) (lf 15503515783) (lf 15503515783)) (node (lf 141300197744817) (lf 9529876494) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047274569) (lf 990868890010042380) (lf 7047274569) (lf 7047274569))) (node (node (lf 7822230220957683957892) (lf 3211601) (lf 107757508804676) (lf 7822230220957683957892)) (node (lf 12819243183) (lf 7895990175650529263644) (lf 12819243183) (lf 12819243183)) (node (lf 12175328519692063621130) (lf 1112510067393658948) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 909393) (lf 9530032142) (lf 909393) (lf 909393))) (node (node (lf 51131384569883) (lf 878287699444989976) (lf 51131384569883) (lf 51131384569883)) (node (lf 1466519) (lf 9297996775047603634216) (lf 1466519) (lf 1466519)) (node (lf 12618104419007622332438) (lf 6493947543058389352456) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13872528070710259515448) (lf 107762072190996) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 4630683653) (lf 141304359002337) (lf 990879885126041632) (lf 4630683653)) (node (lf 123705863954589) (lf 1135014320159031342) (lf 123705863954589) (lf 123705863954589)) (node (lf 139101174472877) (lf 630578718045208584) (lf 139101174472877) (lf 139101174472877)) (node (lf 12987084341976316379168) (lf 666609713080860684) (lf 12987084341976316379168) (lf 12987084341976316379168))) (node (node (lf 10805682313) (lf 3326245) (lf 17180917796) (lf 10805682313)) (node (lf 89464347826474012186542088) (lf 5829873772398985314328) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 581699) (lf 846775146571595802) (lf 581699) (lf 581699)) (node (lf 128108608659657) (lf 666610812592488462) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1253401) (lf 3195229) (lf 9445723865418042146884) (lf 1253401)) (node (lf 3288719401) (lf 9298023790048298139676) (lf 3288719401) (lf 3288719401)) (node (lf 5436465223) (lf 974928) (lf 5436465223) (lf 5436465223)) (node (lf 111830139851395718072385586) (lf 8560280120191559106574) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103914386186389) (lf 878296495806578716) (lf 103914386186389) (lf 103914386186389)) (node (lf 3825541145) (lf 9372080988917983051816) (lf 3825541145) (lf 3825541145)) (node (lf 14967070931) (lf 8781370829800298774536) (lf 14967070931) (lf 14967070931)) (node (lf 16980599003) (lf 122055723565076) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 10134560903) (lf 3195139) (lf 9445615759235775758368) (lf 10134560903)) (node (lf 1335331) (lf 1008913531397734458) (lf 1335331) (lf 1335331)) (node (lf 8523358271) (lf 16577003528) (lf 8523358271) (lf 8523358271)) (node (lf 6778806341) (lf 8559982881516640485388) (lf 6778806341) (lf 6778806341))) (node (node (lf 10134659219) (lf 3359031) (lf 11811733552) (lf 10134659219)) (node (lf 15772115117) (lf 6420178592157042720796) (lf 15772115117) (lf 15772115117)) (node (lf 8412670172895966150788) (lf 107764152565796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 909419) (lf 720654011073822734) (lf 909419) (lf 909419))) (node (node (lf 101715094446217) (lf 3506535) (lf 1071984262045827142) (lf 101715094446217)) (node (lf 417827) (lf 9298167905236374257692) (lf 417827) (lf 417827)) (node (lf 5704933395) (lf 999920075568562268) (lf 5704933395) (lf 5704933395)) (node (lf 8389599349) (lf 720657308937617428) (lf 8389599349) (lf 8389599349))) (node (node (lf 8117288054694580748428) (lf 878300893987373086) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 94905178124558541550665754) (lf 9371954890327439704108) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890978005) (lf 8560081958509419560968) (lf 123709890978005) (lf 123709890978005)) (node (lf 139105067049149) (lf 792718200034066458) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 110512261111943) (lf 3162383) (lf 9445732852826087604256) (lf 110512261111943)) (node (lf 88255274414894044227608610) (lf 963880284506996808) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325151) (lf 12013633548) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 1152998479011020812) (lf 1892455) (lf 1892455))) (node (node (lf 83418980840616371656237060) (lf 3178821) (lf 8560289146082511536176) (lf 83418980840616371656237060)) (node (lf 4094009357) (lf 8412471988117571960860) (lf 4094009357) (lf 4094009357)) (node (lf 57729259970569) (lf 999895880608145456) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 7231916388498450808846) (lf 1957999) (lf 1957999))) (node (node (lf 102815008792731) (lf 3449251) (lf 127558247841886) (lf 102815008792731)) (node (lf 1098981675520925874) (lf 7895981169550786134046) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 121510330785941) (lf 639585918575034376) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549813) (lf 1044916484390027284) (lf 16980549813) (lf 16980549813))) (node (node (lf 52231030431759) (lf 900827139132686376) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723839311931) (lf 8412553066105004310580) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690034775) (lf 9445615746041636225032) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304358985919) (lf 7231970438291049119770) (lf 141304358985919) (lf 141304358985919)))))) (node (node (node (node (node (lf 155653) (lf 140203773386943) (lf 882790194729222170) (lf 155653)) (node (lf 88521357582479) (lf 1035935127954047016) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860061) (lf 9298113878533520130106) (lf 68723570860061) (lf 68723570860061)) (node (lf 52232909938719) (lf 1071931485487415304) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 110512261243017) (lf 3358995) (lf 11811553316) (lf 110512261243017)) (node (lf 3154452519) (lf 1135017070347386952) (lf 3154452519) (lf 3154452519)) (node (lf 35738221944865) (lf 999897532962947084) (lf 35738221944865) (lf 35738221944865)) (node (lf 131407143526567) (lf 7231970430594467725324) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 99516339658901) (lf 3342661) (lf 9445615774628938547260) (lf 99516339658901)) (node (lf 103365905588364) (lf 6420241642551826022428) (lf 103365905588364) (lf 103365905588364)) (node (lf 13490487432) (lf 12617932860) (lf 13490487432) (lf 13490487432)) (node (lf 61030076833839) (lf 8560081961807954444302) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 981886983952621714) (lf 3219847) (lf 8560289170271767347292) (lf 981886983952621714)) (node (lf 466983) (lf 7379481342685233922078) (lf 466983) (lf 466983)) (node (lf 134704470204565) (lf 8559928836122088685576) (lf 134704470204565) (lf 134704470204565)) (node (lf 991351) (lf 96766955749396) (lf 991351) (lf 991351)))) (node (node (node (lf 1597587) (lf 8658067577) (lf 130852219371546) (lf 1597587)) (node (lf 35736342732825) (lf 1144021519279570988) (lf 35736342732825) (lf 35736342732825)) (node (lf 139101174472891) (lf 9372081006510169096264) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332690051153) (lf 8781650052977196253192) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 9961593105863866925062) (lf 3440927) (lf 140746078863396) (lf 9961593105863866925062)) (node (lf 57727112241161) (lf 1144037463741677664) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197728417) (lf 1112496870032703508) (lf 141300197728417) (lf 141300197728417)) (node (lf 8121032805) (lf 1044912086343876620) (lf 8121032805) (lf 8121032805))) (node (node (lf 5838725143) (lf 3391829) (lf 13153992772) (lf 5838725143)) (node (lf 131403519221903) (lf 9371729701549977747484) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695939) (lf 1112519962998456388) (lf 1695939) (lf 1695939)) (node (lf 860241) (lf 1152999578522927118) (lf 860241) (lf 860241))) (node (node (lf 51129505521677) (lf 878304192119652376) (lf 51129505521677) (lf 51129505521677)) (node (lf 2023591) (lf 8412616109902717845544) (lf 2023591) (lf 2023591)) (node (lf 1794139) (lf 84671522357256) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360888) (lf 999880487445512212) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 10000375941) (lf 141304224751841) (lf 792721500716531744) (lf 10000375941)) (node (lf 15100813471) (lf 954870335466537012) (lf 15100813471) (lf 15100813471)) (node (lf 139100905906333) (lf 693629112828510216) (lf 139100905906333) (lf 139100905906333)) (node (lf 123709958095008) (lf 81373255860236) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 87970460827784) (lf 3522857) (lf 1153052355081388068) (lf 87970460827784)) (node (lf 128105521160329) (lf 6641539518842936737816) (lf 128105521160329) (lf 128105521160329)) (node (lf 1859779) (lf 10335182874) (lf 1859779) (lf 1859779)) (node (lf 136904835899593) (lf 81373390077966) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 31337759285257) (lf 3162463) (lf 655430) (lf 31337759285257)) (node (lf 11879702701) (lf 9150485866255372320796) (lf 11879702701) (lf 11879702701)) (node (lf 5302181903) (lf 130853897093200) (lf 5302181903) (lf 5302181903)) (node (lf 2007219) (lf 6493947549655459119124) (lf 2007219) (lf 2007219))) (node (node (lf 88521223348365) (lf 900827138327379996) (lf 88521223348365) (lf 88521223348365)) (node (lf 12416622745) (lf 9150485875051465343020) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 9127100424) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 8781641052375011262484) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1122313) (lf 3383707) (lf 999887084515360800) (lf 1122313)) (node (lf 15235080355) (lf 1144021520219095098) (lf 15235080355) (lf 15235080355)) (node (lf 8523341871) (lf 1071931486091722760) (lf 8523341871) (lf 8523341871)) (node (lf 7852564517) (lf 87970325725196) (lf 7852564517) (lf 7852564517))) (node (node (lf 7748434236364146507923) (lf 3391803) (lf 999895880608383024) (lf 7748434236364146507923)) (node (lf 128655344124066) (lf 7822131141761518780444) (lf 128655344124066) (lf 128655344124066)) (node (lf 98531217821732469624815622) (lf 417828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958123) (lf 792711602964299790) (lf 1958123) (lf 1958123))) (node (node (lf 828746454143238280) (lf 3285391) (lf 15972810832) (lf 828746454143238280)) (node (lf 1466515) (lf 9371972895929856196636) (lf 1466515) (lf 1466515)) (node (lf 1744981) (lf 7231754255613330292744) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 8560009907512451268628) (lf 8389566549) (lf 8389566549))) (node (node (lf 1302559) (lf 963877533244899358) (lf 1302559) (lf 1302559)) (node (lf 12685107355) (lf 9372080991117006307372) (lf 12685107355) (lf 12685107355)) (node (lf 139103322218709) (lf 8117414143935113560072) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153060609606975708) (lf 990876586591158298) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 548871) (lf 9408965512754617893054) (lf 84667764621338) (lf 548871)) (node (lf 8191075032088930599054) (lf 878300894926897196) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723839311917) (lf 9372080998813587701818) (lf 68723839311917) (lf 68723839311917)) (node (lf 105785658228184424664121374) (lf 1044909887320621064) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 221195) (lf 3277077) (lf 882808885621522468) (lf 221195)) (node (lf 11745435815) (lf 1035944475614822484) (lf 11745435815) (lf 11745435815)) (node (lf 96718788228421268288241712) (lf 78068748419086) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1108016365720846502) (lf 8560136003903971360780) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 117110136316053) (lf 3342663) (lf 12617121852) (lf 117110136316053)) (node (lf 61026184060943) (lf 8412490002516081475612) (lf 61026184060943) (lf 61026184060943)) (node (lf 127556839309448) (lf 999902483382517820) (lf 127556839309448) (lf 127556839309448)) (node (lf 1144045712696983726) (lf 882783597659455502) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 33537319477275) (lf 3359103) (lf 33537319477275) (lf 33537319477275)) (node (lf 1515699) (lf 9372080983420424912926) (lf 1515699) (lf 1515699)) (node (lf 1098995421161226388) (lf 666607514057605128) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2040055) (lf 8781442893991406600212) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1409359877) (lf 8658067521) (lf 8781650062872800903194) (lf 1409359877)) (node (lf 10625612834976808796184) (lf 900827139535339566) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 103916399599773) (lf 9298276022413756923988) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010329633) (lf 639588117598289932) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 927837191354310790) (lf 3326241) (lf 127550328799268) (lf 927837191354310790)) (node (lf 31338833158153) (lf 1144039662764933220) (lf 31338833158153) (lf 31338833158153)) (node (lf 7121298999747529801888) (lf 98416223453204) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 66527500738601) (lf 127552744914956) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14429659287) (lf 3408215) (lf 1071964470836330564) (lf 14429659287)) (node (lf 131403384938639) (lf 8264979100320919928860) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925315) (lf 974918) (lf 1925315) (lf 1925315)) (node (lf 663601) (lf 1071934784022380558) (lf 663601) (lf 663601))) (node (node (lf 51131384569877) (lf 1008913529116033048) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362543157) (lf 8265096200508301541416) (lf 4362543157) (lf 4362543157)) (node (lf 6241869851) (lf 8781343808202534502408) (lf 6241869851) (lf 6241869851)) (node (lf 2056315) (lf 9932767252) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1105927) (lf 1157564759124410592) (lf 8117414157129253093408) (lf 1105927)) (node (lf 15100813469) (lf 1116999922052169780) (lf 15100813469) (lf 15100813469)) (node (lf 9298023808194401632412) (lf 846775145363636232) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6913040483) (lf 5903651734897633214476) (lf 6913040483) (lf 6913040483))) (node (node (lf 96767761809544) (lf 3522863) (lf 8560136023695180660784) (lf 96767761809544)) (node (lf 1044936279962468488) (lf 6641602569237720039448) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 11953868501719538221060) (lf 990890334647713818) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1117020816129425608) (lf 6493947546356924235790) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10330428896601853558792) (lf 3375457) (lf 140746078945350) (lf 10330428896601853558792)) (node (lf 106114751766697) (lf 8412670146501176623132) (lf 106114751766697) (lf 106114751766697)) (node (lf 16040845519) (lf 16577691740) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 693635711844433940) (lf 2056403) (lf 2056403))) (node (node (lf 121506840682637) (lf 1026927927893983260) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711688377) (lf 8486457131592242069548) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057693) (lf 6936768480020026228744) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067517) (lf 6936696432321592819738) (lf 8658067517) (lf 8658067517)))) (node (node (node (lf 9740205152082650513412) (lf 3326217) (lf 120957017227296) (lf 9740205152082650513412)) (node (lf 55528088969251) (lf 1008913531800387648) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575583) (lf 806229005090111500) (lf 12953575583) (lf 12953575583)) (node (lf 134705812644037) (lf 882782497342259212) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 46731190542357) (lf 3350935) (lf 122057602613296) (lf 46731190542357)) (node (lf 3288703013) (lf 9297870667660967264284) (lf 3288703013) (lf 3288703013)) (node (lf 57729259987013) (lf 120958292295716) (lf 57729259987013) (lf 57729259987013)) (node (lf 1024107) (lf 78070694576142) (lf 1024107) (lf 1024107))) (node (node (lf 32437673631771) (lf 3359091) (lf 1044957166320730192) (lf 32437673631771)) (node (lf 33538661720085) (lf 9372062967922403770396) (lf 33538661720085) (lf 33538661720085)) (node (lf 51132995510293) (lf 8117197971152999383048) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852433461) (lf 846758097832935444) (lf 7852433461) (lf 7852433461))) (node (node (lf 18144022421519) (lf 1135014319085289502) (lf 18144022421519) (lf 18144022421519)) (node (lf 16845889723) (lf 7896107279136445759534) (lf 16845889723) (lf 16845889723)) (node (lf 9298167940976811344076) (lf 882780298453483528) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1153060609204125884) (lf 7231916395095520575514) (lf 1153060609204125884) (lf 1153060609204125884))))) (node (node (node (node (lf 1106053) (lf 70927023841377) (lf 990876586591518746) (lf 1106053)) (node (lf 8191210140077751713934) (lf 900827139401121836) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570810909) (lf 8265096218100487585864) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699579551) (lf 127552476479496) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1206988891270258698) (lf 3424537) (lf 107757508788260) (lf 1206988891270258698)) (node (lf 15503515811) (lf 1008923977362178134) (lf 15503515811) (lf 15503515811)) (node (lf 96718788228420168508112928) (lf 846775145766289422) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 57731273498697) (lf 8560172032700990390284) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7822122132367603810436) (lf 3260747) (lf 130854501072956) (lf 7822122132367603810436)) (node (lf 11142328850567662002190) (lf 9371720694350722990108) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 745539) (lf 13154803780) (lf 745539) (lf 745539)) (node (lf 9372022478413690945710) (lf 8781532962685419290638) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 51129237069845) (lf 3473791) (lf 51129237069845) (lf 51129237069845)) (node (lf 2023609) (lf 7379481348182792060968) (lf 2023609) (lf 2023609)) (node (lf 52232641470535) (lf 81372987424776) (lf 52232641470535) (lf 52232641470535)) (node (lf 2039929) (lf 8117414150532183326740) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483134469) (lf 70926620958785) (lf 87965628137504) (lf 2483134469)) (node (lf 10625756967207516209176) (lf 1026927929101942830) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557138589) (lf 9150621013826612281444) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010214945) (lf 9445372553860781031436) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 10805698697) (lf 3195173) (lf 14898937892) (lf 10805698697)) (node (lf 57728185999369) (lf 1135043458626453624) (lf 57728185999369) (lf 57728185999369)) (node (lf 9445602264933327044768) (lf 1071955127537877012) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7047028777) (lf 9445723834631716569100) (lf 7047028777) (lf 7047028777))) (node (node (lf 14429708439) (lf 3539287) (lf 130855037943876) (lf 14429708439)) (node (lf 26941189365801) (lf 9371783744745506291740) (lf 26941189365801) (lf 26941189365801)) (node (lf 13758931085) (lf 127555362160710) (lf 13758931085) (lf 13758931085)) (node (lf 1007715) (lf 127552879132686) (lf 1007715) (lf 1007715))) (node (node (lf 103914654638235) (lf 1135014318682636312) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362543145) (lf 9150611973642008690728) (lf 4362543145) (lf 4362543145)) (node (lf 14832853203) (lf 87970057289736) (lf 14832853203) (lf 14832853203)) (node (lf 8255266875) (lf 1071938082557263892) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 2617368583) (lf 1157564758855778496) (lf 8117450185926272122912) (lf 2617368583)) (node (lf 123708011454617) (lf 900827140340645946) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592315) (lf 74774777217032) (lf 4362592315) (lf 4362592315)) (node (lf 15504007331) (lf 693631313797922828) (lf 15504007331) (lf 15504007331))) (node (node (lf 1812127763) (lf 3473717) (lf 8191237171017337569328) (lf 1812127763)) (node (lf 12550791341) (lf 9371756720948718764056) (lf 12550791341) (lf 12550791341)) (node (lf 7822338331541218279556) (lf 882793495881351200) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1117020816129196200) (lf 6493974567954688507918) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 88520954929289) (lf 3408231) (lf 15972810822) (lf 88520954929289)) (node (lf 864788446912544936) (lf 8265105201110486532124) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6510223433) (lf 15973376110) (lf 6510223433) (lf 6510223433)) (node (lf 1728691) (lf 720657306655916052) (lf 1728691) (lf 1728691))) (node (node (lf 121508719730837) (lf 1144021518205829148) (lf 121508719730837) (lf 121508719730837)) (node (lf 9150449853405299277976) (lf 8265105209906579554348) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492374438441861148) (lf 96766150443016) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792889672658288700) (lf 87971265249306) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10268778631) (lf 3260685) (lf 140748226822176) (lf 10268778631)) (node (lf 55528894308389) (lf 1135014321366990912) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325179) (lf 98415686500364) (lf 17114325179) (lf 17114325179)) (node (lf 1099005867797004484) (lf 990868890009763852) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 83418980732527781374738436) (lf 3473729) (lf 8191345257408394657840) (lf 83418980732527781374738436)) (node (lf 33538124849165) (lf 7379454319987958022172) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729259986953) (lf 11811577904) (lf 57729259986953) (lf 57729259986953)) (node (lf 827437) (lf 1044913185855143950) (lf 827437) (lf 827437))) (node (node (lf 85232590957989897477251082) (lf 3375481) (lf 127558113624156) (lf 85232590957989897477251082)) (node (lf 103916265447573) (lf 7379454321087469649950) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308434414017740820) (lf 639585916293333000) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712114357) (lf 9932406804) (lf 16712114357) (lf 16712114357))) (node (node (lf 34636696870927) (lf 878300894658461736) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738222026805) (lf 9371846805035894243374) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298154428528259072156) (lf 8191237149027105013768) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 115457138711701987074490430) (lf 8191147086930162090010) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 1204359) (lf 70927023808577) (lf 1153006175592775706) (lf 1204359)) (node (lf 53328528793629) (lf 1026927928967725100) (lf 53328528793629) (lf 53328528793629)) (node (lf 95509714830349899516968988) (lf 9298167929425630068808) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371954918371161129118) (lf 8560280116893024223240) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 918828892453707908) (lf 3162395) (lf 5369282596) (lf 918828892453707908)) (node (lf 8486285992611741450374) (lf 1144031966183538774) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197744801) (lf 12013649934) (lf 141300197744801) (lf 141300197744801)) (node (lf 7047274537) (lf 1044912086343794700) (lf 7047274537) (lf 7047274537))) (node (node (lf 7822230220957885309060) (lf 3244369) (lf 13153910852) (lf 7822230220957885309060)) (node (lf 11879702671) (lf 8264925057125391384604) (lf 11879702671) (lf 11879702671)) (node (lf 1695949) (lf 999906881429028932) (lf 1695949) (lf 1695949)) (node (lf 909361) (lf 990869989521670158) (lf 909361) (lf 909361))) (node (node (lf 18143888187405) (lf 878288798956634136) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564839) (lf 7379562412976084877352) (lf 1564839) (lf 1564839)) (node (lf 135254830145746) (lf 6936669400828223897608) (lf 135254830145746) (lf 135254830145746)) (node (lf 13872496543863466164280) (lf 8117450179329202356244) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 4630814725) (lf 141304359002305) (lf 1044923081459793952) (lf 4630814725)) (node (lf 10805829785) (lf 1144021519413788718) (lf 10805829785) (lf 10805829785)) (node (lf 139101174472861) (lf 806221308240166920) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345490653) (lf 6936642381429482881036) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 11879424137) (lf 3375401) (lf 1071977664975962148) (lf 11879424137)) (node (lf 89464347826477860678582280) (lf 6641530511643681980440) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 680003) (lf 882803943590625306) (lf 680003) (lf 680003)) (node (lf 128108608659625) (lf 6493920524759159963662) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 13745439023113) (lf 3244381) (lf 8560289157077627813956) (lf 13745439023113)) (node (lf 4362477615) (lf 7822320292945868685340) (lf 4362477615) (lf 4362477615)) (node (lf 6376005711) (lf 2023504) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 8781650056275731136526) (lf 2023669) (lf 2023669))) (node (node (lf 121506572230805) (lf 878297595318222876) (lf 121506572230805) (lf 121506572230805)) (node (lf 8120639529) (lf 7822257251347178405932) (lf 8120639529) (lf 8120639529)) (node (lf 16846151899) (lf 9445453616455050592264) (lf 16846151899) (lf 16846151899)) (node (lf 16980598971) (lf 127553281785876) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11208302727) (lf 3227907) (lf 87966299504672) (lf 11208302727)) (node (lf 2617548835) (lf 1026927929907249210) (lf 2617548835) (lf 2617548835)) (node (lf 4228341807) (lf 990890333439754248) (lf 4228341807) (lf 4228341807)) (node (lf 6778806309) (lf 720652908609404940) (lf 6778806309) (lf 6778806309))) (node (node (lf 10403094675) (lf 3424567) (lf 990888681219342384) (lf 10403094675)) (node (lf 102266259734690) (lf 6641539521041959993372) (lf 102266259734690) (lf 102266259734690)) (node (lf 56630687899719) (lf 135802839924772) (lf 56630687899719) (lf 56630687899719)) (node (lf 876643) (lf 87970459942926) (lf 876643) (lf 876643))) (node (node (lf 101715631349897) (lf 3539303) (lf 1153052355081388102) (lf 101715631349897)) (node (lf 417811) (lf 9371954881531346681884) (lf 417811) (lf 417811)) (node (lf 6107619411) (lf 1112516666074136668) (lf 6107619411) (lf 6107619411)) (node (lf 8121131109) (lf 720657309608706068) (lf 8121131109) (lf 8121131109))) (node (node (lf 8117414157133615939732) (lf 878304192522305566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11585104751532957909018) (lf 8486529189186280128556) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103053766869) (lf 8781442887394336833544) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719069) (lf 882790193923653658) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 10268778629) (lf 3211535) (lf 8781695102167609573408) (lf 10268778629)) (node (lf 88255274378863047984037892) (lf 1008916280780783688) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9371810785588751483038) (lf 9396215820) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 61029942616135) (lf 7231916387398939181068) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 86321931657363) (lf 3195205) (lf 8781695110963702595632) (lf 86321931657363)) (node (lf 12685025453) (lf 8486258964412544385052) (lf 12685025453) (lf 12685025453)) (node (lf 57729796874249) (lf 1112511165563125808) (lf 57729796874249) (lf 57729796874249)) (node (lf 8523735147) (lf 792711605111881742) (lf 8523735147) (lf 8523735147))) (node (node (lf 837756402579759250) (lf 3473785) (lf 130856782774366) (lf 837756402579759250)) (node (lf 9002857885867424759956) (lf 8264916051025648255006) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 639585919246123016) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547861) (lf 1071938082556903444) (lf 16443547861) (lf 16443547861))) (node (node (lf 86441664369572614550798358) (lf 954870334661230632) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 33539064504365) (lf 7822284277342989189172) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690034719) (lf 74772159971336) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304358887647) (lf 103364428267546) (lf 141304358887647) (lf 141304358887647)))))) (node (node (node (node (node (lf 286725) (lf 9445881521099734106302) (lf 107762474844186) (lf 286725)) (node (lf 122606352326799) (lf 1116999921246863400) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738221977645) (lf 9298122885732774887482) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825364418591) (lf 9127460872) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 7379454317793297612932) (lf 3178773) (lf 990888681219162148) (lf 7379454317793297612932)) (node (lf 6912548903) (lf 1144024269602144328) (lf 6912548903) (lf 6912548903)) (node (lf 70922862567473) (lf 1112516660705427468) (lf 70922862567473) (lf 70922862567473)) (node (lf 1108016365787996386) (lf 846753700457709580) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 117108525703317) (lf 3162439) (lf 12617039932) (lf 117108525703317)) (node (lf 1433647) (lf 6862963500321660567580) (lf 1433647) (lf 1433647)) (node (lf 127556839309448) (lf 12617441340) (lf 127556839309448) (lf 127556839309448)) (node (lf 69826438291503) (lf 846754799969337358) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1286173) (lf 3391869) (lf 8781695135152958406748) (lf 1286173)) (node (lf 516135) (lf 9297942726354516951070) (lf 516135) (lf 516135)) (node (lf 1098999269653364932) (lf 8781289765007005958152) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1040503) (lf 8117360107336654782484) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1597603) (lf 70926889590881) (lf 140747824168986) (lf 1597603)) (node (lf 53328528777241) (lf 878300895061114926) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399665325) (lf 8412724220483030745172) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010329693) (lf 8781695088973470040072) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 9961593105864873598986) (lf 3178785) (lf 655396) (lf 9961593105864873598986)) (node (lf 31339370061861) (lf 1035953271707844708) (lf 31339370061861) (lf 31339370061861)) (node (lf 141300197695665) (lf 81368558493716) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047258185) (lf 1152998479011381260) (lf 7047258185) (lf 7047258185))) (node (node (lf 10268893331) (lf 3490133) (lf 990899676335702084) (lf 10268893331)) (node (lf 16040452263) (lf 7084360458003596869660) (lf 16040452263) (lf 16040452263)) (node (lf 1794255) (lf 12013142086) (lf 1794255) (lf 1794255)) (node (lf 860209) (lf 9530114062) (lf 860209) (lf 860209))) (node (node (lf 51131384602653) (lf 878307490654584856) (lf 51131384602653) (lf 51131384602653)) (node (lf 2023575) (lf 8486403086197690269736) (lf 2023575) (lf 2023575)) (node (lf 6376104027) (lf 8117261021547782684680) (lf 6376104027) (lf 6376104027)) (node (lf 1153058410315284664) (lf 1044916484390305812) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 13221601413) (lf 141304224751809) (lf 96767761055776) (lf 13221601413)) (node (lf 10805813401) (lf 1008913530995081268) (lf 10805813401) (lf 10805813401)) (node (lf 7084401006900703232156) (lf 806229004821676040) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1153045214564941984) (lf 8117234002149041668108) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 96766553849992) (lf 3359023) (lf 7231970450385677025328) (lf 96766553849992)) (node (lf 828759099802173576) (lf 6862900447727854010392) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1613893) (lf 12013748250) (lf 1613893) (lf 1613893)) (node (lf 136904835899561) (lf 8191020979543525720078) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 31338296188937) (lf 3277151) (lf 120952453726278) (lf 31338296188937)) (node (lf 106114751783081) (lf 9298059818845317169180) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449862223) (lf 140749501890640) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 6936669407425293664276) (lf 2023651) (lf 2023651))) (node (node (lf 103914654638229) (lf 954870333855924252) (lf 103914654638229) (lf 103914654638229)) (node (lf 16711622837) (lf 9298059827641410191404) (lf 16711622837) (lf 16711622837)) (node (lf 53332555817045) (lf 990866690986508296) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615709) (lf 8781650059574266019860) (lf 8389615709) (lf 8389615709)))) (node (node (node (lf 40134926082057) (lf 3178761) (lf 1044923081460154400) (lf 40134926082057)) (node (lf 1859747) (lf 900827140743299136) (lf 1859747) (lf 1859747)) (node (lf 8523341855) (lf 806222408020246540) (lf 8523341855) (lf 8523341855)) (node (lf 6778560549) (lf 8117288045344570212364) (lf 6778560549) (lf 6778560549))) (node (node (lf 1220629) (lf 3440955) (lf 1044931877553176624) (lf 1220629)) (node (lf 1417261) (lf 8264852999531353325596) (lf 1417261) (lf 1417261)) (node (lf 98531217821735768159698950) (lf 1466404) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925347) (lf 846754799298052110) (lf 1925347) (lf 1925347))) (node (node (lf 828750302635278472) (lf 3441009) (lf 17180917840) (lf 828750302635278472)) (node (lf 1482805) (lf 9150620974244193681436) (lf 1482805) (lf 1482805)) (node (lf 51132995625029) (lf 630578719320277000) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566517) (lf 8781370836397368541204) (lf 8389566517) (lf 8389566517))) (node (node (lf 18144022454295) (lf 1008913529518686238) (lf 18144022454295) (lf 18144022454295)) (node (lf 16845873339) (lf 9297996778346138517550) (lf 16845873339) (lf 16845873339)) (node (lf 123709890928797) (lf 8191201120230085984264) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153060609606975676) (lf 999883785980117018) (lf 1153060609606975676) (lf 1153060609606975676))))) (node (node (node (node (lf 286739) (lf 2105473) (lf 10335338522) (lf 286739)) (node (lf 8191210140627843104918) (lf 878304193461829676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311901) (lf 8412616123096857378880) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202833862871) (lf 1152996279988125704) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1155085) (lf 3326229) (lf 103358791122980) (lf 1155085)) (node (lf 11342766215) (lf 1117009268907638868) (lf 11342766215) (lf 11342766215)) (node (lf 96718788228421268288241696) (lf 98415820439566) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908841) (lf 882782498147827724) (lf 1908841) (lf 1908841))) (node (node (lf 117110136348821) (lf 3375433) (lf 120958896275516) (lf 117110136348821)) (node (lf 61026049777679) (lf 8486276978811053899804) (lf 61026049777679) (lf 61026049777679)) (node (lf 745551) (lf 1071960077420576828) (lf 745551) (lf 745551)) (node (lf 1076488969238724782) (lf 107761669537806) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 51129505521691) (lf 3383707) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564857) (lf 7822194198753371848744) (lf 1564857) (lf 1564857)) (node (lf 9003002017000365523092) (lf 6493920521460625080328) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089207) (lf 7231970434992514236436) (lf 2089207) (lf 2089207)))) (node (node (node (lf 2483101701) (lf 70926889394241) (lf 792721498568949792) (lf 2483101701)) (node (lf 10625756950164884652056) (lf 954870335063883822) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100906021037) (lf 9372081013107238862932) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010313297) (lf 78074720927756) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 9597722761) (lf 3391779) (lf 130849266335780) (lf 9597722761)) (node (lf 57727112224777) (lf 1117019164512288870) (lf 57727112224777) (lf 57727112224777)) (node (lf 9445602264933595545776) (lf 12013699092) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 57731139051561) (lf 130851279847436) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10671546515) (lf 3424599) (lf 120959433146436) (lf 10671546515)) (node (lf 131404458745999) (lf 8412553052910864777244) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925339) (lf 2023494) (lf 1925339) (lf 1925339)) (node (lf 8657707057) (lf 1152999578523009038) (lf 8657707057) (lf 8657707057))) (node (node (lf 51131384569869) (lf 1026927927625547800) (lf 51131384569869) (lf 51131384569869)) (node (lf 3825639465) (lf 9298113868637915480104) (lf 3825639465) (lf 3825639465)) (node (lf 6376087579) (lf 9445426594857286320136) (lf 6376087579) (lf 6376087579)) (node (lf 8523849851) (lf 990873288056635412) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1006706695) (lf 1157564759124410560) (lf 8560136014899087638560) (lf 1006706695)) (node (lf 123708011454621) (lf 1135014320561684532) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298010295745849426076) (lf 882803942382665736) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7181492323) (lf 693631310845132812) (lf 7181492323) (lf 7181492323))) (node (node (lf 1204243) (lf 3375413) (lf 882802289357127728) (lf 1204243)) (node (lf 8560118009301034123400) (lf 8264916047727113371672) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 11953940559313576148996) (lf 846764694902824992) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117020816129425576) (lf 693632412638461966) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10330428900450345598984) (lf 3490145) (lf 14764703814) (lf 10330428900450345598984)) (node (lf 11879686313) (lf 9150539909450900865052) (lf 11879686313) (lf 11879686313)) (node (lf 14966972559) (lf 16577708126) (lf 14966972559) (lf 14966972559)) (node (lf 2056371) (lf 84672327663636) (lf 2056371) (lf 2056371))) (node (node (lf 121508719763613) (lf 1035935127148740636) (lf 121508719763613) (lf 121508719763613)) (node (lf 12416524441) (lf 9150539918246993887276) (lf 12416524441) (lf 12416524441)) (node (lf 68725718556701) (lf 7231916385199915925512) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889361469) (lf 7231844337501482516506) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 79791760605869319544422404) (lf 3178765) (lf 122056528871456) (lf 79791760605869319544422404)) (node (lf 55528894275619) (lf 1026927930309902400) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114341567) (lf 1112477078286237708) (lf 17114341567) (lf 17114341567)) (node (lf 1099005867797004484) (lf 76970511859724) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 46732801155093) (lf 3375425) (lf 127555160834096) (lf 46732801155093)) (node (lf 33538393350157) (lf 9371657643955939688476) (lf 33538393350157) (lf 33538393350157)) (node (lf 40136939708425) (lf 135804450734116) (lf 40136939708425) (lf 40136939708425)) (node (lf 876589) (lf 9529753614) (lf 876589) (lf 876589))) (node (node (lf 32437673615379) (lf 3391859) (lf 1071984262045827152) (lf 32437673615379)) (node (lf 93091568025198314593337380) (lf 9372080982320913285148) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 8190984947447971807240) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980582645) (lf 882786895388770324) (lf 16980582645) (lf 16980582645))) (node (node (lf 34636831121423) (lf 1144021518340046878) (lf 34636831121423) (lf 34636831121423)) (node (lf 16845856923) (lf 8265042160611307880494) (lf 16845856923) (lf 16845856923)) (node (lf 8265136760400524181660) (lf 882780299124572168) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2089087) (lf 792718201510559770) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204357) (lf 70927023841345) (lf 999883785980477466) (lf 1204357)) (node (lf 1318945) (lf 954870334929666092) (lf 1318945) (lf 1318945)) (node (lf 95507501207548606221221916) (lf 9298113886230101524552) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371954918371161194702) (lf 130851011411976) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 9887652997285959254020) (lf 3473689) (lf 13153894436) (lf 9887652997285959254020)) (node (lf 11745419399) (lf 1026938375871692886) (lf 11745419399) (lf 11745419399)) (node (lf 106115691421873) (lf 98415820800014) (lf 106115691421873) (lf 106115691421873)) (node (lf 57731273498665) (lf 76971183226892) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7822230220957885309074) (lf 3342667) (lf 140750105870396) (lf 7822230220957885309074)) (node (lf 91277957943850287122137102) (lf 7379481341585722294300) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 876635) (lf 16577495108) (lf 876635) (lf 876635)) (node (lf 909417) (lf 9445615749340171108366) (lf 909417) (lf 909417))) (node (node (lf 33537051025421) (lf 3506559) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564851) (lf 9297942731852075089960) (lf 1564851) (lf 1564851)) (node (lf 52232641372183) (lf 8781316786604770230280) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872528070710259515496) (lf 882786895523250196) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 4630618117) (lf 8657838145) (lf 87966299226144) (lf 4630618117)) (node (lf 10805829789) (lf 1035935128356700206) (lf 10805829789) (lf 10805829789)) (node (lf 139101174472885) (lf 9298276032309361573990) (lf 139101174472885) (lf 139101174472885)) (node (lf 12987084341976450695200) (lf 5682263784414951669772) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 11879440521) (lf 3227941) (lf 15570108452) (lf 11879440521)) (node (lf 89464347826477860678582308) (lf 1144050657881211000) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 9445602263833815416992) (lf 1112519959777230868) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 66527500509225) (lf 9445732841830971326476) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14429642887) (lf 3539291) (lf 140750642741316) (lf 14429642887)) (node (lf 3288719405) (lf 7822284264148849655836) (lf 3288719405) (lf 3288719405)) (node (lf 14832738445) (lf 655411) (lf 14832738445) (lf 14832738445)) (node (lf 1007699) (lf 130851414065166) (lf 1007699) (lf 1007699))) (node (node (lf 121506840682651) (lf 878288799225069596) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362543129) (lf 9150620980841263448104) (lf 4362543129) (lf 4362543129)) (node (lf 16846135515) (lf 8117288043145546956808) (lf 16846135515) (lf 16846135515)) (node (lf 17114833147) (lf 1153002877057892372) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4764852231) (lf 1157563659344150720) (lf 8191237162221244547104) (lf 4764852231)) (node (lf 15101075617) (lf 954870335869190202) (lf 15101075617) (lf 15101075617)) (node (lf 4362592303) (lf 98415418146824) (lf 4362592303) (lf 4362592303)) (node (lf 8634112179769926238370) (lf 84671790792716) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 5570256915) (lf 3506485) (lf 8560172052492199690288) (lf 5570256915)) (node (lf 12550774947) (lf 7822284261949826400280) (lf 12550774947) (lf 12550774947)) (node (lf 8412634141899923931268) (lf 98417028759584) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117020815994978472) (lf 6936696425724523053070) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 88520954912905) (lf 3424615) (lf 17180917830) (lf 88520954912905)) (node (lf 434227) (lf 8412724189696705167388) (lf 434227) (lf 434227)) (node (lf 1513262256791076936) (lf 16577839214) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9224480056518695862450) (lf 6936696429023057936404) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121508719730829) (lf 878294296917508126) (lf 121508719730829) (lf 121508719730829)) (node (lf 1531963) (lf 9371909854331165917228) (lf 1531963) (lf 1531963)) (node (lf 12839492372788973043740) (lf 8117360100739585015816) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224768221) (lf 8117288053041151606810) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 92919001325703) (lf 3293453) (lf 8560280130087163756576) (lf 92919001325703)) (node (lf 55528894341157) (lf 1144021520621748288) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819226783) (lf 76973800472588) (lf 12819226783) (lf 12819226783)) (node (lf 134155788370116) (lf 999876089398722572) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 83418980840616371656237074) (lf 3522881) (lf 8560280138883256778800) (lf 83418980840616371656237074)) (node (lf 4094009381) (lf 7822176177757792567324) (lf 4094009381) (lf 4094009381)) (node (lf 57729796874309) (lf 12013928496) (lf 57729796874309) (lf 57729796874309)) (node (lf 1024045) (lf 1071934784022020110) (lf 1024045) (lf 1024045))) (node (node (lf 85232590957988797898440714) (lf 3408249) (lf 130856648556636) (lf 85232590957988797898440714)) (node (lf 134702859460757) (lf 6641602572536254922782) (lf 134702859460757) (lf 134702859460757)) (node (lf 12544308438262509764628) (lf 6493893499862860808200) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16980549861) (lf 990873288056274964) (lf 16980549861) (lf 16980549861))) (node (node (lf 52228882915343) (lf 878304193193394216) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738222026797) (lf 9298194936729743179822) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976408625308) (lf 8560172030501967134728) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304358985967) (lf 8560081968405024210970) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1335431) (lf 8658083937) (lf 120956614574106) (lf 1335431)) (node (lf 35736342749209) (lf 1035935128222482476) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557187765) (lf 8486529204579442917448) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918370892693662) (lf 8781641045777941495816) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 1171471) (lf 3195163) (lf 573476) (lf 1171471)) (node (lf 1384489) (lf 1026943873429831776) (lf 1384489) (lf 1384489)) (node (lf 106115557171377) (lf 16577052686) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500755017) (lf 1152998479011299340) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1677910035) (lf 3260753) (lf 990899676335620164) (lf 1677910035)) (node (lf 16040468655) (lf 8412499009715336232988) (lf 16040468655) (lf 16040468655)) (node (lf 1679555) (lf 1044942877702815812) (lf 1679555) (lf 1679555)) (node (lf 8657952849) (lf 999877188910628878) (lf 8657952849) (lf 8657952849))) (node (node (lf 33537319477269) (lf 878294296514854936) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564823) (lf 7822320299542938452008) (lf 1564823) (lf 1564823)) (node (lf 1108007568553951382) (lf 7231817306008113594376) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872528070710259417144) (lf 8560172037099036901396) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 9463472261) (lf 141304358969569) (lf 1071944679626670112) (lf 9463472261)) (node (lf 106113677910169) (lf 878304193998700596) (lf 106113677910169) (lf 106113677910169)) (node (lf 103915996946589) (lf 630578722608611336) (lf 103915996946589) (lf 103915996946589)) (node (lf 123710025212065) (lf 7231790286609372577804) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 11879587981) (lf 3408169) (lf 1044957166320730148) (lf 11879587981)) (node (lf 89464347826477860678565896) (lf 7084252369413516525592) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 811075) (lf 84667093377050) (lf 811075) (lf 811075)) (node (lf 136904835915977) (lf 7231790287708884205582) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 18143619768329) (lf 3277149) (lf 8781695121958818873412) (lf 18143619768329)) (node (lf 3288703017) (lf 8265042150715703230492) (lf 3288703017) (lf 3288703017)) (node (lf 5436465167) (lf 120958292295760) (lf 5436465167) (lf 5436465167)) (node (lf 2056437) (lf 9445804900524521013262) (lf 2056437) (lf 2056437))) (node (node (lf 103914386186381) (lf 878300893853155356) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120639513) (lf 9297996777246626889772) (lf 8120639513) (lf 8120639513)) (node (lf 14967070875) (lf 792708304429416456) (lf 14967070875) (lf 14967070875)) (node (lf 17114816699) (lf 130851816718356) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 10134610055) (lf 3252619) (lf 10737991712) (lf 10134610055)) (node (lf 6644080675) (lf 1035935129162006586) (lf 6644080675) (lf 6644080675)) (node (lf 4228341791) (lf 999897532694511624) (lf 4228341791) (lf 4228341791)) (node (lf 7047258181) (lf 6936696424625011425292) (lf 7047258181) (lf 7047258181))) (node (node (lf 14161191059) (lf 3473719) (lf 1044931877553094704) (lf 14161191059)) (node (lf 128654538801314) (lf 6862900449926877265948) (lf 128654538801314) (lf 128654538801314)) (node (lf 98531217821735768226848834) (lf 12013060132) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1007723) (lf 8117288046444081840142) (lf 1007723) (lf 1007723))) (node (node (lf 6789122479188201341064) (lf 3195245) (lf 14764703824) (lf 6789122479188201341064)) (node (lf 1482931) (lf 8486529180390187106332) (lf 1482931) (lf 1482931)) (node (lf 14430150867) (lf 1112519965414375528) (lf 14430150867) (lf 14430150867)) (node (lf 8121131093) (lf 87970862596116) (lf 8121131093) (lf 8121131093))) (node (node (lf 8117414157133615939724) (lf 878307491057238046) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819341499) (lf 9150611975841031946284) (lf 12819341499) (lf 12819341499)) (node (lf 121510733455517) (lf 7231970428395444469768) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224719037) (lf 84667093254170) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11342651529) (lf 3244303) (lf 846773490995822628) (lf 11342651529)) (node (lf 88255274414894044026257412) (lf 1026930679290298440) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 16577036300) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798886) (lf 96766418878476) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 99516071190675) (lf 3227973) (lf 107764756545596) (lf 99516071190675)) (node (lf 11879686285) (lf 9150341751067296202780) (lf 11879686285) (lf 11879686285)) (node (lf 12101532530700077023240) (lf 1112519961656279088) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 8523735143) (lf 96766553096206) (lf 8523735143) (lf 8523735143))) (node (node (lf 981871590655615122) (lf 3506553) (lf 130857453863016) (lf 981871590655615122)) (node (lf 1098979476296319124) (lf 8486276979910565527582) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 134705007206597) (lf 78074452492296) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443547829) (lf 7231916391796985692180) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521357615255) (lf 963877533915988008) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064504349) (lf 8412580087702768582708) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701911) (lf 9127378952) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358887615) (lf 8117414153830718210074) (lf 141304358887615) (lf 141304358887615)))))) (node (node (node (node (node (lf 155655) (lf 9445881521099733975230) (lf 8117450182627737239578) (lf 155655)) (node (lf 122606218076303) (lf 1135014319756378152) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738221977629) (lf 9298194943326812946490) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664186958) (lf 990866690986868744) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 106507) (lf 3195157) (lf 999895880608120868) (lf 106507)) (node (lf 6912598055) (lf 1008922877850550356) (lf 6912598055) (lf 6912598055)) (node (lf 70922862567457) (lf 1071955127001006092) (lf 70922862567457) (lf 70922862567457)) (node (lf 9076870068535266394278) (lf 103363488743436) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 99516071190661) (lf 3211591) (lf 1044938474622861372) (lf 99516071190661)) (node (lf 26941189316623) (lf 7822194192156302082076) (lf 26941189316623) (lf 26941189316623)) (node (lf 127556839309448) (lf 16577429564) (lf 127556839309448) (lf 127556839309448)) (node (lf 140203773452463) (lf 103363622961166) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143888236565) (lf 3416479) (lf 9445777921807710224476) (lf 18143888236565)) (node (lf 516119) (lf 9298113863140357341214) (lf 516119) (lf 516119)) (node (lf 990909030104334484) (lf 9445372551661757775880) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 974951) (lf 8191147083631627206676) (lf 974951) (lf 974951)))) (node (node (node (lf 873787397950718084) (lf 70926889590849) (lf 8560280126788628873242) (lf 873787397950718084)) (node (lf 53330676293661) (lf 878304193596047406) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399665309) (lf 9298185950421209350228) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332690051105) (lf 5460875833932270125068) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 10671480967) (lf 3211553) (lf 120952453726244) (lf 10671480967)) (node (lf 26940786647049) (lf 1117018065000661092) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197695649) (lf 98416223371284) (lf 141300197695649) (lf 141300197695649)) (node (lf 7047258153) (lf 120955675049996) (lf 7047258153) (lf 7047258153))) (node (node (lf 10671562903) (lf 3539285) (lf 999906875724660804) (lf 10671562903)) (node (lf 16040583343) (lf 7822257242551085383708) (lf 16040583343) (lf 16040583343)) (node (lf 1925327) (lf 16576544838) (lf 1925327) (lf 1925327)) (node (lf 1056849) (lf 990869989521752078) (lf 1056849) (lf 1056849))) (node (node (lf 33537050976269) (lf 900827138058944536) (lf 33537050976269) (lf 33537050976269)) (node (lf 9076653869361316282518) (lf 9150485872852442087464) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6241869907) (lf 8191047997842755108872) (lf 6241869907) (lf 6241869907)) (node (lf 1121531563521933496) (lf 1071938082557181972) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 13221666949) (lf 141304224555201) (lf 7231970441589584003104) (lf 13221666949)) (node (lf 106113677893785) (lf 1026927929504596020) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808194401697964) (lf 693629117391912968) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140752589668512) (lf 8191020978444014092300) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 96767761825932) (lf 3440943) (lf 846773491667009584) (lf 96767761825932)) (node (lf 1044936280432255142) (lf 8486258962213521129496) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 55531042054213) (lf 10335739930) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474212521) (lf 8559955861018387841038) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 84626873552489231146975240) (lf 3318163) (lf 122052099571782) (lf 84626873552489231146975240)) (node (lf 11879702697) (lf 9371846795140289593372) (lf 11879702697) (lf 11879702697)) (node (lf 6375989263) (lf 140754065293392) (lf 6375989263) (lf 6375989263)) (node (lf 2023635) (lf 7231817312605183361044) (lf 2023635) (lf 2023635))) (node (node (lf 121506840682645) (lf 963877533110681628) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953526441) (lf 8265096202707324796972) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057749) (lf 999873890375467016) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615677) (lf 9445732846229017837588) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 9740061028098481635332) (lf 3211529) (lf 1071944679627030560) (lf 9740061028098481635332)) (node (lf 24741763391523) (lf 954870336271843392) (lf 24741763391523) (lf 24741763391523)) (node (lf 12953575611) (lf 806225706555179020) (lf 12953575611) (lf 12953575611)) (node (lf 64328208785445) (lf 8191075021639542636556) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 46730922074131) (lf 3522875) (lf 1071953475720052784) (lf 46730922074131)) (node (lf 33538393350181) (lf 8412426952121298173980) (lf 33538393350181) (lf 33538393350181)) (node (lf 1646665) (lf 974884) (lf 1646665) (lf 1646665)) (node (lf 2056427) (lf 882783596853886990) (lf 2056427) (lf 2056427))) (node (node (lf 828750302635262088) (lf 3457393) (lf 1044956066809086032) (lf 828750302635262088)) (node (lf 33538930286629) (lf 9298194926834138529820) (lf 33538930286629) (lf 33538930286629)) (node (lf 46734814781461) (lf 630578719991365640) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852564565) (lf 9445453623052120358932) (lf 7852564565) (lf 7852564565))) (node (node (lf 18144022454287) (lf 1026927928028200990) (lf 18144022454287) (lf 18144022454287)) (node (lf 138001394393243) (lf 7379562416274619760686) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218653) (lf 8560136001704948105224) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606779068) (lf 1044919782924910618) (lf 1153060609606779068) (lf 1153060609606779068))))) (node (node (node (node (lf 548883) (lf 70927023841401) (lf 1044919782925189146) (lf 548883)) (node (lf 8191210140627843104910) (lf 864785690951942188) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 33538661785629) (lf 9150485886046581620800) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025162911) (lf 120955406614536) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1206980094170578948) (lf 3375385) (lf 12616957988) (lf 1206980094170578948)) (node (lf 15503532199) (lf 1135023667417153620) (lf 15503532199) (lf 15503532199)) (node (lf 96718788228421268288176160) (lf 78073311821838) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7047274597) (lf 107761535320076) (lf 7047274597) (lf 7047274597))) (node (node (lf 117110136283269) (lf 3162443) (lf 122058407919676) (lf 117110136283269)) (node (lf 61027123585039) (lf 9150359765465805717532) (lf 61027123585039) (lf 61027123585039)) (node (lf 876623) (lf 107764152582212) (lf 876623) (lf 876623)) (node (lf 1144045712696787118) (lf 8117450176030667472910) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 15944730714125) (lf 3408255) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515687) (lf 8264916056523206393896) (lf 1515687) (lf 1515687)) (node (lf 1098999269653250196) (lf 6936642379230459625480) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2023655) (lf 846758098504220692) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4630585349) (lf 8658034785) (lf 846764694902702112) (lf 4630585349)) (node (lf 10625756967207516225564) (lf 963877534318641198) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100906021021) (lf 9372081014206750490710) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332555735073) (lf 8117206980551277395980) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 10805698701) (lf 3457315) (lf 140746078945316) (lf 10805698701)) (node (lf 31339370061833) (lf 1135033563021803622) (lf 31339370061833) (lf 31339370061833)) (node (lf 9445602264933595545760) (lf 16577101844) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121032777) (lf 140746884644876) (lf 8121032777) (lf 8121032777))) (node (node (lf 14429642899) (lf 3473751) (lf 122058944790596) (lf 14429642899)) (node (lf 8781505959783715618958) (lf 9150422815860589019164) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1053962173398220994) (lf 120958292295750) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 13577380159482652917808) (lf 120955809267726) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 88521223397525) (lf 1035935126880305176) (lf 88521223397525) (lf 88521223397525)) (node (lf 3825639449) (lf 9298167911833444024360) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608357357961242) (lf 6936696422425988169736) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 999880487445594132) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4764803079) (lf 9482770506747171569856) (lf 882793493264105504) (lf 4764803079)) (node (lf 12953329817) (lf 1144021519816441908) (lf 12953329817) (lf 12953329817)) (node (lf 9298023808193998979228) (lf 74771488727048) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15504023779) (lf 6936669403027247153164) (lf 15504023779) (lf 15504023779))) (node (node (lf 1543675923) (lf 3391797) (lf 107763951239216) (lf 1543675923)) (node (lf 1044936280432255112) (lf 7084360455804573614104) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 11953940565910645915652) (lf 846764698862321696) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1049465172316979368) (lf 693632413309550606) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 88520954929301) (lf 3514795) (lf 14898937926) (lf 88520954929301)) (node (lf 12953460909) (lf 9298113862040845713436) (lf 12953460909) (lf 12953460909)) (node (lf 16040714383) (lf 16577790056) (lf 16040714383) (lf 16040714383)) (node (lf 1859795) (lf 8117261028144852451348) (lf 1859795) (lf 1859795))) (node (node (lf 103914386137229) (lf 1116999920441557020) (lf 103914386137229) (lf 103914386137229)) (node (lf 16711622825) (lf 9298113870836938735660) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441861204) (lf 792708305905909768) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389566557) (lf 720660607472500762) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 9740205152083657170950) (lf 3195149) (lf 127554087092256) (lf 9740205152083657170950)) (node (lf 29140078370853) (lf 1035935129564659776) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325103) (lf 846775145632071692) (lf 12819325103) (lf 12819325103)) (node (lf 134155989721314) (lf 76971182948364) (lf 134155989721314) (lf 134155989721314))) (node (node (lf 46732801187861) (lf 3408193) (lf 130853695766576) (lf 46732801187861)) (node (lf 4094042157) (lf 6346436651858344083484) (lf 4094042157) (lf 4094042157)) (node (lf 57729796874311) (lf 130853897093156) (lf 57729796874311) (lf 57729796874311)) (node (lf 8389484645) (lf 990869989521391630) (lf 8389484645) (lf 8389484645))) (node (node (lf 85231410240267290920763402) (lf 3506547) (lf 1153052355081388112) (lf 85231410240267290920763402)) (node (lf 93091568025198314593337364) (lf 6420223629252828135454) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262509879364) (lf 8781280757807751200776) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712114405) (lf 81368558370836) (lf 16712114405) (lf 16712114405))) (node (node (lf 52229017165839) (lf 878296496611885096) (lf 52229017165839) (lf 52229017165839)) (node (lf 9224227824150620029082) (lf 8412616113201252728878) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298167940976811344028) (lf 107761266884616) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 115457138711704186634747966) (lf 792718202181648410) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1335429) (lf 8658083961) (lf 1044919782925271066) (lf 1335429)) (node (lf 18144022470681) (lf 963877534184423468) (lf 18144022470681) (lf 18144022470681)) (node (lf 95509714830349899919622172) (lf 8412679177889687191624) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8265145767599913156766) (lf 140746616209416) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 11610988677) (lf 3490073) (lf 990899676335603748) (lf 11610988677)) (node (lf 15503581351) (lf 1117010368419266646) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744829) (lf 135799216144398) (lf 141300197744829) (lf 141300197744829)) (node (lf 8121032807) (lf 9395814412) (lf 8121032807) (lf 8121032807))) (node (node (lf 7822230218758660702340) (lf 3178833) (lf 8560280145480326545468) (lf 7822230218758660702340)) (node (lf 11879702695) (lf 7822203199355556839452) (lf 11879702695) (lf 11879702695)) (node (lf 745483) (lf 990899682174271556) (lf 745483) (lf 745483)) (node (lf 1056879) (lf 78070694854670) (lf 1056879) (lf 1056879))) (node (node (lf 51129237069837) (lf 3539327) (lf 51129237069837) (lf 51129237069837)) (node (lf 1466535) (lf 7084360464600666636328) (lf 1466535) (lf 1466535)) (node (lf 12618104422856248672278) (lf 693629111821877256) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 113643749955258445950943288) (lf 882786896194338836) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 2483200005) (lf 141304359002361) (lf 10737713184) (lf 2483200005)) (node (lf 106113677910173) (lf 1116999921649516590) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557073053) (lf 9372081023002843512934) (lf 106115557073053) (lf 106115557073053)) (node (lf 12987084341976450596896) (lf 5903624713299868942348) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 11879587983) (lf 3309861) (lf 15972810788) (lf 11879587983)) (node (lf 89464347790445215167578120) (lf 1144052856904466556) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 565315) (lf 98416625745946) (lf 565315) (lf 565315)) (node (lf 136904835916005) (lf 9445804899425009385484) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7895918115861830975622) (lf 3178845) (lf 8560280149878373056580) (lf 7895918115861830975622)) (node (lf 35737416622121) (lf 8265006121918684200988) (lf 35737416622121) (lf 35737416622121)) (node (lf 120960037978252) (lf 1466448) (lf 120960037978252) (lf 120960037978252)) (node (lf 811091) (lf 140747018862606) (lf 811091) (lf 811091))) (node (node (lf 86322065875085) (lf 878294296783290396) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120705081) (lf 9298194933431208296488) (lf 8120705081) (lf 8120705081)) (node (lf 14832853147) (lf 8191075019440519381000) (lf 14832853147) (lf 14832853147)) (node (lf 16980599019) (lf 120956211920916) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 9597689991) (lf 3162371) (lf 8560172043696106668064) (lf 9597689991)) (node (lf 8265006124671624773784) (lf 963877535123947578) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362592287) (lf 12013600776) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 8117261023746805940236) (lf 1876069) (lf 1876069))) (node (node (lf 82814444134824463330082835) (lf 3522869) (lf 8781532981377116962864) (lf 82814444134824463330082835)) (node (lf 15772000419) (lf 8265006119719660945432) (lf 15772000419) (lf 15772000419)) (node (lf 8412670170696942895236) (lf 12013797408) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925227) (lf 7231844330904412749838) (lf 1925227) (lf 1925227))) (node (node (lf 101715631349909) (lf 3457383) (lf 1044956066809086022) (lf 101715631349909)) (node (lf 483379) (lf 9150593952646429409308) (lf 483379) (lf 483379)) (node (lf 5839167571) (lf 17181892736) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 7231844334202947633172) (lf 2007157) (lf 2007157))) (node (node (lf 6936696433977169445004) (lf 878296495940796446) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11585104751533025091634) (lf 9298167914032467279916) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12839492374438441811996) (lf 8191147077034557440008) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224768189) (lf 8560009910810986151962) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 110511187370119) (lf 3326221) (lf 8781650066171335786528) (lf 110511187370119)) (node (lf 88253503491431971867082756) (lf 954873085252239432) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325167) (lf 9395658764) (lf 17114325167) (lf 17114325167)) (node (lf 134155989721284) (lf 1044912086343516172) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 83418980840616371454885892) (lf 3547567) (lf 8781641067768174051376) (lf 83418980840616371454885892)) (node (lf 3020201997) (lf 8264898035527627112476) (lf 3020201997) (lf 3020201997)) (node (lf 44535120437257) (lf 16577331248) (lf 44535120437257) (lf 44535120437257)) (node (lf 1639378441198141484) (lf 6936768483318561112078) (lf 1639378441198141484) (lf 1639378441198141484))) (node (node (lf 85232590957989897410068490) (lf 3424633) (lf 140752253354076) (lf 85232590957989897410068490)) (node (lf 846777897163571348) (lf 7084324430306089467934) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 121510330785989) (lf 6936615357632695353352) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980549845) (lf 999880487445233684) (lf 16980549845) (lf 16980549845))) (node (node (lf 52228882882575) (lf 878307491728326696) (lf 52228882882575) (lf 52228882882575)) (node (lf 35738222026781) (lf 9298276001523035996206) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 8781532959386884407304) (lf 1826911) (lf 1826911)) (node (lf 141304358985951) (lf 8781442897289941483546) (lf 141304358985951) (lf 141304358985951))))) (node (node (node (node (lf 1597575) (lf 8658083905) (lf 122056126218266) (lf 1597575)) (node (lf 53328528793625) (lf 1116999921515298860) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557187757) (lf 9150611991234194735176) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371950412022486253726) (lf 9445723832432693313544) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 9961448981879698046982) (lf 3277083) (lf 122052099489828) (lf 9961448981879698046982)) (node (lf 22542605918217) (lf 1117015865977405536) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115557105825) (lf 806229005626982420) (lf 106115557105825) (lf 106115557105825)) (node (lf 66527500754985) (lf 9395896332) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2080579607) (lf 3342673) (lf 999906875724578884) (lf 2080579607)) (node (lf 131403519221927) (lf 9150368772665060474908) (lf 131403519221927) (lf 131403519221927)) (node (lf 1794253) (lf 1112516664463523908) (lf 1794253) (lf 1794253)) (node (lf 7449747505) (lf 1044913185855422478) (lf 7449747505) (lf 7449747505))) (node (node (lf 51129505521685) (lf 878296495538143256) (lf 51129505521685) (lf 51129505521685)) (node (lf 2023615) (lf 7896107275837910876200) (lf 2023615) (lf 2023615)) (node (lf 135254360342678) (lf 693629114103578632) (lf 135254360342678) (lf 135254360342678)) (node (lf 141303956283625) (lf 81369229738004) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 10000343173) (lf 141304358969537) (lf 1153009474127298592) (lf 10000343173)) (node (lf 123705863954585) (lf 878307492533633076) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100905971885) (lf 806222407751811080) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345490593) (lf 666609715362562060) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 11879587977) (lf 3424553) (lf 1071978764487606308) (lf 11879587977)) (node (lf 128104447402121) (lf 8264843990133075312664) (lf 128104447402121) (lf 128104447402121)) (node (lf 1614019) (lf 98416626024474) (lf 1614019) (lf 1614019)) (node (lf 136904835915945) (lf 666610814874189838) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 18143619751945) (lf 3293533) (lf 9445777908613570691140) (lf 18143619751945)) (node (lf 4362477613) (lf 8412616103305648078876) (lf 4362477613) (lf 4362477613)) (node (lf 6375989319) (lf 122057803939920) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 5903651739295679725588) (lf 2007267) (lf 2007267))) (node (node (lf 121506572230797) (lf 878304192388087836) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526453) (lf 9298023798844391161900) (lf 12953526453) (lf 12953526453)) (node (lf 14698569883) (lf 846751500763168776) (lf 14698569883) (lf 14698569883)) (node (lf 16846119099) (lf 140747421515796) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 10738073632) (lf 11208351879)) (node (lf 10699552943005363372067) (lf 1116999922454822970) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 8523341883) (lf 1071931485487259656) (lf 8523341883) (lf 8523341883)) (node (lf 7047258149) (lf 7231844329804901122060) (lf 7047258149) (lf 7047258149))) (node (node (lf 10403111059) (lf 3522871) (lf 11811815472) (lf 10403111059)) (node (lf 128655344124076) (lf 7084261378811794538524) (lf 128655344124076) (lf 128655344124076)) (node (lf 98530627489893313900199942) (lf 12013142052) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943843) (lf 8191075022739054264334) (lf 16040943843) (lf 16040943843))) (node (node (lf 720660063086346376) (lf 3244397) (lf 14898937936) (lf 720660063086346376)) (node (lf 1532083) (lf 9150611967044938924060) (lf 1532083) (lf 1532083)) (node (lf 14430134419) (lf 5239505895649074839560) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 8117288049742616723476) (lf 8121131061) (lf 8121131061))) (node (node (lf 8117414155484147122316) (lf 900827138461597726) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105016045559963) (lf 9298185928430976794668) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103053766813) (lf 846751501434454024) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224522429) (lf 84667764342810) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13490135177) (lf 3260687) (lf 882802288551657508) (lf 13490135177)) (node (lf 88255274414894044227608580) (lf 1035937878545055816) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35738356260897) (lf 990890333708189708) (lf 35738356260897) (lf 35738356260897)) (node (lf 131407277777123) (lf 8117360102938608271372) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 117108257235091) (lf 3260741) (lf 8117450201319434911804) (lf 117108257235091)) (node (lf 12684992653) (lf 9297915703657241051164) (lf 12684992653) (lf 12684992653)) (node (lf 128106595131529) (lf 882808893070671932) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927727) (lf 8117360104038119899150) (lf 7449927727) (lf 7449927727))) (node (node (lf 981886983952629915) (lf 3539321) (lf 140753058660456) (lf 981886983952629915)) (node (lf 1098981675319574676) (lf 9371720695450234617886) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 121510330671253) (lf 8117206978352254140424) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443416757) (lf 792714902975676436) (lf 16443416757) (lf 16443416757))) (node (node (lf 105014166282395) (lf 1008913530189774888) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570860085) (lf 9298185932829023305780) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690001951) (lf 990866690986786824) (lf 53332690001951) (lf 53332690001951)) (node (lf 140204578824415) (lf 8560136011600552755226) (lf 140204578824415) (lf 140204578824415)))))))
set_option maxRecDepth 524288 in
private def p36844 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x120c117531585c600740555239877e12aa491d23912454c4e011852ea62304e4089530f8b7a05fa986c26505c54b3e31f92cea6171fec3875309936a09044e052098a624822983c4c30ea94c161e484aa8c4b18942e9528b86ca09fa288c5110a1a4a2a981c01503014c0629682e2a5ff158c2ea52fd8b7a060a43bc8eb10ed4bee3fa870e9153258c45452f98dc64bde18182dea5eb260c49c52f38dc61c3a978c6e30a5d4bbe02b80caa5d716c43fd92eaa5db16c4975c63b0c354ba63bb87e4a5cf06942e952e581b61faa971c3d525c31b8c17152df8b7a05f25dfc099177d4b760148090a5b71e443c6861ea5b31e443c68614a587081496152d7805201aa96ac1130866045a969c18925760344942489f92c6227a968c65f20614b3e3fd861aa59b010404252cb8fae1f743aa52c98936129c1d352c786c60d8401352c5a2e218bc83652c3865202aa960c91f1282155428685d0a4fb00d493e52bf89d245520acc2c302b2021295ec0470a6215fc26952bb810e00c40cd808ea5730a148c54961928e258230ec5330135186630e85250c314ade293852d0c2d4ad6097859ca45f1e34239922e900f1e3440352b3879e0b32958c7ad0f0a204438087eea55f0d7408183c306f507160e681c50b1121e643c898110c94ab61c8838d04254aae31e85f0922b245428c52a991f62462953c035254b0244951c555254321dc475891ea53f11b4256458f8f16163a434c97110d11ea63c587a8a4c304640b0498ba4c2262a4aec98312b947463c591d0a53b48c41b7529b87a247421ecc35702d60f6294cc35707b14a5e1c8838d04114a564769293931a262a948c5ad03ea05c2947c39d09654a3612484b0a51703440b85289a4f60242943c87b11f7260c47d528582e24a0e8dc886ca4fb49f4047458f8d92163a940c13324ff15742cf527d899649ee43b88eb120549e6484897110f923d647a88f7131123464bc88d0a4ef03b41b748e1931a2382872c1971e8d437687290dd09d2435293ac28f0d1149ce09185570b3149c6107836ea4df1e2c36287a2a4db1e0c3ae91b10f3624a69308928a38f0ad41c491c7117549ae0d58e5691af0a0c92a486190c2235a1b7c35506dd49a64c38922a4cf064c7e65265a4b2052a931c35d086a0efc3bc837aa4c326344b9525587761e0c92a525fa4a60aea460c9691181486e308921aa4bb03bc2e4816b1e9d496e478897792f225da92cc85f12f90dfe1ae837ea4af1ed43f2525585761e6c929c8c112d225ea928c35d077e0dea7a2c1891e89493e1dd878306aa1d7c137879b06da083e46789748417082c1ce820ea49b064c725524b845a492643792479306229a922cf45032e3e4a921c86111e9490623684b2a47f409c758818920e94896912814c912725e4449492f925e255e4b48956a47b1e2c3b79233071e1e8a91dc78b0ee60f143d15239930e22424b5c88f0291218e431896b0e7148de908888ea46b233c44852338c9e1a22918c8ef119f261c467522f8f7a201a916c3ad06aa0ab415191c906e1236643188d9071148ae47888bf92f222fa4a8c98d12a148a60a492278712471c4475225912625e4478496792d2259a79fc1a31e7d22561dc82bb029a23044b48894a4471ed43aa52218d020e9a90fc77d06f948762748c50a43704dc1d34897832e06247af485f90be225a90cc35f0f1a1ef43aa437986ba0de21bec35d06f9485e3e490d0a42b1ebc1ebc35707ad484e4a8898d117548464c689289acf1ed44024d639ace358c2748d64a41b4834079520f824a058a906c8ff1117258c44547eb8b6e05f21bbc35d06ed1f9e3f5873d0fcd2e5e1db83b1172d482e3c5876f23ed19de3bb87e88ce3115425ac4910712471c47641678ce21cfc33b415f82ce0e440af44b1896a0e342585209838e15fc2f652078402481606d817ca4071dec3365201908211b440351ff879a0b328fec3c9047a05924afc95f11fb25c447e51fb87961ea28d3c045234d0c5618a91f98712231c4bc88da8b1f0f3c3d445878b0e1d042c7474b8e7a1d2c2c248c992d22322167c12b02c90b26164838f059d47de1e787a6a3eb042c2c551f387a21ea28f8c1850be547be18e870ca3db12dc32e802f09992176048887110ba23f426651eb877e12ba8f4c87323cf258c49e51e5896e199426651e3896e199401d84cca3c3197c156827aa3bf055408851dd807612dc266827d23b7240445bc947116d0c2e18591cea3b316f429751b3806646cc04851d78fa21bda048c0870121475601d82a709da474e027806aa3a31db43d251cf8112028a8e6c3c90965472e2cb87391256261c4b64905930224128e4c389119a471e4c688d8a38b13b48aa51c3827e08b28e0c0550145040623c87b5020146fe43691bd930221e28ddc153074d46e64c0889aa36f22744c1887aa36b25844a38874a36709ec45ac87112e222d24a6c94f129946c62ab859682031e343088839100d03ee07d8101004d46be2a58710a35b1e3c14783a6a35711cc3de83eea353153c05551a78a6613528d2c457044212428d1c3c92343093c0b2519f8f1a1c1c8cec2970d15466e37f82870621466634786a71769465e04c824503c146561a6919381320c0a8c8c3ab06aa09d4202836ca31f04ac2ce518d87560fcc245518b8c9619f23cac7830f292b461d583b515a1) (ReplayFast.packedGroup 6 0x21ec05053c98f861bda12fc65904bd1bbe37785d4a78f4c9c9c953c585fa4dc29e1c8f90b5622b29e0c25925c147662a591d8a77f134c3bd866ea77b00dc13f80f70cae158c26c53bb8a5a25ba9c4d38909994ee608993b78efa4ed61e18378a76724dc2e853b1809a0c2a9d7c52d0e114eb64878952a7571a94353806aa75306bc90253a7a70a135297fc5a525fd4e9638986190cf24e8e2c884e4a74316ac0b9539f8af61d52473c8e7132d4e760d4803101294e6e16e825904f54e6628a85d2a72f06bc94853958b7a25ba9c9c56b099d050e0a18066a7231dbc35b864f0cdd4e3e3fd8850a71b19e4272534da37216ac9a68170a6ff220c4c8534d801e22b299ac5ab01a205d233dc67b09c14c76014808ea63314c4023857f09b14bee02680a0a5d70bc496e52d3829e055c1d3426d84da215a967c04d239d4ae647a87d2a523036c089527d8d020a6a12fc25f071149ce0fa894f23eb001c05051c7809a21b48de91cea36314c495e518d87aa153c98a518b8052471a4c6c08724f9261e04592d290bb00d442e498580624a124c1c4b72669260625b937e92f3153c9a649718dc24bea0acc03f02b125be2a592ce92db153c98c49698f1249ca4a7c08b2521251e3c392b8912f063c44b49438efe47d249ac787231519f63c3867c899712dc26544cf896e133a264c4b70991133625b84cc87b70d5c1ed45978f12165a498c78923611e663c187988f3b1e0c3ce47978f061e5a3cdc7830f3516663c485988fe31e143f847f38f0a1fca3f7c7850fdd139625c84e482ef022c0bb416f811605ba0bac08b02e905ce045817289bb12e426e44e38972138a270c4b909c105c60458170814b0224052436d86aa0db21b8c35506e1027e044809e8143022405044df8972137a492c4532319023e043808e8127021c0494095810e025247bc54f263923ae2a592ea91cf23dc47348cb91ee232a461c8f71185226647b8898910725e444148b991d622e2450c8eb11412236475888c910323ac44048af930622ba008c983002122ce4c188b29227253c4984911929e249212fc96904bd243e4c3896c90b3261c42c4909930e2612471c98711c5035e4c680d6918b263446248e9928e23a242dc97110b523764b88908915b260445648579302215a46dc98112851ce64b787388b5f24d42d7451992261462457c9110a3122b64878518871323741c4488391b60e2212fc8af04bd2166456825e81af220c06b401190b2004242dc85b0021215e42b8010a383150c04491c0a57b010426a529b8f164a6a958c463256149d63c79274a56b157c95a4d678f1a359a937c3cf24dd48f635b923ca4671e3c91952018f1a48025cbc3bb172d47ce3c591f2a3f71e2c8fd51f78f1647da8f6c4f923d92b461db8ad090171e3440548058f1a20122b0c4c10ac11e9e3c587a68f471e2c3d144d3897e134a404c78d1011038e1b180e28f4b1e2c3d2437b86ba0dea344c78f0d1146763c7919c8d171e3c34546858f1e1a128c8c76923211a1e3c786868cab130c32a44d1897e134226cc4bf09b1135e25f84d689ab12fc26a518f8f22463a2cdc7910b3516763c8859c8b431e442d0520b897e4af28d3c6c52415258e25f91a6928b258c4a25285810e063c068928501294e2e01082d503014e2647d8866a35716d48d553878a3614942f653858cd219ac3aa538384d203c29c0c3230e19028e02a80890972219c43d890700d201ac05080a309be04842308283238d4dfe01a82f70cca21729bec7bb05c14dee02c805b074d471e96b80690772471a9bcc38911b625e44638310a6ef152c2d8863d0c2d484e90982b490d723ac4355375836a1faa9b9c03100663daa9b8c6e3063a0b729b7c50d26db1f442e9536b809e4b5a9b4c6b90e114d9e3ba87e8a6cb12ac9b1c3bf079204429b0c1b7022146ae2d987549fa346ac98e4e6185860e9a729ce610342394a730ce61032a3f429afc36b01ed237e1c488f711bd22764c1889ca61b4c340cc81a51fa14c36830818b2025491e372930c9273491c49c535d8daa1b4c327868aa6b71e7c42a4fcb9f963974727818d1d113f2e7e5818903463ff27e5d04b032e3f2a9acc86710df260c437535789124452881d0ff0f92440a9aac2e326a70d7c8d5535194d629d440c8a70927b24f44b188fea69f0e340b1534d8ffa0cb4387534388d64d0c10843ef86be11c41f7534b89560e441064e4b9c9606840c581a51cad4d2619491a89c974d240d681991c954d2673281951fa94d1e31885d2a68b0d7c1f75343872212aa2cfc7910b3d4d063aa86df098614ba44dc89b01e62604442533f8dce1d5299ec485082d25564bc8954977f1b8c16f496d92da1ce259ccbbf167108ae076822aa677010c0db80db02314ce61ea931586521b8c98a4e538316394a99bc4bf09fe4af299ac0350cba2172995d2f51231221e298932a80e3260c443406f80e200040375333a29e151c78c532b897e4cac2f553318afa15dc36f51fd824e47f2997c7810ea94cb643988a904654cae2be857726354a063c89280a6531e44099859e911325c444453279136260447c492d92f224b2991c6e726454c961328026a6471b943aa532191362604452531f87a20e9a98ec32925e54aae2d892aa915723ac455531b8dbe14ba93fc79124fd1b7e37086df0ea94c6610292cea62f)) (q (ReplayFast.packedGroup 6 0x1a8c5d14b9f8d1a141c1668c19182e1aac5cf5339802a004c09b53158b6616c42cd50bd8b6a16dc2928329016e42f43df80af25f142f612b951726293de62db8fe70b6242f42d18525030a071c0e58f791cee00c4068808f10da46e4a00941702ea078c99c8ef2aabf1bac45653d1809a4f44436555d83c6185aaadd1e90ba15566a9e84e92aaf246447d93f0aaab169429d88aeaaa70c4446288ba8beb015427045ef8bde147c2fa5479830e51e2aa8c03529b1553e8f385d6aa9b015426f554b8b7a080430b55498fa21752aa3c04509a54f5e2d593d6aa8b24f42ea554391422502aa0c4cb127a1742a9fc029009a4b3c05092d700d2118408f83330506462aa9ec4e9298954ee290851f07c60604a9cc02105c154de01881a9011d54d602784deaa6700d40475531896e00d42b581a9011e21b44388873115a23f48f386ef099d51ee09f818701a203cc44291bd237251ea915c3b3245554be06d952d87c606028fbc6c923ed54ae3ad8794aa5313a42768e048e6304841d78149111e224490888cf0b2e1cc41b74291804e4b1c14883a6a4570aec91584908f73047c10f814c8f6f1edc3dc852eaa4f08ec0548210aa4b118c3f7552389d21552a90c4bf0a6214baa8fc535039617b2a8ec7b510721f8aa8dc75f0f3554663d89298aa2f119c9a255158ec617343e9424d849a10cc25755138f5a1fbaa88c763076a102493b550f8eba052492c8798891b115c24647478e761d1c2c554e98eba206ca748798aa1b047ca85c0ed02910fbe0bc83eeaa1354245d38ba50d222e8aa84d5090d561a7c60e550998421a5460f5507904e0edc3cc925b091954163da88068c4b16943125461811207d42d694a901414796438886f11fa4794a3084ccaa0716c42a5852eaa0300cca7fc2f7012146be3fd91aea9fb1efc97054fb88f2202aa7cc955125a53de33e87370b2d51860278867120e01a403584e107725182a7ac8692621234e46088d2a913522490254f3836a53c62db85eca9df0c148e054ed8a5a17b2a75c79729d3496c24554e78c764f62a72c04303a2026aa1ec02b2879538e2c1939ea9c316f4a6fc1b724095376a6d92a12989536e01494d98346023aa6bd4c30aa953562db8180a9a71fec32492b6a7b3152c9ec54d1a7a22192903c1af240d533e3c586cca99b18bc0f3853d29921552a65c881123d532648b91bd25f54f2e06893caa98f079c05054c58c5e1552a61c86b123d53063fd8618a97f013c9ffc02927fd52f646e891aa9774cac2eb54b98a9a185aa5bc5ab115d52d6a118754a96718ec2f854b1a37a5262a57c01b010952b62de8210a95723ec26554a991022452a53c02f0a8613b497d94a5a50e13329dcc0452771528e3be8378a9430024035549d89da00bca4e549f8f764d128edd1db04f552768ea866527111b9e2dd86e6a93700ec33284cea93301542a180a0a62300bc26580690ac64c42a4bc4cf0ac6519a9dcc0db27724ceaa4ac50924150c2e2a4830aa9270ec43cb548fa91e03caa48c5f10bda1ddc3db8754a91f001c034548d81a25192a45c7bd08e62012a44c47103014fc601c93f0a90f51f404d548587da1f02a41c1ef0c4e513aa40d3e3289651fe44089408dcf1b9c297547d85fa0322a3dc04d0a2151e6015804d287a219c432889d237a1442a3bc1e725f551d60df947385fa026a9e5c08b097201540f38011279551c609985a09cc30afc73053b38b56519431391b9276551be2a288aca8db0f0c1bd546b911a2502196c4c714d90cae195832d074d05be1ea816e8abf157c2cf53e38c4e4f8aa34c1bb01b60602a33c0cd001a04641b2827ca8cb07a4a31c5ad02e14e0e9c18856a7ff066c9ff943c8cf7150433d5461850a484c4a3545f8aae165c2b8926912555166a2c8084a8bb237c49985971262169c2e85321a64208b2a2dc5ab03ce4f3c0b854598582031aa2bc8d911760aeaa2ac7fb0c91514e0a288df126551460f180a0a89f512c116944d915221fa948c1bb2521512e2a3944a8a23079c28880a0a89707bc050544980aa150c0f38189288f02848df808ea88b0f0c0b25443809a01a2a20c0350cba50fea10808ea87b04fc034543b89c249e405054398dc64762a1bc2dd002e026aa1ad27b272550ce4458872a8630ba4048542f84ca1952136c26d01ed50b63b99408a85707d44c25429a83e4702a13c31705b950962a381f50149508e088877f0225508693d84cca83f21ec4378090a83b0444089941b8efe0de2a0cc77d06fd505e068818f129d50562708305282719e4386541190ee2452a07c6a915f950362e083ed0301502e2a392cea7eb151c9fa5409878a1e92a03c0dd0ac14fee17482a727f64daa08dc4e124f2470208ac11b002a0452a02d2dd26b24b5aa01c5bf0ea950060c793cca7ef4fdc04753ffa6b2023a9fec2e923aa4fee9ac92dca7f306a42b5898ca7ef21c44348068a7eb07d405053f3a37e47029f8c56b09954fbe43d886f01254fb64368094a7d708d405553e988e61ef440553e792ae0e229d8c54927614f962d58174a7c716942e851bb82b646ea9f0c877011d4f7e2379344a7bb241443253c7a78e4f5a9edc04302314ebe4b787fb275d4f663fd8614a7af03440c981708f7f1efc1f753d5825a04c401353d383c623e49e8d1bd01414f3e44f887f01414f360688170a797) (q (ReplayFast.packedGroup 6 0xbfc12b85ef0166029c0f1820304261dfc2c0857d0892038c02482d5004d084e3ef82fb05fe0ca409a82e52ae20d7c8d5907d04263aac3918e9e842717bc83e8563042641f47099589200614242db85a31bde368c90589851b25084e5708212a0fb14b42928fef8cfe1c32109c5b70b461424a00920b04252b8634685ef0ac616dc2d185092b12400c570920b00521c94391957d250a3fba570c7250e4643323dfc89f10e60252109ceab204226147dd41358a5a14943c7878d0e2504c619485b30b6e14b416e82df003a0d8413291a904821efc3ef844f0bde1dfc8d592190f16213a096c2f905ee41f2087c1350b6e16c4294810f15c204b423882d527aa084a096cae1021e04d409687db22d617ba096c5b70b6214a4aa38213074a04c4096957105a2009a570c10f026a16dc2d8852d255a1efc17082df06c209941938213074a46ac3ed8ae10bdd4ab62db85b10a52128c3ef844f089617bc1ae877f08e2084c1d28131025a4c948d5410f8b6216dc09a92ad0a5a005ca7e82e10f7e128c3ef844f0bde043cab7c77f06f953f600b81350b6e55bc17d831d29f955beac284a30fbe17bcab785b3262a55dc2c5557f8cca39daabbc77110a955be02280410189027e026809eaad31cac876556588ea11c4970522b88aa0cdc141922a92974a4c4a55547873e11d4ab85493866e0a0c3385315807e010c0624deb89f213cc88c44fb89ea13bc27d8deaa2d7176c09a8ae18ee2090442a42cd83ea45aa09ac2cd0bde04d43b887430e76095c2db85b50946545c24d84a70b6616c44258ae10e0e4b84010801d04c20e9c2cd8136982f551c60b4f039fea03447814ae1859a17bc09a877b0ee215f42c08257094612a4253852d0a4a1c341828325262a02e416286cd0a162b8298ac1350e76095c25184a90936129c29685250e1a4c5412b535f9616449e3788b109e173fac78580d11ef9438e3af949292cb25dc4b250cb8d621a6c61050c78d321abc3598bb49f3b40247888e93227650ac7ce5003806a4a242654fed8a5a14947bfc78f0f1a1c2277dc4ef09d6448a77bc02d10bb013403544c98a5a147c04d801705c104d612b95652ade0b342db85b50946545c24d84a70a5a1494425870d0f1a0c1419281352ad213241704655896e2172264c84b0f1a095c25184a90936129c18180b9012e14b46e791ab099219526e7c5290732018496344c9858a17bc2d891ab074e3bdca0e84c909ce1b4cac3958921963ec4068958b1f49132632b85630b6e16c42d184c90cd2432cac380d12afa3ec43958f88899313246e780d12aee1cac7bf8f691efa526c47c91bd23823aee3958eba9def195c2b185b70b62168c06680d921961b4c33484e7099313246e7cdcf0e563fb47ec8ecb1fd6526c704d2872381373e8058fef20063684a4e8fde899338243958dcf1df63bdc8e0887b11f613247be819121893bde75d81911ded3bee86381911efd373e78584c911fe222c77d90c71efe42046e7802b26bd3bee77d8055009e35d2785d0d32aea3be277dc53911f223f48de91b9120a246c8e0817109be15542ff8f009c13442cabb81911c1255d478b8efb1dd63c2ca4e8d7a9c13449c87191471c12527485455779b223e5c7cf8f71293a3e02865c5b12b0e3c0e78195770e4655f4abf95750322442a781cfb10e563c0c87c90cb2b023e22ac5c4f11c255626ac4958b09e63812ac5d1432b1313bc27d8dfcab0f16dc7fa8723202104d6ab7884b0f1a16dc2da84a32a2e12a42d985b10a5a14a495a859d073204d48d5826505c2009cac2c097060555be2968525107e1c22ab2c78f04ae128c25384a90b6e16d4a8b82cd2ade55948d555798d7a1e9aab7c78f2ae255bc33f87a6a2d72bac56d83ff15b92b862db85b12af23fd47d8872b1e06437487c90cb1f1207d40c88ae09f63442c7948fb122d6560e0689581832255d27facff50e56405aabdd1bd238155e62db957b2af255fe39187251df555ee39187251fdd55e62d8957b2af255f639187251f0155ee391910aaaf303440c895752aef1c8c39290e2aaeb5094ab9d1b7129d55c6970924706c246aaab7c707109555b635c9232994f47046538d31282e32fa166c257094e126c296852510761c243c7870f059a023425184a9262b16dc2da9517262a55a4ab5c30305c155a62948021003a005c09b8290aacf13d4277911aaacb34dc3958cf4a673139c919916122a213442749130859b095c42285db09521f6c296852510761c2438783250f1e129c28f82cd09ce4ce4163867f0d7646ac26895639a6e558669484e91a254ce627393390d1a48ccaa3c6af0d661a945d953398f1e147c99c80b91d5631e433f91aaa673031460c86d50cfe551c33a4c19a4661344a004507a6f60212166c257108a176c25184a90b6e16d4a8b87db0a5a149441d87090e1e4c54192849b094e147c99c82cd0a0e306299cc78f0a5a147c327923323561ae41b082e118f2025c26986749833095c2db85b52a2e4c543c7851f18321a243a883a72672136475580b9280342d487691311c2652748a84c198f1e14b428f86d50cfe46ac1b082e118f202e404b84d90a05141e3c7852d058e19fc8d5836105c20c0c05c82c4859b1e3c346868924661d4413283a705c24ce426c82cd01720c0a166c68d0a0e0b3460bcc170d4e1ac460f4c17974e) (ReplayFast.packedGroup 6 0x2b3c55e4b3586d62aea56ac04d0a7a4bec43c8bfc959f2b3c0778ad491e70624a9948c98256167a427c39d071a0592404d31303011efe27b85548d07083c1b8467f869e12c22efc5432a99176e55e8b2501da2cd2285c53d0aa9112e0fa92fa864f0bcc04a42d18a621342159c1d30229084e3ae87988407178c3bb87e282eb184423c880882c7058c773865d1de5058e332865f1e21055e29a81d50135053e8658ba70d2e2e9209ac04d29a201aa096cbc10d462f0a094c0d100621efc0ba41258fb64d6a07fc1cd0895038e04b914309ee446a04bc4ed09e2448a024c84f0fbe1f6c07180490b6a16dc2968303012e3fb410940e38b6e14b4292831d18ba080a04bcc4505b9012642787db0fbe01249da884f0bbe02f405c87db0fbe176c193812d01fe01242d985b1042a025c072814f02ae010c8c78119049e08ec01080e31fda2fe2071c5b50b6e147c40686f90b8604d4970812923564d149a9868320fa193c22882c50a16058c7099589024a038c6f78dd30cba0cdc5d1416382c6562499c41638a160b140718c19173e04940b18ba316e62e745d08ba902461d9c300945e82c70a0c15982b109220c4446488f2824b303c60686ab1735038e5f38be917062fcc5f78b9317e22fb45f583b30d561804091926c812f02e442787df009216d42db8097268a0e749a74097909e02f405c87db0bb60c9c09680ff04060c9404b878f235619fc32782c90a0a305c282851f1831025e2d885b70092213c3ed82030652177c26482d1060a03fc05e80b90fbe0c9c09685b30a5a058c8d5942f0cae059c04b80e31c0a1cac6ba8d8d1b32372cac18dd681c704945fc83cd0da6139c29480e3004e012c19483050272319461f872b1e1643147be81911fd53196891802f271201a261fc02f27122ff20b1c3a50726058a61dc10b2add232e465895a864f0c9c2ed884f81fe01241278854864f30ec4c2812d009216dc2d8851f0fb6319442780bd008a02bc26c866f0e8a193c0948305064a0c9c9698c3f18d61c8c86f4c6b9e063e2261fc5b70b621c943958fb11fe904a62db852d0a4a55c49a98712824b14a40948125004d213e09687db18ca26142db852d0a3e14944278c3f09b1319629681311fda46aa427c7db0b6a16dc2968525002e213c3c78c452ae231769a9870e988b0c741938303268a0b8261fc66f04ca193c4274c3b81fe01242f7824710a904b6024852906c60d840968c3b008201cc0134c3b86c60d740968c3b07160e640b180489877071c2bf8047023104b63a1835f04060ca41828049027204b469b8c9b0a7a01348e7887d10d2344c5fec4f7005e01a216ac2ff221504b63a183610a5a0d7c17082e504060ca418280490b6616dc2d885a3025a2ff405c858b130a311462e8c3f1876311463282d5192530fe67f8c71187e328262ecc451906342c16ac19505a931166358cb9193e30fe0d382d49877509443d886f18f22ffe01a809097fb0b9462e8c3f188a3104a1580d1187655d417f8191189504b60aa8c56821f14f48e7410986ba0d8c9ed40ff809214a43c583d1025a084c08781c702aa053c3d38bfd0bde042407f802717fe0184296832912f255c41af83a697ff14b42928681064a1c325fec78b0a5a149441b88f70e1e0c9418e8bf9262a373a27dc4fb1bd637b25fcc325064e0e9a4c2c1cd0fbe17ba087c12d00920f443c585b30a5a1e9c08781cd09461f7c42885ef0b1604c48d5921906ba1122098c6690261043e096804907a21e2c10985b50b6e14a408781cb0172058c907839d02524d1401380970991043e1e887a70f16084c2db852d0a4a043c35b884f8e1a1c2418e93532ad5043e109852d026246ac1af810f040504c633f942e825b01243ed8771048a17ba087c2e1063a0c0a024c1310e7e149429685b70b6a01240e681cb0bbe04b4198810f25f24d4c9a2884f0e260e6c3cf8688821f2fe402481cd0b6e16d41939345130a04b417883310262149429681cb021e177c18182e104b2329c3cf8f7897f301240e685b70b6a0c9c9a2812d066204c40e585df0bba14b428f830305c2005c65784d8930b04b402481cb0e563a7a096c1310a4a147c29685b7009207340e381cb021e177c2ee85b10b4633246a6879f0ee604b4254831d10a24d4c16f92e105ca096400b84d91ef2261472087231c9126160e585df030a16dc2d88bfd17f239bc7148e4d1cd639d473b8fd1007223e44c24bf99f3a2fe25fec1cb039a3a1a5fcc36b17f22ff41fc8bfe9f3b199432f8e929ef306142db85b1012621d445b90bd0e46072c0e381cd0b6e16c42d18f791f3a00cc332827d1f760dac88850bd9e4a024c436901122be3f468dc91bd0a8e49ca096cefd1cfa04b48758f8328563fc26a6ccc9026201240e681c70bbe17743c08855094e0dda664c0490bbe04c4657c76f194f092442a484fa6a6545c42749858cba13d426642ed877a03b4a8741318a4a16dc02481cd038e072c08785b10262080c18e8ca70b46332464e8d0719ee31f46578d4d03ea0bb44c24ca7809207340988203063a14b40e582132ad52b8601a943e85ab0b5401a803119410b5604a886d237a46e46538c9a84270d8413291aa840704d4ab841318b6e16d402481cd0bbe4d4ca8b8850821f0ca49f5801d25c20d7c7e84049821e42f408781310b6616dc29484a30fbe)))) (q (q (ReplayFast.packedGroup 6 0x3a8e75184eb1d294c5e0d2862718d624e498b55fd834208baa34c5b728d13f56243822e9e7f06840d38f5a912f225c79f819b03523f5279fc8971e7e3d3a7a2c1a103363d12afdc1e12baa07727afc49f089d3d567af81ad03523d527afd04b034e3d7aafcc5ab0b4a369a993d3f1264e4f5aafbcd490ad632b27b1d07503523d8aaface150e3a385aaf9c1a327c557c62a09534abdf5734aca55ed8a7657ae2d688acabd3458427c8e0482e716b40f48172abcf174c2eb850d098e1552af2c36306be0602af1d039032e3f22af0c621270d577e2db90caabbb1dec2c555db87da4c1aaecc5c128054f7e17093df05b9575e010817aabab036c0c155d3888e05e422754cf8f1e533a9f0c3bf27c14aa626692a92b51562e0938160a3b700ec8ed54938766524aa30c54728c14f2e2a193caa9d30edca744511830e1442a2dc18d28b54f1e01c93c6a69b022c9a654eb868253aa912c21d244935d60cb8d749973151c65c553d8a7254f261fc4f7187d50ae2d6942a8253063c094550f877a543aa86c3af2a194ee69dc84d8a76706349d953af8a964ebaaa6c5432a99556e1d8955a9bd706346f5556b904655aaa3dc4ef2b15431e015947a829f431c0a740498c820122126c3bf0499549e23a9526a7f312dc9fc40d786b6035a42cc35910b14e4e01c9392ab071a3cac14d99807e36622fac5430be9505622f941499ff1d7c67f55798ee255e2098c6e5026126163208984aa370ec4a8d551988be54629cac20127294cd60c99334928f1a544a354e58a6a53929adc43326b5551e21a9546975301145d444d98a66136261dc3c318755746095927ea56b1e4495a526f8ede49baae7c85710ca01aaae6d2a90999572e234832eab93169430455bf85ee56faae3c563272d57163be866cab870c7464f5397807e05549cb55c18c7a17b2a1ac035286a54daadfc35906aa00cc13e498d896e263230ec0450c3956f609f80f0a5cb06ec9725433a86603c294dc843253556ee0278bfcaaaf555ca6255b98a7213c460755b78b6e07042f955b5840216f40d9817cab670f443d255b18dd222b2ad7c02505b956b627491e2ab5703f401355a98a76188c2aa55958a765652ad3c04d289556962d285d2a60f130498355a38a6a074402180db0b6e4cec08985f3291f1de49da548d830e5232960c1b701b64c42446c62f09ee00bc2b5813f033e4b04435888d291d4c6e9d688648bb312fc2bb85d9263547be37191eeab431b8c657559f8972169429f88acab3b1c3438584790dc2566e3088806a40f16f490355998b4a1752a64c53d299253125d3c535174d476e8ed84ccab2f4fc40a455958c521552aa6c4ed2a9925260f785470c4e16944a455938a7a5312ac8c5470141563e2ae859aa8df1694a37544f89e619ea473c1ef289d1c4622f87b107ae239c3f7470b8e22149c385555baab6083c871558d81b605eaac3c12b02c13f2e3d787d29c97392c7e555858bfe2faaa36c77f021651b2ac1c2870dfe24d2ac0c75b0d5655f61dd8796aaef0ef4109557587761ac43ce5225823e0ed4912848caae3179c22254eb87661ac43af883129d555be94992b0a3ef1dc48fb556b8eb21ac43cb556585060ad2aaec76506dd556e3af836caa8f0efca97c77906f1542e42283cb23a1541e2f38648a9ff040c0eb4be98ebe2fa2a7ed2932a2553c63d687f0a9af14f49e8d3d12639534694987eea52b4a54246543f921225d293dc03529fe49eca4d48b5916a09f2a18c7592a0d4a0e31e82569aeb16ac6ba9283012550be4968930a84b1f7c2f854158f621fc2a00c1ef203d4fae1e0921ea7b71dcc9ed53e188d612ba9eec3c506f54f6e1e287a6a75b150c6495381887e17ca9adc77f021a49429a7d34f1fa6065c835534f8312068c80e5339a67206240c78f5ca6733d340cd8fd2a65721a40335325a64a3b6c0f48f30a64b07d40f3906ca62b064c72a531389822322957c83723a14a7e1e5883f253d4ab614b832e9293252430452a3886e12c2942c1a3012549ce17f8156a41f06fc04d51c3806650c28b5c7e10ea9432e0dc952e8897151c22550bd85fe026a83ec19f23853fd61e682c49fdb1f543aa4fb187420b127bcc3c306ed1c4e37187129e174cac2e94f038a56009a028c05103d60282779c773255d3b9ea6880689cef078c09c82569ceb508c2c281129293252444080a080db4f740364ded85b600840c04deb8b56079c0b94dcf8306008416d4dcb81be07f40be4d9981b2054408b4d75832e05c26a6d1e90125342e02084d699ff0ec41b84cc988ca1fca65cc1ef026932be2a79380994f07b497d4c9f87c60b7a404c5c107ce202260cc5431831324e02a91bd120a50548e74c718b5606340b84c6b834a189c2d2936c98cb00bc27b84ca98bb13fc95e4c458c96197436e93ad1269306648291bd00aa553405085912ab9303e02784e0981b0bc40484bfb8ba64f844a04bf381c215825f8d283011d2fbe0d1955b01252fb61d7950a97d7048c49845758b8e1d8c2ba4be987621e625f3d56504212f0e3b983c506f12ea629984d2974f06fca784ba580fa0f340ae4ba385821b525d0c24f00fe057a5cfc1951fa1136602284d8973b013429e8b9ba9ae01a25c9c021002e045a5b9c2b524a61e6a567c34905b9176e2ed8acf01d62dca5c1d2a3011d2dce0748bfa959f) (ReplayFast.packedGroup 6 0x21a4a9f4959ac562562b3cc2f905ee423a6f2c5a51bc959de2a585b11831587e04f9683130257a639390b8ab634b749ac9442a2db4584855c71922f937068b084eb228535ee3c5878d10a5027e05f809e81ff52948b6409f81fe56c46bd95e91b8200d4b3b84cd120621ac43b88f9237a12a402692dd130201ac17290ab053a027c1a9863f060a502c8544f29840206cc1f1930e813f197401a84cd120621ac47c91bd009a01a4a20806b0272061414e8257013e0d4a6bdc0ff2b6235ec4c08eea9af73ca427c8d7aab6303fc391961f294b1c8c4c090b4a7a71c646c240ff817e03fa8c5d15d0ad63eaa772c7191e6903fe07f8e0501fe3b942748dfc9ebf1c6470a4ee581fe32464c08dc2991b3c942748f1881ff5a1407f45fb85ee42922e2d6810eea1b5207fc0ff095259e44c085c5191a42922e2c981009a12dc96e8655200621b44378919214a1c642858c910bf6171485d4c91810e14f4ad845fba37a021c29e850b01421ba40f188ad0b4617142fd896f22e103fe8c582f701fe13dc85240ffa3160be417b82e50c8212a401a80ff009a32348858c91009207343ef831d0be221541a9851b0d7e47ba646c04d05ca00d4646830506a60a7403586f32711324632084a9221642b40e687df130a3d7c2a485631876132c9e98256991b00d429e92cf0de6529207fd18b05f20bdc172864109520494b438c8d19223b940e687df130a03fc7af937110aa21443de82650f421d542bc837cad0f462c17b8ef51dd552ae2b194aaa317462cb42c4c501c55a0636a86d30c9e19d28c5c03501220cc44c09679006a21c4434804d00d601a443691bd0d1a429429e80a1259e047c230828319ce338c8c5409f83c60c1404f567993023bb28f2c03523c93bd638c8ef4ac27199437b54a183464d1a194c32928254d1e3e49346a67f16dc0e085f0a51706ecb09524785c6491c99f422b8456528486f9083130213a486c422b84561cac8e5ce05214a37ec8e54dc193023702115c0b30455366628d85250a9a4e1cb4085f284571cacb428dfb0e5654ec02b968509ce528401a872b20be303443888fd10ea22dc1788d371a76153c85286652936158c19486e32352078c392872911ee1c348b0916508f21a043fd915f04563eac01f8159074e5a1c9458d988457303443a90a510e622a443691b9116e0bc4046819b291a4044b3c8259236609f41a0822aad0f015c19491a91a6e34ec042927d024e0e9c23c88f6ad0b5284395968393024292ad2c6272b494ebe10293aea5670a2c95956818fbe191ab3fc1b502fd55262b585a52a9159f6276936aac7f58fc034516dacee19528a4d14922d959ce38d872522d92fc60c48bf12ce559e637192e12cf20b72945c29d251508c63158489046159ee1ae8116acf30f8c18156778cca1974855514989d64522b3ac5b7030559ce0c49464aabf557c2e956718eea19d24a5c98b0fdd1fc63f8894b0c6925e64bc83a6acdf0ca4371870ca3cb14e48f2566d839a17bab35c3bf074d59a647d91e2acc70d7c1b092e0a78f16ac9e354a1a94202bcb315667926e1752b31d6631d3d59962a295ea8e0f1c1c3665663a94202bcb025543acba550c9eb56618dd21332b2fd3f1127a59762d5856b03261742b2dc59f0c3d59663959648ab2f0ca4386489992662264acb56578fa206642e952c38a9a4b0ab19c44f05a61122b05c28b058d581e23484aca943582cb03963329415946017813f06d60674b2891dca943528486f495f899a257c37b5655890a41a2b29c621174d594600680f0ac9f1dec2c254a19c0a472c85251db827e3eaa2a0c6d90a8222b28e5c02f23c6199417582a71206476c43594a08ad315a42b291caa31b078c8c65633ac0e582c39596332c931c6487756338e56411439596092c9200bc87596332bdd5936017891911f6133448d8869122e24140278c0f2b7601ac909c947050a051490956498e565922b25c3050e15592639395a321e1591e31790e8aa9f4fc42b5819f2a9e23fab22c56b20d5590e0e885ec859f4ad408c811307860b3a6dbc6231b6d52ce2d894b2ac8314d40e885f2ac7f039c42b495792ae25ea4a9c90f12a6251ab1ec91b2b291c4e2a7878d0f1e0ca43895607815a581a0bbc021019a05dab03d6071d3d58ee33291daac7311ac21b84aaac6f478c841563581be009ab19c665210558c69298796ac5f00fc0a880d9022558b60dc8180ac57244c4985629824e0e9ab13c15101b204dab12c7230e3243eab11c6292589582eb11960b1bf713146fd5623815a588a9e6cd2509d63502971c187279905de9718176ac47582c74f56178b56585ab10cdd30e363852b0fc4f71c2558762748e969bf7038ca948dfaac3708cc49c85d6ab471fec47b53c187aa4f02a1bc53503aa0bfca1b5467913a22cca339464a7034cec0db85350b6e53949c095a2ac33003407b5617831a1742053c01b037e029c3f5520f8a6a483a93ec26124f958560df96138b6e17cab08c72b21b154ee38d9162913704fca46818701a2226a981c9610ded18260f485ad0c11132617f83e3037a54ec2649303013558360cf960cac1f036c0db8112ac1b15ac9f1417f8b6e05faaf5c08b2bd557562de95d4ac1713dcb0396098e56374aa48d4910a5d581e05696058e5639f2b01c3ed0faa1f02b00c4f509d24542affc46b0955)) (q (ReplayFast.packedGroup 6 0x40441039383019a5ad2649cfcf23b6442c0f08fab22c20dac7cb8aba812f40cc04b8c931d3d413e8d585310c7617ac42885770fee1d527cbc37f0efa413a649cc93010e476c016804f09723eac17b8091033621b4438854110d222242d1806727060334068966b2021324e8ed802d009e442c64982f3012a21c4434806909ce3e5c7d5504f97860dfc1bb83c10d9a1cfc1c7868aa0671c6405a8e049f2f0bdc81988711112066c019836b2d9a03e40068563116a195c1684097812e1c648274097816a025c6f74e8d89e252fa04bc0971d1a1c647cb4e8da97e1c6474656df89da52fab6ec5bd040e05f2b6dc0b51b855b4e06d962cad7b16ac0c69346993f448c05a952901fe5b4a33dc7cb2d7913ce17d8c9e80db13cc02782ad00da19eab6cc3bb05695b5e0d596d58fa2175ab28d1e311fe222c33282f52ca15b4e0588e9e9bdb16dc0e08deca79b0dac9e6537f89024dfa819c03120655b4625f8041258d57b618d92488df716b40f48189010e15145f8808f001e21b446d95ed0df6182a193c033064d36662bf8d98ad9f282c1398a1aad9b00dc0ce836b01e15b2e09585a0ad930dac13e56c7ad8e38f401b8e6aad8f00cc0188f6c916b069c1b588b501295b1627484f522b1580647e84ce9d473a8c27484f51d353706b008dc09ccf18bc3118e669d173a2c0c58e689ffb063c7fe55e38346578ab61c127283949169228195035a3d3ab45c1890346404ab22d6451eb94a86950953ca2d717247db47d98fb245aa7acc78b0f1e1cec3a2968a9e933d640cd81891e913f3e0cd81a31f593d667e7818f1eb15b0617d82dc96832d0434b8b42ad7f0134a1e56bd890e105ab5dd4ad03015ae621e8116a3eb079c8fa8c70ad6f10840c155238a72548a6f6c3e31bd95ad61f18182ad67065c7e856b19786045aae0c63322a948a61dc804d259e02841419228838f16c40e395c08c4b1f343124d81ab523602b57c1e91d9d5ab629685f2ad5700d4048887111fa1334437891910da24148de90032882142a914c11f08c248a2491c57112460522b51c4a906a55a0e34586ccacf7151c773567981b659de0d78110a96b099409394b4ac97079c638558588520462a20d1ed125d4fe62de90ca8e3b1c741884e1f8e3a387a988c1ef29314a9e1e88160a07f19e4b25492f8bea177ca4c91c1050e24d449795849e7f11b4387498388e2084207fc0ff016a260a07fc0ff2d05324e79f910a81ff03fc01a93111302024438c886d10de2464aca90b7192618843178eed21624274b3b90b2992700d4048886f12324a9c28585391dd10c862a1854b19250c7e18f8320a0770d8cb3d40ff81fe59e26ccc1d31b3140ce0cd809499231e3c3c586d281ff324407f96831302260c16082fb0e4e40cc38c8981216d40ce18e96a521713f9e8e083052d493f2641c92f29b434b940f19498992300d4648865d099a240c43b868d05ee3684a20955103123f2495d8e071fce5aba7e4c2f72882062401a865d099a240c43b955101ca1c8cb574da185ee027c6d0903486430c841d34c9199220bdc7e4903b1c0e40ca81dc2f7214a3f9e17b82e5206606140cd81891e8216dc1f1818100424dc438c8f7a9f930bdc172809f206a3d4c9fc9033207206140c78fc90b6e0f8c0c0802126e25a8a648c2f7013e324481d9033031240fcaef8fe6a5434a84aa84c91813e0bdc6489037206640fe07282f705ca06240d196af1fc6492418e87192175324681f903303120bdc648503f85ee027c81a8983013e5a8c160961f094240fab35c1c12a5947b68e086ff0be93dd617d92489c1747443d287710be5381e0d1819b1ee936c61ae966a9b230c749704c91abbe3f824c1c09f1922381c4c18db11c1600d432e84cd120621dca209551257606840c48d9093075aac8f6890310ee381c4c0944113065ab4a6d92bb03125abe17c910b214e3dc4aef8fdead5b027c81a56ab9c0e32448b056a98ff64bcab53c09110de246443691bd0a7a56c4b50d2fb294b087c28552f3863a4bca703cc91294936864c0809f0e4640ea6c8d10b1b42381caef8d9099233244b41564d920a21b2924d0cb0a5a327a817d249011d32468178c90a3cb1284a16502fa05e260401a871906621a3404891e521394c464c0809f206d4286421942ca05f0be44c096a10d1a0cc481787192c9a4284988908cac9b260429c804f2c9a47943df931d0de6089461f531185ca260437195c31fba0624819c6f315c140be17c82e513021a3404f8331206640bc027871923ca40f498e854f23de1b8c9b881850cf2570c01080172b723f24483890b031e23ec43593111ea55a962508352ad471c6481e503f8e4e40fab50c08d013e030a9e6c7cb090e106a04fc0b7013d34ce9e684f509d234cab4fc4e91f415a7633a86caad370d7c1b082e2ad331b5caf54c559a4a13b462a4b7387762dcab4bc4e922a55a568af84e9229d5a4e8b184f71c2954a6a9484c52d23038c6fe541187361a2a860c6650cba43028e2d1c51c2d13e636c941089d713e4b4884eb1bf95a4670984f989f213b48a8568f8a8e22b2b0fc31d05f60d4a6fdc2fb26e1027e05f961f1bf6587c274809f2d1b1c9c8aa568b8cea1b42b44c7190e4e46029e1d3c327e13b9e0268ee6ad0f1e3438556858cca197485a437386e60e9ab15c727222954fe48b891b237a) (q (ReplayFast.packedGroup 6 0x223428c82f719b914660ae8519289200cc672488d8a3205740c481e7012621b48de94991a51182601484f12d4d14660ae8519114a015425c860919891efe27480fe8c1314f4044835f06c631bc0c2809310da21cc8de91e70142512c0f187bf0306223430448a582ba0bdc643871919dd2216046858980c6030a28cccc50b1205746378185110a21b48de851918ad22362d1862f2abd14661af8363009a535ca2581e30a3122160c292bb263a024c62081b905f2312a2c4c15d0b1221b44428c6f030a023c0198cdc910b540465b47bf86be0d8cb3a4589a37a14f41af83630f7e0284a2581e30b111efe0ae804b2da2343cab080fe82bb31e405d815c8b1332fc28cd2fd1a61057628c853d02ba162402a804d18a116268de836106be0d8c05091cf03c60c14980818282bb057466245198a3231e40ae8865110a229448b8937158616246378cc48b1306142c48ccb18b606dc0de804d19623424a1e813f0056139c27b8d171752158c675836b01f11626662959309ce1d0c3a981b7037a1efc2c48ba88f7f18bc29e888d19421efc620488d8c5e2234496907d18992236317888d0ad6459c6254ac3817631e2560c0372d91146663c815d2daa33120aec15d18f2079c29e80891582061c0688adb0c5e16aca2d8c710016227c8dc8519126e2b0a56dc1e715b646f4a4c8d2e95b7219456d80bb18b52b6e026813f28f2431c5fe84e70ac62ea468b4ac181762b02562d2f50a7a0224317818d0b5622bc561c6eb0ba52b065608cb115723102560c1e70a7a010c5608c5b0c5e06342d58c73114a24dc11685d10272158c81d4ac19a922ae629e81e725f621ec97a804d011218bc0c685ab28b6174c00786eb115d05761ca839902d2082463c8c8902ba0d8417e93c529ca1c64659415d830e03940f3838b073202ec0ae80bb06be0d7455c809916ea2b6c624813f158a2b041fd8ac296eb0d849e287191a192b6e1b582f516e92ae61ae8adb157204fc625836b189132261b0835f06ba0754180844506920b6a643c36106be3642641c57f207531ce8de91b923e931be1ca839906be0d8c0bd94ad2bc9319ea58886c98c3078caea492d86be0d8c0f181e703de32ec97e8d1a8c130d7c1b18ccb25fa356204bccd719ea025c3048c73125a5b84630492d98c2319c69484bf008e4b1c0258c6f06c201b44968c8698df14e4023835d06c600a4a6e8c6f022e046409c818527ed31be2bf8d4898cf34a4637806d009e48746418c67190e50f41918865120a56e43938679235e322290ed4bf195931fe27b921c98e7182467a8d1318f202d4a5c921d01fd18260588cf4812f33d404b80b1198a1824630492d86be5b92304c36106be31cc06ac5ad03d218a429d80290df62fc40c4800f01aa034c98e886d10e621bc8dc88db2bd622a448c81730c12182c3d9822f2b2a114c40f87ef09e22644496859898df02d462b409799ea580463f96e32b52246463792f5016a0d846358097189531be67a960118fe5b8cad4891925ea14ec2fb836129ba02c404b8c6e98e731cc03696e5190d318605a836106be31440368c612dcb0c8c97056e3816a315cb70c4f11a51580605a835f06c651a42db9601030606fc0f18c79195a06143148031011e21cc454822d027e315a5c1c031170531fe67a96e12dc602c463f56e3816a316c314853b06c200a42aa891910de023c0d080971a115b8605a8c5b09e234bab6ac1bf2c0104260e88108ad9b015cb6856b587560fcc94e8924ad17078c97e566b87160e640b256658eca3f2ab16c0d128b558062db95e4abe3044c1e181189bcb37946f154958e325252637cc8318fe31ac63754b989ee03fa9e4c657279217aaa4ac73922850f9e06d83e72c59459e0d296d4a02f0bdc7b94d999b32457a7cbc77d0ea937b669b87549b33189c8ae4d67aa5203fa64fc19f1d210c6e18d8c9385f637b239cc71920be01b638c806c8cb7074c2f945af91be16ba036c0b500da38122fdc4e91bdd01b6058871900d90ace0c4900680db01b405a8e9f193e196c159949506360bec924968b0052021c25c808f10da24142a08c93202e16ac8b342b380da0acc04384b9297215042d190cb22ba16ac80842b380da02d4905857f263214c427386c71b320c6c17d83532d4a12540e9808709721be42fd89050a8257c42d185910be617b4aa38d670c8e0acc8fe861e8bf700a443685fb0121196e74f910b00da327c7cb9601034200a4043804f01ca12e436c82f9011e21d4436887110e62584474854110d2479c852915d1a7234d43e885ab2b3e169c2d486f72022457c331865b040e1ce4aea891107aa15cc20c84170bae09cc1148066ac03442c2bf93190a62195c0d08029010e12e436c82f9011e21d443689610a821c5c37b85a322ca1f0c94585eb202218ecb32915e81bb011c0e9920b0afe4c6429886690cd61b1c8d583530be610d43ec80dd023152e643694db22b951be29285f2a89f158c5d4406d816201b29c1c207015540ceb0088709f9f16f410394b880db01b47cbc4c50e32327a036c06d214a02d46e18e7109e240dca5f8f7280db1c640364c93809e513a036c06d20bd025e18d82fb07c60b6a036d033012e3a7c01691db00da02d40af86f919263f3c8ed8fab010e00b402784b922ba536c36c886d10e21504a3788691112168c2d5915f00ce) (ReplayFast.packedGroup 6 0x246c47d890510d2132ca9a806b0aca04841dc88990b2d5086017942125b9046e02a854302355bce00b93c4958b14f40f3945b0142003c562887aade343f427f8de0addf02fc65f56ed8a7a23e447e91bd120a246ca4c85df0bfe15525dfc31d177d0a261448026add7178c2c356e98eb61a8c3cb47f38e02205c231879713161fca5eec66517b95b9e2d18540a97718bca5d94c4a9db1484a765325a64a3f4ca008ed084ff179c21d87e684f300b4033400584fe001413c54718cca197c89b52d1a5a2415a68bc58309b1183e307947097174bd44ae8d168e931cf43a48674970b2e143808b8aadcb049cb71c61104195b8634d8bb2a05307bc0f3902892cb25943cb56c98d621a5c3518bb0ad531ec43f752d18cba4b42b53c6bf24e9264e37e8992ad4713ac89849938fde1cbc4b38992ad371ab4b3bc273216959ce1cd838d058959960fa8134a35314f48d49592ac7f073c9775215931a2b8443792152c7d598ea4c94cb2a4558fe48c9522ac731b8c64454f591f653d2479c18911e51bee31480350df523ce7e8886d11e5589e05c8502ab9f015438e556b91c255aa8dbd417236e112a5c1c1a9170555fe0278b9aaabf3064a98c52d275952fe29e8039011e263457092151705491e04385a50a8e54c25eec2f717b948564368905237a557ca2051b58b8216fc9c2496592ca1cba860c3c12a5d3bde860913e996f1a8ca9544b58f0e0ecc14284b48927117490a448f89260e042474bd984aa12aa5eac3ed248d149e29285270f812f4e3af927121c52dfe245925b21c52de65bc8bd316f618145ec4b7997aa2de42fe8b7e97ab17fc3008bd492170154a2591bd122e139caca471dab2a532ca2544df8972013c27895ce86430c847438ef709be242c4358cb71dee137c485886b09e21c7277bc4f110d2589c38ecef7211d0c86278871d10da0c84a5f471d805213c429c8d051a02023c96e82e5236a21f448d84df238252642aa890b2afe0c1410d886b219241249b5871d053a5a8c88a51b589e221a4b13833d26d5137e02784f10a72137c2c895b90cf221f448d91c12932155418281e30dfe18842ff9113221e4adc8da562789e214e402788dd09be589c743908f2a020c862c884f10a7221b443791bd123240eca4c85552226078c31085ff221e4adc190562790d232de8648cb709e2013c864943d1f22589c88694c9299a078c0f78ffb29be16f4887562785fa5392b12c5630b9d474e01682a723a5071e29881c6ac47068c0cd8f92a64307a4990560187fe599266ec3b519b901b610a806cabd71cacb39527d8e565892192c32524f908de11b9638913700ac44d55c3842a588a9dcc1b72771547e31e951ea913036ca4443718ed60dc2ab5c45f18e1550602c9626aa4f1b8caa053a5877655aa2afc1272a4d04be097855e99ab025c66a40a38a86028a136c03704d917862a593a48bb317842ec4c458cc23112995c2a70052470c8d9887100124caaac8c7f50e11547e2d8951eab0f036c0db85bd03c605f2ac2c0550ff6152c08dc70f0e120c1433c811aaaff0134485886b110201ac19c810eaac3151c04491bd115a002ca255321a91a18a40c3813f2641150625c8540a69b065c2a481e7269a21b4a6c80010006516aaafc86d10e2241447e85f50d1e1332aacc4e92d5546a648c91a9122d555e01682a700d51c7602692d70a7a4b3c141802900d20ee4050811f08c2220c463871c9def0a9c77b4b9b8a7213c45cd554985d609ea98dc4ed2635550617d95c2a9d306b419354d780660242a5fc9050bbd52c621b94ad88420b829f9d3f32385520e0768f98a7ef11d41975399a2ee44d42b58fbea71f433c874856b1f051d4e1cc87530b394cc622c94e897bb00d45ee50338cba55fa5eed03301292f6e17b82f120fd2f065ed8bc10d3a2f72987c19f29054c2e2bf9380a60307d49eb91b729314bf6026806b2452510a977c2ff0c390f9e2e083e6a497066c92592ba9a1f343cadb52c783565522940c0b104554876015963ea3eb010495e84d30ef61b928efc22b018946d62a5870ca35f57ec98751a9913a46f48fa4f63806a12dc04385ab1ec540ee43d890723d9071e2bf81c69ec722b44368c5a8dcb1b943374eb184024dd2727c54b2d51392631f938e9b234cc46444d59a36a4a126a9c02f099935260cb931c9a630a4c32986889a5f079ca4c4d1b812621d4439896123ce345e9cc86f69a1f074c06d958528d134360748cfe9a131ac48714cef8526009a675c3cb0ede21243d24cdd843a123266bc2530792561a4a9c36d11a60ae21b8c3af01da0dc2325c7870c96254a665c7530e861612662ce891c76064c7274cbf8e56432265bc0bd209132ce3919110996316c49ec928111d5322625f85312a0531ce6398f631cd131ce6398eb103363f02639c19f03463922638c7b107ad316e0cb808e98af13c429c94dc98a30134ac84c4d8ee21e92625c0971a21312623684670f81310638c8c871aa500fe01f835d06c60554b3b4bfd8a7a4b3a5bac03f23bd2cde2a5930a95b702d41154abd86be0d8c55e407980f25b4256bc3052cc52b0e197969a957b06cc0bd492da5de46a2286c62f0072555c2b5850d2a81229629c9558911b13c4a1e415d82ba087c10b8b3682bb2b5c10d8abc812f1cac67a809702ba335a28cc4bf008a4b1a0aecc9b02ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1f40b248e38d4a040c12382d72e0204b447190c90786528c58e83351615238e3528103048e0b5c90283c329465bfa3c2c75d0ec62da2123c24729fd040e9da810287b70ccc8264103849e040c096946d096239641e181032e020b5c29a812d096220345d894e529460b943c2946d2e123ff42288c1f240a0d941ed884702ca2ed42f9807d00e6305c36a85292dc2096485a916122624544274866523b90f6e2f78b2b16b643043d883da8f0b040ca3683c30c4241d2109c3bb0425040e1e1952f02050f6e5ad8b1b16922d5c57b875d0e02252c152c6b12af9040e0968103049e12c20f2c82510262daa081c6a505ae3ff4235839f2e02307ca36835d101a4b24081907b03ca2b8c56c8aeb0ec60a943ca8bc315d10a96576956f12e50796352835d1ffa0e7c9648103222e5c041e1946d2e120b5c0f28b17164201fc58a94a3163a131c89687d121f9079660f82d70d4a0d747fe839f2592040c83d9117240a04b4228846b101a2b7405683c328da5c2403e807f29460d5c081946d07860de45e187410eae079415285f70c0a1804321918f16a507965b58b6d16c62c045a387832b020a0c87e900503ca25fa152c3570f0a1ec4a0a898f1322265c471897707ae0f6c152879515f90a96141957d16862da45af81e5098e2d320f2c1e511be2c9c0f39031054a4102593c7d11e1d07960f281f11dad2b7656e8b3128da2c9c3b18b3307860de45e18741165e2ca4a7892f7932225dc3ca4b298bee18148c78b28a22f0d747fe839f259251125a8cb5915d618045b64b4796a22d1c2638b62a0f70f0c1ae8ffd073e4b2483d8164a1ff4194350507b8d1a0f0c352835d1ffa0e7c964810305ae04b49ed94a3058e419403f86a0a0cb4194356940ea0cb2d7c35a8af88207040c0ed4f7980420b8a352d3b50d491a1e34686890d0d2cfe2db85ea909f1e544c594148d431a8459f46a5a40a3ff4235911685af3ff42359205030a445c16b42cb8d4a0b2a16bd707025a094c2588847030a5c04902946d25ee213c295852105ae026c00980172dc10b5ea369707025a094c2588847030a213c5a2852b07863ff4a518f7920ca0b5cad5506584a612c44248c3300e659ccb82484f878651b4902812d183e5c04b8382530962211c97b970910923ff4a51884f21fe4a04064807d00fe5c12427c3c3294651b40c28c31109e1c3c03f807d0daa305c832902103164442832d07b0e32419297bc1851c962d1497b4c318a3651ba613d5c320d5086e10d816b1fa5309661285c90b96309a612cc250b9a30c2b84d4a309b15c1ea47824f183e04b42588bc3109543fe87f970720a6062c80350ffa1fe3fe40c69046ae0f06940cc8fccae0b305c36a9026ae07442c0d581991e952eae5d585cd175d3ff61e18ffcae030f0c2348ffd9ffa36c2b70d5ab1ef108f611e846b04195b2611e926aad5b203c5ad567593760a0c4db562b862e098478182e29e2b3c5407f8e32aa13533c6a753b582063de2922c25302c13ff639d8378998b147429485ec825b2ed4096473f8e7e331492281a91ff9331639f8cc4a22f56347bc5075aa5e17ba826c28316e52d1629096ac825b04b4902946d07864ed43bc87730efa3de4081907528d2445c5a2834f20992d162f78253168a1b5416081649ca7394c88551278c0a2faa88bc34f29c941d69da877d1ef2040c07e87730ef204b4902824f06a20d3c1a486d5209a409c0c0852d05bd41367ff8b0b0dea2d827ffc6f3224d3f5eb15910a9d171e9472cd50b109217ba5a2cb451d1639625a2cb451ffe06847eb4b45832a06248264b3d8f96440a59dcb3b168a171c59e5027a04e41347ff818d222d409e8138fd7033241d2813c1a50316409a935c46b17c130ce03b8bc0984315843e08754983f1e342368db0983b11a43c782971b612f860bd82089783094c0b246a58d1e1a943518c20976b01fc8d14bb38cae1a8cb644bb187860582579c1e12cea075a39fc73f15e638d40cc8e4495e70644935473f834e4912350caf30d562d0a343c6a12a1104b61e183790e7e2f0ca51868d240a5b8409682e506a246645df86868d431a8434986ad0d522ed2350cbb10d3a1a845d94bb197621ad461942cb85961a643578c328597307c34b8c1c825b0f0c1bc873f1786528c346970106960b2c041812d0d122f0434786a917c15c061e183790e7e2f0ca51868d0d124662b70c3c31ef203f40838bc329464814b708289053246625b2cb650d2a2bf2b5dcb2b165e2064599417bad7605eab7fcb61165a1004585429985260a62b70c0250a565b841a282e2adc3466414b852b004a0b8ab64ca050d4e2a9a8ccd6c923325b84619520588ce0f0c90296fd849e12aa902c46707860de439d8db10e7a098418b95171ef20d74902920702ca4decad5852b2df70d3c16e56f98b9a172c54352059b620984127810307860d740b2937b016a56ac108852924090a6614c95aaab6300a4ad850cd85f21f4468d43219e0e44141908de096132c2486b871921992c26395871b22552c1e5848b110b8e2c1ab7bce871bc2442ca5c90fcab57041cad54289851a0a229fbc28b01524fda7d8c3cd174a01f47d8544f89ce513ab06d60d033e2504455822cab4b1bacad2567b83de59eab7ad1bf2895507e01a941f2895590e2bf9642913314e401784ed009e548c5cd8919122e) (ReplayFast.packedGroup 6 0x148428e9281049e04e43329039214e3f8c777853d03ce2c8c6e2802f09ee3b9a591cced162b01cc58a4b1d9d2219947394ae3978a2f3c2638bde8fe31fc49268e368fe3067c0c68e3486eb0dd42e685c918350dd660a85cb18250a361e1824f051a058216dc2db1f36066c82942db834606a47ab428d87860a34159c24f12950a365da8103051a093c57e808d00ea10c4219843507860d74159849506922c0460b92490fe24d7a159cbb5020e135c08180fd051a093c57e8075086210cc20e843507860d749af82db163a2c9c7ac8375011a10cc20e835d01962c64159958d16462b8a593c10306ea03f4083808d086610741e1813906ba356c85a90f50fe251c4995958d15c6386c591c46b04c52c765da8afd182d0b6e60b81970346093c04682db1633032c56d80c685b7415c7e68b0108d65632146c24f15fa2ed40818431086610741e18b1d05b62c7c08380fd09ae0a3487f82f105ee42d458c86d11eb22f6c8168c1d052a54cc9248db110e63f6424b91e70b564d1c878428d80fa0d441464b1f849e2ec258cc35d163d0b6e5da8afd163a093c03a810308660f0c1ae8b19174a43fc17882f705b62c7e24a8b0121692c6603a8103020e03f40468431083a0bdc58c4b1d811a01d40818431083a0f0c1ae8b1d05e20bdc58f810701fa2c6658c8ced162d2c7e127808d174a0b6c24a8b01182e31ca58ec24f034606a458f824f00ea040c2188433083a03f458e958d2da65b2429680a905bd2c7e17b8f52963b0bdcaf14b1b89da03fa58ccafb21092b660838ad895fb2bf48d14b17892a2bd257ec24f15f92c1e8f2810295fb1dcc5da810307864f6c3d28161092e20fc03e807300f61b3a57ac2951b612b6607e829485b70bdc842412d984a04b214acad904c20a5416d428d858a0a3456c4293960e2bd41498bd695eb17342e58bc68bdf2bf42f785cb0b8e2bd257ecbad175e172457f4afb85e20bac7394ae3ada60f9ca014ad984c2194e78182e08bdf2eac57b42938b922f3a03dc10306ea03f4083841d086a0d743c78db1052601ec78187c1260e0a6203dc529004d01d60818433083a10d41e1835d0bde094c4c78b4515c601ec03a85290b6616d42d8918f24022bec08380fd06ea3a2c57e84971602020c61986cd299e009c3298ad896031b548d686ca95fb17bc12980750b62191a57dc3c3248a17ba574cafd0da101d62f78253020610741e180752da6058203ac103086a17bc129898f086617cc28e8ae318622d14218841d07862bec31d8161020e03f457492db160201d458a4b01878617bc1298ae315f618ec5808ae988d62ba41044b0182060f0c2f7825315f6058407e81070c7650b421a898f086617cc28e807b086230c45a2841d25b62c043688c33162b0b7c148c46905212c060818431083a2bf660e82de95f7040c21a85ef04a6263c219807b15c62d141e181610c8e210424b884915f21e3ca6780830d952be6081837501fa041c20e843507860d7413196cb184101ee08184310bde094c4c7843508662d1420e953900f52ba605a84b280f70f0c0818435086617bc129898f00f610742188b4515d25b2c129863b15f12ba61e181030bde01ec3c88cd7020e1074571835d092a36c49bd962a80f7040c5718435086617bc129898f1862107403d878d15fa147c57d80b515d25b2430f4afb87861e2c1d1878f15f52bf61e18103086a17bc129898f086601ec3c583a30f1e17cc2d88ae915f70b1c8cc950895d3094c250864680f7040c20e85ef04a62ba42368ae307862104259835d26f601ec60f4aed9b8244c2574c1030bde094c1e18aed15d12be657384b295e300f40ab4aed86ea058203dc07b2c552ba60818435086617bc129898f15c62d14218841d07860d7456c837d020e098c573c46905bd098e261835d1b624dec131802695c717bc56ec25328892b668d58c208bdf040c2198435187617ba4cbc0c700e602aa4c7c3c302160582159c2b320a5238e313960c8fe348fc810818d032e39a2352ce43262a3a9a096cb611696171c5aa4103825a0f0c081839b2df91a8628e828888bb1eb430084650fe10f6622e83d88937100c7e541e58e5643a2081c1e50d1a4f6c0f2812d02061a341e182c685af272c01342479386009a081c1e50d4a040c12382d7025a4edc83286a100fe126a427c84f16ca2d7a427c84f15f21a4457d484f8d3e1aac5ae449b849e032a0f2c3c32a5e0792228c7012a490796a369205183e3ff423582d70d4a040c12383c3294611445e181e5165a2b9c5b18b4b16be2d543008785109d07965e184510d4a040c12382d71ffa11ac60f920528da263c24d96bb11c60794b568b56931f1d6c3b38b4c89372f0c60f8451025a468c24d8155109612c2471c99716d9126e3528103048e51b422885ef11c60b9416b8ffd078604e41b281610936263a4cbcb5116b2213c5b4498fa04a3abc7df917701a200c4a19939c88a30f0ca5186a50206091c16b8ffd08d61144b808c1f025a4814a36825309622034424898f132e2c5c56c8b23163e2c743b38add15e255f44b9929329e217dc30296cb16312b7603e9672932f0f0ca3684512946263c4cb8b6316962d7c958878525ed265e1e1845129461bc44c7cb3116da2c845b08b690f621c043f7899112ee54aa471c6a50206091c16b8fff11c5213e40c884e9297)) (q (ReplayFast.packedGroup 6 0x487c07e8107187601f4149877d020610c4219841d06ba053c24a805b00fe1b4c6488db105324dec677405b8206107421983c300e6487c07e84310efa0a4c03e8c3b020e053c02d807705121944337428988621074329405b892a1df4144805b02ca19bc327865105350a263be82891b61053e259846b08d20a640a786e515cd053e0a7807709fe009c3288674829f1b4c32782df0cea134c28d899680f7053c03d426387360b1a03dc3c304a6058403d8253131e01cc3be8103086610d41e18263178201dc3248647168a30c42d895210cea130c32895aa85131d14648866e84c7094c03d80730efa0a4c324920b047b5a040b34213897e19d20b2c469069212ca041d43f093501ee129898f0526040c218841d101a210403d82a5010617340a781650f1e1bd45c68bd1179a2eec5e593a508be1bf4a7e897282cb053c03d82a5010617344208103092e2034129898f052610c420e8db105022b7403186f5171a2f445e68bbb274a0eec35887ad08be25cc4bd929311821fbc38d82ba829f094c1e1894a810721040818497101a094c4c7841d086a0fc41e1835d0106300c616814f175a46b461486fd0e21053e08183f1086a094c4c7880d054a020c20e8c03108230b40a788bb052630ac2188bcf092e0f0c19e83bb0d62059403182bb05020a146d8878f1851020e4208103101a0a4c218841d086a0f0c1098bbd1812302c04182631731020e0818435083a084c530849700e60f0c1ae91ad27d6020c603810701fa30041448db10f220dd460242139082040c24b84a104a610c421a83c304262f8c11e8db10f221e3c6178c370566020c611837589b634b2159cbb9067a33da11ec3c302c2040c218841d15b1084e15288410206125c250880d07e208f44b987110526040c21a87010dfa0acc1098bf7183a30d2159c103086a0f0c1598bf5176e0a2c03e82c485670d7460e91ad172908f6470929304790a961ae83c3020610d420e843308620a4c406849710820dd41598b0f16222c4c3ac87af08be0a944b992930fde4ac437e8b03183a2c32152cb0f054a116c57742b386ba0f0c08183f1086a107421984310526094c4c7880d092e21041ba86f516d22d3c5b68785056625cc27d8aff08b746b4041845a85671ec422f88e125260acc3f78b210dfa30745b344fb82062034129898f052610cc21a8b6904262d3a22dc7950d5e2d021bacb050dea2cc2159c45b07ad098e19e86b10776084c4b9897b118a23041318be5183a301c14282bb00c62f02131c33d0e020a0c2318310847b040c21a83f108be1ec41ec9519282a1fbc0b485f7047a2e1460e86fd1711053e3d888e125260f64a8c9415029e2e1a041c0831781053e0b485f7047901ee12983c302c201ec0818841092e094c4c780730efa0f0c31d8165029e1d1433793370ce9053e081843508662d1407e810700e61df41e1835d04c646ac57c407b8786053c03d83c30565053e03f8bc080f7040c420849704a60a4c1e1835d02ca352c9bd807b0da6053c8b9429382062c7c07e81070f1610c420e829328590b7e30e867485b711b44034299897e130c33a429188da20fc259416385b6397c64f8e3c825b225c3f88e571c8a061c73240c19ca23a440c98e3c80e730ec039407580ea499c7ab4075831a067c7a34073820610c4219841d07862ed458f810701fa030404d852100e601d41ba8afd15d101d60398103086210cc58f81070182026c28e8bb509ae0d447ac829880e704b4081841d163e10c421981070182026c28f96d3049e01cc5da84d701fa10d403a84a106a202c491d8c172d92058c77b90b50cca1f2496886872012079c5754075825a040c2188433163e041c060809b00e603f45da8435078601d416f83750bde0a4435690b486eb01f435082c485bf0dd459d4075849e0f0c0b2824f020601d42188433163e041c060809b0a36147c16f841d01fa13ea343d2d1031a4022096c0c1020610c42198b1f020e026c28f851b049e01cc07e8075083a10d41e1812d05be468427dc0ad0c865b2496d8af485bf125c324428dad4613ac27d40c180e62ed458f810709ae040c1468075086210cc21a83c306ba0acc060812d05be04b425084971092305c5808e81216a3a4c1758ae31792173458540c187862c7c0838103056601cc5da84d7051a01d42188433086a0d740608e6b1f3a0a4416f849710922c0216fc24f0c910a4e24b8af481830a34060903285230a4c13885ee81830f0c159824f176a2c6458386d480e703041468075020601cc25080bb162d01ce081841d086610c403a8bb5162a2c7c06080fd15b601cc03e824f020e135c1e180c70136147429095ab04c20b7c13282910f163d643438d5a81832c545918103051a01d421883c301824a041598e731ad62c9c73f8afb054e2e42593c4a1162f3acc3938ea08183093c0818b1f01fa041c1468075086210745938c81162e0302593c24f02062c7c08384310866107404d852101920d2416f4b1596462ed458f810709ae040c07e828d00ea10c4219841d07863a4404d851d0a42449458a8b2709421c9c89c4b279be2425c86882eb054e2e4414482c496472ed458f810709ae040c07e828d00ea10c4219841d07862c7404d824f0a3a147c29096d316462c540b24299963e2ed4081849506a236c414c86ce962b346458a4b238136) (q (ReplayFast.packedGroup 6 0x2db63b4827312a52dae99c8e8e96d30084970407b8f0e01ea5b3c0eb1f6d01ee143807a92af255c33e4b65849e47325b1c75f01d249c4a8d4b61a52e57fa14bc709052e1c3a5afc19f034a38ea5aec03305e602425adcd310d12130c0134b5988aa0a0c1d9945696af10ac17145798af216049a04b55a31a4f925a9d471212d2d4618e96c0969f068407e4b49806a30320efc5b50f6e17ca0c7c1df031e2d246d14b4d8c8250925a4cb491697063c0cd8fd3017e2d12192d37b06490c2e8de86d9115a002c18541df83be2d260c79010968f46aca484b3b981a46fc18541df9662066c0c78fd3034e077c59d819b031e3f4c0c28b470a621c9c38c902520461f7c02485f0968f1904393902496772cec5a2c18f16871cac7f84b3b831e2cea5a0ce7701412cee59d80ff20092cee27b9004966746ac2bb86df2a412cc60c781a920392cbe7db81971e992cb647d91e31ee52cae1c8838d04212ca6077836e964f20942e3960084730e341c8823902f20832591d6b902252c8602385310afe343a58fccb10bd52c5ea56809a962b119c589c46905c52c4621382e0961f0ec45e94b0b8eee161243cc2a7005a21e2574c53909e25312448c1bd06021872440c7b725d1216614183392db11c1614387051269133e9348909099e15ba3c1c46b04210ac6141833705690a8e94992110fde1cd42cc42938f060a4c46c88ed12e61244158879c85270a8415182930921165629e80a12996564a2c9c5a510250c86406955a81fb442c06b8de101fa02ec74342e9a21e05262a588f92a622be207ed10b01ae378405a8f071a0e340c3919111029243f4b7884bf00820ba4889910501fa443429891b12416134c3359373211e15dca8086df10da46f405f904928924c447fd91d9221d0ba638c910a8293442c06b8de1016a3c1c39182e9220903f688580d71bc205241908f070e46444495090fd2de2010407e4321a216035c6f080b5197d0526885904901ae5bbc6f040fda21601546838d03158a3fec190910f0b7a052443691bd2382526438c830503c6444c393854b222a2cdc4b887fb0a42187c62e80fd09a50c860d180550a8612e4043944b0b4a21ec440891510de1bb404942e989d20ba407f90c885d313a417496aa84cf0bac86440d78e56432406b8e8700c602c419041df81ae3a1c05e8cbe81af035c6594149aa02423a06bc1df20922c2c87e80d700c6441419081491d1a01b47c891132632482c2a786b923dd077e0318321016e052688290c9211e13c49fd40d781ae13c488240d781ae14e488240d7a21a00a404694dd20920524310862d222a1cac86480d71ff63524436887104ce46e44348f9103be4f5c0f1859281af537482480d7221e05243169115272a1c6488945938952095c05b813928863c1a133c87110d221b48de94dd209200a46828d0101ca2ba478380b7197d052606b910f29ba41240148b830aaa3e4448c920710de316c7fd40d7a9ba00a404386232b522e0c9528919122e246c437890510d2316c88284b9009e2e6ca9a936b2b3e303c1dc85930b2a0a143268149111e224406b801104ce2162174c2e9211d2c363fd910e96171314031832104564a04b7b4b0781b606dc02194f4960b20fc4024b038f5e0f6257fc3c705160b1257ec437095d2beeab9844a95f313a447c88fd1832246c310952295eb00bc9c4885c8bbb153c2ee4aefa636217243cc04d10ba21e418548878a9647ba2eec5e50bba17a44434aeb85ee4b722ecc57d0bb12ba629e92fc95cf1f445fd481381125a3a22ec5c7043e204c22e4ae381d2052492c8be895bb119c4238423095d123610c848c92531d7489389290f312b661db875d043a543491a9276932f088c075882728620e1ca87499587961e8a4c7c3cb109231324c4c9970195252e23a962892271dc4ad9414d82420532488c43327c1230e1258897813207823f8c60508ca449ca78891313291d463b993dc8e8b05e4372c0a904151a863b983c506f91a7608f821f17d91a1e090814a8ca704842ab80ed0b3248dc0a54651885e527a288c76306de23544308911131215c4267c7350fa50d8e3e18bfa86c317942c242b38bc6161207dc4ed181d01e6943949a80ef1b642a48914807f310466f84cf00f202d403b8d3d010e00cc01f8cc1032e16ac6438d431a4a0bdc328403f992a01dc69e835f007e335469294d910da46f4159949918c234fa03bc041097e0d841ae8363241615fc641811900ee03ea03ccc410a2235043a1838b0f4e1d441cb86890ca601e433791988ca71d443a1866f059514462678c4119be0bdc16084ff195602d464a804107160e641af8363017e535c66a816110da021415991bd237234940258d3f29321444b458cc0856746f4159944a8ca315049f6464f8b4a188c5fd45efa37e31422aecd37188233d228cc065000913ee04b8d36899f31e40588519072e0e6405d8060892b51e4a2790c688b7471c96e42df80520b7c0484375918625fcabe42dfa6b259f2159c04b2da10a561ae836316e90a4e47889770f39041e34e8aa682072b6cb668d1081fb15749c2407b88c2047c46c4073809a30fa02dd1a300e60f0c02d8155243d016e03983c3243e03f4083807b0206016c1498431083a10d44258295183d0a9601a9289099d0a2626084bf0a3a17c42c6414f8f824c1a02dc3c300e6) (ReplayFast.packedGroup 6 0x31b65038a8315525a6c5264bb3976631b2759c4bf02cd2cc60b282dc81832cc40604e9d88460b82749c52b004a52c2748c41d05c13a2e25f85029d132e444e44b6b82222dac6ad4e818492026a73fc7770b1939e668281bc8707018c28142bd82d63fe215bc2bd07060ada73bd6cf04de09c45234e7594e606f42608d05247a20a44088a6f14d629d426d8e3714d1341e6838a829cb339645598833154139ce07680ef04962662735c52b09860094260921905c139a626d911a9ccb0f3c8e842b38eee0aca242c485218a12248234485890a121c8204e5f88720b82722ce45140d39764128a6a9cb3209c4168a9e9caf119c1714e459046281235ac4c314de49d44fb46ad8d5a1ad45534e3b89862a9493a8a009c6f18342cd46a3955a1a8c5524e35906206f2704c78d0d271ed498341078d26041c53e46938d263822719c5c71391383625f80810a09160626184bf0b0138263488a809b8b28dc4118a388f470e2c3a187a29b632a0435889f89b3300a427892dd10de028a624c52b0a520f2c62484ae9ac3351c54f88231541356e4e88823139d355e29c92a49a8f20a44178ab29a8b29ec4148a829a87038c6f74d3f948a20845274d199a32207c4188ab49a7b207c4158ab69a3329d440b8a709a0f01944d94d059a0629cc4118a709a0720c44158ab29a0320c454f4cef94822c3c5404ced83de511a577c6eb2b3d06f68aa81bd1d5e12fc89a916509d203fc5774cd78a52006401196d30372109408c4cbf8032007ca2c4cb38a52148c989861e993f46f448291ec98d30154a0f4c338d2e1a6c50245818ede19ca194c28f0d1506f61948529004631a48348d471a8a327c87881bd01320bfc88a84b1090627040c581a5033a406c8b48fb503024e042c095da837b31a48a58c3325023cb402a8543065241a428e8019013632cc0ab81cf037a45a47da962d203532ce64f90f118d20ca483491150962120c1778a10993f31a461992811e5a452c29580250176471417e82dd060a470443d88fb23c642ba217c42f05c1321e43d94f510f9320e51f83ff14a10cb61968a6698db28043588aa698d31cac87884bf004a31a49e28719228131a639590f10176471463480b10a56009416e93c5060a31b438c91e322b6382479e4c6d8e32430a634c72b05fa43c21fdcc6914220fec51f4c6987ea0fcc5054c218a563082200cc61141629342008a3c98c33184506841114c131861fd83ff1441310628e801921792d169be930690f30cf4508432998662d1462090f118c221e419480af0e563cb2194cc33168a318443c8e33016635c46208ea51d3a14e4878852b0a4639e48ea8865120a1c7c60783291d6d31868e280b91d4a13a474e487990f23104577c72b21e121e643c8c4121e22d14619852b0a46452c752916f0172383401790af054e2bba43ccc4121e2318443c871f215d318662090f1168a1c7c70680b91d4931065a28c33017a02fc05b8ea5238a38cc62091e31cf12d165a280bf1866471407f4b4b801a09da5a2cb4b22aa31848788c330a52147426184bf00321304011916518d20614640856318da044c5a281a7273257946ab91150fb217ca640c4e9006a132c80188f9066a55ea636cc3318c245548b28c69030a2d2c00c80230ac6044c7df4c6989d200d490a9532969745540468c61013a031461984c102aa23241288245047601fc8b280230a5205f42918617004a006400f84e914f229ec4ef82470bfe2d2c7e34c6198c230cc1158f3698c3023461984bf017e02dc8e28f1498833a7429485232dda2be475a4c3b897e140261bca73149a0fcc5304c358eba1e52619c4bf226930c625f80190982008c0aa8e74828f047c10e8146985f04841de92650f3130b6ae18d9898570e449474c29abd643b223bc47308ed309629091f488ef11dc1714c23834e0c9a610c02505c104362f5810d0be12cc659890e51f352f6e6408c6d2a9e31a25afcbdb16be06840d2819d1c89307e2a58708983b55149c94c1ba316448a60ac3a50421304e08b8b231785302e7bc818098135bd495d4c0781fe3582602c3b325722ee2601c7b50eda20dc3f24c0181da2e62407c80f0f5a54525fbc3b72dd22fd692d8baa97cb11a41a48bde97c70ef4074875f24e22fa25efc24f26092f6e7aa8b5f1c6e06ac7324bd38f761fa25afcbd32c462d7c7444bd39eaa39725e8d63105792f3e02c9634979b0ef4932879a979743b45e4cf33016a384a5e3c42107dd2f161d283a105824d725e0c12b024e187a4a5c3c908d2252c1d3812b0c3d123e94e848e8f371d743cd48d3824222521b6c11f08ae236215cc3b90572234c1b843338eca09bc1b688d306652ef60b4929895ff0fc45e14345868a2bfa5ddc8492b652ee6415834109152ede21f952e976b17a433b4bb182f211c43284baf887e43025d6c75b0f2d0a4e4198be912fa217c11483b106aa115c08f82930f710d2e1e3834b09552eae22a848a974b1ac4137955a97370efc21884aa86430f2498284b307e20c82597c28505750cce19995648d4b1a940c78b2e97330ebcaae4b958b9249740b589a101d63d3a5c8c999261226f44e889c5075e1a7407692352ab92e3607780eb13412e26802900d09d240425c3cc8d1e192e1685890371fc242945628eec970726dc4de827313952dd6096928100ea3e6c8298187200d)))) (q (q (ReplayFast.packedGroup 6 0x1612419c27104a612fc2608e35147e0ec43af88330fce0fc4a8d8975119e2ca473f8a66906706f4129827110c220cc53a881914d6178c53380ef097e3e62430c7290ab920ce3da878d030a14a428e84c3097e130401187d9260e1ddc53385ed01de04047c6817d07fa4d4c528482d84e20614294802310360604ada922e904314a4011952c903712fc0c2851d003242f406042bd87ee0af21e1c9d901de27821bec271030a094c0de84c3097e0064260802314e21ea440d85e3151a0de45258119080e03bc6518ca107850de60de827104a629c43d485e3151a130c25f84c106ba205452f83f706f20df44d880eb19460f0e3ec8f8c86fb1de41e1837c86f3061400c802306f2044a40ac7790f7610a43f2437987861de41bc852b004a205240dc4bf09822c2c3f381bd04e2094c53887a9030a14a428e84bf0032008c68c951d02021de40be811900ea0304216809a902b10fc1704075951a061400c80231496046407784bf1f36061429480230302297c7a3807502d6090c4f447a9906a2a7a3b4c0ef1f3510f626184bf2b8910be41a881f154509c61388815087a10bc5e181d30d4110be21e842f04e220540de87691cd2179c3bc92570add1da62958025162110f612981bd087a341421e842f04e220540de85e70e9b20d4680456f8ade2a8c40d8a9e8adf20cc4108ab4887b15bc21e881504e2179c21781bd1cca20d44ff46bf8fb20e2c8e8443d8ade1db440a82710bce10f432b842f037a12fc35f874d19b21f942218e768d7f1db43c584c3097e13043ec930718061eec69f827321160fcc52c882114c515be21e81bd0d7e29342b784bf140e09cc39390928adf1da421783ab04e2170c40a81bd0986130441685e5151e34f471b8a990aae15bc4938861232228843d495b3243226cc53083f324ed20b60de8827906a2a8235fcf4d085d10f62178271102a094c0de86bf1a0a39ec21e46bf898612fc2f386bf2ce22a744198aa68d7f39ec41a8a9c887b20ac554442f84a606f426184bf085e19d473d87751a0910be1298a6d04e2205412981bd085e1bc4539442f8a56130c01284c10bce29ac40e882f14ea29c43b68c032432209a138c815105a14ac1298271085e29ca138c253037a12fc138816714da1f245a94271897e06f47ac8f53167a094c6098e7b14da1afc4fb827304e210f235fc6bf0d9229bc53288291022136c5358a751c6e29a221eca11087a28fa588c43d162120b67a6882c982706f43e18c129eb31f2484b4f53897e1f2488e4e37898238da7a6c82b037920b6295882d102a10be3f38443004a10ba416c82d1cd306f4609c2531a092e5626184bf04de09c45268aa90efa19d2416c815105a2e54609843d1785304e5268f4d079e1e943d4c4bf0032008c3b88a8f0f5226cc60994828f530f3c25f84c10f5223242c786bf15322a0c7348aae9e9b293473d8aa9097e281c13990949d3b254438b89469d131dc42c24e7b898612fc73d4b95898612fc5ca8e7b8ede19d25cac82d15522b663798a20905b205429580250fce1db43f187bb104f110c170481584a606f44e08b95104e273c40a882d104227444e9876d0f6a1f8a40ac815137a209ca1689ce902b272441389cf172a094c4e084bf00321304011836507562b644cc8111102a27443f3876d07e216343f1951d138a1eec4e9876b24ee26fcab588cc902b0d9441389cf172a094c4e081bd098612fc26087c3102a2cf44e9844924321f243b88f9b01da271256cc827139e094c4e081bd253620ac4e84827972a094c4e081bd104e20cc40d89d11392274c3f3951d02020fc43bb8779136a27144de8ad91332192412889c8972b094c4e081bd172a20c44e74b9584a627040de8b95106a27225cac25313822e5494d89990bc627140118019022612fca16948313792e560de85290a3a12fc00c84c1004627442f98827139e244ca168771162704442c54253962609545898249172a094c58980190046093c0889423077e0de25cac2530a52147425f84c1172a1f9c2f687770b152e560118529162609040be81bd1ac20f2c129852b097e148c74e80bd253e581c3878f4c84a72c4c23e81bd0a52147401183f1093e39ec2188437083e10e40c082530482093c12a8d610be23d547448f5314c22a844f58b95151d3d4e25f8f529eab14a43b882889ea71ca490b4e9d8a52147425f85f10182274441489c89cf714ac01294ad1ea62c4c00c80231cf6093c0884e7b8a56009474e8f5316263a0424f81bd1cf628844148255143139ee22684bf0e521bd473d8f7d13a20f8c0c74f538a5600947484253837a006401181110232094c4898d60886b10d48f54b1396260d3c7a94f3f8a56148c2348f3e9ea706f425f8f4d162600949b84f4f897e44ca7a6c7270e2e44aa79ec6f114353c563788aa696d7147400c834f01352c4e0de8529097e006401184b116d64a8c218841f0872060458984b307960f246ad81110e5241047f581871ef92c4e295802516252dae295802516d612cc23482dc96d712c45b5852b004a3a725b5c4b1003200941df83c9079606f4295851d162e14ac25f80250032008c170842107c62daa787ca211046287a518ca1913fe28c4522833315413c0e0b582171fa53bde00c801f049e021275bc52b2b5d3a0628e80191d0120964e889cf104a272275ac611245d) (ReplayFast.packedGroup 6 0x17cc4ca89110d1a194e414882b098e284c51589f90ca62902416c3cb0032007c0428bbb285a47cc0b2834f0ede1a34378882b9466280450d8653148d20a64fd8a2d142a290c329c3ad06650c7e03283cb0f52163c0de882b05220d4403286530ee226543468913063e1ea41e581bd0b1e20ac23684af07e2130c548882d16223d5457e82990d9e467c4148a30962306f43d480650b1e20ac1e5846d095e194c48987711522130426192190a56009400c802302222bf41704a3193560ebc5184a918982130c3b892190a56009421882e08ca706f418f8d451cf601d40de882904a7094c543431f8f5201941e581bd0b1e20ac14883310aba11b43c5852b0a521304291865323f623243d286bd0e7a0b6c40286170e1a049c18f465380ca0f2c62687a9037a163c415846d095e00640118653105a10cc08986a0905b20a4522465386ca06f4294851d0032008c2f5811710522a1c4d580ed0f921bc43908a9d0d863f02032c357037a2a4473c8357105a28fc0328a6518761b0c3788a6c80cb0d5c2c78a751c6e29a43558a6700ea131c536926f0ede39d44fb95b3075a26940328652961707d47e9482da85a39e23d4c357037a20b43d48a91905229aa3d4c24b105a0d5c3d486ab14ce14a428e89c10be6173412889c114ce006401189a502262d9a416c255105927fe25f84c10ee21632416c1bd0f5239ec41486f1153920ae4148aa2904f13dc6ff47a98f52208c0de481b84aa09244e447a9837a0d5c53882551ac1163e0de858f0f5120561df8467083a12ba0a7c52b0a520e7c233814e902312fc26089428fc3095425947a9902e2044559458f80ea06f43d487e10d56206ca16881523f633ac55484c70b1e2a0a40ac8110379163e2c786bd1029206e4088a8e902b1fb4291852b0e1206f44088aa9149a281c55782730dfa42da3f0c811103a2a823d4c357037a20445394357837a0d5c3f68d3c8d7f2a3c2638aa886af11f40de83571a091ad69898a9886fb486453043579e9a2adc0de84c309821ad4937876f247a281c90c8aaf06fa0ecc1a0828514c21e1c34d8e372b660d5c2298a991366048446c88bb0576341c3618c3a8d6b3d3403a81bd15520df43558a8f098e2a0c61d858f0d1a1af4503942d155e0ecc1a08285149a09cc15a8e9d11751aae25f80190982008c4898771189a12141e28b128d2b1a5414283f316d9176e5428aab098e2a421aaca891466279c5528a47135a11543c3828706aa0eaca88811f2391121625f84c10bca3a22217ca33098e28b21bcc9e7098e278211fc479047e5b92138c4792b35094e2638a9c82c729140778a8681832e3452180e9135101d60de8163018234f4138818500ea0304355869306f2094c0de84bf14e628fc3e48f9b01d203bc4d2891314cd03060b18253037a03043d482bd885e207453a40c1818201d43c584c309821afc35a80c10bc601d494d876d0d560de4138818504a606f429484bf00461f943dd81810fc2121415e91d0890b3e347a3818b1ead0af60c280230a52060425f85db057a121405892968fc31f840c78e83032239423f0cf8d1e8e065471e47a982c6094c0de8769885e29aa35ac0c100ea1db435583790f1609c40c282530a52147426184bf09824a6c2f182431c160e2c98387d90f763e6415ec185004614a40be84bf0bb60f0c15e8a3d01d2268a060c0750eda1aac1bc8271030a094c295851d097e148c3f387e310121eec22282ff01811aae1bc807504e2061400c80230d55058e1bc807504e2061400c802302c61aae08c89130221058e12986ab02c628fc539807504e206140de84c3097e13043498b3d089248643b88a670b9a1da2355c07504e20614294851d0eda1ed470487e30d230e2c705416380ea09c40c285290a3a006401183790d22244c2f9811902c609c40c2801906f2008c03a86911226046428e85290be612fc5268a8f080e03bc7c68f9b0b922a8440c881a8d231a44138818500ea0de400c80230222058c349c5290a3a12fc26085f30ee2162a0b1c1bd0f9209c42068379030a094c25f9103105a113c0b190530602122490b469184e206141bc801900460444129851d097e26cc526822301d2101c7c68f57089248bcada92ab1035086e01181850a5206045308aa1043627aa1bec82b104d0de6a16807584a606f4682837d04e21f843488a5f07ee27fc01181850a5206040de84bf0f52205408089e902d632ec70483790ef201d2348ce3506fb094c0de8d0504a629c44ff837d037a218470487750ef229b434986ab0d221ad24ffc253106734640de4075897e1304585807486f309c40c284c3097e0064260802306f2178c3ec8a4b02322a340778ca2902b09c40c284bf0032008c3f383790bc6292c08c8a8d01de3e323f0c253037a1f8468c456f8ade4d423f0c253037a130c2609219245e1f8440a8e5914e23974539481584e20614294851d097e006401188150eee04642f687e7085a026c06095b502c51f8626084c324321ef413881850a3a12fc00c802310324d4c734842904061f842168119013603021bec253037a0df468248198a52008c0c08eb502f90df63468253037a0df4349835d0ef2382468c469384e2061412981bd0032008c41981190eee27fc2f18831097e29ac40c8d131a2a1a4c53a49ff84e2061400c80230232249e3bb84bf0982)) (q (ReplayFast.packedGroup 6 0x6f4418881714ca2a1412a846d086a59dc5204947901a20e4ac08a851f1a25cc4a38a7e847b08f40de80651062205c5418a65150a1dd412a846d1c120e2c1ddc55d066212ca11ec9f90f2620341dd8a65108e21045418a85274a1eb44b9897525262424958823d14554126232860529e108f62348349150609540128019003e008c82486f51632284c04c823d048e1deca8a8a76847b12fc11e504984aa006400f83f117be40ce04283d8877720344fc83bb0d62130c26083410aba40cc541877510722a1422c903912fe490c2458d5d0eaa1f54820d0411cca29026aec52b0a461e3c7bf8c911aba1bf453f504187e21dd41f98bd314a540e63cb875d056629da819c47d101a0eec3c984c3004a0064260801f00461f0c9d28e75109a25d44bf88cf2486297452987bd243239dc3bd8a4114ee1024a758ba51606115c509824713be10ac1f74361897e13043bd8360a04340845465031939e101c52550219502131c5534eb5934e131c4d64e798d1a130c3a187751cf23ad2804c76d1c120e2c9574e5989863962803c35d0ef21d527ffc40514193ff655596a914b53fee1f98925221623b438c94d09ff32f4c1704fc19e8e4322531c6f3148d24a622c845314c51da650f8a23142a275c50b83b712511d363a68a6b105e29c215ec2bd0ed1296626184c125963f043aa4a5794b2295c2fe8a629fb3006401189c502261cfa7e6c01900464d8a7e3c393073e12aa7e0c52900461eec3ea81811c953efe40e8817153d0ace25f84c105653e6e3bb8f9a9f3b1ddc7044f9b897e13042f4858c82c7058c4e44eb58986130475a8bb30f1e3e343ba92229f2f205c4178aa29f1b130c73f868495631c04558469f88d6049c5f0437587760a1434f837505753de656d8eec9eb312fc2c3938f151d38d62fb86010bfa27ac71a8a989ba313b46e8494792a21bf44a34f53897e13043bf85849e9b1bc45474f478e56442a79eca6f149210245dc48098a5614a428e84c30982148c01181811012107c73a87549ba313a46e84f0f8ebe1a0a77dd19f05c52ca659489b6969b2d345034eb59866280c3588aac986f320c61b48bd917a30cc5014e9d9d1209cc3788a4c9d131bc45034e838de22a9273fc52b0032007c2918023052e2d6c3844e79a4ea1a8a16bc0250032007c01186f105ad39de26184c106ba3e5a71ec9a5147e29c45348e3d14cd08e63088238994328442048a0a990732846414e758f161e3442646a38d4639a63478697154d39963be82989cbb1b142c0432989860ca272cc28f0d821a22728c5290982148c2cd859f0266186a71ec0ed185d1a0e1d8868317d138d626081330b391d8626184bf0eae1d643b0866d154d382e2f885849bff0ef43cc4dc58eca1d645254aed897e2bb26a3c1071c7629fc3548aac9a8b0a2cae543d78f5e114c1fc83d6975b2acc5d68aa892ef0edc24888f112ee1e5c3ac875b155134fe26093289a7b0d5c0328a728b1f01942c78ab69a0f3bec88c4d0199d63cf45104ceb8dea1bcc55448058e7a20125a9c0e316a532ee032880d1502294c52083ff161d32c64ed83ff13b11e0e0938782953717fc54d4bbb87762eea558c6ff1561328e37e8a34994310241fc8a3c9827297cb5a8a4a870b0ecc60988f114ba0e1452f8bbb8576494c9d24a5d87662eea1c2c3b3070a0a145dc83f914b931265388a6f188b0eec9d2828524bd304e4bb88bf274a0aec1428aac9777114c1fc8bb8971b1adc5b3c6f114f92d4ea948dee96a3114c1fc848a969b27cc20489f6967b1a6c55248bd8d6222f2594c6b1139d2c4627494be910b085444248b5806e22d20a7c46d029d0af631082bc960b07345a64b038ed62ca23a2c2350e890ac61d982b090b31ac442c4afd875e49da4cbc40d132d1e6e1de879a95b3100c581429187960a42548c0432c1d28c61a393f684ff211c13f495381fa4322032c7c300c9028e01480a29223150cac248cd8db23112442c09d110922d617988b4905b32449ae47a98c7632c2286c19f0a19194e01595bc8c8b0854a4a4333ad8a4522137c06506ae29cc1a481bd00ca2a841ab8a731a8e14ac291870d247a2aa41a78ad882eb130cb534065837a208c03281bd0b1e05d4322846d0f5209bc6e2882d09660e3c1e388bd0ca60cca45ec4c30d1a30cc3448aac8ca71ea43298074905b09bc032882b8a560094b7d426f80ca0d243d4807504de194e03183d981964a04064426f82ea01940de858f0c8a11b43d484b3077e292c3b284c3233e2ab41e38e45050a0f244d88c33075212c41f88c2b0046254c1378f0f2546107c4e78a5f01d21ebc5cc88cd11c20f644f480a924d50cce0ba8065037a163c322846d0f5212cc1df8a4b079226c41e38e45075212c41f8833905060ccc15d8f0f117a4a8c46789cf01d22e62322c823156905d603283cb0f161ea42c78175189212bc1ca846d260e1dbc322417580ca0f2c3d4858f0a5600940ba8c3b0d861e9439e864508da0a445a88b0484eb39dc50089f304ea27ba322c6f1155505d618f86ab00ca163c03a817519d6176a0bac3f1063e1aac03283cb0f5201d40de846d05220d440ba8b6b013209340b28e7b0e42194a0bac7a900ca0c7c1f883cb05220d4441687a900ca0f2c148831f0d5601d4294851d003e148c0b280c3069e02ac0ba861104e25674322873d247a) (q (ReplayFast.packedGroup 6 0x7c011812b04720cd4236883b037a08f41af838b0aba294c25984ad0e5a09041248abd1982277c0b58246866b2a1411c812b02ca29ec0128019003e008c40e81bd108a2a04382833506ba0e2c1ca8a4117be12ac1d889a7042a090412489df048e047c571433582562a140b28a7b103a06f44228a810a56148c22f846914561c3c3808339066a27e4509869b06522ebc53f8a41050e438c4b98951252619f4399845088d304ac11c816514f620740de8705108a2a0434b848d078e1a6c23447058a3a006421d84390946129e04d8b18891b1a5c095816514f620740de88450472130c00c84c1003e129a22fc12b150a059453d881d037a211411c84c30032130400f845f0d2e1234253cdb11aba4b2c1158be508d2021425380c88d2f130c37c86fd233a29fa246c81d037a2114540869b078e14ac26184c10a4611a49658f7f19f911a62348a8117ca12ac4d38241077a1e744ef89730c024a4c664445f82562a140b28a7b103a06f44228523047214ac26184bf14561c3c38090e724fa117c19496710d95117e25f85c4886b0d24b7d423d907638240de876d105e2a02095c12b04730d24415412b847a2a0c0328239098204ac3fd859a82572a0c0328239025628ac41f8a810986467c53f8697086a0a2c3698c28886b08acae5412b847a2a0c0328239107e2a043ac846d101a14ac291830502562f7c4d38dff12e6238422f84ab071e0f1c21a88bd13f21b4c53f870d067222fa22fc529004a006400f8023048209244ef824702fa2b649a98a52886b130c2608391071e1674190c7fb0d1504ae5418065047220fc540846d101a128c0958435134d04ae11e8a8300ca08e441f8a8102ca14742368a7b0a5204e4ae8812b07f229dc2f5805b13f236c42e38a4106720a0c86d90e1064209cc5dd804f187d08f65418065047220fc5408165098608f453f919f1456117c12783f913f236c419c82831776018c41583d888bf130c8cf8a2b1506019441f8a7908da14ac01289a7091a27e419c87052df636c45418a8100ca147453d852921da437c22f9045071e18a4b23882d163e43aa382ca7914f614a429182410952185c4ef85ff21d512365418065107e2a0428e846d14f614a40128019003e008c1a883c70652117c3fd82410492123211eca8300ca08e441f816514f629e454085230a3a11b429480250032007c011823d06a20f1c1fc89a708be09041248617091b277c2f882470bfe172c8b8445f9506019440684ab086b10d437a8a12886b0fc40128019003e008c5cd843714822f8c12343f986a201f412783d8847b2a0c0328239107e2a0434b867902ca29ec53c86d3047a17fc4ef824120de18a48b0423d8cf22a0c0328239107e1b4c540869722f21fec8b6423982ca14a42918e510c2a29e411c8a7f150a29ec2fe852b0a461c2437e917a84732a0c11c8b8d1f1908e6541884b00c905960b2823d150208e45428817037a0e341db83bd076229944d38a41108e204402d8a8314ee04ac0938a790fe2277a1c6ca81150a205c0de869b004a006400f8023071a29941a88255108e0f1c54187590f5a1e5c4b9897511c24a4c48492b1145611a425583f10fa61bd45098b9b083e10dc5298cbb048e117c0c99298871b2a045428817037a1a6c23e884d207225cc4bf895111c2490c1c683f107f2430452043f9879a294c3dd83f1150a14ac0128019003e148c0118407080a091c50985e705a64d9c3878a2b14fa0ca43828a7e879b0fcc1fa8a41175e284a1c6c459102e122c19d833f1456284c1698c7114a508e60b2823d15021a6c0128019003e008c21a880d107221045418a650eb20edc3cb897312ea25fc47088cf248623b424683f907220e341e083cd1482269c2048b9919ba03a44ef82470c2208e41068a5302d21ebc2299298891b009400c801f0046092c121824713be103424648ed86620d341a38a131456102c5d5469b89861a3434b927514fd0fe60b2823d150210d44208a650a56130c29183f900fa1a6c93a91ff14fe0a2c34b870d14560cec45fc6ff21f51a6e1fc8165047a2a0421a8839150621045328759076e2034346879712ea233c5b38e651f622904072840906dd0fe611e8a8102ca10d44208a65076e20e4541880d134e1a6c53b88bf16ce08f45408165086a20e45418759108229941db880d0d1a1e5c4bf924312ea24244b988e10c42130c260877b2432294c3d783f91f96114c94c8cdd2a86399465d48bf95061d6426184bf24ea29fc34b879712e6254445f920314f922fe261927514fe560cb058a2a8d37269c5328a83101a2a04abb8975119e54445208e6516cd10d60de883114ca0d4412a83c7248108f60b283cf047a2a0c42191d0847b059472e8b6682cb18844fc823d150205945418065101a212441e8a65150a0ecc1a087ad08b210d47c68e7f14fe1bf434d82851326544c8ac95231322246445f88fb2b5a0ad221ac23d1502059454180651092299441e8a8508b21eb44fc83b3101a10d45dc88ed25261fbc37e8b8d14fd10d64fc8165150608f454080651092299441e8a850f5a11643cf843515fe290221ac3b300ca203425f84c10eca10245dc8c0511e2170c468858506de15ac53b4165847a2a042958025108606f48048a85103e299412a83cb02ca2b74171423d93f21e4c358823d0daa29f45b38a83128e) (ReplayFast.packedGroup 6 0x27ac21595d3047d0c4e19d8baa85b704ac04a821b04e2341426184c105b610245598a730d5e0ec421990e307e6101c4b9897f14c22744462921124861ef490c82d307de1dec51c89eb151e0cec22a8491043a26cc1898beb0d690c4e2fb81ef27d21be4189440984e213d453884090865172e25f84c12c9d13d63b28365003e148c21984090826320c4e087bd05a60fbc357824b013202ac51480c701860cc41a6806311ae2d32219d10b09d2441216dc12b012a086c1388d051a7a0d94294851d097e006401182db0b12129c219825104961904121809b0222442c2c3817d1fb213d47398b0e8b130d942088ca0886704ac04a821b04e20b6c2958d05098612fc012843302ce1b4c259d19f05b910ce35784c321c62c3c4ba88cf04261dec37a80e50eca14ac0128a1515fa267c7d8840f868e0b7216dcd05156629cc51083b70d5e0cfc2028ba516fe43245038455068e28e2138c84100ca2acc420806508660b6c138840f13d510ce25f8748881f0ec435784c30bee183454c812324da2a3c3bd821285132104032825508da0d3c951841f16ca30ac4e8881914c226cc78196e313d5086e04a812b0a52147425f80231ac206f442a828915662a842a986af0ebe0ec4871897512fa233c42f840f07e2128c1b780e5096610dc20f89d10be210cc0c0821b16ea1a7a259cab30ebe358409586af21c625d446783b107e20dbc0de88550946128428e801914422c645d2809b140e10841fc84b2881f2a84236852b09860094260910b0b122884630840f0f7a4864a8b89d10ef605e416e8a8f13d62f9434e89b28b130d9400c8023069e2f7c4d983ff13a204440748faa87ff0d3c5ef8019003e18e2144cd61037a215423680950256006400f83ff153e1abc1d890e312ea233c2e5840d069e2f7c4d582890826272440d858885130b943b283650cae442c1b78c0109d20a2415280991d09172e8718975119e0ec43b2836507e20dbc1448437081b1bd450c428981ca0a240b143ff9ac206f442a846d0a4602540958019003e154c20685cb2216104c1ff8411139e297c50f824901321ef4169834f0696032c1f789890109172e2a98d61037a2154294851d094e10dc2f889cf0b964572253c6f5143d103609585531ac206f442a851d012a006435790e312fa217c20684a109461cb420f8421094d1cb604a87651ac204ac35790e312ea233c1d8855312fa217c20683f106de039448481bd10aa12cc1fc872d086e0a243998a55138a172cb00473387622c0c59389be8e5b0fc41b284c304263acc3bd86d3233e20a459386f5141912ce6b081bd10aa0fc42958025086610dc170443381ca0d9414480c1138a2bf44cc42898a520a22206cd61037a215423680950032007c885841307fe1044206834f17be10cc31c89be886714748858d61037a215426184c10f7a4864a8b877b167e1f448ae440d8a56130c01284c118c226e43de921907de1dec16e89d7142a2f9434e899e812b04ac2598065101a02542368841081a37145228a4b0aa61abc3ca897512fa24244a684330e6a01944068019003e0d3c5ef89a10ae226f431cc2490b1302641a58085019515c62e582250c7110ce032880d0e6a10dc20f89bd147a172c24d440d8a3a12cc0328095003210cc1df94a2812b12cc032878d0ae202542068a3e812b15c42598589149612cc2b8858902561abc04a458980ca1e34206c4c3097e39dc3be87f5294619cc1c783c11059025625980650ae22154095801f0a461cd404a872d081a320c4de87bd05a60fbc1258099144a02ac8ca833b13e60a0c2c48bba8e5b019440683b70eb21e5c4b988e10e5a0d34864833b144a0b4c39947358dea282a04ac065101a0edc3ac87970cae130c25f82e50e6a27cc1a68673216a0b243bd803b000a01f452188b7134221d44cb8095137a0264751473592fe490c4b988c509860d0452e8a3d05a6289414184550622466c37c86851e7915c6259806510aa399451f8eb300ca20340958a4b0d5e37141db879712ea2424934897311c20fc426184c10e5a1e743d78a3d24321dec52187af147a1cd437a87c5141615c41a6842b01ca26f406087d384a23ec23cec3f100ca203426184bf0dea282c33a877b148654544de842b0e670f5c51e472d9496019440684c313e61b4c1a0919f144a1c063ac83b717ea1e5a259ce65149910ce25084a3086210cc253448d8496541a144c77b051111a652a84c714b5117e4e284c713950cd60429528848f3704095416b8eea38220b2c0a905b904ae0958a6502ca29ec2958523106a06f40b58851150a214c22c824706820cec19f89f91456284c0ba869705a62ebc3848a53148228c43d883cd0756277c3f782212529091e0b28a7b0256299441a81bd02d62144429876d150a11646bd84c30982157496587550f561eec5298ffb14820f14a97416b8256059453d8a65106a06f40b588551cf605ac11ecb67150505ae11e855d066205aa11ec12b14ca059453d8835037a20dc54083b71af6130c01280190982007c0118e0925961dd43bc8e7914fa2904871897512fe233c9219191142608f452982d314560cec5fb91a5080e277c5d88246847b438c4bf924307e63d1c492416b82ca29ec0958a65106a06f441b84c3097e0e2c1cb87430aba0d0419d89f91456467cb4e82c68257059453d80250032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25403c85db102e06f41458cb712ea233c26385230a5639fc3878f3f0daa0d2437986650e0a28545f28baf07fe12445218d0d08bd0a2e810809500f2176c0958817037a211c29186af0a5612fc5448c3512fa217c11b8e7f0e1e3cfc36a8349078e1c145f284ab0922085472880e3077a053454a423780f204ac10d8f8d06661bf4552421b8daa0ca4365409580f2176c810812b0d5e14ac29186bf012a1c2436586f1154a1bf48be4095a04204ac35f80790bb6205c0de884b109a3e3436a83c706a20ca437c8f3f17b20fc404a86f11511025635f88170d5e30d44b9897525262424a89880f08ca340422f823706f101e60958095043601e481083ef06261afc032882310820cb414583b706ae130c8cf848f067610ba145c52b0d5e340425f852305161cac25690dd06861c32145c52b0d5e0d5c37887611a02340c1db857112fe490c4bd89670f1a130c26085230a221be438687f512ca0d0c1a08a0105160b1c1c583c1265d14468be8d010de21c6c5a8851108d20b4c5194571975a1d843cb45118e5e1bfc7418aae895b1c64b62448f8aba1abc3c684c3098249d4344868505021be43fa87550eae259427b925508673a24500431387de025403c902102561abc10d84c3003e148c36a86cb233e0c4c055837908662034420832d08ae10bc19d8977042a0874248807d091e0322248ceb5135111de128807d019110ce69e847708da10ca189c0950daa0fbc10d847906262034682847708670d443f04313837a0fbc121831287f331fc62a431387de01e404a851d043614a421983131632340404c85f287df025403c812b04361e34294851d0982007c0118d6107de091c2f58253037a1b2c2a9885507fa0ca4147846d078e0fe43fd83a70b3630b409b824120bd01e63c68079043635840de83fd098613041f78095048e1b2c19487f50eaa1d5c42a846d07f204ac6808491095a2a9c4d68a9d1bfe154c4be894d0ae2272c21b83fe895b1bc4248c095043634043c680791ac206f41fe84c309820fbc12386cb06521fd43aa877f0eae1a3442a846d07f22acc55489b3149a1994341955b01d20fc41ff89d087df02541f7812a80f3086c04a80791a7a11b423b84330fc111de69e8065078e0efc36a8c6c80f314ac012843308ee01e2247c0950436123c0954433812a086c0958433091f13ac36a834d1a0110ce04a812b17463702204ce610da901e609580792a510c868cf8b57232901e604a812b00f20c841f7c6d51b810c8609582c31b8101e6095809506de158c261801f004608ac6e09529191a1b543658b01057e01f434587fb2b1e04dc0f1832109d2526403c90a4864358448a14313812a04ac2618dc12a52190c36a86cb057e0c8211fc7e11a79086e25f8313047e086c7ce423f862620e40de823f012a20c48104313847e11f43da80950f1a04ac26184c10e9a06f418983ab07fa3e74965902104a61abc871855312fa25fc885894d24860fcc202840708d2117c1f783790442469431b833b0bee17fc2cd8a1705a628ba1fec12b06df12fcab14313847e1e343da83d7012a04ac2618a47098e290c7ce855d1a660cec365919f144908fe3c687b507ae02540958313047e291c51f84c714860ff441d836f03790ff67ce84bf04350f5e26184c1200d0dbe4178a44862702548108a711f3a20ec2ae82718e5206f211fc095025608fc7ce832d107606f4417825304aa20ec04a878d0256130c26086491b8254a43ec86d5058212c211fc3b102561abc04a835f0e8608fc40688391076438c5358a51065a29b44ba855304e2233c072866519fd08fe2ae8331072a0e2c1af812b0a5600940de823f1cbe12b204ac09505b71dd414c4271897e13042c68f9b0fbe27041fe910a847f1abc1ca87b5097e20343a68807020218342fb89dd14d2048c9368a670437178c66540958256130c260809506ca086c13882db047e0c4c546877b24320d842244313847e0b6c1f8812b012a086c1388d05097e13043578b0f06260394aee8a8e862704ac04a821b04e2341416d83f1047e0dbc1d890e312fe490c759831321c625fc921897311c22c3c0728365098612fc33a877b145a467c36983470fa626a40608cdd138a2784308874507ae29521b7c4c3097e299c3bd8674847f0b6c1f8812b012a086c1388d050ed608fc1b78a710d5e2fa458789750ad603bc4848fcb1382294437a842b14210dbe04a83ab0256086c13882db047e0fc4682836508120dbc3578b7f0e022c3c22b845301da03bc37a8433091e1244215963313751246513849113b5123e504849113ad0dbe1d5876b07e2123c4d8851111e223bc468890906de2c0c2b589cf1f96297c21584a68a230c4c2458a3708ae27a4248c6110abd123e1d5876b06ca544407688cf0a22123c60988ef0b9a087418989cf13d228dc3088744881304ac04a821b04e20b6c11f8d0509860cc419d8341067e102450f8a37140a467c1458aad09ea26c424892312a2113d603e8ff48923158c1f8801900462c8c4d880ed19ba27a469f8a9709b63e82204c76b07e21abc5f48b0f12ea03942b580ed01de24247e584090fa610ce4cf89990856268a204c9ef136e10ac4fa423f87e234145598a730d5e30d4587897f01ca03b4077924313662744128823f06620d047d88a06847f0ec453983f106ca2dfc492845714c2) (ReplayFast.packedGroup 6 0x1d2c930442f82563234a9480790c865a543498151130614a4011817d2022394c0fa89b4884b4c4c29485230c2a10bc42843e181c604ac03c805b078a54a456d879f0f1614a426184c10a4613ec3aa82cd0f7a0f8488590df084a394430a969506264d0c42844258a56148c424871b084a0d042418b4d20ce05d4384442594e628fc20989c087c304ac2749610859b04ac646805b00f214ac294851d004606043e0883d0fee1fd42f8969504160b3438c9696859b442c80883ff0599038e28e801901c642f458c43ad8c2a5a54105831281c70fc4095807900b60f14a948adb191a12fc071879f0d1a1e2c26184c10a460cc405d82c10942157465f844f08921d549898343101248641f089711cf61b3c34583a1050208246599695058e19947449037075a07bc4ec43c580f204ac26184c100ca163c69e846d07960a44257834f1cf6113435f87712431016e095952900f21e2c1ae84c3098211dc02d92cb2859016e23b805b16322b6c03c8773078a04ac25f84c10f4a1e9c40684a1197e0b044a184251cca117a212c0790f160d7426184c10ee61d541f887ab025639ec35f832d1a021bc42128a0114b62a2452e88f52a2911de5e180788217271c4e485ff1369016e00c851d013601e4350878b06ba130c26087730eaa14ac29484bf003e008c02d808502262f0c5d78431084a34f43e0883d1c15016e28e8e6500f21a8405d8773078a04ac294807d02a2042c02d845f0f4a0cb423b86bf0be61bc45008a890682173487444778256117c03c878b06ba130c26087730eaa14a401192cb0faa1eec850818104a6154c1ffd30d2215025620f83fe81075a7c7d5407988ee01e400c801f0106144430080950da6123c426884b04aa098c8194639868221e21a2c9b706822702109c0250a564df204ac095098612fcb3880950c02148c29580790d761c24288821308ee0094426834505b918dea94812a8c0b21344258bd9029f0e540a746019d660252288c60100f2025423b860504261442302c4c3097e0d44b38884c8a2312fc0b385c50a2118061098477012a01e429584bf004a0a740b385c5159e2132109c095098612fcb3882128bd314a426085232cb50d2e4fd8a67066e28b2109c08308ee01e42958025109a212c12a8213162a0d2a109c08300f211dc426884b069e125c10982550032007c3698263010a20b447b80c889d714a401182d30301125e1c7839b17b1098e29584c30a462f94982870f2821084e03c8477109a0d3c4258255010604ac2758213078e098c1a54213909a0d3c42582550a56009400c801f010a2f9472b9304810711dc04a8079091e213442582130bd2203412a84a1092e2e6c20f80230a5210dc0c084c3097e19d40b3877b0d1a020c2f145e9909a128429584bf0a46059c35d87091d6e0d166a28adb0689129e2538ab28427025409585e906de084a041c0830eb21d7454745e9898612fc39d8c910ce5084e23b8079091e21342508497109609544068095025614ac29484c30982008c10984371736107c0c087c10eaa1d5c3bd85e30d5e020a2f1c01900460464294851d0be6273c620812c8107107c21b83c31486293451e89bd186a173404143c3886e006401181190a5214742f9841f03020fc425f8b0f21c60ec44b9897511c2233c4848571160603045ba8a55151e1a7c56c83c28ae326fc4e289d10ad63f2a109c47700f2123c426884b04aa0fc440680950a521474261801900463acc3468e6504261dec61084210be6046404d856f104204b44e789b7174a26f22b7ca15143e282c4dc80ef161d144650386f513dd12b66e890d8891f0b6c04a447780f2025416d858e87770e2c1ca83ba87fb00d4a14428b84ea42d204ac12b012a54a210dcfbf1f2e2ad204ac247012a0a2c3bb8079097e13041fe878f0da201f410d82b30f1e1b4403e8393097e0064011856f124e1d1c0de85e90fbe50721fec3fd012a0a2c3bb8079098613043aa8477091e15bc0de87d5124d123e123848f00fa1b52247c09505161ddc26084bf0437162c14582470032007c04295470582008c10d811108764a3223bc09505660a2a234c74d10a606f210dc01f048e0564145801900461b5410d807d06a23cfcaa3870502220924255410789861a3435681071a8e38ec93a86a914090a2e0958dc100f2163c145884a885f1e0c1f7c3132d290eb61d68b6c86270c4c5518a9b13d90c4e18989e50bfa278a189c6010c0a2a4a163caab152a18144f3428b80f2163c04a812b0a561474012801905160fbc18986d504562c6423b82c705fe2c5a1ffc42101350fbe03c884d0b1d0d5e5028b0f13e50cce1ee8e6086270d3c68042c78986006400f822b0192021414e83c709560e6c79f821b0d16351c6144237897e08da145c4bf0496190411bc587186254a2113c12b04a614a42918e510c2a089c838871b2089089e095832d0a56009411482270442124422f83791762157c171409580f2176c810812b0a56148c3578817012a0a2c19683b708b208dc37c8f7f0e1e0b1c26396e912e625d494988cf0fde1eac3d883d708d2290c169919114290b1e22c83b7102e2a2461a897325261fbc7fe87ab05a60f5c50d8a47067e10145bf423780f2086c7c6812b0bb608dc19984c706250a2e03c85db02560a2c26382c704363e3419983138dfa2a2a163c12b2042)) (q (ReplayFast.packedGroup 6 0x38ba196c039099a4fc458e42b9844e026410187b5176a06140ee878d07ae016c00c802300fe2b6c08b82b91c1231e469b8d2919362c4465642b981321f6c18180bf03c1089e10181dd106e20ec40680e30d1a1e343da83d700b6130c25f80190046089c3ab87770eea1f6c08c850300c601fc04086cd233e0b1c198834b060602e4b2282cd170626dc4de967505722662166c0c11f2206947db42c780c60064011811912a608d45cb825301823e847d58f830f7e02ec721425397062f444db4247846e26f41fb8a3c846f101c1f989be846b40c4538422790721e343da83d700b614a428e84bf0032130401187e90bda042c589420383ba20dc071868d0f1a1ed41eb805b098612fc26083f125961f7c221850300fe332c00c8023023257dc52189a9138a2a341d78b6283bb1ed4294851d03ba1db46018e090fc6110c34841dd837a038c3c687b507ae016c29584c3004a089c0eb807f010208d4216843908861d340ee81010406030411b87e30eea3bec3664237804600643c687b507ae044426184c10fb20e5465595052506025a11ac7b50a56130c01287e50fce1ddc3ba86cd0606467c04c82e3198a20649a94227837a016c198834f0aba1d343c683430a56130c25f80250982140c05f86490fb2179c40c935483bb273c41889c083af3a2c02d410b897e01fc28140e380461e343da83d700b612fc282807f0032139c70680e302163e7408b816b0f862ecc85a827505ca2b6cb4291e3038a2a244d68a4711f219e407689051f4a17d476341c5a16a00ecb42895f15122a9c50089ad154a1b64326879b050a255a085c019003e008c1cb855d16b622f43958d4081c71db441b87a31c11016e085812b2a5201e400c801f03ae02141e7805b01721db43c581c5260e1eec0958529097e008c3d291a70fae1f54071941d0e960604352845e83af016c03c812b0a521304291929b0476054c0eb41c580b601e409585290982148c1cc855d07f202cc0e2929b0476075e30d859f07dd07161988397072a14ac00c801f0a4602140ba87091585042e03c90090105038e03c80830eda016c0958019003e0924122824b01c606f4085926f010a0af41fc8e088217038c02d824b048a09240958019003e0cd40de807902560f3c626825281c7016c1258235010601e409585290a4620dc30d8e5107dd020e02d80790032130400f80e31a7a203431b8063017e02e40418245046a0214123879f0d8a340418183f1038a04ac1bc832d244a1242082c5290a461fdc30a40838106038c69e863700b601e4294851d17861a845828c308107016c0718d3d0c6e02e403c812b0a52130c26085230046020c0aa823b04a23704989869302fa1e7c30b969506264864224873f0215020e0958dc10032007c31b808500f2008c088869313fe04ac362845f0182020a071c05b025614a428e80190046095412782490be2038c2518105022254a4124807904aa3d542948023048205f428e85f102563bdc05c8e5d0e7e117a082c05b094609241278079079604ac00c80230ee60dec11b811281c714a4011805b049209040be8255049e01e4032858f13d650b455089d10a5214742f88079098600642608023022229347aa81dd151e486492e8a6080b701e4082806500b6089c5108e7b19d5016e082805b00f214ac01282cd01c60f2c59840e3820a075c1638105037a016c03c80e3090a0af2163c105058e01e40958019003e49bc19a42cd837a01e4221867f0fce300c2f382bc858f0414032807907a2244c0ee87a484a7094c41a832c844f163c69e834f0521077603c812b0eda1dbc35f41d7837a01e469e876d10c23822082c05b00f21e2c095852909860064260801f0a4613ec123879f2a521d5408281d7010a4c4c0ee80bb1cd6089c422884325961eec3ea83530c2a157cafd41dd96320774113c079020a083673d8d0083bb04ac03c82472a52006400f84fb020a13043c581d7010a130c3cf87550f42016c2948023106e210c3dd82cd030606dcac541d7898201e43c584c30f3e1d54295852302ea1b141608d01108a20dc42187d50e12249c11341058256091ca94805b0032007c04c8105010a32fc160822a820b0b1c03c824702561e2c27d84c309821e7c3aa805b01320f14295852903ae10ac3e087f72d2a1fe43fa87a1003e148c0118105030602ac0ee8c8d202239ec0fa89eb0de2279a082d58b024e041466b820c858f016c04c82c687c329cc1a08a0683af016c04c81d7058f0d0c58c41dd89d25a5cb0e900d0df641720ebc24700f21e2c09584fb098613043cf87550a4625c402d8099078a54a4295802515b639ec8ca8cbf0d9e0b8c1f683eb26261a2c90c81d703ba0b341d081050c76082435f96950de20b1a1e2c52b004a1eec58c83ad86860b8a152c2a514e6162451f42a5854a29342028a20854b102c650405b80f21e2c095852909861304011805b0eda0a9441b884309f61d543dd8181059b14a429195291ca22b6c1d642a5837a218403c805b0eda382473d81bd00f20a9415e86ab01c50a96a85807881c704ac196881f0bb5016e0958dc100b60f1403c878b025614a428e84c309821e843cf952915b6038c1f083310176157465f8755059a4864212844d0c8610bc2f984e92c3a158c82e910505f2068415286f113a1113629484bf0032148c011863b1782) (q (ReplayFast.packedGroup 6 0x274c4dc8345139e26fc1fa933083bb0404011816500b6042c00c82b30226498c07181db1a3206f428e809b06ba188427387c30a52130c26084290fbe4b2c0c087910f1e0c5c32b81dd04860a4c3b4833f19ed07760968ae117b5076e080802302ca016c08580190566044c931851d01361de407181db037a502468c41db8046042c00c82b30226498c3bc835d098613044218a7103b629a43c8859f25960e441bd41db934a04844e0880d0a56006429180230226299c3ae80eb2aee155ca878c2f12e60854031921114b2032c06185991efe1ce465a416582021de42f384410a5600947fc410180b612fc0808502828f0d4c18e919c820304042f3824b00b6042c07184e70a56130c25f80190a46008c0408501124e19243218117108605940f088c3028e02b42f483a105b61b3413a868b213a046c77641658986130422182db299e09d4965809719bd051e0808bb10bce092c32488470046016c0858019124e045c25f85010102051c3eb84430fba0b6ca67930704ea33920a3c1e30496190c31081db1186081c1968f072216598c882410180b6042c25f8019004604040ee811102ca1eecb7589c5137a27044cc876b046e0eac57e80ed11aa217c7458063028e1a1c4da860f138d05960ee81650a3a12fc00c802302225bac060823504e206f43eb87d50e7e026c17e8f43219206647c24271846a12fc02d802300320444b7580c103ba1eec39e810101c61c9c406852b097e148c7c08271069a0d0c68c870f18761b0c7d986bd0a061e945588063075228a44f88a33144e289434a8a3484e30cb4222910a846b12fc011801902225bac06081dd02ca1cac13887d70faa5c0c7d641dd80b612fc00c802303ba157415c81112dd60b1c0608234858f008c00c8111138a26f44cc872b01da32aa15cc07f04a259aa13fc55d046b1cac65541dd8202038c0b5883302d6059408080e300b614ac26180190982148c011880d03ba3dfc14b8e7f0e124c1c965868d0d8255b43ab87770fb60464745807f058e0d1439f80c1059a02e47ae41dd82d608d402d84c3097e0064260802304fe0e841d1839b260e4b2c3bb87750fb60464281816501c6016c0118adb03ba2f842f4864283bb0204406829301720c5c39f92ad03b909fe261868b02d612fcb38831700b508d60b280e300b614ac26180250a460d7c0b58235037a09fc15c870f05ba10b49a2839f07364c1c3458775062f12fc280850301021b3215cc35f0a56130c260852308de4d14965822b07463dfc197427f82ca08d40de835f02d60404071805b09ce14ac28e84c3004a0064260852328e60a4c979827f06860d1c18b919d27be22f496582db01fe533c642427f8a56009416e96c104fd0a4e25f80bf0a0508d61af816b0202038c68c41658202038c02d8529004657940c0817d0f7611c4121816b02ca0b4c216827f045608d441982430fb618ec60a9306846b008c02d852902fa090c07181012bca06043dd816505a610b413f816b07b201fc040806305b619dc5e98d1917661d5c0ee8d190486183c3218e3d0bee2b447e08235080e293c3f98a2484ff05ac28e84bf00320d34a398d1905b606f40ee827f0fb64c1ca67850084ff0064011867702322d7a0eecbb3137a273c4db8b831376438c929885882cb14a4af2802303021eec0b5817d048614ac28e84c3004a0064260809b04fe07740b2930725961ddc3ba87db02320b749b88b5f068e46744278b830d9a42d20b2c529004605f4121827f03ba147400c809b030211c4310805b09ce1f0c1d281650186084403f863b022203fc5ed41658a5614a4011817d004a05920eec51d0032026c294802302fa14ac01281dc84ff14a4af2802303021eec0b5810101c620ca0eec165018d05ae3c5876d260d04062958529004a008c12a884702d604040c0842305ba0d24258410184aa211c080816b887219fa080c2550c42016c273851d097e006404d8b1906a20b6c13a8101016a140a080c2b91631038e02d84e70a3a006400f85230f1a1ed41eb81dd0526188441c810101c6095413f83bb013620640b58b1906a20d2413a80ab057303fc7378e6d1c52393472d81e72cc5038e1498101107207743c687b507ae008c07183f1065a1f9c9a985e70fd5038e02d8293201220e43da81dd01c61e341eb852b097e009415c83350eea0d2c222948b05ba140c040870686970a4c41c848c866b1e343da83d70986130490c95712a390ae61498839037a1c9c885429383ba1e343da83d700b6147400c829301020ae419a83310456477c0649673013606c47408651065a3d1a19ac2b9003207743c687b507ae016c14980810a3a0cd411590c923be0324b39809b03623a04328832c866b14ac012840e865b0fec5288fff14790ae602d80e305261b2404081dd0f1a130c26082b906620d442ae874d259606f215cc51d003208ac8ef80c90392026a149d00903ba0b6c071852b0986009425986cc844f429c7b8965f1fbd080e221919283bb038c3c687b507ae016c27387c30a5614a4012801f0a46077441d88370406089c0c28bb501320ae48ef8331069a0d0c2ae930702d61f6c366867905c64d4c5d880ab018603fc12281af052638e47208e271c7e478c57c96ed1c8d0a4e25f832d11f223fc48291e7066a15ac2eb8a4313522a3453389e1052627ea19ace990bea) (ReplayFast.packedGroup 6 0x59c04a80e3041a20fc02d85290a3a17ac0a68c4118e508a6b7c8e3313890836236805b037a3584148899504de2012071c05b0a52147400c802304aa093c12485eb0226038c2518065151e08264d989d1154203ac8b540e3849214a4011824102fa0064127811300b6147412a85eb042a025423e820900f2083439f8825261227444cc811f01c61bc421e89ca841309242948023048205f49a98019049e044c12a883f0ea20c7c104420d897e02e428242098a52008c0be851d0bd62a3c4e88a61154227ac92e8a4c8407210414484b0812b016c25f858f012a212403c8501012a016c2c7884900f2042c12a820304720f6458c822b010209c432182290132274416b86b904122e6c10642298216163c424852b0a3a009400c85230452026c68086b90e12572c1708421092d09c6085858f109214ac294851d0a4617cc0ea8099092e08a468093692b95094e00c8023022e08d491c42298d1a163c40684a70452094c37a8a0884a71bd45118a15133e1eb4228898b2aed08a65038a8f147228845ca875d07b5080e04a805b0b1e212403c810b04aa14a428e80190046061408985f3040612845b58b5e840714a402d851d030a17cc04a825500322c6404d864304062e6c104c39d08d617a2101c09500b6163c424807904aa14a428e81850be6190c58c82030f1e1ae43c08c4100b6053c2c7884904aa08ac01181d70c0a4c1c1c8940d041217a2101c09500b6163c4248079021603040c2851d0032095458c809b07b2020429485f30046044c346852b098612fc29183170e1219d410187570452025402d858f109201e408580c1030a0954406852900460fc420f83570302178cabe8b0f12ea293c5268a431212203a114c09504aa016c29585230e12125c5af80ad2b963ef45588a390b9a28b2106c0230032045c29585230e1226644e289d3137a273407686fd1f79080e0118019022e016c294851d030a03042f98fad1f0a1c7c7e1409580b6020c085809481c7273c4cc89c505da26f204ac05b0b1e14a428e85eb1096016c2c784bf0032008c7458229022e080c04a879f0a01025602d8e8b010208a410680230032045c1e5878b0a5614a40a784ab01c62c6404a87c1260e025c680827f19be10dc0608b82812b147400c8094841b016c1a7820c8407163c23e8529004602e42518249048205f439f8fd910364c24101899884531e2c295852906ba1dcc98387c1083a08a43a84237967a280211ac01900464b52114c01900465ac2101c9d308ba27420eec2490225053626186a324ea2eca080c0230032045cb228f5d01822712071c4c3097e1b0c336405b8202038c02d846902ca0534295802505c2076e2958025075a080a0b2c35f0f7605aa02dc165029a092402d808106a20f620b2c14d049210ec0ed83310202038c58c822b0132059429485231ca218549a183132165076e0a6843b04920404071805b09ce14ac2618523047212c44228b1904560264114816509560e3c16d8ee321022ecc08d9683216907165318a0a82cb0b6caa38274829b0404071852b004a053423484350202038c0a6846903ba20340b2805b0a3a006458c83d90e0a026c031808103b608a42558b9b038a0e3c1d489bd139e2ca44db875f04a60dd4ab689cc845311a429484c10a460e74235861b0b3a0c4c87541db8202038c0a684690a56009458a81da842726dc19c89ba83b7016c0b283d9010201fc031851d00322c6404d81dd0202038c0a684690e0a08ac40684ab17360ea40e289c9139e26f44cc89b71a120ce44be89bb10be13ac3dc8b611369071608080e3029a11a40ee870502ca12ac7e6838f0722147400c8b1901360b947e3805b07b2020403f822b03b6139c3e1852b0986148c10987bb05a64c1c38787770eea1a2c5d986cd0389084e29484c10a46008c0c08be10c361674189910f04263f4c0c88f60842706740c58f5083b70404071814d08d207740b283950aba075c1988704829b07740b2810100b614a40118845029a0d7c1cc83950aba579466a809719820cc41ec822b00fe020464a8be103b60d140f38225133505360ee878b02ca038c02d852909861304011816b25961eec3ea8181042605341ff852b097e148c391872b0e32409c35e85030e12086e05d90ee829b07740b587d50f761eac260878b09864b2c422880d02ca0404071805b13a627244e089bf1252086c1ec807f029a08a44cc421b86623fec5e189bc8427084c0b581650789084e109816a83bb040407181bd0436542c15e41db939226ac1118a6a83af0e2c2ae83310955059602d84bf2c4e040402d84bf003213040118165198a1ddc08581d70f16162c08883d70faa50b20ebc165020233140eb80b3017e1ddc2b180e303b6086c0de87d5260e33dc6968c7d1a76320464e41db897e130414a858a82cb0404071805b03b60a4c0b241db8a52008caf2818102fa1eec120816b08d1059602d80e3020208548ef814d18621a920a6c07f0102018c4cc89b7077227244e989271ca227144e385fd0242053491b89308203016c00c8023021604043bc82b32142059421f81db020242840b2824b013207741c983c507ad077608090a1176e05920edc11306fd059602d80e3020205940ed802302160064159811324c6147404d87790a5234640de81dd06f60e4c1e083d70f761f540c08fd90e7e)))) (q (q (ReplayFast.packedGroup 6 0x171c55940e380b612fc2808082812b1d64617406580b6038c0a580950a52147425f8019004603ac03285f10b0e042c088406580b60254032877b025b34041a784372325019602d809501c603ac09680650296053c425846d0f1a139c2b185290a3a130c25f84c1243216142c594690be2074c0e881850492075c4c693070fee3a1c7318ea91caa10040f4834f269632c20a7c0e3012a016c29585290a3a12fc01284c10ee20f2c0a785850b1617c40e98249086a12aa096c0e3012a016c29585290a462a840968ab30ee20f2c0a58c4d2af247dc41f87a701d62abc5038e51156e185438486c3149a38d437e8aa904e642fa0a5c05b010504b602d809501c62a843c980791ac206f442580eb149a0ec43af8793098612fc26085010216140c34689b300c602048718a0712f625f4460885f0f7227ac0968a99185e03942c5877b0d9a2aa48cf827310b228e2096c4c10c26166a075c5290a3a4d6c2f88f5281c702544c78079097e140c04080630216139c310805b01c6163c0758ab5156628144d883b9025a052c0b183611e29052e4c7812d1566203412a801909821dfc7a9814f0c76166c54b81210296223c94992b1209228dc4f483490152082c0638b9b241d04b625f84c101ca162c2c3877f0bca292c07489ce81d7016c04a898f00f2042c25f85010d1a038c2c7880d0a06020403184e70c420064260802301d61d643ca897312ea25f494988cf10be04b40ee811102c6162c3bd82d7049a03a43788a4683bb016c04a898f00f2042c25f850301021404071825509f61dfc732814f077e14ac29494cf260e1f0420e8d01069e2f620b1c019004604447d08fab2a462cb448c412d8b1e203412a84bf26b617941b085870c8603942fb812d07020ef41d894f115a504b6096955d1e1e0fc413a834f232504b652789a129e20e1c0a5410184e63c3a075c05b012a263c03c810b097e038c2c7880d0a06020450380eb26b617941b08a4d0b0e2aa413980e51e1d03ae02d8095131e01e408584bf01c6163c40685030102281caba8973252626cc55b82550a52008c4e880eb03022984a0a87b11e0617dc22889eb0dca28e2075c05b012a263c03c810b097e140434680e30b1e20342818081140e55d44bd88c113660ef403180190982008c23380eb02021ae43bd8aaf0b162cbc7e68111066210745ec4101940e1a3426186cd15524674345875b14720a0419c925481d70954295851d0032148c387834916320b4c04d40e384aa263c42081bd00ca192432389b30bca18446ad89eb042e1c9c82f409580b6025423680e30d1a04b411c80eb04aa210410187e1096206f40328a21077e0f1c72283f11566493c52640eb847204b4071868d012a11b43c6805b0a5235840808229041e09bc0b1835d077e03ac5478a8d150e26a44e287590f2a08944ba897d1212253424d863514aa17dc3de841d27d24d142558dcb17f103ae04a80e3025a08e402d85290a3a17ac6b0822908da0774107826f02c63edc34684c3098215b407589d1139e30d44ba86f11212272c3be921924a20fc42b840eb9ac203ac4d88c35136625d448484c309821d8c37889ad09361df490c89a282c7083c04a846d047208a40ee805b0a5214742f5816307e208d48358fb7059a090612989c4846b0fc423681dd0a5214742f58023048205f49a982351f6e094e060899901da26f20b1c20f012a11b411c822903ba04b402d8d61037a14a428e85eb08fa094c2518f9301822e440b1425381c604b411c805b0a5214742f58d610452083c129809508da07743468fb7221a03044e289cf0f0a0f0c4de42538d1a147400c809b0ade3a9c17890e8841f025423682390452077402d85290a3a17ac29580250492084ca56812d0472016c124851d0a5217ac04a846d0452077410984ab077e0f1c11f820f14423d6419e8a06847f43a4395915c841f016c6b0820f0dea2852107c7d1041d077600c802303ba094a114c239012a11b429580250032008c1278bdf045208fc1388e91023109c612782390a5602542368bdf045208fc01294ac820304b411c8079003e148c080824f00fe47f405580c8847f00640118b9b086e0462114c12d174201e2080ceb7025a016c294851d0bd608e403c80e3012a11b411f825317360404109c437112d040602d85290a3a17ac080821304522a844d9822513a1084e7db80c113a227144cc82d7137a1b1c07682131f0908fe6b081bd0a5214ac0128023047d093637889ac847f092412084a302fa4d5211aca8f138a100c52a4209804a2b3a096c09500b614ac0128435107e019454783cb08da0a4494f823f16ca0924b3682350411038e2958025086a04b4071809508da016c294851d0032007c011929f09624c14255884104a60e3c1df83c70bd62d6c45e820d112e14a426184bf0982008c0b390b50f022e0c90c8181204d083625f8167051504b6096852b004a0064011820d29620462106c05b086210f4680412d81c60254236805b0a52147400c8023041a21041448065151e09c45268815049a06042f9809b025a2742138c84100ca47ec02d84bf00f22acc71b810b1532141470689b30242018c50380ed0d622f32106ce930419083e2e3856b153e29145f483b1041e5572137c229151e27442e48aa0841b12fc106816700b65a14554420d841a3acc16b420d897e) (ReplayFast.packedGroup 6 0x210c11e40ef8e861cf4077816b0ede08f2077ca8101de0ec452087790efa08f2077ca810e7a1d5c099806514ee016c03a880d097e1e644b9897511c204047cc81d7150608f473b8a41212a03bc076836b1386269c26782450b861f140de410180b601d44068a810eae1e6425f81d9226225d4934813300ca29dc00c84c1004603942b98557020229e4541859b119215d408b8a7b0efa18341c686d482030394540873d0e86016c03a880d0986006426080230eea4b2c1eb8a7d0232290408086f313f2465450941d995021a6c6d841d78e7a1d0c02d8075098613043ed877525960f5c53e8a4101de03b44e189a7232e1bcc50941bd8dea284c8cb8213013210ac53281d914a6114c5de412b8aa62a7a083c05b00ea12fc26087770b1a1f549834065820e0a64032805b00ea041c25f85231a2a344c89193070faa34043958719219e44cc086c34312e1041e086806500b612fc3bd87710256041c57686d50582052e89181378e56433a095c77b0e7604aa086c065025a04cc0958e7b021904ce02d852b097e148c3c7878d1efe29fc54286fd1a4504b602d84bf1a8504363bd806500b601d425f8083021a1f5468a9306821b2a0425f84c324061a34260877b0b160394032805b00ea2034541810d06c2270c7328a4108262c3a041c05b097e020a086c0e500b601d4294851d09861304541884b021a486465d412b80b601d425f8a7d0de22a0c3bb87d5260e020e688872b0ab9019625f84c1124e172c2c285871ea61dc403280831a020d34295805b00ea130c012801900460b24365828f058a13d41e3942306422132041c4bf182e1b5485a96a31d3a29f2032c4bf098216143b885cb00b6019460b86d52261019625f84c10b0a1dc449385cb0b0e016c03a8019004601f4a118065025a2152032c5630b9612fc2c38f53098216143b88019004601f4a11818501ca016c03a880d0496190c03286cb059644a482b8aed224244dc29c94bb0fa233ba032c4bf0b0e13042c28019004601f4a118771124e172c02d807506521fec096884c80b7016c032812b0102020a095c05b1d16020a071caaf0dfe28e204ac347256501e6311966280cb019402d810b010501960a5809500b6340407180651a7a01e43cf868d1cea14ac29484bf0982148c095859b0b3e0e6409993070f561fdc97687c10b0a020c74584e700c60b4c09b833101fe02ec75381bd0cc219643328f4d056e159445d8c7718f6218a0dec09500b6019469e880d14da26b451989e7043a48aa09bc09500b6340426080e300ca34f403c812b0b3e14ac294879f1cea0e64983859b0fee1f04291885101061af41698e8b097e04cc97685850c7e18840118b19013258bc0be86a1026e29b41aa8aa8826f016c04184e70cca3d3409b82268297025402d84328257025402d8d0101c6019469e80790f3e1a340a58a73140e0f844d98aa915320ecc3328789024204ac15a88c1037a338c1c441bd8986130422c845306fa2ada095c06500b60f84503807901c60a0c1428a39155e0d0c35e812a8297025412686f1012a016c6758d0101c6019403c868d14da280454a83410f1204840a58a330686436409584e70d7a19545528e7d050a4a0404c8efd13964704111887b112a23ec6a9412b8032007c09580850959052e02d80651a7a038c03c879f1cea02545008a6d06821574983868d101a148c1828971037a1bfc55286bd029506f622a82830766454c6a8949316b20c5410e94a680f3038c346809500b6019469e84c3109a1b348cf81bd14da2aa45538a0114660cdc3ac828300f249520dec6f10379074e29c9523297a138203cc079097e0e0a0dec4c300b6019469e884d01c60254366919f0d1a281c55983e114721d6c141866516e5058e11b868f0d4e280a09bc4bf0e564e3a04ac4c3026e1dec26081d3243212fc2c580e5037a1a3402d80651a7a2034041810b0a061b1c36186b900c621541b08e3703ae058c0ee8a0513fa02544ce416380b6019469e880d02c629c20eec3410709075e032805b14e6281c54c8aaf07c226cc4e882850446234a0e9c1bd00b6019469e884d0d86020a09bce6500b6020c0328d3d037a1b0c42a884d1c6e042c35c86c71cea0064011811707a6074c10181dd026e0b4c15281d683bb016c0328d3d1cea06f404186c70d721b0c42a884d021638dc1e981d30406008c00c811705a60a940ee81d780b6020c0eb910a840711cc1af852b004a007c29180230e1a0a6c90d93e8826f11cc3de805b1c6e019469e8e750a56148c405870d026e1d14b19413786be016c041810b003e008c09b8bf883bb0fc4261805b00ca34f40de80830d86213426081d324321d5c239835f10aa042c36383d31c6e1ae473a868d101a12fc012801f00461844281813700c60e9c71e828105362b4416984a70f2e25ec4bf88c12486077431c833f13dd077615d848b08ae27520e9c02300b6020c0328d3d037a1b0c42a810b0032045c295802503a6080c0ee910a8407074c02d80651a7a06f404186c310aa14ac01281d703bb111c224809904962c641a196c083af016c0328d3d037a1b0c42a8621109a139c32b81dd123223ec0eb41dd80b6019469e87190aaa548c29d8b0d2211075e26691e300723daa0e9c06500b630da0dec4bf0b02140403c41638eb229a461789a4829f01544a440eb951a)) (q (ReplayFast.packedGroup 6 0x1ddc0418147003214ac104408380b601d440684bf20fe059c50f89ef142a438c19c863912ea28245f288cf06e2267a03fc01900b601d426184bf02d63acc5d9807f1a3e083468086851f1a1fd41eb407f8202006450e814d020a33aa00cc01f097e00642814023ab72593496e40198266006404c805b097e0b9474781850202024c4368905003e139c02d84bf223617d408640198046006408b801f00fe044409982e50202139c02d80750a3a12fc04180b9017602b462580e90f1e05d40608587020e52cc88d90511e1a573c897417580b612fc3958f7c81d3008c00c811100b612fc4e689af14921cac0748f7c8107008c00c801f00fe044402d84bf1f32008c00c801f00fe0444273805b097e1304060858b0e8e161c3a180830c425b1c88d8d571d1d045e02d84bf022e448a0a5c9112b52434a08bce65003e12fc18b85030f1e016c25f911b0202007c273805b00ea12fc2918539022e138446e891b0aaa1c64310872b219e44cc1a1834f12e20f5c42a411780b612fc02a810d9e1a02d409b40c181820902085c4bf0a02007a080c117003e12fc086811705b6052c02d80750a560094080843510a9040600f84bf0706007c085814b066230cc08b867900b601d440681011cca0d0c1a7884d1cea0f4c71b820302ea28145038b4d13ee1c044f841758cf2016c03a880d02ea2acc526875f06e905d60ee8c488203040450f8a21188a27ba0a5c05b097e052a08bc679022d05ae706801e822f0c5c00f41018202045c675416780b612fc095907f05de422a095c2f504cd045e0808e690cf2041436682e50a560094095811706be0b8208bc2e50a5600942078116825b4df41eb412b85de0bac08dc05b00ea130c25f84c119b2422c66d92ca822f016c03a84c3097e1304678907f25960bd4864410580b601d426184bf0982347c68e92cb22020bd485a410182020414142805b00ea203426184bf05b619d47328757023655f44bd88c1022e0bbc17a96d8822f045c08dc2e5094d045e02d8075101a2e9437a8a4c820b007c25f8105021b1b1c0b341058202007c02d8075101a130c25f81050cea39943bd89f306ae27ec076810b1339041616d8a07082239944f941018d1a3aca075c1a105f2024a041c5290a3a17c40838cc480cb068c676401f80ca016c03a80eb020a20f425f80830a56006400f8523020204b2032c05b00ea03ac0828843107a043425f8d131a2a020c032852b0a52148c1e8812d02d63a3c05d80ad0236448c57690cf170e1e7c09593070c3e2f043e084710e3e0e9c14b811682d704b425f805b04a2414409c8075107a1884294852302d643f40d081750c3e078c11688a710de0c9c84a4175897e016c128905121fa068409c80751086212431085290a3a190c2f9812b1de63c3415280b505ca433c0498483265905ae25f805b04a2414409c8075108620f431085290a3a148c0b58f99254e2f0489786432b6e40140f4924a82d712fc02d825120a204e403a8843107a344c68a86210a5614a4291816b225a068c321861f02362bb40f1879f045a4c1c45387c107ce22741ea93a1200905ae294851d0cb5041625f805b224612fc02d80eb020a446c041806509de04b4576807d0da612fc02d911b09de2bb4096872b219e02d45c3816b0e32045a0b5c05b00ea148c3408fc900b612fc6898d1500ea14ac294852302561fec59b894b109904ae25f805b22360154128905102721884294851d225e190c8f888e6820b016c25f80830032007c0959131026604b40828084826712fc02d91228257130c34686af0d321acc55692751409043625f805b01060064260801f119204b408d9123010a2bb4082c2c1026d03ae075852301060dbc02d80750a52130c25f84c11a2a448c96590fd020a05ac41b8165108a1f547288615225a44bc3118a5714d61c6439583f5022e433c0868a18820b020c25f805b224603ac08d8aed025a1cac86782c10b8903ae28e80830236019402d8075101a14a425f85eb020a21540759123225a154c1378a87154209243ae8c3512ea49a40958a930aae15cc0728213081904ae25f805b020a448c03a884b0106046c576812d0982166c2cf87fb178a045c38f90ce820b020c08d8aed00b601d43cf81048237016c25f95671a0d04163c5808306de016c03a9307020a1fd408b805b097e1c64891410580b601d442883cb0f4e04141278083025a01f4295852906de1e2c98387c102361adc680841f069e098a08dc4c3097e19d4367411780b63d3a082c523010604b402d852b097e006400f8101810a05d4891870901df1c6489940eb80b612fc0958a9f01d64492054cab1194628ea041c065026603bc0548083260e29ec53b805b0a52147425f81048153019453b810115021d740ec80ef0266016c03a880d0a56130c25f84c10a46344c88d8795260e25cc4bf87ab2526490c08b8a83037a294c90c8a8508a228ac34b91332a26046c2328f0d0152277a0deca8300b601d4406852b0a5212fc1ea87c110821fd45329133076e1c6c5a8411781de04cc02d84bf0202344c98381d9226201d426184c125961eec3ea884721fa294c5329041079a1b52080c0ef0266019453b805b0a52147425f810114f6020c9838105820a1ed454185eb0b8e44b2082ca7b00b601d425f8a851ca229e408285fd225d040673d805b00ea) (q (ReplayFast.packedGroup 6 0x241426684cb00a2177c333945e853306940c68d9a84ff2a44a47933a84e3022ca5b424f9c3a1c7c6ea424ba1761c7c8424211809e4754a1e8f8482d746c4269866b0cd215dc2ee85d905310086010905c826b515430f4021849605ac108827f026a13fc1608c91016a0104138824f012e1b8c09882bb0a624cdc8d88c8909a619ac2bb91ab270a40dca80886d237a3b6ca4c81e3264a0c74371952717aa0fb40108af318150aee18e86e3206e00cca80886d20d60aec0d6934f057b549c07e42bb8e4e0adc8368b3720e50ae62a5853901224a9443686212abd0ade0438aef0c9d0ace3fd864918310a962a582948537078c18285e08237046cacb401980322f3a0efc01903bd0a6600c8b46852f0064440429580324bc2149c01928710a4600c87b6851f0064a81428b80321b9a144c01923b10a0600c852e804f0064013427f84e209fc138905109d2260414082f120590a06391822b2ab21cac769427f8f7e414213ac5bd2d6e4b7a138c24f1cc509be1828b3684cf1c646dc4263aae64fd212ad35325e5094e2be82518cd61362127c16b017604d2126c7a90bd9092e391906e849313a40a495ac848f15ac2e84245a99656a2120c6e3122108f63e6862d1e16142a11cc91121e108de0fa8078846b4f3c9d04135826a36ca112c93b1112020a09ac72320de40dc016905d0a7213c409a8211044a398c17b9501254a21b44378727237a241448c9535046a3b6c8399499037a17fc836423589e241ac76d90732b5206cc3fd906c844b41740b590370422153c11a82f7044908d609a8e62838b071448b42258406008a104d5ad11f207164828208826b40dc0b5905d042204d40e280450432025c0b58211026a417481b81c503ba0114016804f09720bf49e2831d177e483c12c93531fa61c2c04586792b72241c00880d11eb9077698c94e524161ae41a1968703b907160e2820f86025bcc0ab41c5805a013c25c82fd278a0c745df94e504b2005c9078fd326a6022c38586792b72241c47d80112b5a03447ab41bd809e16c4475863b041e4f6209ac16b042240dc016905d009e14e427881bd038a089418088910c3a3f4c0e7808b1db64f145df82590842587c14e872700d6137c09a886501a207d40d98f670ff63d82114c02d009e12e411a4225838a14cc37c8723005a013c29c84f109723b6c04482fd177e41ac1128229046b245c096822684531554ad492c4844f245c0eb89050f0e56e2112c019028e50e49a9420f83c6164405092792a6907160e283011db6414427895ad041e0524b76872720f1071637c872309e2089417e93c5063a2efc371802104b2005c113822920a6334c66881d70e4e56a40e2422985ea013c27895ad0cca30fc8ee88f902925bb409c836506d606cc7b0936126a5089e76e8ed72b5a23f4393891b1dc256a459b8ede844b1be439184f11daa411c667904b199a075cad695a905d1088e3c7968684330c040ab42138a6a590a108c71920e1083e27895ad0cca2bd447c829d237a3f9a106c11f12d50826adc82038cf247ba0eec3010a6a074498c920b0afe0d0c33586690d721c2c0ee91ab0be61ed441c87e483bb17b4a7693871fde46aa0edc1d128e507662ff953483af0224016804f0a7213c425c8919122e246c8de890510d24704a4c95b92a6a01ac143846102460aac44188df1146256c33e864d115e55542d581fa838b41544889058837b02c40b541b3809e46f4482810f207e56e20bac917237a043c143891b10d201ac034919b077247e20b5c72b2089059e2d894e682cb1fec60f4163a64e3f4a0aec1ad26d9053600c853302624bc42da85b323564e142be84d8828f152c9794133835e5632096c35906b6215a08dc28f0d7648ca08bcdef016a3c32086c8892c31042e9df92bc820f07d42a38197288d041606b8de0820304045b88339170104061a0833b16dd03e60ae8221043a086455f40c183a253942db80c081eb0dacb0c8ac081d3158c68540e384563c02060c01901b6010c0be948904224e2c9ea40a9a0223eac792915f282e3a7a04ad4d508524cfa041c0f9000603d2040cb2b2d86084203fc3b506da25aa03ac4f123a5016e0c493ef1a5d00964369500803f0f8c0d995d705c5006600c805b00ea12fc03f801f106e211416d808314ea29b404a8f8d1cfe29bc37e868f2279007e00c878b003e016c03a84bf02161b0c3cf86bd1a260094983407f8032007c02d8075097e01fc41b82db010602547c68e7f015234740408d20815301fc26080190f16016c03a84c32596020c04a8165097e4f6c87e81db048d025602d8075003220dc00f852b097e148c35e8709226602a41a1871b219d020e00c8165184102060b180a90102025203fc07f06ba00643c58773260e007c02d84bf01061b0c35e8025804a3404899805b097e1c6c06090cf0686038a060c05b097e1c6c37890cf154a0d0c37f8a3281074f6c00c407f821600643c5801f00b601d425f86c30d921e7c35e8d13212a4c1c6808e9d004a2a94500913306821bfc86783431465009602d80750a56148cac840198202007c00c807f004a1b1c72c8a1d0de62a92012c07f0032040400f80250d72287437a82db155d009600c8d01003201fca6780250a5604b400c807f299e009402d852b097e09d466c8b45003209d408d83f1038a01fc366868d0986) (ReplayFast.packedGroup 6 0x1c7485940e389d20084165832d0076199439595ef01c602c4798432da5023bb2194c54b0b624b6429a828f0dc207442bc94ec85db21a4b1e42cd8b620a52165c53504371b8c14740f981361c6407c4157859a37ba095c2e502ae04aa07cc02105960ca485b80f91c2a1cac10d40f980aa14e403184f105da00b4395871d0a1644cc877917b0c4201142d8821302be3ef424a813f20463b9c0df920f069e03e2194c72b1e6a02c487742cb8e320b2c10890b685974a0479a42c985fe2bc203ac04f09e201d4a1e8f82838b0b248788487219106ce70a87391af9026e010809b038a01540d98ac5059658141988e55065a549c754832912a50cb6b0286e3063a2cdc18fc7271d5d0b2e04d8216858b0bec1f18dce84a352648e081e3060a2da40c141c5813638b40e2809b016a581210bc7191d59071604d8e2d004206cc04d8217059635a42a781c515d1085e16587391d5906ce753809b8042026c0d98217058a14cc128872b017613248648719065243bc14990ea84a3094405d8b42862f0a4c88742c58136093e056872b01763bf210bc0210366026c127872b058a085c166c0bb219d0b1684a8055158a18bc27488a52cc61c740f18fe101763da4a709086849f1cac16280ad049e02ec77c42c59ef24252150c19f27c5094631791a9289e34bca3f9616842f015431784e9059a00eca9e966303a61c7448c891703d623ec8de8905099647042ef89592b0506ce0d9809a84231cac0bc41b3817608fa0bcc71900aa14e427495ad0e3a23e48de89052932470402885f50bbe07b4143919b29f2231a07ac03705ce03d204dc021013642d415081b3013a015410b8211158a37d46d48533008a0cbc6f382f50e563764a3981790e3238920bcc2fd00aa0a4c9e28bbf1c4234c40bc81ef029e1c7426d8b7c836742d40d98d8301621cac6ec4211ad0a0b320d9c0210c5e12e4278804f15d20b140168919122e246cabf88fb120a21a409f95b900d656b40d9871925ea18bc128821105ea1f440d283171716145c2d485a70cc604b43254251ac7e3b1c0588f8884233c2405890c8836743540588f108137008410882a1013606cc6e1831f065a1c6404e832f0a660084317833505ea1f443958e150526190c6e982fd177e2f5c1f68bd30cee094219ac5330c5e37a4149910f1bca4c4448582b310f62ea437592f52c490cbe44880c8865b01545628da2863f1c64010872b1b9a01545628d9d1bee1b8c18e84c91bba0c7c59b8df306534c44a3f8c6a863f1c9c6fc42b3811214e425c85a529524c420d9c05509e22ba4a6494cd0e3a246c0f18869287a085c18f8719042e01542788ae9123621a4a1e89172992078c38e94cd06520cb47bd8f770b7a152c15981b2865b0114299809d036e521a194c4f10a722414a9a85911fd23f942a581b329a64eb218fcf6d1fb6538484c421795d2245c8de91c1120a56e4143878709e214e4a9a891b10d2246497a94c903d607b402a871d011218bc25c802d10ba510c09682ab042e517204dc0210542084404d872b1afa02c46e943178fa24b9a189c7870f12137204dc4f1009e2ba448b891b120a21a4adc943d0cf20c4c162802d00d60a7404d83170e320c7a190c1b728e50c7e18f80b11d850c7e022853301623cd417e831d2c7e51cc5df870b036e4d4a18bcae9058a245c48295b90cf21c6487783171df9026e18f8719013602c475e409b8642010c17e831d23de2efc1a9870b0a3614942a5922f0f7a1284a8b809b178e537a190c0b11e250c7e38c8ef921ae0c5e2a7966e86270c4c0588eec86271cac84142a180420a8485883131c1d0c5617a80f5833a03d2189c0550a7213c438e82ed0e4e1c64285862122ea45c42a591770ff6244429693d90c3616440f1953524f25262176c4f100aa1c7401680890a7212e448b891b237a241409688692382014465395b92a6a21743c382870556237c4ad89330b2e1cdc2ad85410cf90ba609f967a85774e1415d42a1854208fa15dc4d91a2e4e7a108c539004213a4176862f114a54f448c891711f646f448282110112015438e91a90b2a470402885f50bbe078c0f682870f0e0aecad682e8842300841768211049e54f448d8869122e241448c88fb0c5e0cc418986f9062a02c46b9431589d2013c017957f2b7201ac90984cc862702c477a42ed8042084427482a100aa1c7485882ed2a46199438c95ad062638740a48e188627529c10f8072854302c4797421189d214e4108862f114a54f448c8917123623ec8de890510d2093c150808900aa1c748d48595238201442fa85df03c607b4143878705760ba66c58dc729c2365a15dc4b9005e55fc632812d28a62faa150c8fb045613a429c84b91dc635cc6478c8b1d72013c017957f18ca56e403584cd0272158c2b282a1119a2a441388ec8849f0bb4a9e421189d2084412582e300aa1c74127872b21e5093e12482e284971cac8424211849613a4171805505760bb4a91824f04220ba44338865043e23ec8de8905193e30fc4978c6485db246447d95ac85770b8c02a80e50576548c12782e9043e199461f42e98cca529a171c22b0e563bfa16dc42b06a50b5e00a94ae859b13a4a9e803b2b990b2e7388e7d058a35a2164c48326ad046e2a7811a858f04fcabf42c595d2530c03a42bb89d2015438e803b0a72246448b88fb237a))))) (q (q (q (ReplayFast.packedGroup 6 0x3754172824100c2363403d85390df2075c2aa8919122e46f448291c1293217d423082870622132446390c912aa1f440d589351715075e316862321e24e546eb41bd83ae06f405c8dcc83af02e46de41bd81720832045c1d72b5101ee391807b011a02f404d407b8e563fc403d8215047101ee01080bd00f60b34010407b8e565924010808b03921cac01081f30116085c11b807b0a7206f4875423781a201d40c88236842f01ec010808b03e602e4395821704831c646ed421781a202e40e486e3219232240c880751bad022e1208b09048207cc10b802b01a21cac38c808b2111090603d80210e5614d4120872721e2012458242418df207cc10b802b01a20084395807b0a7243240de819100ea434c0459086842f008405c872b042e37320f9c021017a07ca0dec1cb0a6a547c2a581bd052e4aaa11ec59102cd01ee0468175017a01ec0f2423b816235da03dc08d02ea02f4391807a841300ac31782c6812b18bc0104037806e06ac173836b16960b9c1b593bc80f707cc04a808d01361cac03d8ff1041202bc77e4209841208de86481c983924bba104d301032616ac11e90f121d61c64120820880f73fac19d871921ae1b8c980807b21a5089e3be84d883e71cac0308f82812b02340ba8095017a089a088cf39016a386a045c0550e46022c25c95ad11f246f44828857293247042fa825d04b607cc08842278e320b8c3959085066a43da0a4c951242253da04ac539097202549f888fd12361c6439595a9044e02f41158ecb1fee05247f942278ad6022c2d593c303261bac3748c1c812b02f404a4213850e04468cd88cb0cf902560308111012a1cac7a1411184563aea04ac71900c208dc3958f691f1609247c3407990f6241ca20407580aa098a030c08d00f2018427384e909e213bc03a920b017237ba030c07903a214d4021947300f2084c985872b219e01e4109928104724b949c080db0b6e53940e88535008602e46e5823b0486044404a938b2836009c1c78060842708e439580bd015e3bf439580bd1fe21cac1258301044e1c8c10943018aba01e405e863d038e0ca4584421384961cac2ae8079017a434c67d90f92632094c3348727235643c43208212844f092c395855d00f202f4113804f03a212e42259461219e33dc39191bd0db215fc876891721de142caf0814c84971cac05780bd1dfa01e411380bd0e561c6418090eb04963fc2180c55d017a18f419490ee849700bc02784b928c25bb4b304227844e08e60468174844f1cac05c80bd1ba5085e6de820d8e3256b46ed96ed0492375a0e9c301039e187203cc723011a026c05e80792ad105d6391809a8297188c7984079811a1a3404d80b9011a1a3404d80bd044e0c5419e824b044e085c39580791b9a052c6eb96ed2b5a36f20a5c2491b7901ee393823880f301540448217011a1a3404d82150972052c01786e3067e01ec31195a900f2074c5ce891703f2047c3c3812d02e901ee02a80e519f2421cad6866511f230fc57a91bd120a0ee4a4c91c10bea01ec106433f8bee226431682388297085434686e3067e1c9c0a590f0867f022437c822920fd0cf6046868d0136089c395833b04563bf219dc0af1df10c5627885fa85db08ac6be424b844e085c17683150e5643441258335ab5a0924b7690f2862b13a42788df085db1cac17190d0844f089c127c4f12c11089e046868d0136085c10a82ed03ca1cac6e98cf50df21a3467b824f19e643ac84182272b51093e09885330a960a2c127829485db0234346809b059b02bc3958efc849f16e415d4217811a1a3404d80bd2cb1082639590ee83bf15349c141dd8a6e0a4a0b5c02f2bdd055e2d880f98a9e0a5204dc0751d56008404d807501f2055c04b8e7102d631f47478e2d0a620154b1c8ea926221c7443d84e709e21c9c44e920b1ad23abc721804118ba523426986690cd639542bb91ab270a1b7c3fa960282d7008404b854f18fa3a3c29881791d5207746b4804109fe05aa0eec6290a7212e4278872b005a55fcaca8e7d027204fc48b8e43008e482c2bf931925221ae472a9699195d05e62a785310599055e0ab86291ce21cac0ee81df02f238c20efc2491c59077656d8d690456153c1044157aa46246447d95ad1ce103e603a821681c7158c04140758136008407c80e3059601d40ef815700aa025c0ee824f26221c7443d84e70e561c9c44e896324162ea42be8577017643b467b8f8321e219a436f9385291a1fd43ea91ab290a3fc2127c72b017643aa0eec04500aa0774988871d10f6139c278872b00e222cc4b1920b1752374c32b8d930ac6086401b831502090776022809722f2384412984f10e5643ac0ee82191f72057c887837f28f204fc0ce836b203e06fc55d415780aa44bc38e84f10e56055a0efc05521661c74278872b1b8602ec841407581c60b2c19e833f049e025c03a8e131afa316419d40758042025c395802d03be01d47988efd0c520774abf813f1d85077e02784f122f20bb419a40758a9e1cac27880970686565448d886903be02c403a41df83ba33dc0ef4343816243aa1a0c5b705290cfe78680b1026d0cf607190b5212a025c7768ce90677153c0a6433580c62234196c50924163eea0efc253008a14d40e8857f26320b3c0ef8669270a46aca034211adb63bb2071c02101c60b2c10884e900aa) (ReplayFast.packedGroup 6 0x16946d1815d057908f617b8021018a0cc41318e0f036713c416341758e3245d20abc2330272141a09bc023026e031408b802305ee44b402a8033012237bc436886f237a241448c91c129320c140f180bf00425124ac99311171244bc2de85390e321c9c89991350297152c3fd824b0e1504de062833109e20b8a011c117018a04dc0a5802318ae02dc010402389e200cc29c82f700461c64952867922ea1c9c19180b722ee1c2c3fd8c2682973cbc27880330a720bdc0118ee5254a19e4443814a826f04dc0ab80b50066540438c886d1c2a02dc01081a30e4e0adc70b8e4f1c21055e05a8e0e826f3cbc01995011dca21b46be80bf0042068c39382b71e6e393c798411782ea008404b8117026e44c4019888505ee14c4048821710da353c70984e7237a010498884d322f236448554137822e05d401080c5026e2f240318e8d065904de01085391e2202d439c828d227a00cc17b92a50c6618a409b913e822f0bdc0ba80c500660084048886d237a025c08b8157110a4c44a4c81e3036608f470888eb053508f68e083050a620b0402084ff2362134c648866b0aee4e1436f823d0a961ffc387423da62200cca2481b1203d06ce019809110da46f4a4c81e32622221408b8f5f052e0b9cb44816789fe46c4020853109a615dc9c286690cd60b0431d87d50fee413c30c84a50932574428341578a6200cc010809110da24148dc80970a7206cc11e82b902ae13c46079535254a19e42c886332b423cc40b38f3682af35f40ab8e10857300cc048886d237221bc48c823d0a62565427384f1241635f46c9854f291a0d046d1423d8a6202d4020933709fe46c464e84d31d8619ac33487270aee46ac79b93850dbe1ea43ea87f50f823cc4a4683ed1da106ce298803300420244437891910ea258429c82b9047a06cc2788e8d254a188417385b11dca1ce42a68fbd2a4215fc98c86d727910b9e38c917a85730084aca84f1036608f605a8ee4822f00cc048886d237a1c9c89a81172622526489781e311d603ba08bc0330a720244393913510da241415c80ef022e44bc278823d2a690ae6048886f123256542788116842f14e4952809110da24142ef91bd293217fc437903b22fa0ae48bc417582ea085c17b80c505ce0cc41638301816e3cca173c2f7006614e404892a510da46f448282e72932177c64f85ff017e389415c8e2085cf0b9c05b8d8285cf02d4799421782ea031427881f3817e384a0bac175018a085c17b80c5066200cc29c8091254a098c163886d193e46f448294990bbe17fc0f98e1485c70bdc16342cda37a48a2163c0550066021c25c80912b6250144368c9f05560a7c8de8905025a4704a4c85f508c2047c3c3937884c702fc062421785ee139c27882170066024443691bd2932098c05f829b8e4e385a14bc7191aa9098e0f18033012221b48dc920b0a620cc42ae84a90c8202fc6bd8d930e3238544758e11282e368c2db81b526ea59fc2f8801501c21eec9d3421789e202fc2fd4175818a02dc10b80c502ea3c3402782150066021c19885390972326417b95010e321c9c01192a5280a21d443688711e6a3cdc310829d11d2241443484a92a6a01a42c8812102ce3cc42fc80492c3e22b490480fd0dd63b0c1b581a70832106c22984b4842f13c406280b702eb02fc6be40c58e56085c3959083018a13a44c040c58e5659240ba872b018a433c8418cf521da33dc14b829b04c6374a14dc2f70a9e008c33c966e852f00cc87482971ba602cc01081a329b21c9c43690f1056e568c87542978a7213c4a6e802100660bdc95280230e4e188c33c90f1275e43aa131c04109fe0922062c72b018a3bf2128c713049314c42a784d309aa15f43348b3283cb01847164137ab4644ea062d569018a07940ba813709fe14c402084d30aee317499b82490e56086c87542498e5633d467b90831f064e14a8082f7285621b47f891bd036107960ba872b018a420c019950105ee374c43691bd2932078c482853909e21824a9a92a5004216442ff937721d5031606281e48483185c2c8941309c9031639590ed0e5605d40628241219e33d402a85392106540443691bd120a473ca4c830503c633dc8758249049f152c3fd89710e160804125c6792746187a124c72721e10906395817504820312121c1ad0c49090631185a500aa022484180332a020904083886d10e63e0c7f891bd2b3e479c37593110b9e571c01042418c46169401881a92a6e2fec577886c84734eec59b423789fe342c8da822997e64e120d8c5c10361085e0308e7c841b01548de8905239e0a6ca4c40e98cae03a2100c51f0b724e1462e41f385723842062c061013a03120bac0612c0904be29a807bade651ca030c08d02ea02f4395806109de13c40468dd30172026a030c239059a018405c823880c31c8c0f9872b2c92023404d807b00c214d409790eb2dda58dc86741f383e65962097ceb1051e18f4100812f256d07ce030807b037e16dcb6a872b013a032429a90ed19ee094c098872721e219042f681d78be215dc7f64061811a0184277809b017a018404684ef013602e412780618e460184046809b017a0b32030c08d00c205d20dec4c9062d018605e87232cb21cac03090e90df201ec10a8089210608a439395a921e24e5487541b187da0942030c07b03621cac0de80b90c3a)) (q (ReplayFast.packedGroup 6 0x13fc020811b00fa54ec02b81270a9e040c648866902c20564195892d049e14843708068849f1c34127922082c313fca9d8057024e040c648814902c20e3c1e4864303ae459482f823f04c630b42d281a306c5049e09393488237075c0638315008213fc081953b04a2046c2b1831a823713fc0208057010a134c26b852102350c5e0438eeb1e560c5c8e1402789fe1d4c0134059a2ca34ec05480d722c5009e02087912d96563c2d092b509ae0e441ce80590cae141c013829d04b246cc852431ba2ba417c74f8c2d0b4a2fba18bc54509f10c5617582f11cdd0c2e15b905e83af43ac395915e829b072c32082530a6204c40a6804903ae4e1a180c0f728d61752173c54928ed07ce85681f31f65052e0f795a7289a052a171c18b15bd0b3627b8d68858f17bc96e42b996ba47a4121406d85de01b206ec18d01b908062dd820082d713dc0b540a38c5a028a15bc5f718590ad627b8af48567022418542978f1215a2146c33716b101de0448076850b4514413911c83cb079414242878042416a0f2c1e51b824462142ce9b01fe4482135c1372d5e3b62131c85110aa1ff498f418181b657640c0424f88f211d4387424ba6424002123cebf26423b3211ec1a50356362210ec62f1b6d01fe10e807e846b06647e84065809a019210bc0311edd0846003944683e70dac0ce8b2483cb559c6e0912083b34e4c49e824682ef0dac0d381768367571c805410d86d6308c45a810d10e105de5a580f682cf22e44a040e7a93204dc01180e720c5052e3158fd481bb150c02a80dc829300cc0188f70828b025c258809916ed04de0f78b0a824334ec6f6411d85be56c4166886c822f036c0d7941c82231224318822e820b457c083901081cf0154011944b1a5e405206ec1e7046903168af944b27ea417c9d49010814718c482f403780e222cc01b409b80463c9204bd10b038a5954821408b81d621bc48c887323ce0be431794c509ce098a03cc52d041901b63e5933c80d753bc3874069a9c6134a030c5ab2cad008e391806d00c2008c738802300c20c7c0118719018a01a40308e4f1d5901a6030802301360854034809701163aa4044802d009e13c429c84b92dda133403c91bd120a04b405191c12932303ca9a952303f207dc3c382870c06246448d88af10d21c0c035893505564f9a03cc4f1005a5bb42668c650ece022402784b910ca245cadd806b2a4656a4155826b00f2004408e80e70ab2248a045c0970046018406e8ea900d2008c04d82150e3213c40308c7718f6022c75340dd81ba01840118ea881bb1c6404b80690046026c062804f09e20cc42ae80610a723a3c7568c7d0e4e3abc2548641024a035c72a93f503ea16b443d887d113a2374607953502620c7402481770cf2164438587f50eaa15dc2b040d78c8214c40da85b729e617c42bb87d502621d52051d1bd120a0764a4c4097818a008c04d80b700460792036c06100463aaa034c0c50046026c03080bf1ad1008e01184e901fe0312011c06d012e3a3462b80c5110a00a402784f100464254198853901ae21b443880a3120a21a42fb8c0f2a6a01a496b87190242051414282b5029222ea06bc06325ba4c7407582e50312035c7038eef212257b47f140d78a62035c023857f020a343c7f040d79d723d0418d8f6a814713c443789192b2a42ca04bc0c5004642d403690950146085406b8211013a01546e190b1170a16f406e8f73012e03ac865908e812f33a402a8215012e14e443691bd120a4704a4c87270e320c140f190b9049e42da06ec1a319d2015410a80970a7200c495d8727288e21b438c90b903c646f448290b723820c1412740d7842242cc051931110f621bc85882b30dda4a12051c215012e14e41088055014633a46e193371ee600c40cd944703c6059caf440a3a166084402a871d1812139c9058f7280db008c0368111018a0cc42ae80210a72037408b84f101ae028c85890b31a9254dc7f092071ee5028e0148055010e12e4436886f120a04b460787870145037606283310aba008429c811709e2035c67190b119ce56a4a9f8d9881af13c485a80c50662338c67380a31b3221bc98e82e519d21c6417c90b701ae0c74a9380dd031e3dca08bc0bf1b8504460628021004602dc776406da12a008e17b8117004644c40a5806d022200cc048886f123214e4a62947b0a7200cc048886f12321c64a6284e70c5e21b48de9499262221cc8f380c504c604dc814910f2a4e4622088c117004645ca036c03302960314198806d18ae2f2a036c09110de246443689050a72044479c84f1181e01b495295950cf24614319918306461c2c3fd918682970bdc01080c506620c040d981f2826f00cc10b84e7012221b48de91c1060a1c643938c2522fa2cdc8bf4023822e008c09b82f7047a0314125803329b221bc48c959309ce21b48de91c1060a14e40d18055288e07bc0f19449110a00cca6c886d120a14e431787190e4e0a346d18e111c2a385c2de814a851b00cca6c887323ce0b0413180fd05f65a948c095272049098e0d187d122ce03a468d424b80660bdc44283310aba015429c80911c1e21b46a591bd120a4704a4c93110e4e0c140f1917122ee093c0ba423d818a08f417b8021066206cc019809110da46f48e0830510e6479c02a87190e4e02fc70a8e170dc62cdc70881070c46) (q (ReplayFast.packedGroup 6 0x3042db81bf20be1c6c93980859656442c9a1837709064e2c0f9801917cd00de58c81bf0fd6038406f801b02fe00dc01e920f045603042db96d5020614d482f81ef01da139c04287df07be107cadb8e750b161e7c3bd8408810b0b4c1f482d9050215441118e6102022f7c04240ed83de151c85291e311f246f4a2580a500120ce4b1d40e7a396459402780b91d3e08ac792803501720c54048887111fa039c18a8303006a024443a88b7214a450ca9d866507fa1b8c18283392735039e4c2856329364292027c72b004e013c89140cba58e24f49f840c584563c92027d1cb004e448c8ae914303ae08ac06280cb0c860c2c792853f0b4a12dc044804f22160bfc264820b04d6039c5bd887b0dda22ba027c04f20bd032e05c80c58e563a7c8ae80f503ae03148a182f104563c9402a941f20bd031607a81d70b4a0bc45ff887323ce12dc115808710da21dc08680cb0dae143c43888fd0212045c1788bff045621b42d291bd006a3c941fe805529320c140f180c500b2442c00f8104818b0bc45ff886d237a08ac43888fd1e4a52640f183fd060a015443991e701da24142ff84e50cf21c3429280c51f55045e84d8f171f3e526cb5981b282133a7c8ae80f503ae08ac25b808705e22ffc4368877021204362d2959f26662452084c6e92a52195207ac027224503b625b85a5062e151c15996b3102642b480c80cb2936571c7d940cb835250d42b586ee818f151c032c02900c9009e3958026815f008c8a640a99f4245348068b212209026e154865f2a9101f60118e9680df008c7d04027804e00da02cc1ad1a9a0572027c1ef262d0126ac49160806f1c948b040278092009c0eb80591c0a00dc38d91651a7634dc0a69162806f429401b9143015e00b4153809b0e3614fc0e18d3b1a6e45748b185a5039204c488587d1009e158c2c194e300de404411a81992ccd01be1f68180809f2ea49dc84e72cca404201bd15d2286169402782a705d601142998fab0392442c3e8803703560dac433955709ce258c5d486570ac6032a02cc049004e075c852805904a63814022806f263215fc0e88669059e04248b28d3b23565904a0387d5024101be01682a704a601140af905f23b601f4273806f10ce22cc05484d90ac6476c7d5889b202206fc939910b06fe02b60ce8b3481530bac34686570d721b0c363827b000a2b1c564825b04ba438c38d895680fb417c02289631752195c2b191db054e450c7d5804f04f2219c03888b301ea49cc8854059a14a417c702915d06160a9c175864300b201f42bd8583015a139c8a1804f2aae219c97a8c6b015102b629989630cd21c6c0868f2522ca34ec69b91630242153c36f87f505221c2435b884a80fb13645d486c7171e026457b81a5015101668ae815f20be0c2c85291db05d62b3404c8abf033e3eaa024c0c7004e075c0248e05015a450c74f804f008e0c54043802925d621d44368871116e46e443490a522ba0a9c2d2959f04f2150409c91630dd2001413d8365001a59e48088105032e518c5aa8f2480934594063802703ae38140768e9f22864bac438888910d221b48dc8875116e00a43208531062a013c852807d1f560a9c273827902720164168856302ee442c0e68b0509461f7c12b85b5009253ec42840599a6e34ec29886690cd61c6c8d5805901f2458a076c31522ba450c74f804f010e4bac43688712b3e21a48528fab054e09e437481a9054e4bac43991e710ea22dc00280ed0dd65662065c5d502ce0012063c027019502b690584e700fb429474f8e0527f6450a034d1db1c09009e01380b909fe009c5d4856312c6195c0eb80ad00fa01a4792810d20bd02a6b1f910a80d301a482f81ef262e442c05484c9000e01549d9900a80fb01f499b823e80fb009c0568f25047e450c01384ff1752158c4b186570082031c0eb40699db23bac7608069127e24dc49d88b723722224a4680f500f904360f7963f262e442a063d2732216417c02a944b214a3eac063887a82070b941778af12215031e03888b301e902a6a408185034a0b5430e407da216132476740699db20a847604057834e0432013ce9f00fa015c034815503ae54ec059811b022e010427f80270a6246c426986690cd615dc8d5875502a6056c14a8bf901520c948dd40a990020fac29387d925f101f602b953b0166045c034815302aa0524606886d2372046c063406980ae54ec05981170e3613fc03e84ff03ae015ca9d80b3022e046c03482d7004e02cc0818131035e4e5ca0694e2804f0c54059811b004e045c0a49143181a21b443991e7237246f4043823f1e4a3eac054959f035206c411b86eb25fd046e1118ce1192e349c18293f2822f325466f8d2515ae4fca034c05701661c6c27f806900fb4cdc8d881490cd6303443691b900b101a618a8057004e02cc020807d022e398408181ff00d1045e059954103fa040e852823f1e4a450c0198055020901f602b81d7062a54ec0598149181a21b48dc807d018f0b0c15f8e6122ca02a496487fd17f207fc1f4847a80fb0a7405980412372021c11f914300fa1ba4acf407da14a02a48d98259003101a61619541022e0ccc0994057823654ec27f807d1922015c063804109fe040c1244057818e046ca9d807d0206015c093806909fe324462e86cf1a161b5429086810ee20f444bc87a480d3) (ReplayFast.packedGroup 6 0x2e74b299022815f14f447c890311fa46f4435891b25f6510ca52907080e700aca5c80231c5600ac38c804d0a7a022401194b9005e13dc25b8e6d0cca478c15a807311f20a7c15591bd025a4bec087811f08c20c444638c75110501be02780b100dd02a6332816a80df02a4057806f0056008c01784f701ae3c7495486651dd1035e0118727026502a601580af009e02a406b802309ee0084286807d1edd035e05e804e815302f4026802309ee02a4010807d01ab1c7484f40a9804613dc0548021235201f47ee40af809e00ac79780bd20d601f485840a98a7a00bc27b94e103c62b5497d813910f652ac548407d8a7a13dc33291e300e623e447e91bd12365a82037cee502ea013c01584f7009a02f40378719015241dc0a295a91fa6246448d88fb10d24fc403e8f648153013427b850d2352564c38e902b1232246c5838fc480fb010c960406f8056013c0ba80bd00de1c6427b903d0a1a2ae4a648f7b2b0e3fa2037c71909ee478c47e891b2b2641c2027c02b297201f2015c09701da00ac02780a900de02bc07385350dc601ec14781bf039600840118f950496447a057c0eb01cd01be070806f01de02f40108023008a02c417e86e3241e32241238f1c80df038405780bd0042011410c802302be03540df80d700de04fc84e80ad220903be01180b11e35038629980e1015d03ae29a80e183a201ea054c04f016202a206bc37f0afa089a054c04f005603bc05780231e3201142999475017a008405480d580de008c24a900c8153011429981da809f045c0ac804f00fa00ac05b80a901aa056c05740d58042008c8a780d5201902a60bc80ae809f045c03e802302b200ac0278021015e3c6401180d7263a03ac95d81890151035e011853d10da46f4ad392fb0e4e453c0f188eb22a9013e02780230e464542027c0231e320564015807d015e15740a680231a5a14f429892dd10da46f45fe92fb060a078c02784e72c72453c225900d00bf16dc0da817d002a038402f84d4809f14f496e886d237a4bec0f180231a5a00a495287270c42455425488eb024a054c8a780d7039a013a0adc5310b6e03e20acc0230e32454a0aac2f705f242320a9c87110d221b48de804d1682510a015c02b012d05260d281991fa50516122844a805700ac076413d8e4e014a093c0231c0503b60118dfc8157569409040a19ade388c01bc2f9006d021e11e8daf033e363a015c7190055017e3359385236a4c8c1f68c0a805703b4015805f016201f202fc117005602dc01080950646157402f87270046453c727915480bf536c01481a310e622a4437891923ce21b446d8727010e008c2a7853b0b4a0354af995950c9e158c27387cf0f8a1bac11188ad097a12ec05081e30156006c009805f09a6135c28f85210e1e1c343f692330c0e16443c48969024e24ac65e890e824f060c3de82288143169429d802320fa08b411780a10c1615cc09e845905462482050c53b0c465722015c117024e03b401580290046013429e814502a6052496e886d237a4b3c050830503c608e48a78107006e4034a9391048293393c0a4415380465a320a6c02305ee42720a4c2f905ee423484f9527020e3f72015c02300563a5a02cc2f900b1051601580c28267393c791402b817a00ac0938ab90041049e0118f18805700ac011900c8057011429988910056008c0108127026651cc0db8ca5195205147d382931f4505160d2814b00a504ce1908f8e824f0c8475f402b804200ac44885330c5e067c104813f02661f443918f19009a2e742738ba90ac6459cb0d8127126e24ec23f836b237a21a408780670506554c1584133827e3c14884804d261e06f2093c19f044a459a090c5a52ac1046e162852d003d045e011911a807700eca4b410d81a200e42d5818d03b24e4c9e3821f241904163e88665293604144808515260504264068026820b5514a4d410388ce11acaea41018b7a46ba07bc03100ad03ce1b581a701e1039e011911c8173008c84e402581721c9c01240b9a1be1ca4012406d87aa01b2059c56301cd01e62d580d127ae4cd42ea80f301ee124c1d788e511261ee2012c079012e0092049c1971aea000c10840798e56009605c90df1d3e4594a9d8025004e1fec31f80b300f2128c72487df228a3c9c2a186e3041a21b4a8090a680f302cc88582f1272a450c8088f25032a01e2012c027012600948a1409381663c92012c2f1272a1fec31f854300f2065c371820d004a3f7a03cc7fb0c7e150c06f809303c621b403c896e81eb150c10640ed8046454a073c65700ad037e633809280a7151c31385a518d6014c49b86d92ac1014e0f785a518d6069449b8941237a236cab088ab28960144052860b0dba08bc029952508c64dfa062d3ab0ded021604b90de804f009c042809780464362042c02721bd00de2d2862300b1009e3958027006e448a03ac1370141013e8068b9f220900de39580e707b2075c1158027009e039c01b8f2d20d207bc85782eb00ea3a9401e9273221612c404b80850416406c0a282e2810b00f40eb8f2d20d207bc02785b7037e03049078fb5221612c404b819d15be1c6c042407585d631a48a54037818a2c64081803d045600dc135905f202249cc885818b1fa223e4852914300761994a4d949900ea158c43d80d11f560744a334037963200dc01e920f0456)))) (q (q (ReplayFast.packedGroup 6 0x48b040e78002451a070c0011f3d0356000909a8173000474a40b380024512057c001228502ae00090a48153000470240a5800242a204dc0012069025e0008f70812b000479240838002457203ec00120bd01be0008e9e8043069c010402b83ce511a011c1ef11c500861b58035010603c4263800d11690006037802300562b6c78c872b0046436404a80010d1a01f403780ff013e008438c80b905ee5404332887510da21cc45b91bd115256fcb4b853d00a2008c01580632d2a02a469588f303de507c80680a50012549c8d98953051a57f204ac06f0e321c9c03e80ff2d2e393c95f400180fa008c04680010e46079203acfd3032203447e8894f1162227c560887f001201d2049c2f50ad606ac08240919166026a01fc03f220901f6395807d012d022e0129044810f15ac08640738256420a037c0230002446a02bc54f040e04d47e7403f89924032000c0232c221c8c000802b016a015c0578023007e3c7a02bc72302b200046fd82652a4e01f429e8023015e008401f90b5201e015c17b81e7012500fe010802302b237ec130801d01ae549c18e82fb00fa00ac01f84ff05823244b5292cd2c3e570409c847d093a0e9c0a88f49010e40bc1194057805601048ab853100ae042a000c023000201f401580b500de3c1477481ad064e02fc4398021012a479c9b7808a80df01f4011815900020234015806f00e602fc436887300421c9c8f381a3222a02ac727910e80df01f429e802b011602fc0104057804600ac27f9150800301f4011802b016a010439180011e0a3c6c78f8ee90a6213fc99b803318ba134c0598ebe80031c8c05780210046453403e802302b2055418e86e3005600fc0208531191202a439382230002139c8d8920b09a6195c04385630afa15dc0488873115203541608131270a46ac0378fd72146015c7d4406f863a088c37187d50fea1f0438583ed27223d14037884c81ab021c88390b500ae3e92000c53d00464a94000803301a9035e17d83dd177d01f6015802300f902be05f802a815318a48a740878066085a03ec0bb1d2d01ce7429501211901be23e8499094a055a027c0bf004900de0e480c8805700dc395802a806f1cac01b806f009e02a41078072809f013c70795290e5602bc01b806f00fa021c02795270042564c8d489192cd2365a057c07d010e013c38c8db92b26246447d91e31b9101f6395807c8153013c7af4087809e021c03780730162013c6be40738046013c039806e809f1cac02740a18036012ca2892de810f0cc41764037806e01bc02780a1010e06fc29a807b1ebd0286011807d00de013c01580870142377c05880230042367c6bc8e01031618a47e889172a52142a050c0a1006e0b2c04340a1809e3d7a043c06f009e00ac01180739ace359201bc04f1c1e00dc039807d00de013c01580a1043a02c404080870152363c6f28dbf0cca0762054c021004635e46278c53027a3802050c04f00de0284727829a814300dc03e806f009e02c46d980a10e3237a46318c5f1c4604f46c240818086036c0db94730a3e537ca448080814300ac027806f00fa01cc01b8db301621c646f480a11b2a5a4c28640a19b0a14f40d294e103c65a4c31794c51232247c97a88ab045a04e4548856322cd00de0278e0f00e601f4037804f0056254c05084c501521b8c29b8289004200dc61e8c391ada04f46af4037804600dc70040a984ce1c640d2862f1ade554417c87d110e621bc68d91e71232579a050c023098a008431780a10a9e14dc14a8ddf0b46035a050c0210c8a049a039c04f00fa01bc01580af014202c4262802300e60a1405080b100460bf4076821d2bf202a45df83d5004235e40708d9b188e310c09e8da681c337ac8dc89370ba61f446ef40a9abea203413393d30e32388c6f48c6318be014a039c0ed00e60874afc80a90fa2174c8f3891d0a163602054cdaf1b3646a411d40739b6a369470c8073122e5652050c0c3098a14dc01180a9014203e42d18285004608746ef80d780b23592050c0a11b6a191470e40a1804219140508de8815303fc6b58d6d1cce14ec05440af809e01f4037802b015e038406b95f481c30bf407340d781ae393c07040d781620bf407580d701cf152c12a8bbe81af039c39380d681d7393c07540ed81da378c6da818b1b4903b60a482991b5d03ae0588e0f0e3236146d591a91b71039e70f8e1c81af36ec6c391a91b5902be03e806f009e00ac72580af01ae030a070c7192d25035e015804f098a358c01584c50a6e13a4037804f2a661c64439969323ce393c07c85a31b66383c9a39154815f03fc38c8d6f1c9e1c9c6b8407d80de02f403e40a98aaa246447d91e3180d01f6015804f00de01f404f82cc80fb03fc6b440739c323f446bf406f9ba6013e04b806f0162013a037c07305fa00ac0378073015e01f4a7280d70152035c070816b0cca3bb2070c53509ee3bc4b288719221e3cec0ea807a81533b140548eb881af02f476d407d815e01cc037802b01ae0bf4a72804d09ee1c7401780e1027e5afca3c8b9d10ce188447d84cb0ac62e9c03e8fe481c3013427b871d00fa3dda06bc073017a0082057c06f00e602bc38c85b10a6a008c06b854b1e41035e14a8f34815f01cc17e80730e3202f403794e50b6214d401582a5005e13dc05784cb0ac641c47de813f28f2) (q (ReplayFast.packedGroup 6 0x374a2d811f02221ecc06986d70db6043c055949b052e4e340b2406383a214d40d7806280cb01f40428001013a06dc06d81ab010602ac264940d05d605d408181b309061f440d28b38807300bc057807d00020b2c041806502d600e406e40658086054405d81b701b6538405481e300c900be03e80af00aa05440a9802f00de507c01dc2f7015500be03e815303de02bc02a8151000200ec04280bb2a52140c054802f294e32e403986570cba0a7433c86cf01d500ee03e815303de0274a25887b113a22cc47d803b010630b498b8175039e13240d8818d02d500ee03e804302a602740e894e501820b940b5927302ea02ac0c586650076519202cd4db10e6479c438886910da46f443a88e912c2068c014804d05f21f44062850f0a2a4f44653805100b21754110821f0836019c3b5922c80f3068433d407583424f42039c54300aa50ea032c04d09da321ca4c403987aa0bf45df402382f60202000c151025600040118039013e021404580ae80c71ca408740398002008c026806300fa4ffcb6f96908047008c00080af00da0212011c0390046152c00080af0a8613b49f888f9120a080c07d40398106008c165806e804700e4000802f009a01cc011814d0292151c03c8065020e04cc09a80f1181a0bc443982c708b604248f381e3060a1b8c09e82430371008e03980390046027c0eb9247010501ce03a814d007205240a28073004e04ca039c6f9000201cc2d285470c4e569c0f7887b10fe4bd444e894518d6182c0ba84c901e25af43888dea80eb054c03a8331004d01d601180390002020c042809900ea025c0b5409980c613b4b48409783ea4c9a03ac097017a055a011c1530072000401183310212043c03a807c80470264276802281330264056802f05d2058c08b4023850e02cc09f8022813300bc1748125022e025e06582bc807300e40954079a02e027ca0f81348073000401c8079012e054a045c02f181a21c4434886d120a46f4178804d0112150c1fe94992a9a0c2418381230115025e0178c0d10e221a443691bd05e201340448547058e502c0fc81f7060e02bc045c02f096e04b448282f109da4ff416f942120060c4c90e82af04bd01e603c8087813e021203cc04d00fa30240a94039800200e403680ae80eb04fc0f795a7289a08c2036d49d015500e601c80e10072000404280e7017202f4097828701da03440c38afa8073000401c8145029a04cc0368073817a04d2036c1ef294e199404b4039800201bc04284ed007201b405e815480db5afc43388fb23c6029201cc4ed0a8600bc17480bd0a6a1b8c18e943700f6026c0ba81bf0cca0bd403a400181520544095803900da000493d80aa80db00e401a808d00e6009404280af00fa2d241789449033621d463483fd01be05ac4748153060a078c37185b711d6070497c810f00da05d2039c039006a02bc04f854300aa01f460492bb033651240a9887510da511c0b588e9237a078c8e088eb060a043c64980ab02ea0bdc9e6403f8cca0dac20d828d000900f602a8543237a2414a4c91c103c60c141204039837a01bc01e812b004a00e401f809b022e1994049856b272605d447c88ff2372222c8f384c91fa601e4b2e403f80e602cc06a86650126021c01f407380e605d40418093015501ce02a854300721b8c17f84c900e658b40b5407380aa150c07780d1030e079ca6393cb10f6096444e816f05c100f6037803d02661b8c0dd8026807b01bc29a803d059205d403980990436009c04540998a6a086c00cc025021212c40e2801902ea0674012809d0326082c5bb809915bd00660ba819d007a02740df85b7241e06049c58b2500320dac5f380a503de2b7a0e0c1c107c6302a0dec0bb00dd02b60c980ac80e70bbc03941bb8a6a0a3a082c0010209009e39480268373007c0ba41298062034409493c110ad0576a7491e902b906d6b608174818b00a43e880c48207010c06d8103036e4d920d9c67704fd04460c696bd127204420d8c20b0c862b9208cc531008e15fc0dd80db16424a2c08c95f12a5d06be2d8863b049906ae29a8293018104be0df812e832f05d43f382f5090e2f5c1a78c1082fb05f40c1827505b503a686680e922cd065613786488327079ca00417b85f60f8c86581b90a5a31bc170801705f6036c8658f7507ce06e41f1852d0b7e0c640bd958d05c20e94a5a4191a37e54020bcd41906fe1dfc26c411f84e221eca634079832601e203fc11f00fd041617a8104826f0984a1340f389e614b416240ad826e0552038c03301e500460bc806f032a0854055801102d60644055821502be01a409584c9037e05d40c080ac802302a40268089042a079c173887b10fa21a40c8889d00e202a40168069025609e406881870ca64b8c13485130021065605d8176832351f4a7241818a6a0dfc3bc877f2c2905fe095849502d505e603e806f017a05de38d80848003000460d404980020122034c00100d105d6000910a82d700048084167800234da0b0c0011a75056600084fc82af000475041558002418a0a9c00122bd05460009122829b00047d7414980023eb20a2c0011c8104f60008fb4826b00047ad413380023e02095c0011f55049e0009162824b0004821411780024182087c00122c904360008d348217000469c40f180023d2a077c001202503b6000900a81d7) (ReplayFast.packedGroup 6 0x3fc0228305061e0c3400480331812511c0b581e301e605d417c8715004200f4055402182ea042c08680ab05f2066c5ee8093004200fc2b381410f8e16ba004c001024e009403e801902a24aec43a886d237a1c6c04280ff008a0c34187854900a222dc004804d00aa1c54085810d0062056448680ab11b20bdc332836904f900ce0cd8031005500660008127006606a42e1802501ca02342a486d900fa4aec9a6871b10ea21b4438816b010a25848de81211112054c020801902ea078417c87150fa2028407586f709fe0b0432b80ab259a342c1b5813901c5006600c8305008b4704057401981e6078c00c4041804a023404e80c280670094046809d018600cc012807d2576000409380ab05ee21d44b080830a621b640b08167013a010427f8c5d09a6195c334866b0ac615dc37b91ab01ee4e1499187170f8605d41f287c12a42043c3fb8550804b00bc2a48025009a0854018810d0216011404181a92a6e4f44436887110ee078c8de886927624b3c0428305061a02ac17b8717021e12a4029817505f6046c0b581f10b56013c507807680a70bdca9b8871111221a443a88e9035200c43e8836b0836013c067813b00e1013e3389493028501160178025009a00c40228b3b0109011602784e7015e00bc0228c9f10d9013e0b08167009e00bc2a48033004a013404480ab008a0bdc43a886d10e2116c4b091bd060a4bec0f18053031e05ac8db80d102a618f4057888905ee1b642988031097215042d1885b04b2017c9e484d080bf158c2be857704da4c8c07b81b480a714c402f404f80a6013c0424053805e009402680311675013e04f8150806700cc0174045804a2bac055403d86d6478c3328519004100e604f912e806f4bec628854922f5009601786f9004a02fc05440338e2a03aa017c001024d00960129620805b06b45734027833e00e200fc095003e049c32280b700f9007e0bb8126800b383c8588191000745c4ad3906a8003000c0558033000a00040428c0d10da46f400f40158e520212000c0051c9e043c013800301560004371800519120054727810f009e02a4575887323ce21b448291bd10ea23a402680830f920c742a582f70066059c0b0808923de19e434080af028e12e42a194992382200c2728461005a05d40d6802f02d616ac09480610baa04ac310856325a6022a017c591024608542fb8169240e552c0fd812b0c42228ca1796d6805b00142a591ef0cf2000400186e31912005402780a9009a02ac575886d120a02bc2a184e5097221c44348875116e020c18e82150bee0bdc019808907e237ec17d849f1e5209641a9816b053a16ac09482770e62019a013c72101d5005600280ab0006540443691bd002a021400fc72900d50056055800300fa540443686e30002001464480831c9e043c039816b007a0a4a002c00301560bdc019810d02161b8c00081530a8e009c054804d15d6116c43a886d10e221cc18288b711d246f4434888923ce512c2258c5100fa05ac0f181f703f2007c0ba80150106169415c81ad0fa2043c2ea800501d600b408440058cbe0ab413d800500ce096c1b3922717d900b619881530006009c05480ab15d621b48de8c510a8e0bdc22d8305009a512c03e844b02d61b8c0f1801f02ea000443a88b711d221c444481f7002a020c2d2815d0bfe07e448286f901121a34057959f09ca1b6c109401580fa0bdc086810b0a624b949ba967f0256005406683d5034e0dac9de841508321f2ca49402782a6009c027807c804f02ac001950103de21b48de8019a93202ba001c6e300020064644854b00060274055806f0152020c016853305160a4c14a816b0b4616e40138085006e05d43e8802f0332059c0b0813105764e1409584d901a20dac2b18300804f1b8c00080191912020c03780ab0006393c05e810f0c9201f403180a30f92065a00cc00300de054c00c8027010900660008533008a02a4086810b05fa02f403d8bbf00fa018c0c283d52b4e05d443d814b113a014c0b98083241e05aa001c1610002006404b83310dc632242a58167015601bc01280830a6601f41498295015e05ac100854300aa531ca2d80eb10f6003400180908033025c198809d015601bc012815305d601f42a381ef015e526443d887f25ea251400c80830c8630b463585a5029e182c0ba85910fda132417f820b16f10066198802500fa000405582eb008249cc39280eb266e00640954097837a0212035c54b021e1fec371806b015d00f6290851f0a9646f405791c1032a00f2031c0a900fa000404e832f00c605fa045c6e3011212e406f80f526a64b8412c8b9310ae0d940b6841881030bec5df40738b56068c31887c929422fec49b80032372592a036c1a30b86023417c87d1250a037c43a887303c623a48f3810107aa105c11080e880cb0f54110841680c7074c0644039831a03c2017c72501d5000600080e502a2042c08680af0a8600bc10a803900de027c042802516920bc4a94811d015100e601780af02a202f4042802500da02a2017c151015e000403e802f007201bc01a944902d6018c0428b4910da0a4c8de8da10a6d018e03e815100de00d4a24816b00aa150c0ee8001013a4b940f1944702f62d3a01cc02f0bee01f405780550a86054425b810d000200e4042806502d634bc0f3887b10fa23ec46e80630106))) (q (ReplayFast.packedGroup 5 0xc04e8010800b000c0378021017a01f40058009000a00bc2a48027001e00642d580d103ce05c444f887f25f602a200cc00902d5003e05d802080170014095400980fa13240ba8005001206942e18151020a02aa004c005099200840bc80bb05fa05d403e812b02be01a4055836b05ea2b2a002c00502ea01f42648008800f044c08a80d906e5001603e802f000e05ac005800f0fa200bc36c80210a92027406d802325be078c97d887b12ba010ca39853302a20014055400f804202ec054400b836e00260b5802f000f001c00585490012001e2d586d90a92047c03b80071142592a004c00f28b5001617a96128007009400c8009005e1524002809d01520214026800302a2027c03e802b02d605ec972817503c601d2015c1890055000e00280a90052000c08c81c7006205aa00cc71b005d00260178549000a000c004810b021a020c054812b0db20134014871b010a00d403e81a329b64d349e8887510da21c40b581e303d607b447491bd10d24fe4aea92cf01fa0f5418680190fa20be402c8032806b00bc00280a90052002409580030112481c0b585ab18b621b42a080ae8067105c20c848100fe236403388bb04e60ac200cc2f91ab20062002c02f004202fc01d80af00fa00140a880090256008404e805b02d605ec07e81a101be078c0f792e502a6020c036871509fe03aa015c035005500160028035004202fc018c07d289202ba002c0af02d600240958055006a1524010809d017e01f40bd80fd034254cca23887503c625849728083000a02aa010c177005d00163328018800702a401786f9000a009401d80030042054c90584e70afe011c2a48029009a002496e95b110da21c409c91bd10d24a449fa944b10ba331c66192288043013489792dd10da46f401b93f503c64b948024003807600bc012804d0df2022496e886d237a00dc0f1815327ea008480e8003229a5b9c9d440218db20224acf80ae800b0094014804d005e2cec0428021005e152401880050db2027c9a78032800b027c01780210062152436c80330072031c00240398662027483581ad02f6254a019c4b72a664f4443681ef0b2641aa018c09d01fe131425b8549011245c401c86d920da3d8ca6d81a3203e21d4436887327a2036c0bd896111d222b48f381e3221e168c00c82f90fa2060c26380650bad00860a9802f004200a40268b3a804300840f181f5004a4b940b54025801204aa010c00902560b1c0108953010e01f447995df02d5008617980aa80331b6417c91d6801300640008025006201f409381510336152425b92bb10ea21b44388877116e23a48de888911fa014438d8077010a) (q (ReplayFast.packedGroup 4 0xc8c0f4818917e2261c047800d025621d443986e3000a22dc055808305ee003c905931901d61ae4657400b801605aa007c001016a02a400b802923c1002e000800f002a000c009800b016a02a40a9806f00fa020c15b85a5005200b415e4015800200540a880b51ace005e007806e802b00040ad8002802702dc0004011800202d458d80a8801f02c4000400b800216f42a6800b016a02a400780110036012cb6e8185000602c402b85910026139c8f7867900de00a4047886d120a138c05740138002003c008805d001616f400180570b3e1d3c3a0927f0162004c05a8015009201bc07f81510cde135a00ac001001e004402e800b0b7a000c02b8207064649fc058801b03060f54b6e8185003a004c05a80a9002a134c26b8521195e2cdc35d817d05ba05d4172806f0052023c43a88e900fa01e408740158002003c00185bd016214dc07c400f8002003c2de8015000603e400040158002029c05a853102a22d4c07f806e80230004007c1df0646000a005c00100064b0c102805d002216e42cf800f001500464b6800a801f18fca60400b816e0054087400991ee0002003c7fb021100060008094800b1b8c8f388a9066215743138c6b27c608b40ba856302720becb60808101ae04dc00b8b93084e001a001c01f000300140418001024e) (ReplayFast.packedGroup 2 0x140018729021e00240008006800b0214000c001016e01f40008017016a002c6b381510002005c05a80a900520624047887323ce00140a980030dc6393c644810f2d7a020a002c001002e02d40548029001616b400980af00220544001807d02c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36844 : (runProg 6 (evenMask 217) (s36844,get4 s36844 0) p36844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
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
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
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
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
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
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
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
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h38 h44 h54 h56 h72 h82 h85 h99 h104 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s36844 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3252,(R Z7353 u99 99),(R u1 Z3 1)⟩,⟨Z754,Z4292,Z754,Z754⟩,⟨Z1509,Z5670,Z1509,Z1509⟩,⟨Z2392,(R Z6851 u99 99),Z2392,Z2392⟩⟩,⟨⟨(R u72 Z186 72),Z3390,(R (R Z7503 u82 82) u99 99),(R u72 Z186 72)⟩,⟨Z936,Z4580,Z936,Z936⟩,⟨Z1618,Z6080,Z1618,Z1618⟩,⟨Z2627,Z6978,Z2627,Z2627⟩⟩,⟨⟨Z496,Z3639,Z7693,Z496⟩,⟨Z1135,Z5087,Z1135,Z1135⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R Z6505 u44 44) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨(R u56 Z2815 56),Z7113,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R Z669 u69 69),Z3866,(R (R Z7832 u44 44) u108 108),(R Z669 u69 69)⟩,⟨(R u27 Z1363 27),Z5224,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2162,Z6743,Z2162,Z2162⟩,⟨Z2998,(R Z7230 u104 104),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3274,(R (R Z7379 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z787,Z4364,Z787,Z787⟩,⟨Z1529,Z5780,Z1529,Z1529⟩,⟨Z2435,Z6874,Z2435,Z2435⟩⟩,⟨⟨(R Z322 u8 8),Z3449,(R (R Z7537 u82 82) u99 99),(R Z322 u8 8)⟩,⟨Z995,Z4668,Z995,Z995⟩,⟨Z1647,Z6194,Z1647,Z1647⟩,⟨Z2657,(R Z7010 u104 104),Z2657,Z2657⟩⟩,⟨⟨(R u27 Z522 27),Z3707,(R Z7737 u99 99),(R u27 Z522 27)⟩,⟨Z1183,Z5113,Z1183,Z1183⟩,⟨(R u101 Z1892 101),Z6562,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 (R u54 Z2870 54) 56),(R Z7143 u99 99),(R u56 (R u54 Z2870 54) 56),(R u56 (R u54 Z2870 54) 56)⟩⟩,⟨⟨Z685,Z4072,Z685,Z685⟩,⟨(R u91 Z1390 91),Z5375,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2221 u99 99) u108 108),(R Z6771 u104 104),(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨Z3096,(R (R (R Z7258 u44 44) u99 99) u108 108),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3300,Z7424,(R u65 Z65 65)⟩,⟨(R u72 Z811 72),Z4432,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1545,Z5962,Z1545,Z1545⟩,⟨Z2477,(R Z6909 u104 104),Z2477,Z2477⟩⟩,⟨⟨(R u72 Z400 72),Z3512,(R Z7563 u82 82),(R u72 Z400 72)⟩,⟨Z1034,Z4922,Z1034,Z1034⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6262 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2683,(R Z7045 u104 104),Z2683,Z2683⟩⟩,⟨⟨Z577,Z3749,Z7768,Z577⟩,⟨(R u56 Z1219 56),Z5152,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u37 Z1970 37),(R Z6614 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2933 121),(R Z7174 u82 82),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z707,Z4148,Z707,Z707⟩,⟨(R u91 Z1422 91),Z5467,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2322 101),(R (R Z6798 u82 82) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3155,Z7279,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3339,(R Z7462 u104 104),(R Z139 u99 99)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4508,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1570 27),Z6022,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u54 Z2558 54),(R Z6938 u104 104),(R u54 Z2558 54),(R u54 Z2558 54)⟩⟩,⟨⟨(R u65 Z450 65),Z3589,(R Z7661 u104 104),(R u65 Z450 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5063,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1788,(R (R Z6372 u82 82) u104 104),Z1788,Z1788⟩,⟨(R u101 Z2740 101),Z7081,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z614 u108 108),Z3816,(R (R (R Z7799 u44 44) u104 104) u108 108),(R Z614 u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5181,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2112,(R Z6717 u82 82),Z2112,Z2112⟩,⟨(R u57 Z2951 57),Z7197,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z723,Z4220,Z723,Z723⟩,⟨Z1477,Z5500,Z1477,Z1477⟩,⟨Z2366,(R (R Z6832 u44 44) u108 108),Z2366,Z2366⟩,⟨Z3203,(R (R (R Z7313 u44 44) u82 82) u108 108),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3262,Z7358,(R u1 Z10 1)⟩,⟨Z771,Z4316,Z771,Z771⟩,⟨Z1513,Z5705,Z1513,Z1513⟩,⟨Z2404,(R Z6858 u104 104),Z2404,Z2404⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3415,(R Z7510 u82 82),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z964 91),Z4600,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1626,Z6098,Z1626,Z1626⟩,⟨(R Z2644 u99 99),Z6986,(R Z2644 u99 99),(R Z2644 u99 99)⟩⟩,⟨⟨Z500,Z3645,(R Z7703 u99 99),Z500⟩,⟨Z1156,Z5095,Z1156,Z1156⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),Z6510,(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨(R Z2853 u120 120),Z7124,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z673,Z3879,Z7844,Z673⟩,⟨(R u27 Z1377 27),Z5305,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2166 u108 108),Z6749,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7234,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u56 Z3278 56),Z7388,(R u1 Z36 1)⟩,⟨Z796,Z4380,Z796,Z796⟩,⟨Z1533,Z5809,Z1533,Z1533⟩,⟨Z2444,(R Z6887 u82 82),Z2444,Z2444⟩⟩,⟨⟨(R u72 Z334 72),Z3472,(R (R Z7541 u82 82) u104 104),(R u72 Z334 72)⟩,⟨Z1002,Z4688,Z1002,Z1002⟩,⟨Z1652,(R Z6199 u99 99),Z1652,Z1652⟩,⟨Z2661,(R (R Z7017 u44 44) u108 108),Z2661,Z2661⟩⟩,⟨⟨(R u91 Z546 91),Z3716,(R Z7744 u104 104),(R u91 Z546 91)⟩,⟨(R u85 Z1190 85),Z5130,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1898 101),(R (R (R Z6574 u44 44) u99 99) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 (R u54 Z2874 54) 56),(R Z7148 u104 104),(R u56 (R u54 Z2874 54) 56),(R u56 (R u54 Z2874 54) 56)⟩⟩,⟨⟨Z689,Z4088,Z689,Z689⟩,⟨Z1394,Z5381,Z1394,Z1394⟩,⟨(R u37 Z2284 37),Z6775,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3103 u108 108),(R Z7264 u99 99),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3309,(R (R Z7437 u44 44) u108 108),(R Z87 u82 82)⟩,⟨(R u72 Z817 72),Z4452,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1549,(R Z5974 u82 82),Z1549,Z1549⟩,⟨(R (R Z2487 u104 104) u108 108),Z6913,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z3540,(R (R Z7636 u44 44) u108 108),(R (R u72 Z404 72) u104 104)⟩,⟨(R Z1038 u82 82),Z4949,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R Z1733 u38 38),(R (R Z6268 u44 44) u108 108),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2693,(R Z7054 u82 82),Z2693,Z2693⟩⟩,⟨⟨(R Z588 u44 44),Z3757,(R (R Z7774 u99 99) u104 104),(R Z588 u44 44)⟩,⟨(R u72 Z1235 72),Z5158,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u37 Z1974 37),(R (R Z6630 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2939 121),(R Z7179 u99 99),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z711,Z4164,Z711,Z711⟩,⟨(R u91 Z1426 91),Z5475,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2342,(R Z6804 u82 82),Z2342,Z2342⟩,⟨(R u54 Z3172 54),(R Z7293 u82 82),(R u54 Z3172 54),(R u54 Z3172 54)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3353,(R Z7467 u104 104),(R Z163 u8 8)⟩,⟨Z885,Z4524,Z885,Z885⟩,⟨(R u91 Z1584 91),Z6036,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2570,Z6942,Z2570,Z2570⟩⟩,⟨⟨Z471,Z3603,(R (R Z7667 u44 44) u108 108),Z471⟩,⟨Z1107,Z5070,Z1107,Z1107⟩,⟨Z1819,(R (R (R Z6376 u44 44) u82 82) u108 108),Z1819,Z1819⟩,⟨(R u56 (R u54 Z2754 54) 56),(R (R Z7086 u82 82) u99 99),(R u56 (R u54 Z2754 54) 56),(R u56 (R u54 Z2754 54) 56)⟩⟩,⟨⟨Z618,Z3830,(R Z7807 u104 104),Z618⟩,⟨Z1321,Z5190,Z1321,Z1321⟩,⟨Z2134,(R (R Z6724 u44 44) u108 108),Z2134,Z2134⟩,⟨(R u57 Z2955 57),(R Z7203 u82 82),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z728,Z4244,Z728,Z728⟩,⟨(R u85 Z1487 85),Z5542,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2374,Z6837,Z2374,Z2374⟩,⟨(R Z3209 u118 118),(R Z7318 u82 82),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u56 Z3266 56),(R (R (R Z7370 u44 44) u104 104) u108 108),(R u1 Z18 1)⟩,⟨Z775,Z4328,Z775,Z775⟩,⟨Z1518,Z5736,Z1518,Z1518⟩,⟨Z2418,(R (R Z6864 u44 44) u108 108),Z2418,Z2418⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3433,(R Z7516 u82 82),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z973 91),Z4620,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1631,(R Z6116 u82 82),Z1631,Z1631⟩,⟨Z2649,Z6995,Z2649,Z2649⟩⟩,⟨⟨Z506,Z3663,(R (R Z7714 u44 44) u108 108),Z506⟩,⟨(R Z1170 u21 21),Z5100,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1881 37),(R Z6538 u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2857 u120 120),Z7133,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z677,Z3883,Z677,Z677⟩,⟨(R u91 Z1381 91),Z5321,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2170,(R Z6756 u104 104),Z2170,Z2170⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7241 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u56 Z3282 56),(R Z7401 u82 82),(R u1 Z40 1)⟩,⟨(R Z802 u8 8),Z4396,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1537,Z5841,Z1537,Z1537⟩,⟨Z2451,Z6896,Z2451,Z2451⟩⟩,⟨⟨(R u72 Z382 72),Z3488,(R (R (R Z7546 u44 44) u82 82) u108 108),(R u72 Z382 72)⟩,⟨Z1008,Z4708,Z1008,Z1008⟩,⟨Z1656,Z6210,Z1656,Z1656⟩,⟨(R u56 Z2665 56),Z7023,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3722,(R (R Z7750 u44 44) u108 108),(R u91 Z555 91)⟩,⟨Z1201,Z5136,Z1201,Z1201⟩,⟨(R u101 Z1936 101),(R Z6582 u99 99),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2917 57),(R (R Z7153 u44 44) u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z699,Z4112,Z699,Z699⟩,⟨(R u27 Z1398 27),Z5403,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2304 101),(R Z6785 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3118 57),(R Z7268 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3314 u120 120),(R (R Z7446 u44 44) u108 108),(R u1 Z99 1)⟩,⟨(R u72 Z821 72),Z4472,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1553,(R Z5994 u99 99),Z1553,Z1553⟩,⟨(R u121 Z2523 121),Z6922,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u1 Z411 1),Z3566,Z7646,(R u1 Z411 1)⟩,⟨(R u85 Z1069 85),Z4988,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1759,Z6309,Z1759,Z1759⟩,⟨Z2697,(R (R Z7061 u44 44) u108 108),Z2697,Z2697⟩⟩,⟨⟨Z593,Z3784,(R (R (R Z7778 u44 44) u99 99) u108 108),Z593⟩,⟨(R u72 Z1244 72),Z5164,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R (R Z2009 u99 99) u104 104),(R (R Z6645 u44 44) u108 108),(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨(R u121 Z2943 121),Z7183,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z715,Z4184,Z715,Z715⟩,⟨(R u91 Z1430 91),Z5480,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2351 u38 38),(R Z6821 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u54 Z3178 54),(R Z7299 u104 104),(R u54 Z3178 54),(R u54 Z3178 54)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3375,(R (R Z7472 u44 44) u108 108),(R Z167 u8 8)⟩,⟨Z896,Z4544,Z896,Z896⟩,⟨(R u91 Z1591 91),Z6062,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2590 u82 82) u118 118),(R (R (R Z6952 u44 44) u82 82) u108 108),(R (R Z2590 u82 82) u118 118),(R (R Z2590 u82 82) u118 118)⟩⟩,⟨⟨Z480,Z3616,(R (R Z7672 u44 44) u108 108),Z480⟩,⟨(R u54 Z1111 54),Z5074,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z1825,Z6456,Z1825,Z1825⟩,⟨(R u56 (R u54 Z2764 54) 56),(R Z7090 u82 82),(R u56 (R u54 Z2764 54) 56),(R u56 (R u54 Z2764 54) 56)⟩⟩,⟨⟨Z640,Z3854,(R (R Z7818 u44 44) u108 108),Z640⟩,⟨Z1331,Z5197,Z1331,Z1331⟩,⟨(R Z2140 u44 44),Z6730,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2975 121),(R (R Z7207 u82 82) u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z735,Z4260,Z735,Z735⟩,⟨Z1500,Z5548,Z1500,Z1500⟩,⟨Z2379,Z6842,Z2379,Z2379⟩,⟨Z3234,(R (R Z7336 u44 44) u108 108),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3270,(R Z7375 u104 104),(R u65 Z23 65)⟩,⟨Z780,Z4344,Z780,Z780⟩,⟨Z1525,Z5765,Z1525,Z1525⟩,⟨Z2431,Z6869,Z2431,Z2431⟩⟩,⟨⟨(R u72 Z287 72),Z3439,(R Z7526 u82 82),(R u72 Z287 72)⟩,⟨(R u91 Z982 91),Z4644,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1641,(R (R Z6141 u44 44) u108 108),Z1641,Z1641⟩,⟨(R u56 Z2653 56),(R Z7003 u99 99),(R u56 Z2653 56),(R u56 Z2653 56)⟩⟩,⟨⟨Z510,Z3690,(R (R Z7733 u99 99) u104 104),Z510⟩,⟨(R u85 Z1176 85),Z5107,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6548,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u56 (R u54 Z2862 54) 56),(R (R (R Z7138 u44 44) u99 99) u108 108),(R u56 (R u54 Z2862 54) 56),(R u56 (R u54 Z2862 54) 56)⟩⟩,⟨⟨Z681,Z4052,Z681,Z681⟩,⟨(R u91 Z1385 91),Z5361,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2194 u44 44),Z6767,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R Z3075 u44 44),(R (R Z7250 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3293,(R Z7405 u82 82),(R u1 Z44 1)⟩,⟨Z807,Z4416,Z807,Z807⟩,⟨Z1541,Z5953,Z1541,Z1541⟩,⟨(R Z2461 u44 44),(R Z6903 u82 82),(R Z2461 u44 44),(R Z2461 u44 44)⟩⟩,⟨⟨(R u72 Z390 72),Z3496,(R (R (R Z7551 u44 44) u82 82) u108 108),(R u72 Z390 72)⟩,⟨Z1013,Z4904,Z1013,Z1013⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6250,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2676,(R Z7039 u82 82),Z2676,Z2676⟩⟩,⟨⟨Z565,Z3743,Z7758,Z565⟩,⟨(R u56 Z1208 56),Z5146,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u37 Z1959 37),(R (R (R Z6603 u44 44) u104 104) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2929 57),Z7159,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z703,Z4132,Z703,Z703⟩,⟨(R u27 Z1402 27),Z5417,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2313 101),Z6791,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3137 121),(R (R Z7273 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3319,Z7452,(R u65 Z116 65)⟩,⟨Z830,Z4488,Z830,Z830⟩,⟨(R u27 Z1560 27),(R (R Z6004 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u54 Z2547 54),Z6928,(R u54 Z2547 54),(R u54 Z2547 54)⟩⟩,⟨⟨(R u65 Z434 65),Z3572,(R (R (R Z7653 u44 44) u99 99) u108 108),(R u65 Z434 65)⟩,⟨(R u85 Z1077 85),Z5059,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1763,(R Z6362 u82 82),Z1763,Z1763⟩,⟨(R u54 (R u37 Z2703 37) 54),(R Z7074 u104 104),(R u54 (R u37 Z2703 37) 54),(R u54 (R u37 Z2703 37) 54)⟩⟩,⟨⟨Z605,Z3791,(R Z7792 u99 99),Z605⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5176,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u57 Z2074 57),Z6654,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2947 57),(R Z7193 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z719,Z4204,Z719,Z719⟩,⟨Z1470,Z5493,Z1470,Z1470⟩,⟨Z2356,Z6825,Z2356,Z2356⟩,⟨Z3194,(R Z7308 u82 82),Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z177,Z3382,Z7482,Z177⟩,⟨Z905,Z4560,Z905,Z905⟩,⟨(R u91 Z1598 91),(R (R Z6074 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,(R Z6958 u82 82),Z2594,Z2594⟩⟩,⟨⟨Z485,Z3632,Z7678,Z485⟩,⟨(R u54 Z1115 54),Z5082,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨Z1834,Z6473,Z1834,Z1834⟩,⟨Z2806,Z7108,Z2806,Z2806⟩⟩,⟨⟨Z647,Z3861,(R (R Z7823 u44 44) u108 108),Z647⟩,⟨(R Z1355 u82 82),Z5214,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2150,(R Z6739 u99 99),Z2150,Z2150⟩,⟨(R u121 Z2979 121),(R Z7211 u82 82),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z744,Z4276,Z744,Z744⟩,⟨Z1504,Z5592,Z1504,Z1504⟩,⟨Z2383,Z6847,Z2383,Z2383⟩,⟨Z3241,Z7343,Z3241,Z3241⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3257,(R Z7354 u104 104),(R u1 Z5 1)⟩,⟨Z755,Z4296,Z755,Z755⟩,⟨Z1510,Z5678,Z1510,Z1510⟩,⟨Z2395,(R Z6854 u99 99),Z2395,Z2395⟩⟩,⟨⟨Z187,Z3401,(R (R (R Z7505 u44 44) u82 82) u108 108),Z187⟩,⟨(R u27 Z941 27),Z4584,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1620,Z6082,Z1620,Z1620⟩,⟨Z2633,Z6982,Z2633,Z2633⟩⟩,⟨⟨Z497,Z3641,Z7696,Z497⟩,⟨(R (R Z1147 u82 82) u118 118),Z5088,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R Z6506 u44 44) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨Z2819,Z7114,Z2819,Z2819⟩⟩,⟨⟨(R Z670 u69 69),Z3868,Z7833,(R Z670 u69 69)⟩,⟨(R u27 Z1364 27),Z5225,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2163,Z6744,Z2163,Z2163⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7231 u44 44) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u56 Z3275 56),(R (R Z7381 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z789,Z4368,Z789,Z789⟩,⟨Z1530,Z5788,Z1530,Z1530⟩,⟨Z2437,Z6876,Z2437,Z2437⟩⟩,⟨⟨(R Z323 u8 8),Z3463,(R (R Z7538 u82 82) u99 99),(R Z323 u8 8)⟩,⟨Z999,Z4672,Z999,Z999⟩,⟨Z1648,Z6196,Z1648,Z1648⟩,⟨(R u56 Z2658 56),(R Z7012 u104 104),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3708,(R (R (R Z7741 u44 44) u104 104) u108 108),(R u27 Z531 27)⟩,⟨Z1184,Z5114,Z1184,Z1184⟩,⟨(R u101 Z1894 101),Z6564,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 (R u54 Z2871 54) 56),(R Z7144 u99 99),(R u56 (R u54 Z2871 54) 56),(R u56 (R u54 Z2871 54) 56)⟩⟩,⟨⟨Z686,Z4076,Z686,Z686⟩,⟨(R u91 Z1391 91),Z5376,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2276,(R (R Z6772 u44 44) u108 108),Z2276,Z2276⟩,⟨Z3100,(R Z7260 u99 99),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3302,(R Z7426 u104 104),(R u65 Z66 65)⟩,⟨(R u72 Z812 72),Z4436,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1546,Z5965,Z1546,Z1546⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z6910 u44 44) u108 108),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z3515,(R Z7566 u82 82),(R (R u72 Z401 72) u104 104)⟩,⟨Z1035,Z4924,Z1035,Z1035⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6265 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2687,(R (R Z7046 u44 44) u108 108),Z2687,Z2687⟩⟩,⟨⟨Z579,Z3750,(R (R (R (R Z7769 u44 44) u99 99) u104 104) u108 108),Z579⟩,⟨(R u72 Z1230 72),Z5154,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u37 Z1971 37),(R Z6622 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2934 121),Z7176,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z708,Z4152,Z708,Z708⟩,⟨(R u91 Z1423 91),Z5470,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2329,(R (R (R Z6799 u44 44) u82 82) u108 108),Z2329,Z2329⟩,⟨Z3158,Z7281,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z141,Z3341,(R Z7463 u104 104),Z141⟩,⟨(R u65 Z872 65),Z4512,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1571 27),Z6023,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u54 Z2559 54),(R (R Z6939 u44 44) u108 108),(R u54 Z2559 54),(R u54 Z2559 54)⟩⟩,⟨⟨Z455,Z3591,(R Z7662 u104 104),Z455⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5064,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1789,(R (R (R Z6373 u44 44) u82 82) u108 108),Z1789,Z1789⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7083 u82 82),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z615 u108 108),Z3823,(R (R (R Z7801 u44 44) u104 104) u108 108),(R Z615 u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5182,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2117,Z6721,Z2117,Z2117⟩,⟨(R u57 Z2952 57),Z7198,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z724,Z4224,Z724,Z724⟩,⟨(R u85 Z1481 85),Z5508,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2367,Z6833,Z2367,Z2367⟩,⟨(R Z3205 u118 118),(R Z7314 u82 82),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3263,(R (R Z7362 u99 99) u104 104),(R u1 Z11 1)⟩,⟨Z772,Z4320,Z772,Z772⟩,⟨Z1515,Z5707,Z1515,Z1515⟩,⟨Z2406,(R Z6859 u104 104),Z2406,Z2406⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3417,(R Z7512 u82 82),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z967 91),Z4604,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1628,(R Z6113 u82 82),Z1628,Z1628⟩,⟨(R Z2646 u99 99),Z6988,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨Z501,Z3651,(R (R (R Z7705 u44 44) u104 104) u108 108),Z501⟩,⟨Z1158,Z5096,Z1158,Z1158⟩,⟨(R (R Z1870 u104 104) u108 108),Z6514,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2854 u120 120),(R Z7129 u104 104),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z674,Z3880,Z674,Z674⟩,⟨(R u91 Z1378 91),Z5312,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2167 u108 108),(R Z6750 u82 82),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7236,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u56 Z3279 56),Z7390,(R u1 Z37 1)⟩,⟨(R Z798 u8 8),Z4384,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1534,Z5814,Z1534,Z1534⟩,⟨Z2445,(R Z6892 u99 99),Z2445,Z2445⟩⟩,⟨⟨(R Z352 u69 69),Z3475,(R (R Z7542 u82 82) u104 104),(R Z352 u69 69)⟩,⟨Z1003,Z4692,Z1003,Z1003⟩,⟨Z1653,(R Z6202 u104 104),Z1653,Z1653⟩,⟨Z2662,(R (R Z7018 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨(R u91 Z548 91),Z3718,(R Z7746 u104 104),(R u91 Z548 91)⟩,⟨Z1193,Z5131,Z1193,Z1193⟩,⟨(R u101 Z1899 101),(R (R (R Z6575 u44 44) u99 99) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 (R u54 Z2875 54) 56),(R Z7150 u104 104),(R u56 (R u54 Z2875 54) 56),(R u56 (R u54 Z2875 54) 56)⟩⟩,⟨⟨Z690,Z4096,Z690,Z690⟩,⟨(R u27 Z1395 27),Z5383,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2285 37),Z6777,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3105,(R (R (R Z7265 u44 44) u104 104) u108 108),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z88,(R Z3311 u120 120),Z7438,Z88⟩,⟨(R u72 Z818 72),Z4460,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1550,Z5986,Z1550,Z1550⟩,⟨(R u57 Z2490 57),Z6917,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R (R u72 Z405 72) u104 104),Z3543,Z7639,(R (R u72 Z405 72) u104 104)⟩,⟨(R Z1039 u82 82),Z4953,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R Z1734 u38 38),Z6270,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2694 u120 120),Z7056,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R Z589 u44 44),Z3758,(R (R Z7775 u99 99) u104 104),(R Z589 u44 44)⟩,⟨Z1238,Z5159,Z1238,Z1238⟩,⟨(R u101 Z1998 101),(R (R Z6632 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2940 121),(R Z7180 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z712,Z4168,Z712,Z712⟩,⟨(R u91 Z1427 91),Z5476,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2345,Z6818,Z2345,Z2345⟩,⟨(R u54 Z3173 54),Z7296,(R u54 Z3173 54),(R u54 Z3173 54)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3359,(R (R Z7468 u44 44) u108 108),(R Z164 u8 8)⟩,⟨Z887,Z4528,Z887,Z887⟩,⟨(R u91 Z1585 91),Z6038,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2581,(R Z6949 u82 82),Z2581,Z2581⟩⟩,⟨⟨Z472,Z3613,(R (R Z7668 u44 44) u108 108),Z472⟩,⟨(R u54 Z1108 54),Z5071,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1821,(R Z6378 u82 82),Z1821,Z1821⟩,⟨(R u56 (R u54 Z2755 54) 56),(R (R Z7087 u82 82) u104 104),(R u56 (R u54 Z2755 54) 56),(R u56 (R u54 Z2755 54) 56)⟩⟩,⟨⟨Z621,Z3833,(R Z7808 u104 104),Z621⟩,⟨Z1324,Z5191,Z1324,Z1324⟩,⟨Z2135,Z6725,Z2135,Z2135⟩,⟨(R u57 Z2956 57),(R Z7204 u82 82),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z729,Z4248,Z729,Z729⟩,⟨(R u85 Z1488 85),Z5543,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2376,(R Z6839 u99 99),Z2376,Z2376⟩,⟨(R Z3210 u118 118),Z7333,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3267,(R Z7371 u104 104),(R u65 Z19 65)⟩,⟨Z776,Z4332,Z776,Z776⟩,⟨Z1519,Z5754,Z1519,Z1519⟩,⟨Z2427,(R (R Z6865 u44 44) u108 108),Z2427,Z2427⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3434,(R (R Z7523 u82 82) u104 104),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z977 91),Z4624,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1632,Z6126,Z1632,Z1632⟩,⟨Z2650,Z6997,Z2650,Z2650⟩⟩,⟨⟨Z507,Z3666,(R (R Z7716 u44 44) u108 108),Z507⟩,⟨(R Z1172 u21 21),Z5101,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u37 Z1882 37),(R (R Z6542 u44 44) u108 108),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2858,Z7135,Z2858,Z2858⟩⟩,⟨⟨Z678,Z3884,Z678,Z678⟩,⟨(R u91 Z1382 91),Z5330,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2181,(R (R Z6757 u44 44) u108 108),Z2181,Z2181⟩,⟨Z3052,Z7242,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3283,(R (R Z7402 u82 82) u99 99),(R u1 Z41 1)⟩,⟨(R Z803 u8 8),Z4400,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1538,Z5854,Z1538,Z1538⟩,⟨Z2455,Z6900,Z2455,Z2455⟩⟩,⟨⟨(R u72 Z384 72),Z3489,(R (R (R Z7547 u44 44) u82 82) u108 108),(R u72 Z384 72)⟩,⟨Z1009,Z4724,Z1009,Z1009⟩,⟨Z1657,Z6226,Z1657,Z1657⟩,⟨(R u56 Z2666 56),Z7026,(R u56 Z2666 56),(R u56 Z2666 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3724,(R (R Z7752 u44 44) u108 108),(R u91 Z557 91)⟩,⟨Z1202,Z5137,Z1202,Z1202⟩,⟨(R u101 Z1938 101),(R Z6586 u99 99),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2923 57),(R (R Z7154 u44 44) u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z700,Z4116,Z700,Z700⟩,⟨(R u27 Z1399 27),Z5405,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2307 101),(R (R Z6786 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3123 57),(R Z7270 u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3315 u120 120),Z7447,(R u1 Z100 1)⟩,⟨Z822,Z4476,Z822,Z822⟩,⟨(R u27 Z1554 27),(R Z5995 u99 99),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2529 121),(R Z6924 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u1 Z417 1),Z3568,Z7647,(R u1 Z417 1)⟩,⟨(R u85 Z1070 85),Z4990,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1760,Z6311,Z1760,Z1760⟩,⟨(R Z2698 u120 120),Z7070,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z596,Z3786,(R (R (R Z7780 u44 44) u99 99) u108 108),Z596⟩,⟨(R Z1249 u120 120),Z5165,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u56 Z2028 56),(R (R Z6646 u44 44) u108 108),(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u121 Z2944 121),(R Z7188 u82 82),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z716,Z4188,Z716,Z716⟩,⟨Z1446,Z5481,Z1446,Z1446⟩,⟨(R Z2353 u38 38),(R (R Z6822 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3181,(R (R Z7300 u44 44) u108 108),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3376,(R (R Z7473 u44 44) u108 108),(R u72 Z172 72)⟩,⟨Z898,Z4548,Z898,Z898⟩,⟨(R u91 Z1592 91),(R Z6066 u99 99),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2591 u82 82),(R Z6953 u82 82),(R Z2591 u82 82),(R Z2591 u82 82)⟩⟩,⟨⟨Z481,Z3617,Z7673,Z481⟩,⟨Z1112,Z5078,Z1112,Z1112⟩,⟨Z1828,(R (R Z6465 u44 44) u108 108),Z1828,Z1828⟩,⟨(R u56 (R u54 Z2766 54) 56),(R Z7091 u82 82),(R u56 (R u54 Z2766 54) 56),(R u56 (R u54 Z2766 54) 56)⟩⟩,⟨⟨Z642,Z3858,(R (R Z7819 u44 44) u108 108),Z642⟩,⟨Z1345,Z5198,Z1345,Z1345⟩,⟨(R Z2141 u44 44),(R Z6734 u82 82),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2976 121),(R (R (R Z7208 u44 44) u82 82) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z738,Z4264,Z738,Z738⟩,⟨Z1501,Z5550,Z1501,Z1501⟩,⟨Z2380,Z6843,Z2380,Z2380⟩,⟨Z3236,Z7338,Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3271,(R Z7376 u104 104),(R u65 Z25 65)⟩,⟨Z781,Z4348,Z781,Z781⟩,⟨Z1526,Z5772,Z1526,Z1526⟩,⟨Z2432,Z6870,Z2432,Z2432⟩⟩,⟨⟨(R Z298 u69 69),Z3441,(R (R (R Z7531 u82 82) u99 99) u104 104),(R Z298 u69 69)⟩,⟨Z985,Z4648,Z985,Z985⟩,⟨Z1642,(R (R Z6142 u44 44) u108 108),Z1642,Z1642⟩,⟨(R u56 Z2654 56),(R Z7005 u99 99),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨Z511,Z3691,(R (R (R Z7734 u44 44) u99 99) u108 108),Z511⟩,⟨(R u85 Z1177 85),Z5108,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1889 101),Z6550,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 (R u54 Z2863 54) 56),(R Z7139 u99 99),(R u56 (R u54 Z2863 54) 56),(R u56 (R u54 Z2863 54) 56)⟩⟩,⟨⟨Z682,Z4056,Z682,Z682⟩,⟨(R u91 Z1387 91),Z5363,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2217 u99 99) u108 108),Z6768,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R Z3076 u44 44),Z7251,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3294,(R Z7407 u82 82),(R u1 Z45 1)⟩,⟨(R u72 Z808 72),Z4420,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1542,Z5954,Z1542,Z1542⟩,⟨Z2464,Z6906,Z2464,Z2464⟩⟩,⟨⟨(R u72 Z391 72),Z3508,(R Z7555 u82 82),(R u72 Z391 72)⟩,⟨Z1014,Z4908,Z1014,Z1014⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6254,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2677,Z7041,Z2677,Z2677⟩⟩,⟨⟨Z567,Z3745,Z7759,Z567⟩,⟨(R u56 Z1210 56),Z5148,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u37 Z1960 37),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2930 121),Z7165,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z704,Z4136,Z704,Z704⟩,⟨(R u27 Z1403 27),Z5445,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2316 101),Z6792,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3138 121),(R (R Z7274 u44 44) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3321,(R (R Z7453 u99 99) u104 104),(R u65 Z117 65)⟩,⟨(R u1 Z833 1),Z4492,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1564 27),Z6006,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u54 Z2548 54),(R Z6932 u82 82),(R u54 Z2548 54),(R u54 Z2548 54)⟩⟩,⟨⟨(R u65 Z437 65),Z3575,(R Z7654 u99 99),(R u65 Z437 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5060,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1773,(R Z6364 u82 82),Z1773,Z1773⟩,⟨(R u54 (R u37 Z2706 37) 54),(R (R Z7075 u44 44) u108 108),(R u54 (R u37 Z2706 37) 54),(R u54 (R u37 Z2706 37) 54)⟩⟩,⟨⟨Z608,Z3792,(R Z7796 u99 99),Z608⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5177,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u57 Z2076 57),Z6660,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2948 57),(R Z7194 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z720,Z4208,Z720,Z720⟩,⟨(R Z1473 u21 21),Z5494,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2361,Z6827,Z2361,Z2361⟩,⟨Z3196,(R Z7310 u82 82),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3384,Z7484,(R u72 Z178 72)⟩,⟨Z906,Z4564,Z906,Z906⟩,⟨Z1603,(R (R Z6075 u44 44) u108 108),Z1603,Z1603⟩,⟨Z2600,Z6972,Z2600,Z2600⟩⟩,⟨⟨Z486,Z3633,Z7683,Z486⟩,⟨(R u85 Z1123 85),Z5083,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1837,Z6476,Z1837,Z1837⟩,⟨(R u56 Z2808 56),(R Z7110 u104 104),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R Z665 u69 69),Z3862,(R (R Z7825 u44 44) u108 108),(R Z665 u69 69)⟩,⟨Z1356,Z5215,Z1356,Z1356⟩,⟨Z2152,(R Z6740 u104 104),Z2152,Z2152⟩,⟨(R u121 Z2980 121),(R Z7213 u82 82),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z747,Z4280,Z747,Z747⟩,⟨Z1505,Z5599,Z1505,Z1505⟩,⟨Z2386,(R (R Z6848 u99 99) u104 104),Z2386,Z2386⟩,⟨Z3245,(R (R Z7346 u44 44) u108 108),Z3245,Z3245⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3259,(R (R Z7355 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z759,Z4304,Z759,Z759⟩,⟨Z1511,Z5685,Z1511,Z1511⟩,⟨Z2401,(R (R (R Z6856 u44 44) u104 104) u108 108),Z2401,Z2401⟩⟩,⟨⟨Z191,Z3412,(R Z7506 u82 82),Z191⟩,⟨(R u27 Z945 27),Z4588,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1621,Z6088,Z1621,Z1621⟩,⟨(R Z2641 u99 99),(R Z6983 u99 99),(R Z2641 u99 99),(R Z2641 u99 99)⟩⟩,⟨⟨Z498,Z3642,(R (R (R Z7698 u44 44) u99 99) u108 108),Z498⟩,⟨Z1148,Z5090,Z1148,Z1148⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R Z6507 u44 44) u108 108),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2824,(R Z7119 u99 99),Z2824,Z2824⟩⟩,⟨⟨Z671,Z3874,Z7838,Z671⟩,⟨(R u27 Z1371 27),Z5233,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2164 u108 108),Z6746,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7232,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3276,(R (R Z7382 u44 44) u108 108),(R u65 Z33 65)⟩,⟨Z790,Z4372,Z790,Z790⟩,⟨Z1531,Z5796,Z1531,Z1531⟩,⟨Z2438,Z6879,Z2438,Z2438⟩⟩,⟨⟨(R Z324 u8 8),Z3469,(R (R (R (R Z7539 u44 44) u82 82) u104 104) u108 108),(R Z324 u8 8)⟩,⟨Z1000,Z4676,Z1000,Z1000⟩,⟨Z1650,(R Z6197 u99 99),Z1650,Z1650⟩,⟨(R u56 Z2659 56),(R Z7015 u104 104),(R u56 Z2659 56),(R u56 Z2659 56)⟩⟩,⟨⟨(R u91 Z541 91),Z3713,(R Z7742 u104 104),(R u91 Z541 91)⟩,⟨(R u85 Z1187 85),Z5116,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1895 101),(R (R Z6570 u99 99) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 (R u54 Z2872 54) 56),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u56 (R u54 Z2872 54) 56),(R u56 (R u54 Z2872 54) 56)⟩⟩,⟨⟨Z687,Z4080,Z687,Z687⟩,⟨(R u91 Z1392 91),Z5377,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2278 37),Z6773,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3101 u108 108),(R Z7261 u99 99),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3303,(R (R Z7427 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u72 Z814 72),Z4444,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1547,Z5966,Z1547,Z1547⟩,⟨(R Z2485 u104 104),Z6911,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3536,Z7633,(R (R u72 Z402 72) u104 104)⟩,⟨(R Z1036 u82 82),Z4925,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1712,(R (R Z6266 u44 44) u108 108),Z1712,Z1712⟩,⟨Z2688,Z7048,Z2688,Z2688⟩⟩,⟨⟨Z582,Z3754,(R (R Z7770 u99 99) u104 104),Z582⟩,⟨Z1232,Z5155,Z1232,Z1232⟩,⟨(R u37 Z1972 37),(R Z6626 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2936 121),Z7177,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z709,Z4156,Z709,Z709⟩,⟨(R u91 Z1424 91),Z5471,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2330,(R Z6800 u82 82),Z2330,Z2330⟩,⟨(R u54 Z3166 54),Z7285,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩⟩,⟨⟨⟨Z161,Z3351,(R Z7464 u104 104),Z161⟩,⟨(R u85 (R u65 Z875 65) 85),Z4516,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1572 27),Z6030,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u54 Z2560 54),Z6940,(R u54 Z2560 54),(R u54 Z2560 54)⟩⟩,⟨⟨Z459,Z3593,(R Z7663 u104 104),Z459⟩,⟨Z1095,Z5066,Z1095,Z1095⟩,⟨Z1791,(R (R (R Z6374 u44 44) u82 82) u108 108),Z1791,Z1791⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7084 u82 82),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z616 u108 108),Z3828,(R (R (R Z7802 u44 44) u104 104) u108 108),(R Z616 u108 108)⟩,⟨Z1307,Z5184,Z1307,Z1307⟩,⟨Z2122,(R Z6722 u99 99),Z2122,Z2122⟩,⟨(R u57 Z2953 57),Z7200,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z725,Z4228,Z725,Z725⟩,⟨(R u85 Z1482 85),Z5530,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2368,Z6834,Z2368,Z2368⟩,⟨(R Z3206 u118 118),(R Z7315 u82 82),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3264,(R (R (R Z7363 u44 44) u99 99) u108 108),(R u1 Z15 1)⟩,⟨Z773,Z4324,Z773,Z773⟩,⟨Z1516,Z5711,Z1516,Z1516⟩,⟨Z2414,(R Z6862 u104 104),Z2414,Z2414⟩⟩,⟨⟨Z247,Z3420,(R (R Z7513 u82 82) u99 99),Z247⟩,⟨(R u91 Z970 91),Z4612,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1629,(R Z6114 u82 82),Z1629,Z1629⟩,⟨Z2647,(R Z6993 u104 104),Z2647,Z2647⟩⟩,⟨⟨Z504,Z3652,(R (R Z7712 u44 44) u108 108),Z504⟩,⟨Z1167,Z5097,Z1167,Z1167⟩,⟨(R u37 Z1879 37),Z6526,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2855 u120 120),(R (R Z7130 u44 44) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z675,Z3881,Z675,Z675⟩,⟨(R u91 Z1379 91),Z5318,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2168,Z6752,Z2168,Z2168⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7238,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3280,(R Z7399 u82 82),(R u1 Z38 1)⟩,⟨(R Z799 u8 8),Z4388,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1535,Z5816,Z1535,Z1535⟩,⟨Z2449,(R (R Z6894 u44 44) u108 108),Z2449,Z2449⟩⟩,⟨⟨(R u72 Z380 72),Z3479,(R (R Z7544 u82 82) u104 104),(R u72 Z380 72)⟩,⟨Z1005,Z4700,Z1005,Z1005⟩,⟨Z1654,(R (R Z6206 u44 44) u108 108),Z1654,Z1654⟩,⟨Z2663,(R (R Z7020 u44 44) u108 108),Z2663,Z2663⟩⟩,⟨⟨(R u91 Z550 91),Z3719,(R (R Z7748 u44 44) u108 108),(R u91 Z550 91)⟩,⟨Z1194,Z5132,Z1194,Z1194⟩,⟨(R u101 Z1901 101),(R (R (R Z6576 u44 44) u99 99) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2879 56),(R Z7151 u104 104),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z691,Z4100,Z691,Z691⟩,⟨(R u27 Z1396 27),Z5388,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2291 37),Z6778,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3106 57),(R Z7266 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3312 u120 120),Z7440,(R u1 Z89 1)⟩,⟨Z819,Z4464,Z819,Z819⟩,⟨Z1551,Z5990,Z1551,Z1551⟩,⟨(R u57 Z2499 57),(R Z6918 u82 82),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z406,Z3563,(R Z7644 u104 104),Z406⟩,⟨Z1040,Z4959,Z1040,Z1040⟩,⟨(R Z1735 u38 38),Z6305,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2695 u120 120),(R Z7059 u99 99),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R Z590 u44 44),Z3762,(R (R (R Z7776 u44 44) u99 99) u108 108),(R Z590 u44 44)⟩,⟨(R u72 Z1239 72),Z5162,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u101 Z1999 101),(R (R Z6636 u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2941 121),(R (R Z7181 u44 44) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z713,Z4172,Z713,Z713⟩,⟨(R u91 Z1428 91),Z5478,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2348,Z6819,Z2348,Z2348⟩,⟨Z3174,Z7297,Z3174,Z3174⟩⟩⟩,⟨⟨⟨Z165,Z3372,(R (R Z7469 u44 44) u108 108),Z165⟩,⟨Z892,Z4532,Z892,Z892⟩,⟨(R u91 Z1586 91),Z6044,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2588 u118 118),(R (R Z6950 u82 82) u99 99),(R Z2588 u118 118),(R Z2588 u118 118)⟩⟩,⟨⟨Z475,Z3614,(R (R Z7669 u44 44) u108 108),Z475⟩,⟨Z1109,Z5072,Z1109,Z1109⟩,⟨Z1822,(R Z6380 u82 82),Z1822,Z1822⟩,⟨(R u56 (R u54 Z2757 54) 56),(R (R (R Z7088 u44 44) u82 82) u108 108),(R u56 (R u54 Z2757 54) 56),(R u56 (R u54 Z2757 54) 56)⟩⟩,⟨⟨Z630,Z3835,(R Z7813 u104 104),Z630⟩,⟨Z1329,Z5192,Z1329,Z1329⟩,⟨Z2137,Z6726,Z2137,Z2137⟩,⟨(R u121 Z2973 121),(R Z7205 u82 82),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z732,Z4252,Z732,Z732⟩,⟨(R u85 Z1493 85),Z5544,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2377,(R Z6840 u104 104),Z2377,Z2377⟩,⟨Z3211,(R Z7334 u99 99),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3268,(R Z7372 u104 104),(R u65 Z21 65)⟩,⟨Z777,Z4336,Z777,Z777⟩,⟨Z1521,Z5759,Z1521,Z1521⟩,⟨Z2429,(R (R Z6867 u44 44) u108 108),Z2429,Z2429⟩⟩,⟨⟨(R Z272 u38 38),Z3436,(R (R (R Z7524 u44 44) u82 82) u108 108),(R Z272 u38 38)⟩,⟨(R u91 Z979 91),Z4628,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1634,(R Z6138 u104 104),Z1634,Z1634⟩,⟨Z2651,(R (R Z7001 u99 99) u104 104),Z2651,Z2651⟩⟩,⟨⟨Z508,Z3670,(R (R Z7717 u44 44) u108 108),Z508⟩,⟨Z1173,Z5105,Z1173,Z1173⟩,⟨(R u37 Z1885 37),(R (R Z6544 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 (R u54 Z2860 54) 56),Z7136,(R u56 (R u54 Z2860 54) 56),(R u56 (R u54 Z2860 54) 56)⟩⟩,⟨⟨Z679,Z3885,Z679,Z679⟩,⟨(R u91 Z1383 91),Z5338,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2188,Z6762,Z2188,Z2188⟩,⟨(R Z3073 u44 44),(R Z7248 u99 99),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u56 Z3284 56),(R (R Z7403 u82 82) u104 104),(R u1 Z42 1)⟩,⟨(R u72 Z805 72),Z4404,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1539,Z5866,Z1539,Z1539⟩,⟨(R Z2458 u44 44),Z6901,(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨(R u72 Z385 72),Z3491,(R (R (R Z7548 u44 44) u82 82) u108 108),(R u72 Z385 72)⟩,⟨Z1011,Z4728,Z1011,Z1011⟩,⟨Z1658,Z6228,Z1658,Z1658⟩,⟨Z2667,Z7030,Z2667,Z2667⟩⟩,⟨⟨(R u91 Z558 91),Z3741,(R (R Z7753 u44 44) u108 108),(R u91 Z558 91)⟩,⟨(R u56 Z1205 56),Z5139,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 Z1940 101),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2924 57),(R (R Z7156 u44 44) u108 108),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z701,Z4124,Z701,Z701⟩,⟨(R u27 Z1400 27),Z5409,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2310 101),Z6787,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3132 121),(R Z7271 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3316 u120 120),Z7448,(R u1 Z101 1)⟩,⟨(R u72 Z823 72),Z4480,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u27 Z1558 27),(R Z5998 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2537,(R (R Z6925 u44 44) u108 108),Z2537,Z2537⟩⟩,⟨⟨(R u1 Z424 1),Z3569,Z7648,(R u1 Z424 1)⟩,⟨(R u85 Z1073 85),Z5003,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1761,(R Z6318 u104 104),Z1761,Z1761⟩,⟨(R Z2699 u120 120),Z7071,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z602,Z3787,(R (R (R Z7781 u44 44) u99 99) u108 108),Z602⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5172,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6648 u44 44) u108 108),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2945 121),Z7191,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z717,Z4192,Z717,Z717⟩,⟨Z1447,Z5487,Z1447,Z1447⟩,⟨(R Z2354 u38 38),Z6823,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3187,Z7301,Z3187,Z3187⟩⟩⟩,⟨⟨⟨Z175,Z3378,Z7475,Z175⟩,⟨Z901,Z4552,Z901,Z901⟩,⟨(R u91 Z1596 91),(R Z6067 u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2592 u82 82) u118 118),(R Z6954 u82 82),(R (R Z2592 u82 82) u118 118),(R (R Z2592 u82 82) u118 118)⟩⟩,⟨⟨Z482,Z3619,Z7674,Z482⟩,⟨(R u54 Z1113 54),Z5079,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1830,(R (R Z6466 u44 44) u108 108),Z1830,Z1830⟩,⟨(R u56 (R u54 Z2768 54) 56),(R Z7093 u82 82),(R u56 (R u54 Z2768 54) 56),(R u56 (R u54 Z2768 54) 56)⟩⟩,⟨⟨Z643,Z3859,(R (R Z7821 u44 44) u108 108),Z643⟩,⟨Z1352,Z5209,Z1352,Z1352⟩,⟨(R Z2143 u44 44),Z6736,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2977 121),(R Z7209 u82 82),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z739,Z4268,Z739,Z739⟩,⟨Z1502,Z5579,Z1502,Z1502⟩,⟨Z2381,Z6844,Z2381,Z2381⟩,⟨Z3239,Z7339,Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u56 Z3272 56),(R (R Z7377 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z783,Z4352,Z783,Z783⟩,⟨Z1527,Z5774,Z1527,Z1527⟩,⟨Z2433,Z6872,Z2433,Z2433⟩⟩,⟨⟨Z300,Z3443,(R (R (R (R Z7532 u44 44) u82 82) u99 99) u108 108),Z300⟩,⟨Z989,Z4652,Z989,Z989⟩,⟨Z1643,(R (R Z6144 u44 44) u108 108),Z1643,Z1643⟩,⟨Z2655,(R Z7008 u99 99),Z2655,Z2655⟩⟩,⟨⟨(R u27 Z515 27),Z3692,(R Z7735 u99 99),(R u27 Z515 27)⟩,⟨(R u85 Z1178 85),Z5109,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1890 101),Z6554,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2867 56),(R Z7140 u99 99),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z683,Z4060,Z683,Z683⟩,⟨(R u91 Z1388 91),Z5373,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2219 u108 108),Z6769,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z3077 u44 44),Z7253,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3296,(R Z7409 u82 82),(R u65 Z62 65)⟩,⟨Z809,Z4424,Z809,Z809⟩,⟨Z1543,Z5955,Z1543,Z1543⟩,⟨Z2465,Z6907,Z2465,Z2465⟩⟩,⟨⟨(R u72 Z393 72),Z3509,(R Z7557 u82 82),(R u72 Z393 72)⟩,⟨Z1015,Z4910,Z1015,Z1015⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6257 u99 99),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2681,Z7043,Z2681,Z2681⟩⟩,⟨⟨Z570,Z3746,Z7764,Z570⟩,⟨(R u56 Z1214 56),Z5150,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u37 Z1962 37),(R Z6606 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2931 121),Z7172,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z705,Z4140,Z705,Z705⟩,⟨(R u27 Z1404 27),Z5452,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2317 101),(R Z6794 u82 82),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3144 121),(R (R Z7276 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3322,(R (R (R Z7454 u44 44) u99 99) u108 108),(R u65 Z125 65)⟩,⟨(R u1 Z840 1),Z4496,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1565 27),Z6010,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u54 Z2553 54),Z6935,(R u54 Z2553 54),(R u54 Z2553 54)⟩⟩,⟨⟨(R u65 Z441 65),Z3577,(R Z7656 u99 99),(R u65 Z441 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5061,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1786,(R (R Z6366 u82 82) u99 99),Z1786,Z1786⟩,⟨(R u54 (R u37 Z2708 37) 54),Z7076,(R u54 (R u37 Z2708 37) 54),(R u54 (R u37 Z2708 37) 54)⟩⟩,⟨⟨Z612,Z3811,(R (R (R Z7797 u44 44) u104 104) u108 108),Z612⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5178,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2093 121),Z6696,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2949 57),(R (R Z7195 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z721,Z4212,Z721,Z721⟩,⟨(R u85 Z1475 85),Z5496,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2362,Z6829,Z2362,Z2362⟩,⟨Z3197,(R (R Z7311 u82 82) u99 99),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3385,(R Z7501 u82 82),(R u72 Z184 72)⟩,⟨Z908,Z4568,Z908,Z908⟩,⟨Z1606,(R (R Z6076 u44 44) u108 108),Z1606,Z1606⟩,⟨Z2616,(R (R Z6975 u44 44) u108 108),Z2616,Z2616⟩⟩,⟨⟨Z488,Z3635,(R (R Z7690 u44 44) u108 108),Z488⟩,⟨(R u85 Z1124 85),Z5085,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1843 u44 44),Z6488,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u56 Z2811 56),(R (R Z7111 u44 44) u108 108),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R Z666 u69 69),Z3863,(R (R Z7828 u44 44) u108 108),(R Z666 u69 69)⟩,⟨(R Z1357 u82 82),Z5217,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2160,(R (R Z6741 u44 44) u108 108),Z2160,Z2160⟩,⟨(R u121 Z2981 121),Z7228,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z751,Z4284,Z751,Z751⟩,⟨Z1506,Z5602,Z1506,Z1506⟩,⟨Z2388,(R (R (R Z6849 u44 44) u99 99) u108 108),Z2388,Z2388⟩,⟨Z3246,Z7347,Z3246,Z3246⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3260,Z7356,(R u1 Z9 1)⟩,⟨Z765,Z4308,Z765,Z765⟩,⟨Z1512,Z5700,Z1512,Z1512⟩,⟨Z2403,(R Z6857 u104 104),Z2403,Z2403⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3413,(R Z7507 u82 82),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z954 27),Z4596,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1622,Z6094,Z1622,Z1622⟩,⟨Z2642,(R (R Z6985 u44 44) u108 108),Z2642,Z2642⟩⟩,⟨⟨Z499,Z3644,(R Z7701 u99 99),Z499⟩,⟨Z1154,Z5093,Z1154,Z1154⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z6508 u44 44) u108 108),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2850,(R (R Z7121 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z672,Z3875,Z7839,Z672⟩,⟨(R u27 Z1372 27),Z5283,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2165 u108 108),Z6747,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7233,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3277,Z7384,(R (R u65 Z34 65) u69 69)⟩,⟨Z793,Z4376,Z793,Z793⟩,⟨Z1532,Z5805,Z1532,Z1532⟩,⟨Z2439,Z6884,Z2439,Z2439⟩⟩,⟨⟨(R u72 Z331 72),Z3470,(R (R Z7540 u82 82) u104 104),(R u72 Z331 72)⟩,⟨Z1001,Z4684,Z1001,Z1001⟩,⟨Z1651,(R Z6198 u99 99),Z1651,Z1651⟩,⟨(R u56 Z2660 56),(R (R Z7016 u44 44) u108 108),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R u91 Z544 91),Z3715,(R Z7743 u104 104),(R u91 Z544 91)⟩,⟨(R u85 Z1189 85),Z5129,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1896 101),(R (R Z6572 u99 99) u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 (R u54 Z2873 54) 56),(R Z7146 u104 104),(R u56 (R u54 Z2873 54) 56),(R u56 (R u54 Z2873 54) 56)⟩⟩,⟨⟨Z688,Z4084,Z688,Z688⟩,⟨(R u91 Z1393 91),Z5379,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2281 37),Z6774,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3102 u108 108),(R Z7263 u99 99),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3306,Z7434,(R u65 Z70 65)⟩,⟨Z815,Z4448,Z815,Z815⟩,⟨Z1548,Z5967,Z1548,Z1548⟩,⟨(R (R Z2486 u104 104) u108 108),Z6912,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨(R (R u72 Z403 72) u104 104),Z3539,(R Z7634 u99 99),(R (R u72 Z403 72) u104 104)⟩,⟨(R Z1037 u82 82),Z4947,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1726,(R (R Z6267 u44 44) u108 108),Z1726,Z1726⟩,⟨Z2689,Z7049,Z2689,Z2689⟩⟩,⟨⟨Z586,Z3756,(R (R Z7771 u99 99) u104 104),Z586⟩,⟨(R u72 Z1233 72),Z5156,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u37 Z1973 37),(R Z6628 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2937 121),Z7178,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z710,Z4160,Z710,Z710⟩,⟨(R u91 Z1425 91),Z5474,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2341,(R Z6801 u82 82),Z2341,Z2341⟩,⟨(R u54 Z3167 54),Z7286,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3352,(R Z7466 u104 104),(R Z162 u8 8)⟩,⟨Z884,Z4520,Z884,Z884⟩,⟨(R u91 Z1580 91),Z6034,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2561,Z6941,Z2561,Z2561⟩⟩,⟨⟨Z463,Z3596,(R Z7665 u104 104),Z463⟩,⟨Z1106,Z5067,Z1106,Z1106⟩,⟨Z1818,(R (R (R Z6375 u44 44) u82 82) u108 108),Z1818,Z1818⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7085 u82 82),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z617 u108 108),Z3829,(R Z7804 u104 104),(R Z617 u108 108)⟩,⟨Z1318,Z5185,Z1318,Z1318⟩,⟨Z2126,(R Z6723 u104 104),Z2126,Z2126⟩,⟨(R u57 Z2954 57),Z7201,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z726,Z4232,Z726,Z726⟩,⟨Z1483,Z5532,Z1483,Z1483⟩,⟨Z2371,Z6835,Z2371,Z2371⟩,⟨(R Z3208 u118 118),(R Z7316 u82 82),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3265,(R Z7366 u99 99),(R u1 Z16 1)⟩,⟨Z774,Z4327,Z774,Z774⟩,⟨Z1517,Z5714,Z1517,Z1517⟩,⟨Z2415,(R (R Z6863 u44 44) u108 108),Z2415,Z2415⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3432,(R (R (R Z7515 u44 44) u82 82) u108 108),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z971 91),Z4616,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1630,(R Z6115 u82 82),Z1630,Z1630⟩,⟨(R u56 Z2648 56),(R (R Z6994 u44 44) u108 108),(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨Z505,Z3661,(R (R Z7713 u44 44) u108 108),Z505⟩,⟨Z1168,Z5099,Z1168,Z1168⟩,⟨(R u37 Z1880 37),(R Z6534 u99 99),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2856 u120 120),Z7131,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z676,Z3882,Z676,Z676⟩,⟨(R u91 Z1380 91),Z5320,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2169 u108 108),Z6753,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7239 u99 99),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u56 Z3281 56),(R Z7400 u82 82),(R u1 Z39 1)⟩,⟨(R Z801 u8 8),Z4392,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1536,Z5837,Z1536,Z1536⟩,⟨Z2450,Z6895,Z2450,Z2450⟩⟩,⟨⟨(R u72 Z381 72),Z3483,(R (R Z7545 u82 82) u104 104),(R u72 Z381 72)⟩,⟨Z1006,Z4704,Z1006,Z1006⟩,⟨Z1655,(R (R Z6208 u44 44) u108 108),Z1655,Z1655⟩,⟨(R u56 Z2664 56),(R (R Z7021 u44 44) u108 108),(R u56 Z2664 56),(R u56 Z2664 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3721,(R (R Z7749 u44 44) u108 108),(R u91 Z554 91)⟩,⟨Z1199,Z5135,Z1199,Z1199⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6578 u99 99),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u56 Z2884 56),(R (R Z7152 u44 44) u108 108),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z698,Z4104,Z698,Z698⟩,⟨(R u27 Z1397 27),Z5401,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2299,Z6782,Z2299,Z2299⟩,⟨(R u57 Z3112 57),(R Z7267 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3313,(R Z7445 u104 104),(R u1 Z92 1)⟩,⟨(R u72 Z820 72),Z4468,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1552,(R Z5993 u99 99),Z1552,Z1552⟩,⟨(R u121 Z2516 121),Z6921,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u1 Z408 1),Z3564,(R (R Z7645 u44 44) u108 108),(R u1 Z408 1)⟩,⟨(R Z1041 u82 82),Z4980,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R Z1737 u38 38),Z6307,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2696 u120 120),(R Z7060 u104 104),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z592,Z3763,(R (R (R Z7777 u44 44) u99 99) u108 108),Z592⟩,⟨(R u72 Z1241 72),Z5163,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u101 Z2000 101),(R (R Z6640 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2942 121),Z7182,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z714,Z4180,Z714,Z714⟩,⟨(R u91 Z1429 91),Z5479,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2350 u38 38),(R Z6820 u99 99),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u54 Z3175 54),(R Z7298 u99 99),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3373,(R (R Z7470 u44 44) u108 108),(R Z166 u8 8)⟩,⟨Z894,Z4536,Z894,Z894⟩,⟨(R u91 Z1590 91),Z6058,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2589 u82 82) u118 118),(R (R Z6951 u82 82) u104 104),(R (R Z2589 u82 82) u118 118),(R (R Z2589 u82 82) u118 118)⟩⟩,⟨⟨Z478,Z3615,(R (R Z7671 u44 44) u108 108),Z478⟩,⟨(R u54 Z1110 54),Z5073,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z1824,(R Z6394 u82 82),Z1824,Z1824⟩,⟨(R u54 Z2758 54),(R Z7089 u82 82),(R u54 Z2758 54),(R u54 Z2758 54)⟩⟩,⟨⟨Z639,Z3840,(R Z7817 u104 104),Z639⟩,⟨Z1330,Z5194,Z1330,Z1330⟩,⟨(R Z2138 u44 44),Z6729,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2974 121),(R (R Z7206 u82 82) u99 99),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z733,Z4256,Z733,Z733⟩,⟨Z1496,Z5545,Z1496,Z1496⟩,⟨Z2378,(R (R Z6841 u44 44) u108 108),Z2378,Z2378⟩,⟨Z3233,(R Z7335 u104 104),Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u56 Z3269 56),(R Z7373 u104 104),(R u65 Z22 65)⟩,⟨Z778,Z4340,Z778,Z778⟩,⟨Z1524,Z5762,Z1524,Z1524⟩,⟨Z2430,(R (R Z6868 u44 44) u108 108),Z2430,Z2430⟩⟩,⟨⟨(R u72 Z285 72),Z3437,(R Z7525 u82 82),(R u72 Z285 72)⟩,⟨(R u91 Z980 91),Z4640,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1636,(R Z6140 u104 104),Z1636,Z1636⟩,⟨(R u56 Z2652 56),(R (R (R Z7002 u44 44) u99 99) u108 108),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨Z509,Z3689,Z7719,Z509⟩,⟨(R u85 Z1175 85),Z5106,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1886 37),Z6546,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R u56 (R u54 Z2861 54) 56),(R (R Z7137 u99 99) u104 104),(R u56 (R u54 Z2861 54) 56),(R u56 (R u54 Z2861 54) 56)⟩⟩,⟨⟨Z680,Z3886,Z680,Z680⟩,⟨(R u91 Z1384 91),Z5341,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2193 u44 44),(R Z6765 u82 82),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3074,(R Z7249 u104 104),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3291,(R (R (R Z7404 u44 44) u82 82) u108 108),(R u1 Z43 1)⟩,⟨Z806,Z4412,Z806,Z806⟩,⟨Z1540,Z5868,Z1540,Z1540⟩,⟨(R Z2460 u44 44),Z6902,(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨(R u72 Z387 72),Z3495,(R (R (R Z7550 u44 44) u82 82) u108 108),(R u72 Z387 72)⟩,⟨Z1012,Z4732,Z1012,Z1012⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6238 u82 82),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2675,Z7036,Z2675,Z2675⟩⟩,⟨⟨Z560,Z3742,Z7755,Z560⟩,⟨Z1206,Z5141,Z1206,Z1206⟩,⟨(R (R Z1957 u104 104) u118 118),(R (R (R Z6602 u44 44) u104 104) u108 108),(R (R Z1957 u104 104) u118 118),(R (R Z1957 u104 104) u118 118)⟩,⟨(R u57 Z2926 57),(R (R Z7157 u44 44) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z702,Z4128,Z702,Z702⟩,⟨(R u27 Z1401 27),Z5410,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2311 101),Z6788,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3136 121),(R (R Z7272 u44 44) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3317,Z7449,(R u65 Z115 65)⟩,⟨Z826,Z4484,Z826,Z826⟩,⟨(R u27 Z1559 27),(R (R Z6002 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2541,Z6926,Z2541,Z2541⟩⟩,⟨⟨Z429,Z3570,Z7650,Z429⟩,⟨(R u85 Z1075 85),Z5005,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨Z1762,(R (R Z6322 u44 44) u108 108),Z1762,Z1762⟩,⟨Z2700,Z7072,Z2700,Z2700⟩⟩,⟨⟨Z603,Z3789,(R Z7783 u99 99),Z603⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5175,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2067 57),(R (R Z6652 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2946,Z7192,Z2946,Z2946⟩⟩,⟨⟨Z718,Z4196,Z718,Z718⟩,⟨(R Z1469 u21 21),Z5492,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2355 u38 38),Z6824,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3188,Z7303,Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z176,Z3380,Z7481,Z176⟩,⟨Z904,Z4556,Z904,Z904⟩,⟨(R u91 Z1597 91),(R (R Z6073 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6955 u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨Z484,Z3620,Z7676,Z484⟩,⟨(R u54 Z1114 54),Z5081,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1831,(R (R Z6468 u44 44) u108 108),Z1831,Z1831⟩,⟨(R u54 (R Z2778 u38 38) 54),Z7107,(R u54 (R Z2778 u38 38) 54),(R u54 (R Z2778 u38 38) 54)⟩⟩,⟨⟨Z644,Z3860,(R (R Z7822 u44 44) u108 108),Z644⟩,⟨(R Z1354 u82 82),Z5211,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨Z2148,Z6737,Z2148,Z2148⟩,⟨(R u121 Z2978 121),(R Z7210 u82 82),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z742,Z4272,Z742,Z742⟩,⟨Z1503,Z5584,Z1503,Z1503⟩,⟨Z2382,Z6846,Z2382,Z2382⟩,⟨Z3240,Z7341,Z3240,Z3240⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u56 Z3273 56),(R (R Z7378 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z784,Z4360,Z784,Z784⟩,⟨Z1528,Z5776,Z1528,Z1528⟩,⟨Z2434,Z6873,Z2434,Z2434⟩⟩,⟨⟨(R Z321 u8 8),Z3446,(R (R Z7534 u82 82) u99 99),(R Z321 u8 8)⟩,⟨Z992,Z4664,Z992,Z992⟩,⟨Z1646,Z6170,Z1646,Z1646⟩,⟨Z2656,(R (R (R Z7009 u44 44) u104 104) u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u27 Z518 27),Z3696,(R Z7736 u99 99),(R u27 Z518 27)⟩,⟨Z1181,Z5112,Z1181,Z1181⟩,⟨(R u101 Z1891 101),Z6556,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2869 56),(R Z7141 u99 99),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z684,Z4064,Z684,Z684⟩,⟨(R u91 Z1389 91),Z5374,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2220 u99 99) u108 108),(R Z6770 u99 99),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨Z3089,(R (R Z7257 u99 99) u104 104),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3297,(R Z7410 u82 82),(R u65 Z63 65)⟩,⟨Z810,Z4428,Z810,Z810⟩,⟨Z1544,Z5958,Z1544,Z1544⟩,⟨Z2471,(R Z6908 u99 99),Z2471,Z2471⟩⟩,⟨⟨(R u72 Z396 72),Z3510,(R Z7559 u82 82),(R u72 Z396 72)⟩,⟨Z1025,Z4914,Z1025,Z1025⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6258 u99 99),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2682,(R Z7044 u99 99),Z2682,Z2682⟩⟩,⟨⟨Z576,Z3747,Z7765,Z576⟩,⟨(R u56 Z1216 56),Z5151,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u37 Z1969 37),(R Z6610 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2932 121),Z7173,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z706,Z4144,Z706,Z706⟩,⟨(R u91 Z1421 91),Z5462,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2320 101),(R Z6795 u82 82),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3150 121),(R (R Z7277 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3337,(R (R (R Z7461 u44 44) u104 104) u108 108),(R u65 Z126 65)⟩,⟨(R Z852 u21 21),Z4504,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u27 Z1566 27),Z6021,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u54 Z2554 54),Z6936,(R u54 Z2554 54),(R u54 Z2554 54)⟩⟩,⟨⟨(R u65 Z443 65),Z3579,(R (R (R Z7660 u44 44) u104 104) u108 108),(R u65 Z443 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5062,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1787,(R (R Z6370 u82 82) u104 104),Z1787,Z1787⟩,⟨(R u101 Z2738 101),Z7077,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z613 u108 108),Z3813,(R (R (R Z7798 u44 44) u104 104) u108 108),(R Z613 u108 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5180,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2106 121),Z6713,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2950 57),Z7196,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z722,Z4216,Z722,Z722⟩,⟨Z1476,Z5497,Z1476,Z1476⟩,⟨Z2365,(R Z6830 u99 99),Z2365,Z2365⟩,⟨Z3200,(R (R Z7312 u82 82) u104 104),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3386,(R Z7502 u82 82),(R u72 Z185 72)⟩,⟨Z909,Z4572,Z909,Z909⟩,⟨Z1609,Z6078,Z1609,Z1609⟩,⟨Z2621,Z6976,Z2621,Z2621⟩⟩,⟨⟨Z489,Z3637,Z7691,Z489⟩,⟨(R u85 Z1129 85),Z5086,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1860,Z6494,Z1860,Z1860⟩,⟨(R u56 Z2813 56),Z7112,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R Z668 u69 69),Z3864,(R (R Z7829 u44 44) u108 108),(R Z668 u69 69)⟩,⟨(R Z1358 u82 82),Z5221,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2161,Z6742,Z2161,Z2161⟩,⟨(R u121 Z2982 121),(R Z7229 u99 99),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z753,Z4288,Z753,Z753⟩,⟨Z1507,Z5641,Z1507,Z1507⟩,⟨Z2389,(R Z6850 u99 99),Z2389,Z2389⟩,⟨Z3251,Z7349,Z3251,Z3251⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36844 ok36844)
