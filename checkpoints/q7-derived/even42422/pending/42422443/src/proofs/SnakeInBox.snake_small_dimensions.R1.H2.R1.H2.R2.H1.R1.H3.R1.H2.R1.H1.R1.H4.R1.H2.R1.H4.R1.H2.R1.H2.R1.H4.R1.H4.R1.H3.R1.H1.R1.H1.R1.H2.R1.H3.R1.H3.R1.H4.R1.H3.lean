import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s38040 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326241) (lf 9445795893325266255886) (lf 57349)) (node (lf 11208532131) (lf 1135014320561684532) (lf 11208532131) (lf 11208532131)) (node (lf 4362592315) (lf 1026913080728879144) (lf 4362592315) (lf 4362592315)) (node (lf 8121000009) (lf 891820490371940420) (lf 8121000009) (lf 8121000009))) (node (node (lf 1122313) (lf 3244381) (lf 8781388854094412939290) (lf 1122313)) (node (lf 828759099802173576) (lf 1117010364661170262) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 98531217821735768159698950) (lf 1144009971320029230) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17248919729) (lf 9445399573259522048008) (lf 17248919729) (lf 17248919729))) (node (node (lf 117110136283283) (lf 1026927927625547800) (lf 8781532974780047196196) (lf 117110136283283)) (node (lf 1581233) (lf 864774697781821464) (lf 1581233) (lf 1581233)) (node (lf 12618104419007622332438) (lf 135800021213210) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114833147) (lf 846758097832804364) (lf 17114833147) (lf 17114833147))) (node (node (lf 4093878299) (lf 954870334661230632) (lf 8191345257408394657840) (lf 4093878299)) (node (lf 16711688377) (lf 9150611967044938924060) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 792714906264010772) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023808577) (lf 1062971565098647564) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1138823) (lf 3424565) (lf 7305649324896429572116) (lf 1138823)) (node (lf 99517145063587) (lf 954868683447631936) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325179) (lf 783720899605282860) (lf 17114325179) (lf 17114325179)) (node (lf 15906726115) (lf 1153030364848906310) (lf 15906726115) (lf 15906726115))) (node (node (lf 11342651529) (lf 3342701) (lf 8781442897289941483546) (lf 11342651529)) (node (lf 103365905588388) (lf 1117018061242564708) (lf 103365905588388) (lf 103365905588388)) (node (lf 1925315) (lf 1135006070466150452) (lf 1925315) (lf 1925315)) (node (lf 2023603) (lf 8707601867903835865096) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 878307490923020316) (lf 9445804912619148918820) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 6346436651858344083484) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16644735128) (lf 999873890375589896) (lf 16644735128) (lf 16644735128)) (node (lf 68727329366109) (lf 1062934181702746124) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51131384569877) (lf 878300894926897196) (lf 9445624786226239815748) (lf 51131384569877)) (node (lf 1548349) (lf 7084333437505344225310) (lf 1548349) (lf 1548349)) (node (lf 1859683) (lf 990876586591281178) (lf 1859683) (lf 1859683)) (node (lf 141304224751809) (lf 8781316789903305113614) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 8707655917696434176020) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 116561319460936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728433) (lf 9150449846254446313516) (lf 141300197728433) (lf 141300197728433)) (node (lf 139104127639781) (lf 666607512983797768) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10671480967) (lf 3539321) (lf 8707854079378573721626) (lf 10671480967)) (node (lf 855780697969049742) (lf 1144052853146370172) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14295916691) (lf 9372062987713613070400) (lf 14295916691) (lf 14295916691)) (node (lf 7852564533) (lf 8707655911099364409352) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825410069) (lf 1144021518205829148) (lf 108864805060676) (lf 3825410069)) (node (lf 1515699) (lf 9297933718055750565916) (lf 1515699) (lf 1515699)) (node (lf 14967070875) (lf 108863664209932) (lf 14967070875) (lf 14967070875)) (node (lf 139104664527069) (lf 13288128524) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6375596047) (lf 1135001673426501676) (lf 8781650087062056714310) (lf 6375596047)) (node (lf 68723570810925) (lf 9371972897029367824414) (lf 68723570810925) (lf 68723570810925)) (node (lf 59930162274341) (lf 11811577904) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260681) (lf 8191093037137563779086) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617319431) (lf 3195211) (lf 8191345242015231868948) (lf 2617319431)) (node (lf 3288670247) (lf 116561319559252) (lf 3288670247) (lf 3288670247)) (node (lf 1613893) (lf 1144008871808598060) (lf 1613893) (lf 1613893)) (node (lf 110621361574202983892762670) (lf 6493893499862860808200) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14161240211) (lf 125353654517827) (lf 130852890460196) (lf 14161240211)) (node (lf 11879702701) (lf 756688306724732952) (lf 11879702701) (lf 11879702701)) (node (lf 14295916693) (lf 1144050653250650184) (lf 14295916693) (lf 14295916693)) (node (lf 2040055) (lf 8781641045777941495816) (lf 2040055) (lf 2040055))) (node (node (lf 87421711769747) (lf 1035935127282958366) (lf 130856782774366) (lf 87421711769747)) (node (lf 4362543157) (lf 9371810766343270563868) (lf 4362543157) (lf 4362543157)) (node (lf 139103053766869) (lf 12013649934) (lf 139103053766869) (lf 139103053766869)) (node (lf 115457138711704186634616894) (lf 1071960072789655564) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 4362330141) (lf 878304193998700596) (lf 4362330141) (lf 4362330141)) (node (lf 106115557138589) (lf 864783492264230952) (lf 106115557138589) (lf 106115557138589)) (node (lf 6912794663) (lf 15973376110) (lf 6912794663) (lf 6912794663)) (node (lf 3195157) (lf 8707655914397899292686) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155655) (lf 3227941) (lf 6493947549655459119124) (lf 155655)) (node (lf 29139809902627) (lf 878307492936286266) (lf 29139809902627) (lf 29139809902627)) (node (lf 4228341807) (lf 1144006672785342504) (lf 4228341807) (lf 4228341807)) (node (lf 1621361843396968520) (lf 999906875724562483) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 9740061028098481635332) (lf 3162463) (lf 107762474844186) (lf 9740061028098481635332)) (node (lf 26941055082509) (lf 125353654517856) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575395639430) (lf 8486529190285791756334) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1007733) (lf 8117261021547782684680) (lf 1007733) (lf 1007733))) (node (node (lf 99516071190661) (lf 1116999920173121560) (lf 8707755005684329529380) (lf 99516071190661)) (node (lf 417827) (lf 1134990677303361560) (lf 417827) (lf 417827)) (node (lf 14967038151) (lf 666607519627640840) (lf 14967038151) (lf 14967038151)) (node (lf 17114816747) (lf 999880487445102604) (lf 17114816747) (lf 17114816747))) (node (node (lf 51129237069845) (lf 1026913083346157608) (lf 8781650074967428808752) (lf 51129237069845)) (node (lf 9150449853405299277976) (lf 9372062967922403770396) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699612375) (lf 891794094777851924) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889394241) (lf 1153051255569743884) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1204363) (lf 3359031) (lf 96766955749396) (lf 1204363)) (node (lf 99517413531813) (lf 107215269396544) (lf 99517413531813) (lf 99517413531813)) (node (lf 9371810785588751483038) (lf 7084360466799689891884) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1126030764565946594) (lf 1112518865097424988) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 122891) (lf 3309935) (lf 8707709964190497603610) (lf 122891)) (node (lf 1433647) (lf 1144039659006836836) (lf 1433647) (lf 1433647)) (node (lf 128657491771530) (lf 1144016568389795898) (lf 128657491771530) (lf 128657491771530)) (node (lf 1859795) (lf 103363220307976) (lf 1859795) (lf 1859795))) (node (node (lf 84023517438318590189256710) (lf 954870333855924252) (lf 120958090969136) (lf 84023517438318590189256710)) (node (lf 101716973625493) (lf 756690504137375772) (lf 101716973625493) (lf 101716973625493)) (node (lf 8255152219) (lf 1153019920025387016) (lf 8255152219) (lf 8255152219)) (node (lf 114852675792889672121417788) (lf 792723697592205324) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121508719730843) (lf 878307491996762156) (lf 9445723865418042146884) (lf 121508719730843)) (node (lf 68723839311931) (lf 8486285987109820284958) (lf 68723839311931) (lf 68723839311931)) (node (lf 15772459235) (lf 792723697793630244) (lf 15772459235) (lf 15772459235)) (node (lf 3162371) (lf 6493947546356924235790) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 8707709960891962720276) (lf 4630683653)) (node (lf 6912548903) (lf 13087014984) (lf 6912548903) (lf 6912548903)) (node (lf 1153027620231151792) (lf 1026915279751938092) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16980484269) (lf 792708304429219848) (lf 16980484269) (lf 16980484269))) (node (node (lf 1450127) (lf 3391869) (lf 8781650062872800903194) (lf 1450127)) (node (lf 8781505959783715618958) (lf 6346382606463792283672) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132995625029) (lf 1144030862041055304) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114389) (lf 8117450172732132589576) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893321) (lf 810734803673841694) (lf 130855037943876) (lf 10268893321)) (node (lf 2023609) (lf 7084360458003596869660) (lf 2023609) (lf 2023609)) (node (lf 1810525) (lf 130853897093132) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 15972810764) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 105014032031887) (lf 878307492130979886) (lf 8707863122861712195676) (lf 105014032031887)) (node (lf 95509714830349899516968988) (lf 8412490009113151242280) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 134706081079493) (lf 13154803780) (lf 134706081079493) (lf 134706081079493)) (node (lf 3195149) (lf 96766553096206) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764852231) (lf 3342667) (lf 8707863083279293595668) (lf 4764852231)) (node (lf 2751766537) (lf 1117009265149542484) (lf 2751766537) (lf 2751766537)) (node (lf 11953940559313576148996) (lf 9298276000423524368428) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911023) (lf 8781289765007005958152) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190542357) (lf 878294296514854936) (lf 7305703376888051138596) (lf 46731190542357)) (node (lf 12953460911) (lf 9371702677753190219800) (lf 12953460911) (lf 12953460911)) (node (lf 16443482325) (lf 9298185950421209350228) (lf 16443482325) (lf 16443482325)) (node (lf 2039929) (lf 9445732839631948070920) (lf 2039929) (lf 2039929))) (node (node (lf 120409073885339) (lf 1144001176099864606) (lf 140753461313646) (lf 120409073885339)) (node (lf 4362543145) (lf 1035913683047874588) (lf 4362543145) (lf 4362543145)) (node (lf 138553297944788) (lf 882803942785318926) (lf 138553297944788) (lf 138553297944788)) (node (lf 140204578824415) (lf 1062957271447273484) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6510092319) (lf 107214463893556) (lf 6510092319) (lf 6510092319)) (node (lf 139101174472861) (lf 9150449844055423057960) (lf 139101174472861) (lf 139101174472861)) (node (lf 131407143297191) (lf 882803945067020336) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375385) (lf 8191237152325639897102) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 286739) (lf 3178801) (lf 8191048004439824875540) (lf 286739)) (node (lf 55528894341157) (lf 102263910301754) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341871) (lf 9371972902526925963304) (lf 8523341871) (lf 8523341871)) (node (lf 1621361843262521384) (lf 1153029265337278532) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 9740205152083657170950) (lf 3342687) (lf 129752707727386) (lf 9740205152083657170950)) (node (lf 59926672416781) (lf 136348770959456) (lf 59926672416781) (lf 59926672416781)) (node (lf 4899512329) (lf 837768493180338228) (lf 4899512329) (lf 4899512329)) (node (lf 2023669) (lf 9445426594857286320136) (lf 2023669) (lf 2023669))) (node (node (lf 117110136348821) (lf 756690508633669660) (lf 8707854084876131860516) (lf 117110136348821)) (node (lf 1466531) (lf 6198817663272125448220) (lf 1466531) (lf 1466531)) (node (lf 16711868629) (lf 9127223304) (lf 16711868629) (lf 16711868629)) (node (lf 16846119099) (lf 738675003700232204) (lf 16846119099) (lf 16846119099))) (node (node (lf 1946329101) (lf 1116985075893731368) (lf 8781532987974186729532) (lf 1946329101)) (node (lf 94905178124558541550665754) (lf 756691603649003550) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139652943790294) (lf 1112511163684077588) (lf 139652943790294) (lf 139652943790294)) (node (lf 14167680482238152835136) (lf 81373390077966) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 1597587) (lf 3522871) (lf 122055723565076) (lf 1597587)) (node (lf 125905424130181) (lf 1035935129564659776) (lf 125905424130181) (lf 125905424130181)) (node (lf 70922862567473) (lf 7084387488397454164012) (lf 70922862567473) (lf 70922862567473)) (node (lf 1639378441399517284) (lf 1112518865231642718) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1206980094170578948) (lf 3391859) (lf 8707745992987516633114) (lf 1206980094170578948)) (node (lf 61026184060943) (lf 1135033559263707238) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449862223) (lf 1135012667535720512) (lf 7449862223) (lf 7449862223)) (node (lf 8389599349) (lf 122054918258696) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671546515) (lf 1026927927893983260) (lf 140749300564016) (lf 10671546515)) (node (lf 134702322458773) (lf 8486258964412544385052) (lf 134702322458773) (lf 134702322458773)) (node (lf 6107586587) (lf 98417296834572) (lf 6107586587) (lf 6107586587)) (node (lf 141304224768189) (lf 990882084149297164) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 120958896808090) (lf 94567328907308) (lf 8781713136357328388164) (lf 120958896808090)) (node (lf 68723570860077) (lf 7822284265248361283614) (lf 68723570860077) (lf 68723570860077)) (node (lf 8634112179769926238370) (lf 990882084149420068) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3416479) (lf 8707556835206096961550) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 8191237155624174780436) (lf 13221568645)) (node (lf 11342766215) (lf 126456924258376) (lf 11342766215) (lf 11342766215)) (node (lf 565315) (lf 1144008871808401452) (lf 565315) (lf 565315)) (node (lf 61030076833839) (lf 990866690986311688) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1543675923) (lf 3359103) (lf 9445804907121590779930) (lf 1543675923)) (node (lf 35737416622125) (lf 9150287705672744402968) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327672045589) (lf 138546787385416) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980549813) (lf 9445615746041636225032) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416393353) (lf 954849991749959710) (lf 129755660517446) (lf 12416393353)) (node (lf 1564839) (lf 9297996768450533867548) (lf 1564839) (lf 1564839)) (node (lf 53332555767837) (lf 140754065293324) (lf 53332555767837) (lf 53332555767837)) (node (lf 9335178535360133824700) (lf 891809487940616204) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 122608365592719) (lf 95666840535086) (lf 9445795936206219739228) (lf 122608365592719)) (node (lf 139101174472891) (lf 9371720700947792756776) (lf 139101174472891) (lf 139101174472891)) (node (lf 1099008066820260036) (lf 14765416540) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3326221) (lf 120955809267726) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10134560903) (lf 3490133) (lf 9445795896623801139220) (lf 10134560903)) (node (lf 92919941079177) (lf 1144030862913814612) (lf 92919941079177) (lf 92919941079177)) (node (lf 125357547602052) (lf 864786790799114286) (lf 125357547602052) (lf 125357547602052)) (node (lf 140203773485231) (lf 6493920521460625080328) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 83418980732527781374738436) (lf 83572212432920) (lf 8781442902787499622436) (lf 83418980732527781374738436)) (node (lf 11879686313) (lf 8412490000317058220056) (lf 11879686313) (lf 11879686313)) (node (lf 16443416725) (lf 1135033558256894048) (lf 16443416725) (lf 16443416725)) (node (lf 17249018041) (lf 9529573388) (lf 17249018041) (lf 17249018041))) (node (node (lf 6862900449933387776138) (lf 810740301231980584) (lf 8117450194722365145136) (lf 6862900449933387776138)) (node (lf 8120639529) (lf 8412670146501176623132) (lf 8120639529) (lf 8120639529)) (node (lf 138553297895580) (lf 1062927585371848718) (lf 138553297895580) (lf 138553297895580)) (node (lf 9445881521099733975230) (lf 999907975236206604) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6510092313) (lf 107214464090164) (lf 6510092313) (lf 6510092313)) (node (lf 139100905906333) (lf 1026913080728682536) (lf 139100905906333) (lf 139100905906333)) (node (lf 1108016365720617126) (lf 990888683031461936) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3244315) (lf 8191246159524894654478) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 90169885884436) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 1135009370007896122) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575583) (lf 9298275998224501112872) (lf 12953575583) (lf 12953575583)) (node (lf 8255283307) (lf 999907975236206643) (lf 8255283307) (lf 8255283307))) (node (node (lf 92919001325703) (lf 3178861) (lf 7305703371390492999706) (lf 92919001325703)) (node (lf 59927477723149) (lf 139647305891936) (lf 59927477723149) (lf 59927477723149)) (node (lf 647179) (lf 98962489540660) (lf 647179) (lf 647179)) (node (lf 2007219) (lf 7231862342004387381256) (lf 2007219) (lf 2007219))) (node (node (lf 7822230220957885309074) (lf 783712106397941788) (lf 8781650068370359042084) (lf 7822230220957885309074)) (node (lf 64325255864341) (lf 711654509474201628) (lf 64325255864341) (lf 64325255864341)) (node (lf 16644751572) (lf 882803942382665736) (lf 16644751572) (lf 16644751572)) (node (lf 68727732019293) (lf 882790193923571724) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6241361933) (lf 1144006673658003496) (lf 8117459212916736180292) (lf 6241361933)) (node (lf 1126004373065261234) (lf 7895981169550786134046) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 70925010329693) (lf 738675004706947098) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304359002305) (lf 7305577264003856629774) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 872488965) (lf 3522875) (lf 7231916391796985692180) (lf 872488965)) (node (lf 6641602578041397330052) (lf 1135014321366990912) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 96718788228421268288241712) (lf 864785691287486508) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1639378441399468076) (lf 1071986465699643500) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1171471) (lf 3408249) (lf 8707755000186771390490) (lf 1171471)) (node (lf 11142328850567662002214) (lf 1135043454868357240) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5704933395) (lf 1116998268757999680) (lf 5704933395) (lf 5704933395)) (node (lf 8389566565) (lf 7231916385199915925512) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253401) (lf 1116999920441557020) (lf 122058407919676) (lf 1253401)) (node (lf 9002839869819446395028) (lf 774704902646890524) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16846135515) (lf 96765009592332) (lf 16846135515) (lf 16846135515)) (node (lf 141304224719069) (lf 1153011673150554124) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6375596059) (lf 1035922481624170540) (lf 8707854103567829532742) (lf 6375596059)) (node (lf 35738221912093) (lf 8412670147600688250910) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315693637) (lf 1062939679261089828) (lf 7315693637) (lf 7315693637)) (node (lf 3383707) (lf 6493992582353198022670) (lf 3383707) (lf 3383707)))) (node (node (node (lf 882795696851320965) (lf 3227975) (lf 8117459186528457113620) (lf 882795696851320965)) (node (lf 15503515783) (lf 138551552344136) (lf 15503515783) (lf 15503515783)) (node (lf 1614019) (lf 9371909854331165917228) (lf 1614019) (lf 1614019)) (node (lf 13503584176538450182222) (lf 1152996279987568648) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 5570256915) (lf 3506559) (lf 108862657576996) (lf 5570256915)) (node (lf 1369121227842879528) (lf 6346436649659320827928) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12544308434414017740820) (lf 1144039658134208584) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 991351) (lf 8781541966586139164680) (lf 991351) (lf 991351))) (node (node (lf 85231410240267290920763402) (lf 107212987695134) (lf 129757136912476) (lf 85231410240267290920763402)) (node (lf 2023591) (lf 8412580074508629049372) (lf 2023591) (lf 2023591)) (node (lf 12839366271999406669852) (lf 693632415926796302) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70927023595583) (lf 1071953475719790604) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 999903581552459918) (lf 1035923581135798318) (lf 9445804944504986124382) (lf 999903581552459918)) (node (lf 103916399599773) (lf 8486285992607378423848) (lf 103916399599773) (lf 103916399599773)) (node (lf 9003074083391570215076) (lf 15839158380) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260687) (lf 140747018862606) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 7231862351899992031258) (lf 11208351879)) (node (lf 6789194545579406164104) (lf 1026938372113596502) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 98531217821735768226848834) (lf 95663954657326) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040960177) (lf 8117233999950018412552) (lf 16040960177) (lf 16040960177))) (node (node (lf 86321931657363) (lf 963853892469833752) (lf 7305793448880598712356) (lf 86321931657363)) (node (lf 1450157) (lf 8412499007516312977432) (lf 1450157) (lf 1450157)) (node (lf 9003002017000365523092) (lf 1144052852273938528) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615723) (lf 693635708220506124) (lf 8389615723) (lf 8389615723))) (node (node (lf 8043618172539877081226) (lf 878307491728326696) (lf 8117459201921619902512) (lf 8043618172539877081226)) (node (lf 12416622745) (lf 1026906483659112476) (lf 12416622745) (lf 12416622745)) (node (lf 53332690001951) (lf 9932529684) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023841401) (lf 999920069864292364) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1297089473536049180) (lf 1035935128759353396) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 9298023808194401632412) (lf 1144006672785145896) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6913040425) (lf 1071953475719815216) (lf 6913040425) (lf 6913040425)) (node (lf 3178785) (lf 8781641049076476379150) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 90117) (lf 3391779) (lf 9445804900524521013262) (lf 90117)) (node (lf 15235063971) (lf 1144013270727770164) (lf 15235063971) (lf 15235063971)) (node (lf 4362592303) (lf 1035920280117837864) (lf 4362592303) (lf 4362592303)) (node (lf 8120999977) (lf 891820486345408580) (lf 8120999977) (lf 8120999977))) (node (node (lf 40133852209159) (lf 3277149) (lf 9445471640749164757018) (lf 40133852209159)) (node (lf 828759099802157192) (lf 1135024763170685014) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 126458200121538) (lf 1026916379263762478) (lf 126458200121538) (lf 126458200121538)) (node (lf 1941681) (lf 84671522357256) (lf 1941681) (lf 1941681))) (node (node (lf 86321931657349) (lf 1035911486507892760) (lf 9445615761434799013924) (lf 86321931657349)) (node (lf 1466419) (lf 83569326751768) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248573974) (lf 98415417589768) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599019) (lf 882786895388639244) (lf 16980599019) (lf 16980599019))) (node (node (lf 6241361947) (lf 963862688562855976) (lf 8707854091473201627184) (lf 6241361947)) (node (lf 12416524441) (lf 9298185919634883772444) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424664186910) (lf 1112485874916261908) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 70927023611969) (lf 1071978764487606284) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1204359) (lf 3473717) (lf 8117306064141126238228) (lf 1204359)) (node (lf 125905424130211) (lf 954870336271843392) (lf 125905424130211) (lf 125905424130211)) (node (lf 12819226783) (lf 8486285994806401679404) (lf 12819226783) (lf 12819226783)) (node (lf 16846266603) (lf 999920075568562268) (lf 16846266603) (lf 16846266603))) (node (node (lf 756688309476966532) (lf 3162479) (lf 7231970438291049119770) (lf 756688309476966532)) (node (lf 129754184655012) (lf 1117018065000661092) (lf 129754184655012) (lf 129754184655012)) (node (lf 1925339) (lf 1144013269855109172) (lf 1925339) (lf 1925339)) (node (lf 2056419) (lf 8781388844198808289288) (lf 2056419) (lf 2056419))) (node (node (lf 2080579607) (lf 85771235688476) (lf 103365904662576) (lf 2080579607)) (node (lf 93091568007182266614972436) (lf 6420223628153316507676) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1794139) (lf 1062947927477813256) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 1071941381091704844) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384569869) (lf 837764098019508268) (lf 8191345268403510935620) (lf 51131384569869)) (node (lf 35738222026805) (lf 783713201413275678) (lf 35738222026805) (lf 35738222026805)) (node (lf 6913040483) (lf 999883785980239898) (lf 6913040483) (lf 6913040483)) (node (lf 17249050817) (lf 9445399576558056931342) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 8781442893991406600212) (lf 2483134469)) (node (lf 8412526040113757855876) (lf 117657073008712) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 869299194305118384) (lf 9298023798844391161900) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 139104127639725) (lf 693629111150673928) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11745353871) (lf 3187075) (lf 8781641055673546145818) (lf 11745353871)) (node (lf 1071961176731410598) (lf 1144052856904466556) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430134419) (lf 9372081002112122585152) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 8781442887394336833544) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825410057) (lf 756691608145297438) (lf 120959433146436) (lf 3825410057)) (node (lf 1564857) (lf 9371720694350722990108) (lf 1564857) (lf 1564857)) (node (lf 14698569883) (lf 120958292295692) (lf 14698569883) (lf 14698569883)) (node (lf 139104664527037) (lf 14764703756) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6375858207) (lf 1135014320024813612) (lf 8781713137456840015942) (lf 6375858207)) (node (lf 68723570745373) (lf 7084324435803647606824) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307497681093) (lf 12013928496) (lf 130307497681093) (lf 130307497681093)) (node (lf 3293449) (lf 8707601871202370748430) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3244363) (lf 8707854076080038838292) (lf 4764803079)) (node (lf 2751782921) (lf 1026937272601968724) (lf 2751782921) (lf 2751782921)) (node (lf 55531042054213) (lf 8486529189186280128556) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040943847) (lf 7305550239107557474312) (lf 16040943847) (lf 16040943847))) (node (node (lf 7748434236364146507923) (lf 702645114081869848) (lf 140748495257636) (lf 7748434236364146507923)) (node (lf 106114751783081) (lf 8412471985918548705304) (lf 106114751783081) (lf 106114751783081)) (node (lf 121510330785989) (lf 1144052852273938504) (lf 121510330785989) (lf 121510330785989)) (node (lf 2089207) (lf 9445723832432693313544) (lf 2089207) (lf 2089207))) (node (node (lf 102815008792731) (lf 1116979578335592478) (lf 140752387571806) (lf 102815008792731)) (node (lf 3825639465) (lf 954848888547246108) (lf 3825639465) (lf 3825639465)) (node (lf 121510733455517) (lf 9530433550) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304358985951) (lf 891820483057057804) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 6509813789) (lf 864790093830291508) (lf 6509813789) (lf 6509813789)) (node (lf 139101174472885) (lf 864783493874843688) (lf 139101174472885) (lf 139101174472885)) (node (lf 61029808365639) (lf 17180917811) (lf 61029808365639) (lf 61029808365639)) (node (lf 3227925) (lf 8781442890692871716878) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286727) (lf 3309861) (lf 6936669407425293664276) (lf 286727)) (node (lf 29140078370853) (lf 102263910105146) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228341791) (lf 8486529186987256873000) (lf 4228341791) (lf 4228341791)) (node (lf 1621361843396968488) (lf 999906877402497092) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 9740205143286557491204) (lf 3211615) (lf 108861986488346) (lf 9740205143286557491204)) (node (lf 59926672416805) (lf 125357412614240) (lf 59926672416805) (lf 59926672416805)) (node (lf 4899528773) (lf 9150611976940543574062) (lf 4899528773) (lf 4899528773)) (node (lf 1007699) (lf 8191047997842755108872) (lf 1007699) (lf 1007699))) (node (node (lf 117110136316053) (lf 1134990678310223896) (lf 8781541981979301953572) (lf 117110136316053)) (node (lf 417811) (lf 1143997876692320280) (lf 417811) (lf 417811)) (node (lf 14967038103) (lf 693629112828510216) (lf 14967038103) (lf 14967038103)) (node (lf 17114816731) (lf 1062930883167813644) (lf 17114816731) (lf 17114816731))) (node (node (lf 33537051025421) (lf 1026927928699289640) (lf 8781713125362212110384) (lf 33537051025421)) (node (lf 1531963) (lf 9372080982320913285148) (lf 1531963) (lf 1531963)) (node (lf 122610245099679) (lf 990873288056397844) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926620958785) (lf 1153052355081388044) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1335435) (lf 3408183) (lf 107762072190996) (lf 1335435)) (node (lf 95119098552453) (lf 1026926277485690944) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 810742497369554988) (lf 1581121) (lf 1581121)) (node (lf 1941613) (lf 1071977669606621276) (lf 1941613) (lf 1941613))) (node (node (lf 221195) (lf 3342703) (lf 8781496940485470027802) (lf 221195)) (node (lf 61026184060967) (lf 1144039662764933220) (lf 61026184060967) (lf 61026184060967)) (node (lf 6375989319) (lf 1135009369001033786) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 107761266884616) (lf 1859763) (lf 1859763))) (node (node (lf 10268893331) (lf 85771235885084) (lf 122057602613296) (lf 10268893331)) (node (lf 103915996881045) (lf 7822176177757792567324) (lf 103915996881045) (lf 103915996881045)) (node (lf 6241869851) (lf 1153057303420731400) (lf 6241869851) (lf 6241869851)) (node (lf 114852565098911132447113276) (lf 846766893925957644) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121508719730837) (lf 107213927022636) (lf 8707863109667572662340) (lf 121508719730837)) (node (lf 33539064504365) (lf 810734800788160542) (lf 33539064504365) (lf 33539064504365)) (node (lf 15369789603) (lf 882803944261713956) (lf 15369789603) (lf 15369789603)) (node (lf 3227907) (lf 7231817309306648477710) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 8781496937186935144468) (lf 4630814725)) (node (lf 3154436131) (lf 125353654517832) (lf 3154436131) (lf 3154436131)) (node (lf 1153027620231119024) (lf 1035922479140896812) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 139104127590573) (lf 846751500762972168) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1450121) (lf 3416479) (lf 9445732849527552720922) (lf 1450121)) (node (lf 1071961176664227982) (lf 7084252369413516525592) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 46734814781461) (lf 1144031961552699464) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114357) (lf 8191237149027105013768) (lf 16712114357) (lf 16712114357))) (node (node (lf 101715094446217) (lf 864777999202385950) (lf 140750642741316) (lf 101715094446217)) (node (lf 1564851) (lf 810733701276532764) (lf 1564851) (lf 1564851)) (node (lf 68725987057755) (lf 135805658841100) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131196) (lf 17180917772) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 122606218076303) (lf 95666840338478) (lf 8781650099156684619868) (lf 122606218076303)) (node (lf 106115557187765) (lf 8486276985408123666472) (lf 106115557187765) (lf 106115557187765)) (node (lf 134706081079461) (lf 13288128563) (lf 134706081079461) (lf 134706081079461)) (node (lf 3244301) (lf 103363622961166) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764917767) (lf 3342675) (lf 8781650059574266019860) (lf 4764917767)) (node (lf 3825606697) (lf 1117009268907638868) (lf 3825606697) (lf 3825606697)) (node (lf 11953940565910645915652) (lf 9372062976718496792620) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 17114718383) (lf 5682263782215928414216) (lf 17114718383) (lf 17114718383))) (node (node (lf 46732801155093) (lf 774702708119928856) (lf 8117360116132747804708) (lf 46732801155093)) (node (lf 12953460911) (lf 7084324427007554584600) (lf 12953460911) (lf 12953460911)) (node (lf 14832803989) (lf 9298276022413756923988) (lf 14832803989) (lf 14832803989)) (node (lf 13872528070710259515448) (lf 8781713103371979554824) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 120407194820755) (lf 1144021518340046878) (lf 7231970450385677025328) (lf 120407194820755)) (node (lf 4362543129) (lf 1116978477548503068) (lf 4362543129) (lf 4362543129)) (node (lf 121510666338460) (lf 891811142040076302) (lf 121510666338460) (lf 121510666338460)) (node (lf 140203773386943) (lf 1071964470836232204) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4362313753) (lf 954870335466537012) (lf 4362313753) (lf 4362313753)) (node (lf 103915996946589) (lf 9298023796645367906344) (lf 103915996946589) (lf 103915996946589)) (node (lf 1108016365720846534) (lf 891809487940640816) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3408153) (lf 8707745986390446866446) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 548883) (lf 3211569) (lf 8707556838504631844884) (lf 548883)) (node (lf 88253503491431971867082756) (lf 107214866743354) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341855) (lf 9150620980841263448104) (lf 8523341855) (lf 8523341855)) (node (lf 1925227) (lf 1153057307447263300) (lf 1925227) (lf 1925227))) (node (node (lf 9740205152083657170948) (lf 3514795) (lf 130852219371546) (lf 9740205152083657170948)) (node (lf 33538124849165) (lf 136352529055840) (lf 33538124849165) (lf 33538124849165)) (node (lf 1477220814650114056) (lf 9297996781644673400884) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2056437) (lf 90169080578056) (lf 2056437) (lf 2056437))) (node (node (lf 117110136283269) (lf 878294296783290396) (lf 8781641061171104284708) (lf 117110136283269)) (node (lf 1466515) (lf 7084261378811794538524) (lf 1466515) (lf 1466515)) (node (lf 14430150809) (lf 12013600776) (lf 14430150809) (lf 14430150809)) (node (lf 9372081034554964132026) (lf 10334978060) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 4093878293) (lf 1116999921246863400) (lf 9445615774628938547260) (lf 4093878293)) (node (lf 105016045559963) (lf 756691605259616286) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610177982622) (lf 1062947928283119636) (lf 122610177982622) (lf 122610177982622)) (node (lf 14167680481138641207360) (lf 6493920524759159963662) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 1597603) (lf 3359035) (lf 129752305074196) (lf 1597603)) (node (lf 99517413499013) (lf 1116998270033264704) (lf 99517413499013) (lf 99517413499013)) (node (lf 8657575997) (lf 837764093523214380) (lf 8657575997) (lf 8657575997)) (node (lf 1639370194860933164) (lf 1071978765091717214) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1206988890263601156) (lf 3506547) (lf 8781532969282489057306) (lf 1206988890263601156)) (node (lf 61026049777679) (lf 1135033563021803622) (lf 61026049777679) (lf 61026049777679)) (node (lf 6375989263) (lf 1144019866924679232) (lf 6375989263) (lf 6375989263)) (node (lf 8121131109) (lf 129751499767816) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642899) (lf 1035913685531148316) (lf 107764756545596) (lf 14429642899)) (node (lf 6936804533563976614036) (lf 9150341751067296202780) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8255135771) (lf 1466380) (lf 8255135771) (lf 8255135771)) (node (lf 139105067180253) (lf 999889283538255884) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 120958896808084) (lf 107213927219244) (lf 9445795923012080205892) (lf 120958896808084)) (node (lf 35738221977645) (lf 864777996316704798) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876069) (lf 990882085961695268) (lf 1876069) (lf 1876069)) (node (lf 3449251) (lf 8781343811501069385742) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 8707745989688981749780) (lf 11074183301)) (node (lf 15503532199) (lf 136348770959432) (lf 15503532199) (lf 15503532199)) (node (lf 581699) (lf 954857685445673004) (lf 581699) (lf 581699)) (node (lf 69826438324271) (lf 999873890375270408) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1812111379) (lf 3383707) (lf 96768029491236) (lf 1812111379)) (node (lf 35737416622121) (lf 6346391613663047041048) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327135043605) (lf 139646433230920) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547861) (lf 8117459179931387346952) (lf 16443547861) (lf 16443547861))) (node (node (lf 828746454143238280) (lf 954870333990141982) (lf 130855172161606) (lf 828746454143238280)) (node (lf 1564823) (lf 864776895194464284) (lf 1564823) (lf 1564823)) (node (lf 68725987057693) (lf 806225706689396750) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872510601273245884) (lf 990888681219162124) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 855771350710796430) (lf 107214061436974) (lf 9445804943405474496604) (lf 855771350710796430)) (node (lf 103916399665325) (lf 7084333443002902364200) (lf 103916399665325) (lf 103916399665325)) (node (lf 1099008066820260004) (lf 14764925020) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3162383) (lf 122055320911886) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208302727) (lf 3359063) (lf 9445804903823055896596) (lf 11208302727)) (node (lf 101716705222821) (lf 1144030866671910996) (lf 101716705222821) (lf 101716705222821)) (node (lf 1026937276495052932) (lf 7822284274044454305838) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1144045712696983726) (lf 6936642379230459625480) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 83418980840616371656237074) (lf 107212584845336) (lf 7231970443788607258660) (lf 83418980840616371656237074)) (node (lf 11879686313) (lf 9150359763266782461976) (lf 11879686313) (lf 11879686313)) (node (lf 134705007206597) (lf 1144040757645852768) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153058410315284664) (lf 792711602964119564) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8043492070650799079562) (lf 878300894658461736) (lf 8191237171017337569328) (lf 8043492070650799079562)) (node (lf 8120639513) (lf 9150539909450900865052) (lf 8120639513) (lf 8120639513)) (node (lf 1826911) (lf 1112518859862933518) (lf 1826911) (lf 1826911)) (node (lf 9445881518900173848766) (lf 1062958370958917644) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1297071879068287000) (lf 1026919680415924276) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 7084401006900703232156) (lf 1035920280117641256) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9076870067985174806694) (lf 1112510066051481648) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277083) (lf 8707754993589701623822) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204357) (lf 3326257) (lf 6493992585651732906004) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 1144021520219095098) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114341567) (lf 9372062974519473537064) (lf 17114341567) (lf 17114341567)) (node (lf 7449960547) (lf 1062958375723958342) (lf 7449960547) (lf 7449960547))) (node (node (lf 10268778629) (lf 3195245) (lf 8117360110635189665818) (lf 10268778629)) (node (lf 103915728511141) (lf 139651063988320) (lf 103915728511141) (lf 103915728511141)) (node (lf 876635) (lf 1144013269854912564) (lf 876635) (lf 876635)) (node (lf 2056439) (lf 7305649318299359805448) (lf 2056439) (lf 2056439))) (node (node (lf 7822230218758660702340) (lf 837755301926486044) (lf 9445732855025110859812) (lf 7822230218758660702340)) (node (lf 33538661720085) (lf 8412426952121298173980) (lf 33538661720085) (lf 33538661720085)) (node (lf 14363033752) (lf 891787497708085256) (lf 14363033752) (lf 14363033752)) (node (lf 70926889492573) (lf 891797393312530444) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6241624093) (lf 1144021519011135528) (lf 8191246189211708604484) (lf 6241624093)) (node (lf 9224227824150620029082) (lf 774706003769131038) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338141) (lf 10335182874) (lf 6510338141) (lf 6510338141)) (node (lf 17249067257) (lf 8117234003248553295886) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1409359877) (lf 3309885) (lf 7305703368091958116372) (lf 1409359877)) (node (lf 8412526040113757855906) (lf 1144019867797536832) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691421873) (lf 864785692898099244) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906726117) (lf 1112519965682810988) (lf 15906726117) (lf 15906726117))) (node (node (lf 9961593097067773902854) (lf 3424633) (lf 8781541976481743814682) (lf 9961593097067773902854)) (node (lf 11142328850567594819598) (lf 1135043458626453624) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6107619411) (lf 1135012667535917120) (lf 6107619411) (lf 6107619411)) (node (lf 8389566549) (lf 7305703361494888349704) (lf 8389566549) (lf 8389566549))) (node (node (lf 1677910037) (lf 1134992877333479452) (lf 129754989428796) (lf 1677910037)) (node (lf 9002857884217955877012) (lf 7822194192156302082076) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853147) (lf 107756703342604) (lf 14832853147) (lf 14832853147)) (node (lf 141304224653533) (lf 11811553292) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 2080563215) (lf 1035935128222482476) (lf 8781641079862801956934) (lf 2080563215)) (node (lf 68723839311917) (lf 1026907583170740254) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315693605) (lf 1062947929356861476) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 7231862345302922264590) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3293511) (lf 8707754996888236507156) (lf 1105927)) (node (lf 8486285992611741450374) (lf 139647305891912) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630403) (lf 1026915279752134700) (lf 1630403) (lf 1630403)) (node (lf 13503516619794991923246) (lf 5460875831733246869512) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10134659219) (lf 3539327) (lf 120957285662756) (lf 10134659219)) (node (lf 1369129474381430828) (lf 6420223625954293252120) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12544308438262509764628) (lf 1117019159478976584) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1040503) (lf 9445624753240890982408) (lf 1040503) (lf 1040503))) (node (node (lf 85232590831888008332066826) (lf 1026907585788018718) (lf 130856648556636) (lf 85232590831888008332066826)) (node (lf 2023575) (lf 8486367050803601473564) (lf 2023575) (lf 2023575)) (node (lf 12839492374438441861148) (lf 738668407637180430) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 69826438225983) (lf 882808885621522444) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 999903581552427150) (lf 1116999921649516590) (lf 9445804952201567518828) (lf 999903581552427150)) (node (lf 139100906021037) (lf 9150368779262130241576) (lf 139100906021037) (lf 139100906021037)) (node (lf 1099008066820014244) (lf 15838666860) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3293455) (lf 7231916388498450808846) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13355835527) (lf 3539287) (lf 8117306067439661121562) (lf 13355835527)) (node (lf 828759099802173604) (lf 1026938375871692886) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 98530627489893313900199942) (lf 1026916379263565870) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2105583) (lf 8191020976244990836744) (lf 2105583) (lf 2105583))) (node (node (lf 99516071190675) (lf 83572212629528) (lf 8117450188125295378468) (lf 99516071190675)) (node (lf 12953460905) (lf 8486285983811285401624) (lf 12953460905) (lf 12953460905)) (node (lf 1761367) (lf 9150621013826612281444) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 738671705165299724) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 92368305455144) (lf 8191246178216592326704) (lf 1286173)) (node (lf 16711622837) (lf 1116978477548699676) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701855) (lf 12013699092) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841377) (lf 1062970465587003404) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1297089473536032792) (lf 1116991672963498036) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 9298010295745849426076) (lf 954855486422417448) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8121016393) (lf 1071955129416925232) (lf 8121016393) (lf 8121016393)) (node (lf 3211553) (lf 8707863079980758712334) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 6051225691885624573972) (lf 155653)) (node (lf 1017911383462019235) (lf 1144021519816441908) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4362592287) (lf 1116985074618466344) (lf 4362592287) (lf 4362592287)) (node (lf 6778593321) (lf 990899676335603763) (lf 6778593321) (lf 6778593321))) (node (node (lf 40134925950983) (lf 3293533) (lf 96767358402586) (lf 40134925950983)) (node (lf 1417261) (lf 1144031962425442390) (lf 1417261) (lf 1417261)) (node (lf 117661100425350) (lf 1035923578652721198) (lf 117661100425350) (lf 117661100425350)) (node (lf 2105521) (lf 6493947543058389352456) (lf 2105521) (lf 2105521))) (node (node (lf 99516339658901) (lf 1035935126880305176) (lf 8117459195324550135844) (lf 99516339658901)) (node (lf 434227) (lf 1143997876692123672) (lf 434227) (lf 434227)) (node (lf 14967038163) (lf 135798812934152) (lf 14967038163) (lf 14967038163)) (node (lf 16980599003) (lf 891794094777597964) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944730714125) (lf 92368305651752) (lf 8781641067768174051376) (lf 15944730714125)) (node (lf 16711622825) (lf 9150620974244193681436) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664121374) (lf 882786895388893204) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889590881) (lf 1153043558988234764) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1335431) (lf 3506485) (lf 8191093040436098662420) (lf 1335431)) (node (lf 99517413499043) (lf 963875882702389312) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325167) (lf 9150368781461153497132) (lf 17114325167) (lf 17114325167)) (node (lf 16040943843) (lf 1112511168515915868) (lf 16040943843) (lf 16040943843))) (node (node (lf 1138699) (lf 3211631) (lf 8117414153830718210074) (lf 1138699)) (node (lf 129754989985965) (lf 1135032459752079460) (lf 129754989985965) (lf 129754989985965)) (node (lf 1794187) (lf 864793389479493690) (lf 1794187) (lf 1794187)) (node (lf 2056403) (lf 9445471630853560107016) (lf 2056403) (lf 2056403))) (node (node (lf 5838675991) (lf 107212853280796) (lf 107763951239216) (lf 5838675991)) (node (lf 103916265447589) (lf 6641584557038233780252) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376104027) (lf 1071955126732570632) (lf 6376104027) (lf 6376104027)) (node (lf 114852675792889672658419772) (lf 1153006175592333324) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914386186389) (lf 878304193461829676) (lf 8707854102468317904964) (lf 103914386186389)) (node (lf 35738222026797) (lf 783713203023888414) (lf 35738222026797) (lf 35738222026797)) (node (lf 7181475939) (lf 11006271524) (lf 7181475939) (lf 7181475939)) (node (lf 17249018049) (lf 6051225688587089690638) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 7231970434992514236436) (lf 4630618117)) (node (lf 1368103) (lf 117660831105096) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545776) (lf 9371810775139363586092) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16980484325) (lf 738665108095467528) (lf 16980484325) (lf 16980484325))) (node (node (lf 783713206178758790) (lf 3219847) (lf 9445723842328297963546) (lf 783713206178758790)) (node (lf 1071953480082833550) (lf 5829873772398985314328) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8043744303020015894674) (lf 116554675683400) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980582645) (lf 8117414143935113560072) (lf 16980582645) (lf 16980582645))) (node (node (lf 10330428896601853558792) (lf 774706006654812190) (lf 122058944790596) (lf 10330428896601853558792)) (node (lf 1515687) (lf 783712103512260636) (lf 1515687) (lf 1515687)) (node (lf 16846119067) (lf 135804450734092) (lf 16846119067) (lf 16846119067)) (node (lf 139104664395965) (lf 14898937868) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 52228882915343) (lf 1144008872681259052) (lf 9445795924111591833670) (lf 52228882915343)) (node (lf 95507501207548606221221916) (lf 774711499716657192) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 130307497681061) (lf 12616958003) (lf 130307497681061) (lf 130307497681061)) (node (lf 3326217) (lf 8781388847497343172622) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543626759) (lf 3260747) (lf 8781641052375011262484) (lf 1543626759)) (node (lf 26940786647049) (lf 1035944471856726100) (lf 26940786647049) (lf 26940786647049)) (node (lf 11953940565910847266882) (lf 9150611975841031946284) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 17114718443) (lf 8190993954647226564616) (lf 17114718443) (lf 17114718443))) (node (node (lf 1220629) (lf 711652313336627224) (lf 6936768495413189017636) (lf 1220629)) (node (lf 11879702697) (lf 9150341748868272947224) (lf 11879702697) (lf 11879702697)) (node (lf 121510330785941) (lf 1026937269984690260) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023655) (lf 8707863076682223829000) (lf 2023655) (lf 2023655))) (node (node (lf 120407194837147) (lf 1116999920575774750) (lf 130857722298476) (lf 120407194837147)) (node (lf 3825639449) (lf 85768350007324) (lf 3825639449) (lf 3825639449)) (node (lf 139103053766813) (lf 1112485874513608718) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304358887647) (lf 990899676335603724) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 4362330137) (lf 878307492533633076) (lf 4362330137) (lf 4362330137)) (node (lf 106115557073053) (lf 8412580081105698816040) (lf 106115557073053) (lf 106115557073053)) (node (lf 131407143526599) (lf 17181335680) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277077) (lf 7231970431693979353102) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548871) (lf 3440943) (lf 7231817312605183361044) (lf 548871)) (node (lf 55528357437477) (lf 107214866546746) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341883) (lf 9150611973642008690728) (lf 8523341883) (lf 8523341883)) (node (lf 1621351947657871400) (lf 1071964475467087940) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 9740205152082650513412) (lf 3277151) (lf 120956614574106) (lf 9740205152082650513412)) (node (lf 33538393350157) (lf 126453166162016) (lf 33538393350157) (lf 33538393350157)) (node (lf 40136939708425) (lf 9150620984139798331438) (lf 40136939708425) (lf 40136939708425)) (node (lf 1007667) (lf 8707556831907562078216) (lf 1007667) (lf 1007667))) (node (node (lf 99516339626117) (lf 1143997877564981272) (lf 9445624768634053771300) (lf 99516339626117)) (node (lf 1482931) (lf 9150611964845915668504) (lf 1482931) (lf 1482931)) (node (lf 14430036119) (lf 1112473779482869768) (lf 14430036119) (lf 14430036119)) (node (lf 17114816699) (lf 1071938082556772364) (lf 17114816699) (lf 17114816699))) (node (node (lf 51129237069837) (lf 1035920282600914984) (lf 7305793462074738245692) (lf 51129237069837)) (node (lf 67624059232283) (lf 6420223629252828135454) (lf 67624059232283) (lf 67624059232283)) (node (lf 140202699612319) (lf 1112510064172433428) (lf 140202699612319) (lf 140202699612319)) (node (lf 14167680482238421467232) (lf 5682263785514463297550) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 1597579) (lf 3424567) (lf 108861583835156) (lf 1597579)) (node (lf 125905692598437) (lf 1026927930309902400) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592305) (lf 8412526040109193527340) (lf 4362592305) (lf 4362592305)) (node (lf 68726792478821) (lf 1112519964609069148) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1171595) (lf 3482023) (lf 8117450182627737239578) (lf 1171595)) (node (lf 34637904994319) (lf 1117019160754192486) (lf 34637904994319) (lf 34637904994319)) (node (lf 7449731143) (lf 105559559307328) (lf 7449731143) (lf 7449731143)) (node (lf 9224480056518695862450) (lf 108860778528776) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671562903) (lf 107212853477404) (lf 129754184122416) (lf 10671562903)) (node (lf 134702859460773) (lf 756690505747988508) (lf 134702859460773) (lf 134702859460773)) (node (lf 8255168603) (lf 98415820259340) (lf 8255168603) (lf 8255168603)) (node (lf 114852675792886373586534460) (lf 882795691481792524) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 103364630364308) (lf 954857688331354156) (lf 8781650085962545086532) (lf 103364630364308)) (node (lf 33539064504349) (lf 8412526032412612132894) (lf 33539064504349) (lf 33539064504349)) (node (lf 15772475619) (lf 1112496871106445348) (lf 15772475619) (lf 15772475619)) (node (lf 3252619) (lf 7305604285601620901902) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 7305793440084505690132) (lf 10000343173)) (node (lf 11342766243) (lf 125357412614216) (lf 11342766243) (lf 11342766243)) (node (lf 1153027620096901296) (lf 1116987273641525292) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1135037413930598572) (lf 882780298318807048) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11812323464) (lf 3441021) (lf 8781713113267584204826) (lf 11812323464)) (node (lf 1450033) (lf 702645109585575960) (lf 1450033) (lf 1450033)) (node (lf 64327672045637) (lf 125351037239368) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549861) (lf 8707745983091911983112) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268876937) (lf 86870747316254) (lf 120959567364166) (lf 10268876937)) (node (lf 1466535) (lf 9297969746852769595420) (lf 1466535) (lf 1466535)) (node (lf 68725718605909) (lf 140746078707724) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345000124) (lf 846773490995822604) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 122608365592731) (lf 107214061240366) (lf 9445732885811436437596) (lf 122608365592731)) (node (lf 106115557187757) (lf 9150359772062875484200) (lf 106115557187757) (lf 106115557187757)) (node (lf 130307497435301) (lf 13289021510) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260685) (lf 107761669537806) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4765048839) (lf 3375445) (lf 9445732846229017837588) (lf 4765048839)) (node (lf 3288670217) (lf 1135023663659057236) (lf 3288670217) (lf 3288670217)) (node (lf 125358554259650) (lf 9372080991117006307372) (lf 125358554259650) (lf 125358554259650)) (node (lf 140203773485287) (lf 6051198663690790535176) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 46732801187861) (lf 810731505138958360) (lf 8191147092427720228900) (lf 46732801187861)) (node (lf 1450159) (lf 774702703623634968) (lf 1450159) (lf 1450159)) (node (lf 16443416773) (lf 1135032458745249888) (lf 16443416773) (lf 16443416773)) (node (lf 17249018101) (lf 9445795890026731372552) (lf 17249018101) (lf 17249018101))) (node (node (lf 120409073901723) (lf 774711504212951080) (lf 8707709976285125509168) (lf 120409073901723)) (node (lf 8120705081) (lf 1134992876326420508) (lf 8120705081) (lf 8120705081)) (node (lf 138553297944732) (lf 1062927584633184270) (lf 138553297944732) (lf 138553297944732)) (node (lf 9445881521099734106334) (lf 1153029265336860684) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6509797401) (lf 98965375418420) (lf 6509797401) (lf 6509797401)) (node (lf 139100905971885) (lf 9371810772940340330536) (lf 139100905971885) (lf 139100905971885)) (node (lf 1108016365720846502) (lf 891811144321777712) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162395) (lf 9445615749340171108366) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 8781343814799604269076) (lf 77978150488493595035746308)) (node (lf 88255274414894044227608610) (lf 1026922978950807610) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575611) (lf 9298194933431208296488) (lf 12953575611) (lf 12953575611)) (node (lf 7449976939) (lf 990900775847247923) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268778631) (lf 3228009) (lf 140747824168986) (lf 10268778631)) (node (lf 59927477723173) (lf 138547794247776) (lf 59927477723173) (lf 59927477723173)) (node (lf 745551) (lf 864790090944610356) (lf 745551) (lf 745551)) (node (lf 2007267) (lf 6493992579054663139336) (lf 2007267) (lf 2007267))) (node (node (lf 6641530511650192507012) (lf 774704907143184412) (lf 9445723847825856102436) (lf 6641530511650192507012)) (node (lf 1482805) (lf 711654507863588892) (lf 1482805) (lf 1482805)) (node (lf 16711868569) (lf 16577003528) (lf 16711868569) (lf 16711868569)) (node (lf 2072701) (lf 792718200033984524) (lf 2072701) (lf 2072701))) (node (node (lf 6241361941) (lf 1134999474403246120) (lf 8707854098070271393852) (lf 6241361941)) (node (lf 138001394393243) (lf 8412471989217083588638) (lf 138001394393243) (lf 138001394393243)) (node (lf 139652943790238) (lf 1112518860265586708) (lf 139652943790238) (lf 139652943790238)) (node (lf 141304359002361) (lf 6936642382528994508814) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 130851816718356) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 1116999922857476160) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362543153) (lf 8412553061706957799468) (lf 4362543153) (lf 4362543153)) (node (lf 1639378441399517228) (lf 1153043562411065438) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1206988891270258698) (lf 3252619) (lf 9445615755937240875034) (lf 1206988891270258698)) (node (lf 61027123585039) (lf 1144040758518464614) (lf 61027123585039) (lf 61027123585039)) (node (lf 7449731087) (lf 1026926274868412480) (lf 7449731087) (lf 7449731087)) (node (lf 8121131093) (lf 130851011411976) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429708439) (lf 1035935127148740636) (lf 108864268189756) (lf 14429708439)) (node (lf 9002857885867424759972) (lf 9297915703657241051164) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967087323) (lf 2023436) (lf 14967087323) (lf 14967087323)) (node (lf 139105067180221) (lf 1062939679260966924) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1302559) (lf 1026915282369413164) (lf 9445804930211334963268) (lf 1302559)) (node (lf 35738221977629) (lf 8412580075608140677150) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315693667) (lf 1112510065246175268) (lf 7315693667) (lf 7315693667)) (node (lf 3514795) (lf 9445426598155821203470) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 8781532965983954173972) (lf 13221666949)) (node (lf 15503515811) (lf 136352529055816) (lf 15503515811) (lf 15503515811)) (node (lf 680003) (lf 9298113870836938735660) (lf 680003) (lf 680003)) (node (lf 69826438291503) (lf 1062924286097981448) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5570207763) (lf 3408255) (lf 103365099356196) (lf 5570207763)) (node (lf 35737416605737) (lf 7084261376612771282968) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308438262509879364) (lf 1035953265466703944) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443547829) (lf 8191246156226359771144) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269787) (lf 963877533244899358) (lf 140750776959046) (lf 1269787)) (node (lf 2023615) (lf 7822284264148849655836) (lf 2023615) (lf 2023615)) (node (lf 68725718556701) (lf 1112470481350590478) (lf 68725718556701) (lf 68725718556701)) (node (lf 2089087) (lf 999895880608120844) (lf 2089087) (lf 2089087))) (node (node (lf 999886538786652302) (lf 1026916381881040942) (lf 8781713150650979549278) (lf 999886538786652302)) (node (lf 103916399665309) (lf 783718698971414568) (lf 103916399665309) (lf 103916399665309)) (node (lf 1062975421309026468) (lf 14898937907) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211535) (lf 129751902421006) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355786375) (lf 3408215) (lf 6493992588950267789338) (lf 13355786375)) (node (lf 97318121808009) (lf 117657073090646) (lf 97318121808009) (lf 97318121808009)) (node (lf 1026937276495052932) (lf 864786792409727022) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17248936173) (lf 7231790284410349322248) (lf 17248936173) (lf 17248936173))) (node (node (lf 83418980840616371454885892) (lf 954846693215076376) (lf 7305757420083579682852) (lf 83418980840616371454885892)) (node (lf 12953460909) (lf 9297933715856727310360) (lf 12953460909) (lf 12953460909)) (node (lf 121510330671253) (lf 1135043453861691488) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056315) (lf 846754799297871884) (lf 2056315) (lf 2056315))) (node (node (lf 8043618172539944263818) (lf 837761898996252712) (lf 8707746005082144538672) (lf 8043618172539944263818)) (node (lf 12953526453) (lf 963856088607408156) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701915) (lf 1071955127135223822) (lf 69825498701915) (lf 69825498701915)) (node (lf 9408965512754617893054) (lf 1071965570347876364) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1297089471254331416) (lf 1026927929504596020) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 9298023808194401697964) (lf 1116985074618269736) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8121016421) (lf 999895880608145456) (lf 8121016421) (lf 8121016421)) (node (lf 3293467) (lf 8781541969884674048014) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 6936714443421567451156) (lf 1335429)) (node (lf 88255274414894044227608580) (lf 105562444988480) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819325103) (lf 9372080988917983051816) (lf 12819325103) (lf 12819325103)) (node (lf 8255299691) (lf 1071965574978715718) (lf 8255299691) (lf 8255299691))) (node (node (lf 11342520453) (lf 3244397) (lf 8191147086930162090010) (lf 11342520453)) (node (lf 130304007577765) (lf 1035953267949748324) (lf 130304007577765) (lf 130304007577765)) (node (lf 12175328519692063621130) (lf 1026919677798645812) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2023651) (lf 8117306057544056471560) (lf 2023651) (lf 2023651))) (node (node (lf 7822230220957683957892) (lf 878304192388087836) (lf 8781713118765142343716) (lf 7822230220957683957892)) (node (lf 93089501971846011145191444) (lf 9150296715071022415900) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 136353804877976) (lf 990866690986631176) (lf 136353804877976) (lf 136353804877976)) (node (lf 70926889492541) (lf 990876586591076364) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 33537050976269) (lf 783720902490964012) (lf 8707755023276515573828) (lf 33537050976269)) (node (lf 1126003273486450842) (lf 8412490003615593103390) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8657838175) (lf 12013748250) (lf 8657838175) (lf 8657838175)) (node (lf 17249067201) (lf 8191020979543525720078) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 8117360107336654782484) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 1144021520621748288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744829) (lf 8412580083304722071596) (lf 141300197744829) (lf 141300197744829)) (node (lf 16980484331) (lf 1153051258992459884) (lf 16980484331) (lf 16980484331))) (node (node (lf 9961593105863866925062) (lf 3449251) (lf 9445624763136495632410) (lf 9961593105863866925062)) (node (lf 131403384938639) (lf 1144050654123114616) (lf 131403384938639) (lf 131403384938639)) (node (lf 102157552558725185994768402) (lf 1144019866924875840) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389566517) (lf 8117360100739585015816) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677910025) (lf 1135014318951071772) (lf 130854501072956) (lf 1677910025)) (node (lf 466967) (lf 774704904257503260) (lf 466967) (lf 466967)) (node (lf 14967070931) (lf 107764152565772) (lf 14967070931) (lf 14967070931)) (node (lf 141304224653501) (lf 12616957964) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6375596055) (lf 1116987274916986924) (lf 9445723866517553774662) (lf 6375596055)) (node (lf 68723839311901) (lf 1116979577060327454) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564549) (lf 1062939679999754276) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 7305649321597894688782) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1006706695) (lf 3490121) (lf 8781541973183208931348) (lf 1006706695)) (node (lf 1384489) (lf 139651063988296) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 1116987273641721900) (lf 1728707) (lf 1728707)) (node (lf 13503584176538449985582) (lf 6051171642093026263048) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10403094675) (lf 3309953) (lf 122056797306916) (lf 10403094675)) (node (lf 1369129474381430824) (lf 6862945483724127797272) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14832804051) (lf 1144040757645852744) (lf 14832804051) (lf 14832804051)) (node (lf 974951) (lf 8191345235418162102280) (lf 974951) (lf 974951))) (node (node (lf 85232590957989897477251082) (lf 1026927928028200990) (lf 140752253354076) (lf 85232590957989897477251082)) (node (lf 9076653869361316282518) (lf 9150449837458353291292) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492372788973043740) (lf 806234502782550030) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 115457138711704186634747998) (lf 891816085010481164) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 8191210140077751713934) (lf 1135002772938129454) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021021) (lf 7084360464600666636328) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 16577822828) (lf 1892455) (lf 1892455)) (node (lf 3326223) (lf 7305703364793423233038) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13355901063) (lf 3178845) (lf 8191093043734633545754) (lf 13355901063)) (node (lf 792726454291169416) (lf 1035945571368353878) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 98531217785703672605851654) (lf 1035923578652524590) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958065) (lf 8707529810309797806088) (lf 1958065) (lf 1958065))) (node (node (lf 99516339626131) (lf 107212585041944) (lf 8191237164420267802660) (lf 99516339626131)) (node (lf 12953460905) (lf 9150422813661565763608) (lf 12953460905) (lf 12953460905)) (node (lf 52232641372183) (lf 9372081021903331885156) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523833403) (lf 9932275724) (lf 8523833403) (lf 8523833403))) (node (node (lf 1946378261) (lf 107213658587176) (lf 8707755012281399296048) (lf 1946378261)) (node (lf 12953526441) (lf 1134992876326617116) (lf 12953526441) (lf 12953526441)) (node (lf 69825364451359) (lf 16577101844) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023841345) (lf 1071977664975962124) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 6644080675) (lf 1116999922052169780) (lf 6644080675) (lf 6644080675)) (node (lf 9298023808193998979228) (lf 9298113868637915480104) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8121016361) (lf 1153018270220443696) (lf 8121016361) (lf 8121016361)) (node (lf 3244321) (lf 8781650056275731136526) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 84672327663636) (lf 286725)) (node (lf 1351717) (lf 864793392365174842) (lf 1351717) (lf 1351717)) (node (lf 8523358271) (lf 1134999473396383784) (lf 8523358271) (lf 8523358271)) (node (lf 8120770601) (lf 990899678147739716) (lf 8120770601) (lf 8120770601))) (node (node (lf 40134926082057) (lf 3342685) (lf 103364428267546) (lf 40134926082057)) (node (lf 33538393350181) (lf 1144031966183538774) (lf 33538393350181) (lf 33538393350181)) (node (lf 126457193447558) (lf 1116988373153349678) (lf 126457193447558) (lf 126457193447558)) (node (lf 140753462198448) (lf 7231817306008113594376) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 117108525703317) (lf 1116976279800709144) (lf 8191246171619522560036) (lf 117108525703317)) (node (lf 483379) (lf 1116976278525444120) (lf 483379) (lf 483379)) (node (lf 14430134471) (lf 806222407751811080) (lf 14430134471) (lf 14430134471)) (node (lf 16980598971) (lf 990873288056143884) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537051025429) (lf 107213658783784) (lf 8707863098672456384560) (lf 33537051025429)) (node (lf 16711622809) (lf 9298275991627431346204) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424395685918) (lf 882786898811584532) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889590849) (lf 1071986461069115404) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1597575) (lf 3522869) (lf 8707601874500905631764) (lf 1597575)) (node (lf 125906229436579) (lf 105562445185088) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325151) (lf 6862999537914772619308) (lf 17114325151) (lf 17114325151)) (node (lf 16846282987) (lf 1062970470351863900) (lf 16846282987) (lf 16846282987))) (node (node (lf 106507) (lf 3285391) (lf 8191201130125690634266) (lf 106507)) (node (lf 1062952877965025444) (lf 1135032463510175844) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1925259) (lf 9298023806540972556346) (lf 1925259) (lf 1925259)) (node (lf 2056371) (lf 96766150443016) (lf 2056371) (lf 2056371))) (node (node (lf 5838725143) (lf 954848892238331932) (lf 108863462883376) (lf 5838725143)) (node (lf 103916265447573) (lf 7084306414808068325404) (lf 103916265447573) (lf 103916265447573)) (node (lf 6241869907) (lf 1112519958971924488) (lf 6241869907) (lf 6241869907)) (node (lf 114852675792889672658288700) (lf 11006148620) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572230805) (lf 864785695783780396) (lf 8781641078763290329156) (lf 121506572230805)) (node (lf 35738222026781) (lf 8412499010814847860766) (lf 35738222026781) (lf 35738222026781)) (node (lf 15504023779) (lf 12013830180) (lf 15504023779) (lf 15504023779)) (node (lf 1157564759124410560) (lf 84671925010446) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 8117414150532183326740) (lf 2483200005)) (node (lf 3154452519) (lf 9328918600) (lf 3154452519) (lf 3154452519)) (node (lf 1153027620231151800) (lf 94564443029548) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676909) (lf 9126903816) (lf 15906676909) (lf 15906676909))) (node (node (lf 1171593) (lf 3375485) (lf 8707863086577828479002) (lf 1171593)) (node (lf 1071961176731410574) (lf 6198808653873847435288) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1744981) (lf 1135023662652096584) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 8781496930589865377800) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893333) (lf 783713205909569566) (lf 129755526299716) (lf 10268893333)) (node (lf 1515671) (lf 6862999529118679597084) (lf 1515671) (lf 1515671)) (node (lf 9224371956933029675162) (lf 129754385448972) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104127525053) (lf 15838576652) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 87421577519247) (lf 1144021519279570988) (lf 9445804931310846591046) (lf 87421577519247)) (node (lf 95509714830349899919622172) (lf 774711501327269928) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 125909316706469) (lf 12617932860) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178765) (lf 9445471634152094990350) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617368583) (lf 3293515) (lf 9445723839029763080212) (lf 2617368583)) (node (lf 3288670245) (lf 1035944475614822484) (lf 3288670245) (lf 3288670245)) (node (lf 11953868501719538221060) (lf 9371972904725949218860) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 17114718439) (lf 8707502788712033533960) (lf 17114718439) (lf 17114718439))) (node (node (lf 29139004497941) (lf 756688309610414104) (lf 7231916400593078714404) (lf 29139004497941)) (node (lf 11879702697) (lf 9297915701458217795608) (lf 11879702697) (lf 11879702697)) (node (lf 14832804037) (lf 1035944469373648980) (lf 14832804037) (lf 14832804037)) (node (lf 2023639) (lf 8781650052977196253192) (lf 2023639) (lf 2023639))) (node (node (lf 120407060603027) (lf 1134993976845107230) (lf 140753327095916) (lf 120407060603027)) (node (lf 8120639541) (lf 1026906483658915868) (lf 8120639541) (lf 8120639541)) (node (lf 139103053717661) (lf 882783596854009870) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304358756543) (lf 999906875724562444) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6509813785) (lf 98965375221812) (lf 6509813785) (lf 6509813785)) (node (lf 139101174472877) (lf 8486367057400671240232) (lf 139101174472877) (lf 139101174472877)) (node (lf 127008828350631) (lf 17180917879) (lf 127008828350631) (lf 127008828350631)) (node (lf 3227927) (lf 7305793436785970806798) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 155659) (lf 3457327) (lf 8117261028144852451348) (lf 155659)) (node (lf 55528894308389) (lf 954870335869190202) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228243487) (lf 9298185926231953539112) (lf 4228243487) (lf 4228243487)) (node (lf 1621361843396739112) (lf 1153029265336860723) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 79791760605869319544422404) (lf 3318163) (lf 122056126218266) (lf 79791760605869319544422404)) (node (lf 59927477755949) (lf 126456924258400) (lf 59927477755949) (lf 59927477755949)) (node (lf 4899528713) (lf 7084387492795500675124) (lf 4899528713) (lf 4899528713)) (node (lf 111830139851395718072385586) (lf 8781343808202534502408) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117108525670533) (lf 711654512359882780) (lf 8191345250811324891172) (lf 117108525670533)) (node (lf 1532083) (lf 9298275989428408090648) (lf 1532083) (lf 1532083)) (node (lf 9076798001593970114710) (lf 806234502379896840) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 1153002877057400844) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569883) (lf 1035935127954047016) (lf 8117450201319434911804) (lf 51131384569883)) (node (lf 11585104751533025091634) (lf 7084306415907579953182) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140202699579551) (lf 999880487445356564) (lf 140202699579551) (lf 140202699579551)) (node (lf 14167680482238421270592) (lf 6051198666989325418510) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 1335443) (lf 3506487) (lf 120956211920916) (lf 1335443)) (node (lf 125906229469349) (lf 1035933476740448320) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362575921) (lf 9297969755648862617644) (lf 4362575921) (lf 4362575921)) (node (lf 68726792429613) (lf 1062971569863491678) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1269899) (lf 3359091) (lf 8191237158922709663770) (lf 1269899)) (node (lf 61027123601455) (lf 1117019164512288870) (lf 61027123601455) (lf 61027123601455)) (node (lf 5302181903) (lf 1116998268757803072) (lf 5302181903) (lf 5302181903)) (node (lf 2007157) (lf 120955406614536) (lf 2007157) (lf 2007157))) (node (node (lf 14429659287) (lf 1026906486276390940) (lf 130853695766576) (lf 14429659287)) (node (lf 134702859460757) (lf 8412471988117571960860) (lf 134702859460757) (lf 134702859460757)) (node (lf 6376087579) (lf 135799618306060) (lf 6376087579) (lf 6376087579)) (node (lf 141304224768221) (lf 891802890870751244) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 120956816408724) (lf 954870334929666092) (lf 9445732872617296904260) (lf 120956816408724)) (node (lf 68723570860085) (lf 864777994706092062) (lf 68723570860085) (lf 68723570860085)) (node (lf 15504007331) (lf 891802890870874148) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 8117261024846317568014) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3260741) (lf 8117450179329202356244) (lf 11074084997)) (node (lf 11745435815) (lf 126453166161992) (lf 11745435815) (lf 11745435815)) (node (lf 1597507) (lf 1135001672419442732) (lf 1597507) (lf 1597507)) (node (lf 1957999) (lf 891787497707765768) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 3539325) (lf 9445795899922336022554) (lf 1204243)) (node (lf 26941189365801) (lf 702645111196188696) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132995510293) (lf 136347495694408) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549845) (lf 8781532959386884407304) (lf 16980549845) (lf 16980549845))) (node (node (lf 12416393365) (lf 107212987498526) (lf 122059079008326) (lf 12416393365)) (node (lf 1466519) (lf 7084387479601361141788) (lf 1466519) (lf 1466519)) (node (lf 68725987057749) (lf 140749501890572) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513899808129212) (lf 882802288551657484) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 122606218043535) (lf 954870335063883822) (lf 8781713149551467921500) (lf 122606218043535)) (node (lf 106115557187741) (lf 9297933724652820332584) (lf 106115557187741) (lf 106115557187741)) (node (lf 134705543946405) (lf 14764703795) (lf 134705543946405) (lf 134705543946405)) (node (lf 3293453) (lf 108861181181966) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597689991) (lf 3391829) (lf 8781713109969049321492) (lf 9597689991)) (node (lf 3825541129) (lf 1135023667417153620) (lf 3825541129) (lf 3825541129)) (node (lf 116561454579844) (lf 810743596881182766) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407411994799) (lf 81372987424776) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 83417800140907063963435012) (lf 864774700667502616) (lf 8707655926492527198244) (lf 83417800140907063963435012)) (node (lf 106114751766697) (lf 774702705234247704) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295802005) (lf 1144039658134208608) (lf 14295802005) (lf 14295802005)) (node (lf 16712114361) (lf 9445804897225986129928) (lf 16712114361) (lf 16712114361))) (node (node (lf 120409073868947) (lf 878296496611885096) (lf 7305793455477668479024) (lf 120409073868947)) (node (lf 3825541145) (lf 1144000075715379228) (lf 3825541145) (lf 3825541145)) (node (lf 1135028616763703452) (lf 1062947927880466446) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445881521099734106302) (lf 990900775847247884) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6510092317) (lf 98962489499700) (lf 6510092317) (lf 6510092317)) (node (lf 139100905971869) (lf 92365419773992) (lf 139100905971869) (lf 139100905971869)) (node (lf 1108012517094375590) (lf 990888681219186736) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3195163) (lf 8117459183229922230286) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1106053) (lf 3260721) (lf 9445426601454356086804) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 1116994971498381370) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575599) (lf 9371981909726180720680) (lf 12953575599) (lf 12953575599)) (node (lf 7315742819) (lf 990900777659367494) (lf 7315742819) (lf 7315742819))) (node (node (lf 11342520455) (lf 3309929) (lf 7231916395095520575514) (lf 11342520455)) (node (lf 59926403915789) (lf 138551552344160) (lf 59926403915789) (lf 59926403915789)) (node (lf 876623) (lf 9298023803242437673012) (lf 876623) (lf 876623)) (node (lf 2007251) (lf 6936714436824497684488) (lf 2007251) (lf 2007251))) (node (node (lf 7822122132367603810436) (lf 878296495806578716) (lf 8707863092075386617892) (lf 7822122132367603810436)) (node (lf 33538930286613) (lf 7895918118056491204636) (lf 33538930286613) (lf 33538930286613)) (node (lf 16711852185) (lf 792708304630841352) (lf 16711852185) (lf 16711852185)) (node (lf 70926889607261) (lf 846761396367736844) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 4093878285) (lf 1135014319756378152) (lf 8781641074365243818044) (lf 4093878285)) (node (lf 855787295844221082) (lf 774706002158518302) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139652943757470) (lf 1153002877057654804) (lf 139652943757470) (lf 139652943757470)) (node (lf 17249067261) (lf 7231790287708884205582) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1089541) (lf 3440955) (lf 140747421515796) (lf 1089541)) (node (lf 125906229436549) (lf 1135012668542779456) (lf 125906229436549) (lf 125906229436549)) (node (lf 8657575985) (lf 9297996777246626889772) (lf 8657575985) (lf 8657575985)) (node (lf 13429788191944845590572) (lf 1153057309192093790) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9887652997285959254020) (lf 3375481) (lf 8117459189826991996954) (lf 9887652997285959254020)) (node (lf 11142112670088899641358) (lf 1144040762276560998) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5839167571) (lf 1035933474257371200) (lf 5839167571) (lf 5839167571)) (node (lf 8121131061) (lf 140746616209416) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429642887) (lf 1116978478823964700) (lf 120958896275516) (lf 14429642887)) (node (lf 9002857885867424759956) (lf 7084324429206577840156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832853203) (lf 96760446189580) (lf 14832853203) (lf 14832853203)) (node (lf 139105067049149) (lf 1071946878649925644) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 2080595983) (lf 1026927928967725100) (lf 8191345269503022563398) (lf 2080595983)) (node (lf 68723839311925) (lf 1144001175227007006) (lf 68723839311925) (lf 68723839311925)) (node (lf 6778806341) (lf 999889283538378788) (lf 6778806341) (lf 6778806341)) (node (lf 3547567) (lf 90169483231246) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 9445615752638705991700) (lf 13221798021)) (node (lf 15503581351) (lf 138547794247752) (lf 15503581351) (lf 15503581351)) (node (lf 811075) (lf 963864884700430380) (lf 811075) (lf 811075)) (node (lf 61029808201775) (lf 1071931485486940168) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1812127763) (lf 3441023) (lf 107763145932836) (lf 1812127763)) (node (lf 11215908654132681343016) (lf 711652310450946072) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12544308438262509879316) (lf 1117018059967332424) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443416757) (lf 8707754990291166740488) (lf 16443416757) (lf 16443416757))) (node (node (lf 32437673631771) (lf 86870747512862) (lf 122060555403356) (lf 32437673631771)) (node (lf 1368215) (lf 864776896805077020) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441861204) (lf 693632411363393550) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70927023726687) (lf 1062946276330831884) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 999903581552459926) (lf 1026927929101942830) (lf 9445795937305731367006) (lf 999903581552459926)) (node (lf 139100906021045) (lf 783718700582027304) (lf 139100906021045) (lf 139100906021045)) (node (lf 1099004218327990436) (lf 16577708126) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244303) (lf 130851414065166) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134610055) (lf 3424599) (lf 6936714446720102334490) (lf 10134610055)) (node (lf 101716168319113) (lf 117660831187030) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630279) (lf 8412580084404233699374) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 7305577260705321746440) (lf 1958125) (lf 1958125))) (node (node (lf 83418980840616371656237060) (lf 954870333587488792) (lf 8707709969688055742500) (lf 83418980840616371656237060)) (node (lf 12953460909) (lf 783709902878392344) (lf 12953460909) (lf 12953460909)) (node (lf 134705007206549) (lf 1144050653250650208) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523849851) (lf 1152999578522468364) (lf 8523849851) (lf 8523849851))) (node (node (lf 8043618171440365453450) (lf 864783496760524840) (lf 8781532981377116962864) (lf 8043618171440365453450)) (node (lf 12416622761) (lf 9371909845535072895004) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701911) (lf 738671710735466516) (lf 69825498701911) (lf 69825498701911)) (node (lf 2105473) (lf 1153030364848504844) (lf 2105473) (lf 2105473))) (node (node (lf 10625756967207314882584) (lf 1035926879670681652) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 9298023808194401697948) (lf 1134999473396187176) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6913040457) (lf 1062947930162167856) (lf 6913040457) (lf 6913040457)) (node (lf 3326235) (lf 9445624756539425865742) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 7231862348601457147924) (lf 1597573)) (node (lf 95119098552483) (lf 107215269199936) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819325087) (lf 783720897994670124) (lf 12819325087) (lf 12819325087)) (node (lf 16040960235) (lf 1112519963132674118) (lf 16040960235) (lf 16040960235))) (node (node (lf 92919001325701) (lf 3309933) (lf 8707655920994969059354) (lf 92919001325701)) (node (lf 130304812884133) (lf 1035953271707844708) (lf 130304812884133) (lf 130304812884133)) (node (lf 1794243) (lf 1035926877187604532) (lf 1794243) (lf 1794243)) (node (lf 2023635) (lf 8191093033839028895752) (lf 2023635) (lf 2023635))) (node (node (lf 7822230220957885309060) (lf 864776899690758172) (lf 9445795905419894161444) (lf 7822230220957885309060)) (node (lf 93091568025198314593337380) (lf 9371657643955939688476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16644751512) (lf 1112510063367127048) (lf 16644751512) (lf 16644751512)) (node (lf 70926889361469) (lf 999883785980035084) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 51129237020685) (lf 810742500255236140) (lf 8781541999571487998020) (lf 51129237020685)) (node (lf 1126004372998078618) (lf 9371720695450234617886) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838173) (lf 792718200235491354) (lf 8657838173) (lf 8657838173)) (node (lf 17249050873) (lf 8707529813608332689422) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 8191147083631627206676) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 116557561364552) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197728441) (lf 8486367059599694495788) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906726061) (lf 1153057310265835630) (lf 15906726061) (lf 15906726061))) (node (node (lf 9961593105864873598986) (lf 3473785) (lf 8191345245313766752282) (lf 9961593105864873598986)) (node (lf 131404458745999) (lf 1144050657881211000) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430150867) (lf 9298276011418640646208) (lf 14430150867) (lf 14430150867)) (node (lf 7852564565) (lf 8191147077034557440008) (lf 7852564565) (lf 7852564565))) (node (node (lf 1677893641) (lf 1144000076588236828) (lf 140750105870396) (lf 1677893641)) (node (lf 93696104730989123072213014) (lf 8412490002516081475612) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846151899) (lf 107760126033932) (lf 16846151899) (lf 16846151899)) (node (lf 141304224522429) (lf 13153894412) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 4228112399) (lf 1116999921515298860) (lf 8707863110767084290118) (lf 4228112399)) (node (lf 33538661785629) (lf 1144001175227203614) (lf 33538661785629) (lf 33538661785629)) (node (lf 6778560549) (lf 1153011673150677028) (lf 6778560549) (lf 6778560549)) (node (lf 3227913) (lf 8117306060842591354894) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1543577607) (lf 3162443) (lf 9445624759837960749076) (lf 1543577607)) (node (lf 26940786663433) (lf 116557561462868) (lf 26940786663433) (lf 26940786663433)) (node (lf 1859779) (lf 1135001672419639340) (lf 1859779) (lf 1859779)) (node (lf 13503584176538181550126) (lf 78074452492296) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14161191059) (lf 116561319460875) (lf 129753378816036) (lf 14161191059)) (node (lf 1369129474381414440) (lf 7084306412609045069848) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14295916741) (lf 1135043453861691464) (lf 14295916741) (lf 14295916741)) (node (lf 974935) (lf 8707854069482969071624) (lf 974935) (lf 974935))) (node (node (lf 85232590957988797898440714) (lf 1035914785042776094) (lf 129757271130206) (lf 85232590957988797898440714)) (node (lf 1515577) (lf 9298023790048298139676) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441811996) (lf 9529876494) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 115457138711704186634747966) (lf 990895278289027084) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 2080612377) (lf 1135014320159031342) (lf 2080612377) (lf 2080612377)) (node (lf 106115557138605) (lf 810740298346299432) (lf 106115557138605) (lf 106115557138605)) (node (lf 7449927751) (lf 15972810803) (lf 7449927751) (lf 7449927751)) (node (lf 3178773) (lf 8191147080333092323342) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3195229) (lf 8707601877799440515098) (lf 13356032135)) (node (lf 828755251310133384) (lf 1035945575126450262) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 98531217821732469624815622) (lf 1116988373153153070) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2105581) (lf 8781316786604770230280) (lf 2105581) (lf 2105581))) (node (node (lf 117108525670547) (lf 1026904287253135384) (lf 8707745998485074772004) (lf 117108525670547)) (node (lf 1450153) (lf 864774696171208728) (lf 1450153) (lf 1450153)) (node (lf 12618104422856248672278) (lf 9372081032898448162936) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255266875) (lf 792714901499052044) (lf 8255266875) (lf 8255266875))) (node (node (lf 1946378253) (lf 954855489308098600) (lf 8781541988576371720240) (lf 1946378253)) (node (lf 12953526425) (lf 1144000075715575836) (lf 12953526425) (lf 12953526425)) (node (lf 69825364418591) (lf 792714901700608020) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023808609) (lf 1153042459476590604) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10699552943005363372067) (lf 1135006071473012788) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1564735) (lf 8412679160297501147176) (lf 1564735) (lf 1564735)) (node (lf 6912811049) (lf 999902477677985843) (lf 6912811049) (lf 6912811049)) (node (lf 3277089) (lf 8781713106670514438158) (lf 3277089) (lf 3277089)))))))
set_option maxRecDepth 524288 in
private def p38040 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e0c5444a43868a28fc0f88a8c947f199c2f84a25943a07c4523498391de496447d88f10f062434380876f0cce17fc48149519196207a4a4c347068602bc05681d291db1c343b842cb8f7220a419f42c78dc20b1c37982cb070e0e041a189750042006405188ed0a22289453a8a430f121e0c5418a850e021dbc33385ff14f923b637086f306f60e1c1a38343015e02b401680290032046c28d846f11da27b452f88fb148e03ac09180871cea260c4ab48ed8dc21bcc1c3851b06f60e041a38343015e02b451f895113c623b43c18123140649944a44951803200b423780290dc21bcc1bd838702360e041a38343015e02b44a88a2111de28740758123010e35dc4a54983930607724a8c019005a11bc01486e10de60dec1c3811b068e0d0c05780ad0f0636040918d0912a249945384d81870e481c2ff88f09a1302bc056812301d6342452d8969010e35de0ee8e75130714244c14d098e021dbc3b8858f129a17fc333895e947f00a400c811b094a02bc05692590ad2048c3258a3f01d6342451b89670f0607742c78ac09a131e242a78d77143928fe53687891441192e4ff878913c50b1e4ba86c70d960b1c4f9860513cd0b1e01586cb00321b1c11f86c90d8a25d425280290042192c28a80a30ad2046c1638d0914c6181451f4d099a12083c47f8aa5149603ac2a78d77810e39e2684cd0911fe18144784d0981d6408c736854f1417021c52b498d921a1dec48548f9805600843b787710cd6199c285926a8c971b1c36286930dc225d453c8a8314ea1e243bd8a25150a106c2fc876f0cce29f2165c381070e0b2c2888a2511f207c453a42cb8c960e1c1c082cb11ea28840f88a5e8c970dec1c3838111da278c0f889ec859700a400c837b070e046c4ba802b00420b2c36e920701d6028c684826904da35dc6c082f904710b2e4ba864b00320dec3778381005a00ac23782cb143a181451585a712ff175c2e8864704710b2e00c8021070e028c4ba864b12fe481c075802906f6046c1a3834506861b8405780ad005a0b2c35185ef246e07740f88a471416255a325c97f005200641bd838702360d1c1a180af015a26340ee8e6a85970d0c1a080af073e25d44bf9207068a02b40f88a110c96091c4e886690595481e1c3838106861b84477890311f649643c1890d0e02199c3b74e6b80420064481895f01d6028c5278a0b810e39aa4c6c02900320dec1c3811b005a00844bf890314fa03ac28480a308de293c0438e751307122c73b497f849225fc3258343068202bc2ff8a4714161e0c1cf870d14b525fe1c085ff1439192e3618305070e1bbc1c0835f005a006420083a3067e20a43dc881d06420c7c07582070416083c47588ff08de496432585da92eb2644370898512ea25dc92d86c50de60e1c0f888e692eb261437080af005600841c086f30d261a6435786c70d8a1b243658989132a25fc4b8877b060a266420d87710ede0e7c2b9866b0cce25d44c6825b0df61b742d1835d0242142c4c184b7240e479a93ec2570cd217c293dc6c50de549e620d870124ef04ac3b852758e021ab2095c4a5015e02b4016802b004200642c9812b03a549ce36a83389cd702bc0568e5b1cf6071473542c7803200b423888fb14be2a244f68a4708c6083c163527181ce4072937c5150b2549b60e98592a4d7096c1ae526983323be2933c17f03063c1a932c58f03b9498e54884a5146622b43c486e324c508c61878230a4c72ae4380876d0ede109c2c95261a4c2083410589f2a4c326d4107899ea4bf0c3419a4339861a0ce292ec32b047d496e4ca89770f12261292cc8fb12161e2447752578042006492ac14d0145494e869912d052e3cea928c2992245493e204924d8df60e3e183838e84631c34118524b91a621ca74cc7010edd0b1e0438e98858b0b141a882c6a49303c4923c84f0fcb229c3f252458a7605ca199c30d06651d4e3a986930e9d490e18787070739490635185d2a47f0c3c1cb45d58dca09542d785ec889b175434a85da889311341a18448a47b2fb45f1877f17d148ee36985d0a4730e0c14052378a12121291ad2230b72225e428860d0f5f1ebc44b5233913a213645a884c8a071b7c2815231867e203445e882c890f116c24348ad957a2a443c18a32901f22b4407428384a617c213ec27d068a0a0a579cb0d161e18bc579412b825a04ac2c984a5006948be2fd8607131948b612b85a70bd925ee4bd85fd149d26e64dc85fd12d948ae0218289245302cc913c2d9244b1f244628812a41f123c907522388a216e401f84688f5b02cc3e587ad109a11a2910c5b90c65487e3e6921d914e220a90dc6cd0d59486630f84a8a42f2144405c88f1015485615880bca427174c33b85eca423150425451ef808647bc059c0a70165483e031808c817b02a405e520d8096099c2df8216a4170dfc225520989fe481e3478875240b232c458485591862152901c807118a1ef2900c33f103a234c41451ff827e07d28fec033003a11c28fdc069017947e63e391f791861f4a8fac8c30fd947ce3f788c50fa947c644f888f0f9d47be10b91ed8f96202645a8808a3d7153c35d8726a3d3100418383a5071d479e25b84fe820703e40818034846310841cf4223844608c401a51e584ae17ca8f1c2530bd94786287812f0a41477e1b083a30871477610f822b0069) (ReplayFast.packedGroup 6 0xdd4538877f0f1628ec38092718c8a1d2a538c8fb250624aa48dc285015e12940d6856d248600ac00c8239123626144f688fb1256082c1df927092370a140158019047202bc0d6878b24fe29c448d920694e31ccc538491b88921a0c3a543bf877e0eac48d527f815e06b493f88e6957327fc2b387370e8e2ae4473898524ff07b44884ab9957249fc47d89b112560f9c941c1eb144d49fe3c5920707ce24540f688eaa4f30f8c1f69269934e1e2c4d84ab9894e00b4015828515720c341f19269144e1e0454c86e30d5a49e419c83430ede199c22685b0a4f300ac00c823d0b4e17f454652698f16481e47781ed123d2ae6142802b003208e45388603089a2a22538c603089a24bc0f688fe93ff12942b687b112ea0f841634975930a1e144ca48cd93da1e144ff47b592a222e23d8c335152a1e1c51343358f0a1e2c51b42c78bfa180c163878515121ec454642c7954a1ec4558412b815e00ac00c8975058e0cd44fd830506c604ac2a48a710f6a2a4490384eb0ace139c0d68ab907421af43c48a3307ca0f3c4de8239142e082c37d831f10421ecc466872b0c5618bc2268aa0a40f2a4448384a5015e00a400c811b0ad206b41f49206a4cf06b4439c4eb0ad11ed609587b51bae0b1c19a8975094a15a427488729baf129427385688f6b0b1c53880af015a2a443da83e9146622b40f489631b0304b46bbc42703a51ed6163833513f602bc9218a170f6a0e8c1d58a33137a29a617b84488f6b0b1c0578a7112ea0cd44fd812b035a03942b38a690d8615241b18305064220943da887109b611849338a5290e721cc5294aad80520064540c4eb023929c61638937015e02b454881ed03c607bc4838963146625fe09681d98832074a0eac1d506a60762439c5ff0c0a2ab455087b18b4e25fa095c2c7015e04ac0d789370c962a44057859f1bad192e0578d811aed04ae43982c7066a27ec4ba84ef09e2294c095864b0f621b045388aa08c9725d4163833510e6294c09584a5015e02b40148019126e0454289814715222a04289864a95031fac2c881d5103f078c4b147eb8dc649e2095c9fb0052006455c86bd0f620454289814f15221dec3c48abd14661b8c20d84470256112c3b882f70e1a0fea3d8c0e506c60c1405780ad0362041c1d089070642021c40f87b10fd60514090812502462a044b181d3144210644564873858e0cd44fd8a690d8625d41b18305015e00b4014801914a611bc4399269157217fc55686e50b4e25fc349869924fe06bc0d880e50236495c0a783a1064220943da887125062a443bd8789157a28cc20d88f8a507294c01680211502121425b84d92503122c2488eaca4ff29a44fd8029003224dc08e80ed0aaa35da4bfc02b003225fa93bc1f524db1f24935c8c50ff549a64ba82c714a60064016846f24cf21cc3668a70a4cb1b3432285d124c71a8c3a44a21884e288292dd00b031a411a903c1f1146539ae368874c908b1edc4224335858e0cd45294dd7832205f478e4d77815e35da6c0d26724d135de933900e866b0b1c19a8975005a00642378a5f120e0de4548860515421b545388ab90f121dec5198abd156b0c0420d844a94e317fc556864514cb169c2e84a5f8272148252bc415072d21ce3028aa0866b1b5c18682c712ea2a444398a810dce12fc5298335146622b43c48ab90e021ab42ff8605155a169c5504335858e21cc5408513120e2a4419a8ab90ef62af420d8a2103ce258a510c0af015a04d4932433586ea1b5c186802b00320cd2439c2c71522129427d88730dc6164455e85771bad21ce1638a910dae0c344ba802b003221cc1ba8a21157a1dec55c833587c60cd419b84eb0ea61914324823c94432884483841b1522295c1f081ed126d295e1ba83010889288620d84fb0256294c3b9866713cf17fc556487389f6192e45692630cce2ab42ff8a52858f25d401680210dc20b1c27d88731306192c364848513ce1bcc4f68345070217fc4f189f70f0617c43338a028c97260c43982c709f61b844ba84a5015e02b44f68a210d8e1bcc1a183470702278c325878314be280a510c98313da13ec0168029094a131437084a7005627cc51086f306820d0c1c089e30c961e0c50187010d5a1dbc33385b094431b8434986c50c9627fc3bd8a0308361dbc33385f913ed263637086c714fa0d1437949838dc21b2c1bd86f290e700ac18a80190dc2260c37986c7047e1b24362869312ea288455a887314da298c3bd8a7108361dbc33385f914c921ce4ba82c70dc2260c37986af0d8e1b14364802b062a006411f8ab5144212942b4869306c613ec014898d154a1dec554841b0ee204ac08d88ff10e6498417b844a931b12942b484fb0dc218144c68a570ef6296c20d9276931b083c1b183150052006408d8873131a106c3b785f91a13199c4814873860a1b7c09280eb0646408c40e85990f7221ca510ca21156b2a243028a46944328843c48aa50c0a295a542c8cb0fd528862528569005a006423a8a21144e28ac51b820f0a9e43ec2318a1c915f1ee4457868e90e721cc8f34a5f8e0249b43b84a43868a0d0c3b786a30bd928960f88a8893070e1c1c0834506860b1c27d86e112ea00b40108485130628942ff8a43145e29f43028a2a948700840168485068a290c52f8a7d151a1e0c55a4a7d8b4e17ba52fc6051552)) (q (ReplayFast.packedGroup 6 0xbf41f489371522112c20c881e935b106422543d1894a0f424d3c9f7126d1fae356850f0e6e147c28c814d09f10f4626e856a866b0cd44c182c7066a0c341bb86d1066e1fac38083d10e9a26662758520866b0b1c19a88e78dc20e1493d4335815e490c163802b00321fac38083bf066a0bcc4738241135a269c3c58a1113da2a244cc89b0934f00640158241140e278c51589a704220eac86a49ad803200ac1208a1713f628cc55089bd13330e8c10890d491cf1b3493848ad86a20d0c1404829894a00a400c88ac866b0b1c3f583bf066a12940148019105222b62b5811d0c9624ac48f878b126d20a619a8829015a0332414c0af005200640d6814d02351fae1638679075b20a44564335815e0cd42b381b0866b1b3c0579243058e00ac00c833511ce1c043a6874b155a266450b89fb126e0eb4322864915421fac4de49998dc62662473c2c711ce22b44d1c6e113330e1437948e7858e0df447388f98dc21bca473c37d094a02bc5488a1713f624dc55e83ad05fa111420c89630b2a15ec0ab90a6866b1b3c16383350cf30bf422443bf86fa106c17d8444866b20a4380874d155a0cd44f6878b13c50cd641487010e9602bc921802b00320cd4508892b144e0e8c322864904822a2433c89b0866b02bc921802b00321e2c19a891f050a0efc3228a2b0fd7090433cc21120390f46252830d0da20de419b874d020a042c2b542c78256268c3c5877f058e0f4447386791332181c52d467986fe106c33c83e9088d19e61bf84a50dc61fac20d87010a2628843b7844b11f215ac33c874891cf239c41449a3956204aa473c70111cd20a69418ab48343068478e42f780560064538833907be08f2163c3d1134604ac163890d135a1ec4948841b10523424371837f094a02bc056802b0042111c22581d305ee0fec186835d04b6280c3b9876f0b261a8c28485ea935b051c3254975805a0064289846e921b24ac3c2893a8c97243432542c7934604ac3d8929108360f441bf8975015e02b40168019036206bc1f08107028e074c47c846f058d23e637184a50d261a643b888f90b25268e09587b12522106c1e8837f094a15a427384e913fe111a413c42110511ede3db882686430c14190499f8dc61c043b649959286181c4a64971815a0c040664945919621ba486c0af032205f40ca8f1c8f731ee4419838e91d71b9453e48cd85f20a8a414c0af061e1c341cf474f9e86060c78946f5814603321e8c12b0056006447586f507a2261447d89b106e220a453a874f0f62106c68482f713a2091c46682a5054211143238375047d233654a86b10f621b641d083df07ca0f34466892b14220c14073840924020c823a7c9b1105223ec4c2802b0052006438086490e9e1d2493c92690d9a27b44958115047e2a24073820f12e120a69488a9910524a0a1e8c6f511d604ac3c2877f121a25141e89289251e27141f38ab8928b26544b6882987ce19243a943d1921a106c09587850dea23ac36c80af06e20f444e0890b1a12277412389451416267c4d187e90f7220a419f840914320c3c1e68396934702bc0a281ed01ca06bc49d499f815e0c0c1828307119a28641ef8396928b04940918a831442259a1e8c90d08361b8c380876f0dea23ac09586e90cce0f4428e86cf0e9a0f9c4dc43d1921a106c37187010ede199c37a88eb025628844a283d10d9e19dc3a4494588361b8c186837511f10f46014801902360f443a9864913710f46057926907a20f9c4d68915134625144cf80ed0aa2055c807490d82561e2c3bf86f511d61ec44d38a3b0c921c043a783f1240d1bd609586f52506243455aca3b0f162a62486c12b0dea2434558d293130925de42188bb917a22ea486c12b0f621c043c588e792ee1b8c2fe8603145e28ac33385a70bda0d443b746f591d604ac4739291252a1e1455a92911a12277420d86e312ea0dc494583a1119a243418286b7041624ec18f85fd079e20745588a190f72199c20488330ede1bd41c752958256239c9498974956b0dd455a52938c0e291a53ac125024629d45108956a5234a3c54c877915294a3e3c2877f1581342605682eb24fd280e01580210cce19ac12d49338602112a486c17b12ea4a2c142802b0052006411c8115119a0fec4868d09082a1b8c386876e91cf04ac475928b050a00ac00c83e907c608e44738933121b0064014811513ee24343bf88fb251e27b2486c90d14064a3e073820b12e127de495877f127d24ce00c8029022a1b8c20d87010ede27dc68485fd0cce24ca4fbc6670bfa27da684c20b0bfa25c40738d0892e302bc8119005031a3bea473c019005223ac94583e907c60454473891112e2039c325528d8d9a1d32945c30108914a263bf82f7138949a61f483f124d123ae09588eb25094a1e0f3894aa50b1ba4290433b861a0cea475c12b09ba13ac27384e911d54a0e3bf8781144d49fe33582c494af02bc1878a56a0ef1c043a5501d815e407483b81851e552ae648d89c494e30c341ba8336866b49fc19a491b8c920a92475c4a5015e2ae40d6856d2486246c538900b24fe112447581ed05ee2452475c2f711d5402e05781ad13da23ec4958a1101ce0eb4780817f201529c605781ad061a0cdc1ba8a7124ff1dfc3c58a3b134e1c04324874a923702bc25281ad0ada00ac00c828512360c3419d8337047a) (q (ReplayFast.packedGroup 6 0x1efa19ac90d126d04ae2638568805b00b409587a3066a44c2016c0ad005a033409580190042076455e837f06fa028a016c02d015e02b40ea85da825700b425280af015a04ac46881d50b2223c451b8a950f622b043c186f3226123c605780ad11a20754252812b0b2214244729131026a074c1a886e70cf61e7c2f888fb11e207c45488a470bf62a3244dc8c5113523c605680cd11e2294c48389e7132123c6481897b014223c2481d22f0bf6028448148fb946628742fd8a2e91cb1ddc19a48d3815e02b44fd48d191a244c409584a50b2a29f44ab894b0f0625a2468c12b005a129405688ef0b2a29f44b3879f019a02844ca89628f63242c51b45db94fa259a095c02d015e02b40958797146e2a540f4890b1b02259a095c019004202b409588ef1442033446980a2825744c401685db02560cd451b412ba26202b43c580cd014204aa2edd131005a0cd454a402d815a1c5401685db0f62289c46880cd0142261452389d10f36181c54848d18bb61ec4513802d0e2a129405780ad153223943be81d511a244c23d8c02d015e02b43d8879d12fe23962ed84a512ae165453e47b191ca00b22edc02d0bb61ec4472c37f0896106c68447b1805a176c89887890ef6239438a84a512961ec49378a7c91cb02bc056812d142e074c2138a3a8bb700b438a84a5015e02b42ed81d5025a074c3b3841911a31644379c5150f4d176e33f85db005a1c5425280af015a03340a686f30b2a164c3ce8513129615a40f781af121d1bce016894d015a033405089430e2a1294895859b0c0a17fc894895b12be15a46eb85a72475176e0168715094a07a40f18a7d0b2a164c25280af015a144c3ce8569123e06bc1d6c14d019900b638a84a5015e006401480ad11a223bc0ea894911ca1644373802d22621bcc1d686c90d9615a408d8aad035e24ac3bd893e805b1c5425384a511ca234447780af015a07542c8850b03a6107c38983510696142428286e7005a00ac00c8021005219fc33d87a70be21bb428886ad0ad211bc2d88aad019a176c051822f045a046c1fa81af2016238e48f81f111c5239646888ef11ca28843cd851e91df23bc51389c111f523be80e89dd11dd40760f8928691cb234400c8021015a033405188d314421c5489889d124b24a1c51348d38a3e146c3cd86c91345076625280af015a16540ec859091a312940578019004202b406680a306fa2af468487770cf61e94162851f0a4223442ca81d98a160762468c0af015a075453e895711ca25a44a3896303da1b6c37b84110d620dcc375890f116e22e446988cb11a223243b0859b0e4e0e840d884eb035934262529131142e165453e89570ef625a255ec41b0f3a112a55cc20b21a52ab60578aad1e2a2ad60cc909a87230c1c1c84ab1868e0d0c0e94a17815e02b450b4aad82fe060c7a94a8391a6234253ec0af015a29f484e81b71fbd29f605780ad037207047d447b18f6228ca53ac52f038a056a538c35308951bce37983ac94b7034c0ad4a3f93fe02ca50cc7d5109723144254a178832112c1a381d29423056c505d1f50f8d280e50180b0940f13ac2b54a0388ce27fe3e8883d10a527ee21182c106ae074a4f1c859116a1f5a4e8c9e3058e44c44f180af0032008405689d105a603340518985029207a46bb894293a327ec0578019004202b406680a313a205240f48d77128d1ee63dc883e93f702b493f49e38dc612940578019005202b44f1838513061bcc36480cd014215a428d811b1442192c0d789c111c5208645e882093db03ac190483391a620ca483c0ad019a02844838a9093c702b406680a10a3e28844e088fb13bb07a447249c183ca07c44ab490b952a07c448547b390420e3c3d98836937b17ec3008a9c934f094c2f747eb882e1faa414cf0302fe403240fcf0d02fe40523f5c24f05c60b021e8c6e124f50cd619a82c7005600641e8837d05fa0f9c1f187eb103e1a1a3f5c33507a20f8c1f382c705fa0df401580190fd6207e322824104f60d4422547eb858e0f4417e833507c60fa41f3837d11ce129c016802b0032112c1a8841b082e09ec4d3867304821b342d385d108de13bc273864a87a3207c16388e7066a129c016802b004200641d686e30e02209c4e0834306960d441a98427137a278c4ee876b13da0fcc414864905e60a8c3678749050208b4243847107a216c43f549ed93ba0b1c19a881f11ce0eb44e08427137a0d4c1f889fa93bb0b1c40f88e7075a27041a8842713c6277432282ff0d0d278e37184a50cce28fc4cf89c58a12164a4dec3ef137a271451381e3129527163c581e112ad27064f6802b005a129425382c7066a239c1d687010dc61dbc33387711382164c28289e30a16207c4fd864907e20a8c414822d0a2627fc3c589c493ff481c51349e38e021b8c18686d113c61ab432285b093f70b1c47383ad0cce209c380881f066a0fcc4ee86cd0c8a1d242b381ab0a4227de1c180a102a527b617f82c693c71c04371830d0da20fbc35687490b6215ac273822f089927764e2878b145617d451749c5951217d454649c1858e239c1d680af015a28840e9812d0a3d26f6495878b123d207e16388e7015e02b4548881f075a28cc4de8963084e074c096890783e2241a4dec2c711ce2a4440f81e9146526e626e86ac93631b343228748903f0b1c473833506fa) (ReplayFast.packedGroup 6 0x177c23e52a78bba1d5432c528781ba05ca91ac0390161484e29788b2a3cf017405d51e18522289a8efc07b0189375e2ca8a758e1a10841cc4a43856247ea508c1c51126279e00480ba93231854158865c923f01743e391f70179242e18792aa912f114444b48dd8d364a9a465c0a7123d23260558990918b12444f348c3814e242a3d6c0450f5922f62d39212916b1b9c8f048b380822842458c28f2589228e228928685ef0dd417b4895892248d2406c4511019224e0558a74911f1b8c521446788a2119a235c45108d51196228846488d3114423444ff8dbe13fa444c6df23cd1bae36c86ea8a031b7c28047618db61d823aec6db0eb91d7e36d875e8903114c2404159815605620afc0ab02bd0576055815c88f3114c23c447f88a611fa23ec45308f9056e055815a817f02a405f431d860a0c7218fc305063d0c8e1828322817702a405d447b88a611ea423c40123bd02c605380b0816b029c05a40b7814e02da41ec30f1bad20e642388388fcf22f43f347f7907a1fda3eec83d0fb920b6462882c900f23144034879912621e2438c89310e12176449885c90d7232c45841ff919607fa433c8cb119120d6465883490cb223c46e483b911e20ea094c8b50251005645a801490c722d444a4859916a2162401c8c310051ea646187a890c3230c451485f91862222347c8b30d1d12f643584bc893b219424e482f90c61272416c861093920ae433849c9007217c24e433f905e0cfa3f3c82d067d1eae415833e83ff200c0ff41298fce04a200ac7ab00291ea63d48014a5c702bc05681d4a5b3114424885b9007e4b628fdc4af015247ea93ec05108e123c622c88f0934f1b944d34e998dc63a62922c6e524f90efe3ce83bea45b02bc92252238dca48b2141c6e5050505d6057817482e302bc0b84177815e05da0bcc0af02f1479624892228907116c24140c5815a03123b6c6e30ed90e7e187839e873b0c3c1ce47758dc61dd23b7c6e30edd05ce0578172898b117426247738dc61dca071c31301c50cde18683368bdf1b942f751e38dca47922f9c6e50be517ae37285ea942f1b948f145ed8dca17b22f8c6e50be1122622d8488890b116c24245b188be16c2236c45908d911ce22c847288e31164238420586220812287c6e70a1d11d622c84748d431a8450b52e18f3e239a163c777058d229e263856a911b229c4464a11814e06140698a11016d13ce42587bc88eb015c27985cf08e94b3e29c92ce9153223c45452df8eae197296ec05108df1164273846ea5b7014c11e480d808a0a5c2e087ac80e301c4039835c85730cfc41688bd101a0ae296cc46925af48cc31947c5907a1f1296ac6cd0e954b4e22c84e700ae11ba968c7230ab54816031899484870cfc3479205105508ee121801d04754b3e29b86ac8fdb1fb446187f903f120c619f884710611fbe46287eea4d700bc08d487fa4d621fa966c6c50e954b2e1528242a593116423752c7a58e3c5c0c18f5ea58f05fc0cc90a4a58b0a4479e52c384da0242960c7bd0f9323143e452bf852244ea95ec45900ae11c28c9d18f0e36464a95dc039252128be0578a2ea57328a451e877f1469220e44188a7109d4ade3858770a56b1c8c31a52b3807209b405992b1a44a0b7a4eec03913b94abe60c8c070efe3072956d22505b54aae6eb856c87370c3c20f839aa553065c0c0819b1e394a9e35186270bde19ca952c59f0ab54a8e187839aa5431ab4917845f09514a7e04080cca53b0d14161529b8fda03c446187dea53300fc7b55297885e0b6a94ac431078d206e41e881a903320643e75293897e1ab2948c26d241d22c6458868ea51f037408e5289825a108c0e94a3b804a08f20fbc7ed147607da943c0450b721eb23f0c0270951024e07887bd118a1f82048c09300020242546c05d15194a0e3e687ff03f549ee07a87e3916a1f8a93cc7ed1186212243bc8bd10ed49c612782c287330c3c1cc526f83e649a63f68a3b91861fe240cc88f103228ea400c83d10014966254922f8c4e18943565229885e07e244fc045113e02ca542c017004a0a9411e486f950a21ba44fc7cf111e227c9105207827e00ec06980eea14f14d453e90770b29407601884a8a01704e408b476b8ed616526ebc7070731342622f86ac95830dfc2214aad8b32156a52dc3290235126624c849514b52a66147828d1ee51f4641e87d0952b139c2b547ff914e1ffa548c8c510fd2a36136808c94fb14d43b2859494a71b3c3a54a3b84da0b7a51bc0af01ba4912519c43705b528be06e854102e5289e01c80b294431b9c3718590943b16e42df911c942f0d3435585ec94071b8c3788a4293f709dc05149e7807e16fc1348897912e11a24eec0b10f8e1f2446188c50fda1ef40ad80090119270618a823e932b00e4046499182fe24340698a108fe7229c3f9498584ce48aa4bfc6f10a3d25ee4ab80b292d313bc08b49678e460a640d1863523e202d24afc313062200d24abd1f10c69252e1488943807209b4914493f911e206248fc045140524360538041032202c2485c041016e47c43194907911e227a481c4a30b2523ee33284a891db1b8c21088ec8ee31b8c3b848f180a211ca468c385050121a6186810506f20cda3f5c0af072f0c3c1cb47d38fa6230c3dd47bf90d212721cbc41f072d1ec605687ea8de71f2c04685db916a)))) (q (q (ReplayFast.packedGroup 6 0x1562a47c51109095236034847ca91705fc14880b487371c1c1cd5489808a513aa43d21d0abd52163ab858491571f44455548392ae02daa40c06908f54c262959308a8ff220c2ae547d8eae2dfa0a5c14b28f70c9c08a54798f9e1f6c0598001017551de020819f016151d6031847aa8e70634a38c04501614f8e09f817d01a603c43ef91f723ea4f8aa37c0a30a2a1212a36c983047151ae334946984ae17b2382c54102e91c0e38187050951519e208875ea8cb005c0128240a8c70aa402d80c4a877010c2dd943aa8c31bdc3af4cdb91f61dba66bc3ef10d1335636888688737058c1cd4bf599aa2fd45f985f517e1335666b86030bfa335266bccdb0bf2335aa2fc7010ee12ab62928aaca8bb14d4254545b8086516614b80b2a8af000405854558b7647baa21c453288518362ef860d0f5e216aa29c9030b22109c3b753f7a7ee4a1a9bdc03b26f5514601c944f833202c2a26d3070f75512e14b913aa89300543e55447836a1652a22c1b70175510e9558615105d510643a84fea87f018c9a0c039268150f639d8568a87718cca1cd1f1016550de295882ca86b0104059543385b202fca18d1f7102150be49f82de93f7052c4fd542d8966070405f525988b64962a15d1f7282150a601180a2a84f15040ed49c18b662702a12c4e10d59286650c8468945f072c517540d8daa5032901c2692405508e234885110a6202c3e28217001602329d9c2a927654d569aa8580a5471c1c95153838272046a901c03d0b764e0c9018216a42f012c90b5421806a03f4120541f8f8a0232a0ec0230235506e0048088a833169c35654178a7e14f49f9482b920e20aaa0ac8311181504e02585c108d5504603484af017520be42c882ea81f1434242500b807e119c04584c72015503611a925ea817160427d8484a8130ac405f540780ea501622d9236a42b12d490a5403856247ec3eb88592555500638d859f0abd485e99c921724194ffe42788530fca1f149fdd3fb01e14ff62b6856b0d9e1c0c35653fb8012022a336c5350a1212243368590a7f3034c9d444218e1a10843b753f7883e05da998c04926614fd603f85ed09054e760e0859b2739150e2a2854327e7170c2e486aca7e3018c01d848f26f64fbe3dd93ed90aa4aaa9f5c89b27a94fa698e93930fba221a9f3c0bf0cb64f9645487daa7c7017424c53e1836e479a9efc089062a097411c53dd84aa16bc10253db8b824f529ecc1b5250d4f5e3e880b6a7ab185431953bf80a2116493e92c90b864c8c9df9320829305440a4835ca7a71b342e953d18962200a9e7c379066d491e9238466a79b4d8405b53cb88c628b29e4c02f019e08fc18a80eea78f028411f53c5857a0afc1ae53c389ca4d729e0c5350ad54c762cd931ca77f151425453bd85a62f1a9ddc1a701ba05da9dcc4a902ee1c3c1cc53b78f7a1f2491a53b5855207cc9d9c1b501894ec63e5884d23c94ebe1138034a75b207418f53ab8686075a9d4c1b90a5e056a9a0c19126824dea52dc14f14b514ce03b807906b914c6298853309ae1a3e438868ea74f4d742544945896e13fc26b894510e94e9614e823ca60b14ac0db930502b54e8e012823ea74348bc9084147829e051c1ae539f836a02ea9ced393273707d49ccc7ff0fb149560269254a72f01fc1ae539389664e4a24cc1b7093202ea9cac0d301e14e4e0e080baa72303749c7c04d09d6053408b538d8a0a13129c5c1912713122c9bf538780d212bc0db817f270b02ec8fc80b0a42302bc908483d883e20f29c1c269241d4e0602e808aa6ff01142dc937da6c202c29bdc13f0115278e23e89e30175155e2cc8556a6f327fc97553778fca1f329bac28901654dce0e288b2a6e34d7c8fd536f86fa09ea9b6c4b3038a02fa9b5c0af01ba04549b4c22100694d9e08a86d7022d4d9625685df08f14d8e02282890b7e02cc9b0c9ff08d14d7e3ea87c901654d7631186210d594d6e0698185112518463d78610a6b34b3c356862309514d5e3008b32a6ab20b4445535388b212a2989c4ad26254d4612e808ca69f12449a5496980aa25a29a6c02f04794b6e2e692bc823f4b6c19b4119823e006c08c534b807209a498a84f313294d162e585c526894d262a186aca68f014c11e802f022d4d16967856d0ad61ccc4dc534385124cfe99f92baa6834b04058533fa582289a99ec19f099e232a99dc4cf01e14ce62459332a66f47e48fd53358f9202da999c5bf08d14cc62678466a65f1f543e480b4a65b015c2e68472a65747e405b532988421c343ba53278b4e17b2955c4ad25554c9640487cb016d4bd625a92f48fe71fcc24e53238c461884990c4df09da1ab298fc52b02bd4c762928558a637214c98cc7d101614c5e3e380b0a62716fc2459312a62b16fc2488468a62711a42ef884910aa11f2988c8570f9202c2987c6cf0e994c3642a87baa5ff213497f5279a4f24c22985c4c101c54bfe02492fe8ecb1d942c8530981a606240ad5307a3ee02ea982c7f30fb202ea981c6d309f14c0638d8638a4f349e497552ff8b724baa97ec6d30ba54bee38d8634a5f3142424152f790fa156297ac05d24294bce41a8840a5e314943df52ef840200d246dc52b02b920e641c88daa5db067c02080b68b8f171c2e786aca5d7133c23552e98d8e169c2e952e79152196a972d1f50a56056c0098802a557) (ReplayFast.packedGroup 6 0x29605288e5154a0efc554877b15110efe05282c7077e0df420d844b014a0b1c17d83bf904e0efc05288e5154a0b1c5158787154227444c182f307e90efe05288e5154a0b1c25387b3142a19e455483bf14561e1c55089d113060bcc326944a877f19e455480a5077e0b1a33cc0a511ca2a94163877d0cf228aa3d9c8e5154a209c52b8aa90efa28aa170d1f10169082628b8114814b49844da88e1015e02940568de31bce3d2c7ec90950f66438c02193c713e6565405b87c72b220b3417882f505c2262451589d506c60824abf8247080610e442195712b1156469e39595125e27cc3d99261136a564c15183a107ca0f641f8862b1456285455284010d7a1bec39294ab071d4f1e05790951e9649844da93c72b260fac0bf892ea78f498417c89b48f6749844da82f9040e49844da959307420a7c9e38a152b2227ccaca892f07ca0fc45158aa508020d8435e86fb0f660c7aacbc83310395656057909502fe3d2aac8c0af212a3d2c93089b507d60cacac85593a26244fc224842f1455498625380af005600641428f4b212a498487182412b2a44c41468291227e459c19595930c99565614280190056498487182ff0479498605790951e960a14253828905260a5c898913f22ce19343a3915d031a24bc17f83ef24c22622ac9c3ef2b2340dc0c2892e91a7234c4ad557f874655fa9e3c2a505460f3451582f90056006405680cd151207bc0f8892f11fe0fac9e3558f8d7a0c82ac6c6b7063d562e368925eaaff0edc50a957f154956263f380d70f51512e4f9802b003226d412083ab21aa512c79e5587820a06b2944c0af015a4a22ac2c6b729f1560e3be95818dee1d8220ec41d073d4c1e9839234aaff02bc1ed9242aafb07744ad557b8dee101c40e87b71506233c3b0859b0e4d55e643388b8a8b30114a2c89ff282547b68f6821aaa5714aca958a0b016955de39f856ca76f00e402e93b7011955d61bb86d5045e0ce2ab9c48f2a2955aeab5815aaae3019403387e691df4b8c477556f86f60cdaab6c37b0d96497aab5c495017529b611482f3054124ee2ed8088921f05fc0db890e924f249c2a8855314d9249e493854f1275489616d9225016d55a6002815aaacf13ac28d556585be489405a55638d8e268aa9ad5350b0155863ee8890aabf0f942245431817e50c416d555d833202d2aadc04326e955663a286acaaaf14d42ca54e587260b0a02fc05f29c9555602f8088aaa74bd4158954eaaa309b416e554fa8620b62aa6c19523fd0f1e21883c6aa97184c32d554986f20cca4fdc04f13f5551e28494eeaa8b04e40fd5543894200d2aa0c065037602ea434c6cb10d15136a26808aaa6712d40e087572a664e4aa9fc783195d28ee00b8a3aaa7b00942ea8486aa7716740e08757177d54e603a8486aa6f169c2f5553591221f7405d530da61a023aa99c7db0fb222a444685850b0e126c27d86590bba120a9f7c063091e4fbc90755318562489c05a43c78e3e0f1aa97c32b047154b60d28a2eaa5706340ad5529a43e02d2a93c5cb0b8a1ab2a92c6e91306183c304952384ba16cc11d55218e461854a41551f80f61794243501d815e15141ca901caa2b12bca8a551d8a56060c0ad551b8336166c29292d0aa33065c05b5517808a119aa05c52510be47dc2cd93930382016ca05551590aa47dc0349481017613eca4b534b892201749a55513894618f42b7551180c611f2a87c2910165543624b82970c65229e0bd88a699b71c2466d550b90a2241c318550983324e22a83c69509f154160cc93198ab64c6444355038d521a542d3847109f1540650580b0a9ff01eca0254fd83325246a4880b49113049c44444db8a9e1aec26d54fb8dee1d72a7cc3670dd54e5e03e9396a9ef02841c189f729eb0d5c14054f394221f1aa78c1cb02f153be29a8590a9db062c50854eb829a1482a74c8b50a31539e031848d0115539603082caa9c712b423d401d805e007408d526b80a649ac12054e18a121462a6fc4b709ad535e20c94d6a9bb116c25454db82fe51c2a6cc07b09092d565a98b5508c62d62a6bc37f088d407680e8176a9ab223c2c854d3802e4e8a191c7b506454c563e5884d00964c52a68c0530236533e017823ea99b06dc8f3849502b5532e2579480a9930ac416c54c7852602daa62c1ab0231530e35a86ea986f30dc7dd85b91f8530de2df85bb1fd530c61a8893295030c341898a80985f0a34928912c985343dc7ab4c27984e310c61783a3186d309e6138c31075e30a2613c3a9076e309aa60c57912893d360858f4ca97f00fc04554bd808a02caa5dc73f0ae152e64248466942347d48fb84b3142152de4ff80b6a66b4db444987d5000a4cd2a5ac05d00d2393aa59c4f3241d4df6022937ca96304cc01a48c588a223128b6c7cd016d3d3636b8338852b0a547a650e585320a5c87250f7a1ee45b414990eea1ef0a3414490f6850f0a1c79a54af8dee5184393886711a952b62bb88889e570a44145828f1e5552ae41988c6a953011451f8466a94f01a402e8ebaa94b017404654a3831602d214ac2951e51528603e8486a93f014c08a549d9096204a3d6c4510f5947ce2dc85bb1b55224e9b691f31125526e22d9407246e01ec066530780ba4c1c3e35499852218d2a4bc1b50b25279e4f3815aa92b0634295815aa927067ca3b9491a43e)) (q (ReplayFast.packedGroup 6 0x1f2c49f88a923ee1f8c32d80bf01de184c0db813903ca0b7412e80a30032013c254853b1b31363e1ba844a9b134dd414487cf10164bba68dc5250b01084e68d8ddf096a1144054931f04250056054830b06120052109ca0b1b1e368c6c48dff08a202a4a4481990f9e1f1c3e693f91016487402d806924aa386412e80cb1baa37d46d782890425363e6ff84510152501c0cc93f900d2372a6c4d27b1bfe1144054936b1b1e501c91b8d88a6d7346c6ef84b508a202a498fc5252912166c0e087c723ee217c4018653817e194c2c2523780d24daa6ffc4510152344402e936a802b00543eb92149bd70a5c9774d21829e51ea68dc19928e21f3490e87cf1076202c3e380a908a24fe402e806900b6282c93d8d211bfe346c6f58daf9b5e501c48d8db69bd70f140658d7f24aa09d41e28deb1baa367a1e2c28d0789375606e80af029a013c22d9407006a088408d84c7263a37526ffc04506120c142df8293043534860cc94710f8e02a422893f900ba01a402d8dff1a37346c22d9237123634826ffc19928e21f1c054845127f201a402d8a0b24f650540a68dcb009a032c051845b2a72501c2f4891b009a368c6ff80dd034a052c98f54159b12501c48d8d8ea8071b542e8536b83324fe298fd36b04f5282e0c6947314160c2c183931ea7f30c2c1848045289251c29edc04d08b602bc06e953d00694f462d38a16a78f1f943e6890ca4f70114185830528ee133c93d539580a654ba9bcc04526f251da977c309060a010c10d527b833e49ec3e548a7aa2e229ca3852c788a2232a954c30b060a4a9e09f80ee946f069c51b421386120c140218212878b0c1c1828197085e0f12944c28b27b5499e29a8568a4c314ec0d4856ea487166c2929492a017221c3e894769bcf122c9be4d8180d2500a684c9ff25d905260a480a299ab177c44b4aa983224dfa552c0fb00692a8602e9392953b14942ad4a8d834e402a463c8af118e1c9a544c291114529e62548a6d88ba342241fc491107d298e2488a8c94af17e4a88483f84da20fc8f24a4b80ba12449bd4a2b82fa4fe2512c05b2015285609f89f382fa4e524eac0890016085a4e8c5b3257926f628492f9254e165a4dac03925764b04a874989891e510a4adc5b308d924be292855c923712cca0548ff80a24b22073c0e701212386246948091a70704259859b0a4a54d2421c5090a35210625980ba907f507c42948398a4a4f42413c48f25551fae14480b68dfb103437e838f10721d7a3dcc0dd02e11ece22d807f25dd142e28585928ce319c4254475d8df61c9a398c6c106410da695492c686bf15e444442f781da1544a6f42e78dae042c9e742c18dae042c17b41218782084418f40a582422a9405282c10f4628aa160c121154a0b041d080af248628541d189f3074e24bc66a8a2511fd0b060908aa5014a1ddc1b48a2b05820b9c55488270f2a2854550835f06da210c41f88bb10661bac34486b713e60fb48f489b485cf02940908aa505821cc41b48a2b015e0b9c50a83dd073e24bc20f81e112b50b9e37e83691456101c16087b906bd0b060908aa505ce0da4515891b136a0b0489182e786d228ac0578121154a490c50a8401059a0b9c41f88330eba2aa43d8c6fd071d1d760908aa50f2e02921dfc4eb066d0da605281210f462a92160ca8905a20b044ea435f95120d7c0908aa503de0b0449789d507e20b444da435f82422a940528777108e27cc54483ef03de24ba173c0af02422a949218a15014a1ddc200843906d20db44c492e115410486052812105ce1e7451542e795120b9c0f888fe85cf2a2409080af015a07a46c0895a858307c40f488ff2512256a090c2c113aa04845158715014a1e9c378835f06d20dac4c488ff049e0b9c33c435f95120b044ea812114560d7c16681e911a50b060908a2b05821d741dd83bf13691d7605281210e2a1e9c5448a2b15521bdc3bb875d067a0dac47f85170a2a298c53c91eb295a492c463475d95120b040908a2b06be0b3405681f1019a028447f43bf87420edc53689f286bf029409087150f4e2a245548a2b080e1ddc1af8a630eba10e40f483be8ebb2aa40908a2b080e1bdc0528777107e210454188672b0647ac2bd83bf87420ea44ad87eb14290d7e252835e8583048425282c10d621aec5508a6306bf144428b859111dd0b064c4835f125e048451582d306d22aa42038715014a1ddc05780ad05820e8421c883f1506560c2b981d5151215ec4ad435f824228ac16983691552101c37b80a50eee0ef421c884110ce1c9c2a98a888583129405792670361077637487a682432aa436d80a50eee07744ea841102420d7c1c0837f06ea0df44a48aa111fe27cc4c4895b0d621bac1828247024650520eecaa90dee02943bb80af015a1ec420b89890f4a0bac55082c505821ac41b8864f06ae1bac45b8a830ebe1d7420985732af9048655484110dee1c540528777015e02b43d28a8915421ac4090898906e21bac45b8a830ec215cc2bd857712b629e420c813503b9048605287a515422a243bb82fd005a04844f983bf28ce235c45d86eb06e623fc33c8253137a292a33cc0a105010efe25380ad056219547788a9d04a609ec11489b50c9a0a447ea412188221b6c0528777015e02b4182836729f222dc541875f0ec20aac2b9857b0596256c090841903b9) (q (ReplayFast.packedGroup 6 0x19b23b2c5050ec9537e6f1856a8e731ce42b4468f896e1a3ca6f46358c2a18d2ad0c6151d6919b6336945cab3f04740178240ab3b0ca4a68559b827a1eaa9c1c1f5019e4e0a973c4ad0bbe4b9aaccc3eb047d4b9e2dc861508d2372c44b8851059e4b9aacac9070c71564e20c83e5088556461868311047d5636002951c866708a41bb83eb066556262dc8638ab07184c31a533380964ccaabfc30d06221a6435585d1047d13f61a881d6827709dc138835c82530344035813b09fa04a2abec1a502ed55ee16a82d117ad55c6096835ca52f0a3c94b5229837248a2aa8c1ab0ad554d63da9584aa5f163c3d3552b805e08e2a90c32b298948a60c09228a9f30afc8ef52b5851e4ad2a3ac52b28e94f6621b93d92601528e0fd887f0abd2216442890726011fd609f8a2b0fea1fc4a40c80b13ab176c4ea547ba7b218e2a3ac1830ab151ce15f81d1018951be21b859d03f1512606e81a5022d4bde292859b032a133c97b465d8eaa1972a1dc53b0add4a6e09f8a2b02fa034c94d541f837214bc2c047f3815614bc3f98a2aa7b30b7c44d8812a75f06549d753bb81ba0694a4f53af899e4c729c6c53b02e94d56292859b26a934060558d00a6a31504a1d534d8b820a2c3195325a7fa12a293dc419088537e621b82de9beb066c2cd951b10fe48a26f7cdc50ad61d149674de39b8a1ce49674dc58ada15c427492ce9b83065c0fc4dbf8a764eea6dbc43303f136a60c8817f0332403a6d2c237275d09cea3286d104e5368600d934c9b3f0c34188824084e7519451d8273066d366e02d9351147536660d9943b0361365e295818d0ab5362e0e580c5004605e2244c6e50dce01ec2444d89aa2619326afcd5f21c135e629585251d15357e149913c9a1334249984d1d8dca122268bc1992639344625694749a0314bc401473d865649ac11d813904ba02421e2c13f26f6002407743038f96176c3e388550956295c90242138a5e06e40ae4159861a0c3c1fd408586260c3c0bb4015a71a0054142804501661f3c40580851bea0a1414f82cd042502160648dc0802b00540428d5e82570114144932524190216a3d8085008a04ac042941e825702c43e7883b078a3712042d449008a1cf42d980850e8e37046c48d0b0256172c2e2815901621f1c3e591f5109a11ac2638d110e8e0c0c68092cf0ad13446263830b060e057c291856882b3342c0bf8d9a825701146cc817f02b202c40dc87cb1b6e213429a812b08d5342e3a38a0b835214ec2b640858e7a16cc0428da126fa12446888a0b018e342a688c0c71a39021639e85b32892021402294730f96213423584c71b9e49ec6888d8b29f235e2688c73d0b6636246d2408586120c140228451014e37bc6cf946f0332522406e81a527f24df43e787cb1016213423584c7010a0864a518da8810b016c12e808524aa345a39ec04508a2029ca3d873d0e8e193433f84a31bc610dc6cb8d9b02fe056405893f9036a1f3c02d80c7018a24fc68882a92aa1365e0d4856c8e7b1cf424880c71a21362e0d28d788e7b52046fc947b06160c240228451014e51cc3e787c70f961f3449f88650f5221343ff805b08ce11a42638d8b1b9e49ec6df87150e7a365c2cf843703f21e4c0da8603018a0aa416e4dbfa4f6193433f84a31b2e167c21b8d7903f206949ec4d979b2e36fca8cc0dd034a528a6c5c4c702f606646c58db129f30374a51c053291b0cac08e4df99bf251ea9a4c545269152066cd8a0b1b9d51eea248dc0a8e752246e7546f9afe49ec6f74d9f9b3e282c6f7544b89461932a24c0150192357aa21c01f006608e20acc30b060e01140bf950102b10c96192823aa87703740bc525f8daa497aa0fc1971b89362e0cc81911b155056373813506b922fe40788bea7c70fd40b183fc9b4306640bf8da0a5bf12c496f5391891611a29c6c0151abd4dd6195823aa6e71decabd536b8532548224cc17d09314c160c19304a4f3012493c52e581564b9217bc6c305ed4cf60c6952aa67301d4a37531f8a5e4dca989c29728754aa6025931292cf029c4b348bd8dca22f2470c03b25511ae625788e082431ae409052ef80725462975c03b27c54b5e14c94a2985f0e8461750e585224392928c29124a1052e026814aa46f012c99c4f4d88a24cf20ffc30903fd12f622a84bc9c3301249754dff86ce5632203c4072b0537f6257948c9bab14f49c64dcba5ae11a266bc1d1084a0312618c3791e9902fe3688cd6802b02fc02284510d06344402e80150cee377a05fcdd5008a032c05f8285053e02cc3e7880b04270c246e0920d1b4902fe6fe8dd50196084c3a3804508c2114433b867f1bbe00540348dcb2a7217549e885a70bda02fc1a281ab272a30c42eb832f07f937f66ea82130e8e19340658451008a187c6ef801500d2372c3108dd51b8237e4a9c8da5017e175450b9394802b00546e04df98b7e36260228d889bab37546facdc5008a37d26eacdd51b81047e08f823a9beb0a3405987cf10760f126eac0cb1b8a11440548d1100ba065c9fc4daf89164aaa6d1c1a72721084e1098dce817f35e41098dcf00ea121427d80bf0d0619dc33f8df91bfa243425a87c710be501c6fa8587838216743ab8586817f011418480bf26ea0a243e7880b241902fea9c85dd00ea116c33b8ddf056212d4022830b060a064448687cf0f8e) (ReplayFast.packedGroup 6 0x46a465d0331a124562073c0cb01cd19b60c88197209109ceb0c87c71092229a073c90b050a3ebc022845101ce52149a5937d0162232c2d987c7098e47dc8fa885510be366c73e964b2b9e4e4c24c93811dca3a34b0c853524ce02bc76b961304e619b477555cf80b601a476b86850cfa50142428eed1dd63b9427d84b50b0d4e069c984991dca3a3429a960a9b37011405887cb0bb61f1c42a91f726fa16cc7d7805d276e366c2fc8dfd2682017482d9393280a41a29a5c90b290a3ebc10c81911b2b01740bf817b008a36546c990130332065c83190490a7659349c081df0ad6282c26384e909ba1cdc2338a6d109247dc9c980bb20d212d49d0906ea1bf14d44e240e792163ebc86f80e69f874d2c02e9341204d08660c88e7c81cf01142308f9f1cce3f0c61b826926664d3c9be885110a6002c40587c501ce0862485c0cb2cb652147d7890b2b9e3acab09c4b527264aac05d8ee51dae06d44e255cf808a02c43e585db0f8e21548fb937d0b66114446582851f5e029c02e93811b364fe41b79151272650148af490b850a5214b2d8db91f5e242c8cac19703324652485cfaf02fe05ec0cb90a91b7e14ec51b841f121536e67d7804508a20cac6dc95cf26fa02c446585b30f8e1f2c26394650bb65464b188e8d270e284476b94051dc9573e19580531f5e01140bd95cf2c261ef4425959f88d2119c2d984c72b3d573e0cc8ede9b733ebc0228461035658d4af9885304ba1f443e294a5016205fcae78e8c9087131c6dc804500ba4e049c9813906de445c4219108acbb13aca5d565b9f5e5214065965b26963acab2dc04508a23a8402e965b26fa02c446593b70f8e1f2c26385f923ee21542ed8dfd27264e0488491170272210ab2dc17b033205fc888907f2cb314ec50356578b7e4442b2ad48521bf3ebc7598faf2696437ab29c3cf02f1594603a8484ac9f0be41808c38ac9b58143de564b9cfa3d3476f5649831a284235cc5290ab5133603a80a3134614821b7c045294a0dbc02e84af0d725444a0891fb0dbe0494124840f067e4e4c266544d89665132b23c17f218154760db951cac8b0f5c08e5643829a4eeab09c0452c260974a5256418e8e1932a42cfaf1fa9071625a852f038a52126c4c7471b113ebe0658faeac7f01d492a4f958322065c7ca563daada046aaeec3132bb94a1e0d29286ab2f565c1c8560b835215aa7d7c8a32c1601142dc846910a61f447d7890d1cdd58ee0c881971ce558d623484670b66131cb1a5639898e499ab05c0450b7211a442987d11f5e582ca448eaeac170a647d78ea92c163ebc9bf817f2b9e3a0ab1bc1b7116558d6029829b065606acacf560d8332064473c4ec5832e0664762560b9146582c7d7c0c923ca214c3e287d1109247dc2dc862b008a11849bf88a302f60a1414c960d28a224340bf8faf00ba4e044ca81df04ba479c25a96352c2619f489e56358cfa40d27d7cfcb1f2257cc195825d012204e49dd811909d63ebab06c62b08c21134022960d270207b4666563388be16b4254483d946e36fc41e943a944b1424a02851b020a2892546c0dd1519574618695d0ac270114b09832b272a16cc0178469293e214c09c87c5270158c614d873c878b064409f83c4abe7014c1959613272a00bc101923b02390f1604895f3078958be42a87c6ac5b49b4058562b95061d82b14c0dd14b5589e0968152ac4b06449be56238922122c76d4dcb8c2a16e46e550e1852e43824ffd2ed13fe3862a1cd4390c7158862598802ac3f260c11f5595ab2a1f3a24ec49d243a1572b0ec6a50e91131639b8745259e1ab426e8507098a008c242561b8c2a18c2a26c05d2899586629a9514ac2f0a647e55615944e4b049c0561385364dd244fc615113d50e60229438ac234e5ca02560f8c2a4b62b06c80d1f6d582e14b8e92ac134d240bc536b83464daab03c2971f6d58163e4884b114d580e0a784f10a4158062b489b989d226e2affc199254957f60bf95d9837251ba952c71b25494e0eaec81b9270557ee36d86dd0cb14eee19593baa877069ca1d4a2580462892afcc4b1283d2a762cd8a9c9b1715046c555f7835615c2afac1a7145d57ce12e95f1862a08eaa5dc1ab297557be30a9220a72301142dc9390ab531854148922081b7036cad445318a9a14c2af6c3d3022957ae0cf871b290557a6246920494b7014c52d4d0189563402af3c26d27dd54060bf95012bb1579614895e38b72122c3d655e1886e07eaaefc45f040600d2aeec30d0235187630e852d1005576e29d8178abb305fc9d455d78d9a1762913d2272a1d57560a69520aba705344cc55d186ea0d72ae7c4eb2a31573614b90d2ab970a2486f52798a5649e2ae4c4b11a0152ce01f91e504da52caae3c4f10662046aae2c4fb036a346aae1c52b099e06242ac55c18dce1b8c2cb55bf851e1c8c31c55bd99ae1c2c3b755bb8f323a621fec2a307f956e617383370da215c2411c6e10a3d203e4078822ab6f185441c55b58e2a15c29ffc05f275949be0dc926f1455482630a84ad1005133643c8888899313342649208a66300fc09f9331099e06549ff55b388361dcaad8c08b011a04e412e94d0ab4f1384ad3552189d65482ad7c84923c9521ea43884eab5b1c3c1ce55ab837214bc2c255a981ba075aad3c0df1ba956960f882deab47080c2d8466d88b6))))) (q (q (q (ReplayFast.packedGroup 6 0x28ab69c26d04ce3a5a823c1990322411a617cc2f2da55abe3c096aeacb70ebcb2d53ed89164fb2b01c6ef2c0534062298d00ab8f014cae355cd85225732094c1bd02514a6e01d929a932312d44c8567d870259f29fbc0dd27ed598e02b96628f6310343d85195808a46529dcc0af2771277605589dca7f700ec9fd542180a650829e4c01b27914ff625193fcadc31c2425456df8922039ab6ec491132954ce2ce9532adb7122c073493b84ca00e4aad91ef0f96002c49d5457a4da51c2986c03d2619502ea0588d30f8e515ab6cc4c72d2d5b5e25980a923ee200c0069392adab1854258865aa413114c90452e5831a12d40db92e50f8e513c000800526095b4e928913a9057185441593d4ada31aa42e942178516085ab67c437227d526630a9498ad9b0ac44c25679852e1854b3c56c5ad8a2122b4fc0552d3d502625a9408ad971a0c07352c389224b0ab64c66924455b1e29d84e70ad211b436692d3015e4d4c3229692ad8b21546d756c38b7218c2b60c71b0e4644faae5c2912b955afe02180b2a96f4e4414894b6ad7b0a4489356bbaa2a1f1ab5cc5df0c2a12b432d56b78cf60b12accd5990479109633584250edd43de36692630bb1439687290f6ad6b0a241489110ad6716e44ff56b188460b22a0ac42328295abe3bc877f19753a860228ea1016d5ab614b829121cd4c6e022931b08d55aae8a38f4f05163cb2b54d6a52d4f451c2dd8f2cad4b16e42df8f3498c7318c62485fb18c9553eaa780bcad4706549ce56a18b5a121ab4fc4ef25915a7603f9630ad3714ecb0256998a76069c2b5466f8cde095cb1856979a2e06649f4888700025a563e8944eaafb1514abe5645ac8a4982b49c5a90ba536666cc8704ad23150405794dcad1f47dc90a53bf815e4efab46c04508a2029c29588030f8e59dab45c01700fe4c9c23852b58c2a4ad2b44c1cb0b294bee148955d0f9e1f34483921d25f6126caff5687a4fa4bf447f56858a6a1d1c0d5856cad0700e405b568184aa16bc2f7567f836e5042b22c1ab01ba59146df567d8f4a23e2985c5cd24f93c5e029832b048105867af8f0103123c5a098c6210b6103fe098816101fe4c2ab3dc48b1b0159e638d897aa747013c9d180a2acef063405855e18b3e5782099c4c30266038a420c05d108159d603d84868fc302b43f080c4ace713ac08c520d8016483230fc61f28b959c647c8520acdf370c1448da69043208446b566d9bc20ac46b0566b853e0fd2b34c26705bd599eb30828d1b8d078e21789a883bf078c0f381df16ad078e58081e31595509e8fc9470a3db011c8f6408586960d3c187831302e2509c0424d9d9af636fc6ce5665a8561f1ab31c311061a17341205661869a0d2c1a0834f2149577627595dcacbf2d7c1d78b4eac9b06a4b2655dd809a0534aee565b8d7a1d72b2ac0d32609593629d8084ac9716ec2dc8f2ca75305fc9d45647832e05fc8515635808a02dc3e789072bdd4ea68fa95c900264ea2abec0dd072a55f2b18c5ad0bd958be0ca8f64ac2b12447d753ed9b9657bc00093ed1131584e14195370baa08f2436c17f2159216e436885aab730de4adc560b83960312ae7c8272c5e5142a29c50528a53a8675087caab6315040e585929bab03846ea559fa7e23c0a413c063104d41260dc8a2b0a5e4122909c1b924255566246943ea99b0374abe54c78a56060c952498980c612b44c45485807a09a49f753d7a7ae2282a0fc71b2c354c36247806304d24c34955538fa6ba5902448c8911455257e22c805112bd4e0602194c69123507c3fb8890a697435c14b8f3e9ccf16ec733525b9342083c4db47378b761cda8f6c31b043546560218041203d42a60ce831b23da02da852cd351a660d72824c7ef1116161266ac5bf19a93f0e24d85849d4321342354e6798c62f242fe8c64830b06148524e3b8332591a6edc17f218536e671c8e3b06b9366e92d818b0346403a546c1ab271d28960bf81912025232e0bf8199211922be0cc906090db22a432c4843825a075a39bc2970c2a230a2dec73f1415125639b9558878b0a5c86c436f8e961a54314415d8b7e27fa074c32b00a6567a073c0cb290a03a4073815d06de3ebc465436f82ba011405987cb109a4ccc3e3885f10aa47dc7d7866d06de0f14ae793931dca14d4b09867d1dd50f1617c8d9a86df3f0c750415d9f5e210c0ae836f1d650e3648d8ee486df3ebc8ca804501661f2c2ed87c710aa47dca548451014e0174b0a93f906de0e349c99151008a02cc3e5884d08d216cc2ed94a9098e0174ad88329061a3ebc8af8ddd04310e360d883c482bb210c7d78eb300a6039402280b30f96213423485bd0b6e16cc2ed87c710aa47dca5484c71f5e1144053805d294a56c454685f91bfa36549fc913b02ba42e49c98a25218d05762a491f523ee4f84a6681b7092a12e40ae84d7071a21b46ed88ae9b2b05fc0cb90a89087011405987cb109a4ccc2ed87c710aa47dca548faf10863a8239ec05d26f50f1617c8b38843315044e29405039a4e5a074c0cb078a412414d80e71f5e01146dc80b329521f1c26391f723ea217c10c80e91b36592cae7938084333ebc73e8d951b3503a610c80e92c290f1606590490536039c7d780451cce02cca5487cb098e176c3f1884d08d216cc39e83c51f3d412606596549a13509c0bb490b87d6) (ReplayFast.packedGroup 6 0xf2c1f1843d0cf657442ea82592e3a533443689170b7202946734b43935e09e404f83e116862e0c1958b6705f6561a5c1c9af1686027c1f08b82924b01044924b8393ee2d9a5a1c09903322d0c148830122512dce3008b729687026413c9158935f027c62a8b42922f2cec4d58917136e26bc231886c9687027c5fe837902a60cac28a809904f20f7c1f083cb07c6317c20c841b087a1ee42cb958716762e645c18b4298bf0de43d2844a98ab11044c14c5383420ce25fec6cb0dc2027c1ef8379029a0ce402780a1034257445fdc43d13052d0e59d8b3d16822d0c3bd91cc8cf3339433c4b3b96762fec62a8c5e97f715542a98c5296572ff45fd85530a9e2caa5fecbfd180e154459a55438f0a1dec6354e67ad6a3dec1458f3097f72fec5964c558aa231526dac6e51be635147148db50512399a253c4a72a855c76252849f00695bce29d853701c5572e9a59146ab0f572c9295369aba21b945fa5357ade6112a04cc09f07c20f8c1bc85710216054c04f83e107c615c461883df009e0264794c2710341026604f83e107c615c4618804f02160f7c28984dd0a2e4d5c252849f0a76038c04c8f28a6af027c1f083e30ad93ca651d95df090a2dd204cc04f01324da213cc09f07c60f7c79482792e5602849ab53778266038c260851884f33ca404f837902a60cac180827907c60f7cb9593578cee1934b188bf4a58b1b9c28c4f2986020d441bc867f0895365672482691e51304e253864c97073de40bf90be94cb33942df81951df524de250864c9263512c2ca4925833e51dc9bb80f68cf32e0c5b8854f16f1027e1bc8301013e0d4422141618af6104cac0409fae5619e4ac38c1302c20c04532837904f648e404f8099045e088449189250c0224e449b8034924b24c405280349247248c492803494cb19e4ac3816116ce0de436a925f046e0c0433c958702c20b9c9648b3114ca4c9c33a8448924f249c4954cfba2464b1489d4ced8d6a1aec5c34ce98c0218146024b818c062fe25bbc37129852cce3c2877b17112cc65988b3296cf2d9c597cb2f0c0a4d5a597cb810c0e2cba33cc2e70cf202fc58e971c96eb17bc5fa4b1d8a7615a258acb15163a180458d467996ee2dd420c817100460de43dc83370daa1a540708705060233a4b8b86791b2a0a9422486750bd92d9e67d8b668cf30de433c4ce986f20cdc36582e70a3105860bd8b7508322ddc0b087b919d206040cb8f1299d33cf40bf9086830b061489d4ce599ca15442a98ce899cb33942aa8cecab7317c45fa4161860211245ba841916ee0de419b86cb02a61a5434b82e70a32058445a867b0bda54e20b0c17b2b721c140b05721893e16525fdcbfb0aaa301aaa4c41903ad304e1bc80fb18252e2e3bf8b8a96fb2dec5be877916fd366e1bc97209b2b1ee40b88da12a910686100823c831f127c2b541859b2a06820b0c18f02c2366c0cf818482c3063c0b057318afe22228c9d731232644eab98c71f0e3a4692b97c299228d5cb65b18b6d0a9e2d92b95c7a513055ca622c85d0ae4f10645b54b698b2e2c5c89c4b3196d217ec3038b3096d32ca42fe8b68ae4b1164b91c6450ba13426371841b2ba133f63bf878519f92e16600860719992dae68481d296672dac59985ff17095c860828152ae3f23c40a9571d820a06caaedc1b32bb606b20d0c1811e41063eb8e81a11df2063c78341a1830e0682b8ec19d1b355c6e3bc8c0899f72ca43018b6a97eb302c5fa4c13866e1a5c0714c0d8b723d92605cc0b0bee18143008c129817302c2fd85ff1819302e605860719f531266328bc90c0e3122b8cc77b18353426684817099cf095412c8aa496ef10545bac3790602110a58fc5550aa6339a58bcb17163e2dd42bf8b7e963f15ec2bc8b76962f2c6458b8577163d2cee59e8b410a9e2ceab8bc4870a1d2a960848aa4adfb0944b7e56b1849e030cb5851e9880647a2b8ad5150f755c4e33582c2ae23189c2545695ad2a221ab87c54109165452b86c19527d15c2e2479340955b1c6c5565709891a5862b83c05d11a5525e05491f7100602ec2919496a89b0704a265705a3f24e4a9afc04526be4e4ab81c30326f909ce29a8272ae0314eca6e5361807e4d845135283a8a2066494156ff8382502262cc22918b11ace35986eaadfb093401a51e985a247a49798438adf71c243b64d8983563622b7cc4cf292548663be81f89aef02b490c421d8a6a1424a0289c529de01f46bb4215807a0222003c21d000e0852b7bd6f721d609b474e56f784ce09a475e46298ba21a4c31452418d264902650cca1074632eab7ac6a90d46151ab79c351068609e29d3c05d107f00fc41f4a7988b2505c9d3489d913a4f52399c7330c7a1d0453c56f18a825bbe9a892871bad4c4601c93111bf9502e259819928154ec69d89450addb05fc50887c729b51ec641987b0add715044e2543f891e50fab74c4912661562e2679242a957166ca49541581a65402647c4e924cd318615f80c48e4b1b4c27c86a924750e4637d872529560e4262cc3772b151cb612794148e531ca4344872c877f0dec1df4c57861a0ddc1ae4b9f8832076a5cdc2292ad90ec61e083b1191d2e665cc8c57173615fc6304b9998b22e642bb8b9e98b315e42bd8c5899270e941dd83b319255b9e1a283572d3e054ab72c4590b864d62b71c05100ea)) (q (ReplayFast.packedGroup 6 0x383470e85b909161eb46a449af856212d4aa7491d9ad2192c70049199ade192c70d49178bbe294248ac04f2b2124462d993ea8c9701a425782b12a9d155621b8bc2898318045ed40e38cfa038c6e142278c6605d62d9927c81c719ec33b8dd901c60974b30830f1bca4bec21b8dd105be204c3e4890d29163672071c6770cf6089c6ec834d06960d041a78175009e55fc8528de525f6038a0bacda70cee089c6ec86990d56174c93e867d04ce05d2220d50f2d7e01146d542278cf6089c6898de51a6610f621b92b2879716cc2dd85b91a1e08dc68c43358b6616ec2dc8d5d1ad208de02b9590844f19f46e14175a3e60a8c5e441098bf62a8a071d2dd1ba1027e3e784a7120e131cada86388133103c09182ca812b172453c407186f2027c1f183e107be026436a855500e202540a9810b06560c0407193572d3e175c2d3810916c65bdc5e58bc50bf62f32071c379013e026436a855500e2054c085832b06024b1406680ad087a1304ae88079154a16acb4f85d681c3162495b409580e2027c1f083e306f215c4085815280e3155404c809f07be0f841e583e3066a110462f832b045e02540708071015a129401695770c96244448a82cf2d6e2462070c22f06561ddc36a83a10062127cabb8cc702ee09d46628929127224f448e891319da2ddc2a7891680e3025404f8c5f0656026411b8227045e15541f083e3006a01c4372869f01c6282c0ba80e11b1a064459841758dca34bc6a28195166103863728199166101c604c8c5f012a089c11b8035013e0cd421e837907960f8404c85550882317c1958237044e08bc36a830d26ee03840ba86a300e2031cb5b4175a6ee038421e86ad0a8a05d406389af03b619fc2c885d10a264b224d7c0e10d5a15143b181db02e9249e89282911e7d130622c845f0bad042659581091662181c2ff8b1f135d0cd60658334894f011451f846a80e31b54186941900e10cd604a8379066a027c62f832b0aaa026436a83e107960f8c186844b06aa10645b884a70ae214644938274894f130425380e296e308dc11381712e3a15b413a433586f2027c62f832b066a026411b822716e21b541ef83e107c60bac04a8c492e3a331c6d289111232245418082cf0059331e22e84590ada13e2662c92d12563692624c3cb06561b541f0830d0982038c49984a786aa10649c6817509f215142e3433586f2027c62f832b0aaa026436a83e107960f8c18680950a321b9c662841908360cd42538133124f130c38281750a8a5064b8b44a7846e089c36a830d094d0cd62b88927066a4572253cda5094e5c746244cc58196112a62fc09906f205349394071861a5744038825a98ab0bac55e86730d0d314e31d969298931c4c5364c0d8a8253325fdc199173306448174b8382fe06448034b73852240a2175c41705d6112a5b8c099029a55d25b1cf43168744a414490da962f376c7be486d90da3d9233cc41b0ee1155604c86d52cf911ce0ca8f52887701a46d742c197fa58bc78142759b522d0c78e817d1e0d03ee1489128813303ec28b80fb021630c404f83df06f2026421d815304f209d49b44279809e3ca20d0d1f70fbd026607d810b1862131c04c8279013e0f7c1bc813913ee144c0a9809b034234241608f4308e640f48318d8d0522574420c859717324182239c315008206449e380f68583027c1ef80fb021627dc618837902a6026c0d08a3b05823684aef8513098e026413c83e1079604e4239972729b22dd2239cd0907c20f2c18a81710b2e11cc2aa89251b522c5c6c890692ba24bec21e906c8aab34242cb83e116862c5c7a244738b2e11cc0ca8b17124a3d52239c5971dfe40fc0cc8b1682af060c0ca900c82131554b9640fb96c6027c1f083e30cf2055c084809f065611cc07d82792d4e09e407d809f02ae0cacb524b6381f602647a14b3b967646925a1c19503063be2532d25305163c9a2aaca650aaa15446684a65998e154c662415786f2054c04d89f7013e0f7c0ab8bfb1685055e0ab83792e3e03ec04c8279013e0f847bd8f691e16133c0ca8b7116e62d8a0abc3792e3e27dc07d809904f2027c1ef83e10796055c5c18419087a10ec4c18a651b4205c43a78b6694cb260c1f083e314ca2d9a5c1c15706f2054c04d89f70132027c1ef83e107c62d0c5fa83010dca57440d08b830cf22cac31786050c06337a5c1d1290516436a532d6ab24a629947334b3b8b7643ea0abc37902a6026cb8f89f701f6026413c809f07be0f841e583e302ae10f459d8b438dc21b2c62995d09677027c21e844106f2054c04d971f13ee03ec04c827907be0f841f18bf50dca2cecae881a12d523d4c79882671791055e1bc89830602112c20c815702e23684b548c4882af2cec225841b08322d9c6068156935f33d42a88cea922f55e43ae40fb813209e404f83df07c20de44d78b4301f627dcb8f891716ce2e0c5fec1990322413a48bc3df07c20f8c5b38b3b0f73064483140fb935e026413c809f07c20f2c08480fb06562ff448b8b671c761ee4a66972701825c749ee8bf497fb028417d827c922f0c0448b4157986a319462d8cfd173a055c862491786f2027c1f183cb07c20f7c13c89af16860cac084847316ce2cec04c8db517ea245c22584190f7221b45c1c8a30b7231943038bc8922f042423980fb1686026404f83df07c2) (q (ReplayFast.packedGroup 6 0x5f48564db988361e741808d9f07ca482c22583470a3a36a43b8858d12920e0447d8909127207b45494db582fa3c626d4c6650ed240740eb451d88360c043ce844b0702482c6cf83e707ca3674ad9876f1b5216342c786930062007c28e4da98e121c2c20d83010f3a112c4a484a89b4f0c046d2c3811579368645d95848a3b0454663851c9b3f1e745344d9d86ea0f7c2224d938dca095c1ae41a1acfe06844f94d91956249ea6c6c19503363c026bac43705b935beb4085ef08be00d26b5c1a72cb1139627284f72541358621781972ac9357689282b12291299653295871e8d352667d8c2f051e3cea46cc12511b12996ac38a6498d318548a9490b98d2242a6a3c5950a1d208e3738822843b53fc10e4423849e108a6a0c0452a1d34f614f938e9a671794a9c4d31891652a2697d1f70c2a200c006921499ab099c66a485b8bbe216c4134d2d9b8a37bc26e8494898b13146e24d23891a039a68cd2cf2649343e37386e5090534263a3873f0d0d13ce27992c299f3543c8fc921492770a2449d4cf799ee33e43c38cbc9a0f0d1c1a181da9a0703b41904c6d8c8212a2635c3f5184e448a634cc6918861de46204c698f021df4634490b98da31143c38c6a89eb242c08b405580aa13d4b224cfd86ea0df411f4ced99ce0a7c49b4ceb853e3c5a673c7350e8629b22abc5250e36155a672c03f2845294e3818a52838b16740e24c1f8a4a307a662c54102e5256e263895a991b18549894aa585222a92645c28b04ca554a644c0c324fd31fe1f284468ec714fc3b1859481bf037c02981ab0656139408e4c7d8a7a12a25b0cb8916ba2d843bf8b56971331f45c4878316f531f63c0878b16fd31ee25982b10eae197a631c4e32dc9317e03f85e9090d1f4e02e94a50fa64852624c297144d309693e85a72d0d308e2458fae983f02a4b104405860a10149008bca98170e0447c4bdb88364ada5eccb7100a655b246cc577080e23642814423884655c25e5c6bd076e0c7a5bbc37b0d96047cab6468b8a7e164226bc6890d16135a46cc87911b12dc6365956e872f058c1cb4b2b8d960dec19c4137826e52c2177c2ef2abd2c7e092814494f30f74951425184a24772393c6bb064220943db8871119e135c3458726923f045c08d832b0361247648d87c69233185425a87be8d57212c91b434d8196370a189d1f727c109fe18783130a8253c20acc1b51379038e3ab9048812f038c04b82852cc21aacb37966304fe372433b86a11bc20564a9c80c71b9a59ec6b04159812e0a1435580e32cc259bcb31827f1b92599c1a68341061a0a04689823b092216cc322937d02f60562355c0e31b86598404b82911bb109fe6e180e386821a6434288f90cfa1a843418097050a1aac17f8a790d561a64188830d047208ec02b85d0812f025c06480970196038a11bc91f144d038eb308d13012e09fc58f82370b66246451f809706821a6434288f906961a9c071876f0d421a0c48c891d1ade38f402e8b2b091e386c97c95331c5d2caeb278b2b0f161e046694b2b85f2313258fc0970d062c7c8a3891d2dbe351a58fc9190c2a2c7c96c8dc8963f1a6404b86830d5617441a0868511f2038c3508d191a0616e40738c0b05e6318a13fc34d012e0d0413f80e30d421a6434288f90d061aac53cc5d317e924763418d22846f015c11b82f31b3d24660718de0844f09b440d409786820d341138097018e0a041a5867f08961a6447c80e30d420c3c1868bf50c8e19141fa8c271b8d206e21b923c844f089c6a380e31c72370c04b881b1c3624540638d22922b00e4af3481b812e038c35096748883166c68d43cb83720cd63ab859d177d089e1a6834b06820d3c8528097018e344c04b80e31b861a84b3a82270072579c6e64227936a387204bcdc3069a0d2c07182c90d320d041a7891d2cda089c04b83cb1b71025e11380e3012e247419a9539103659b41a6834b0592373434c83410bbe2f646118267088219fc32388f91912180c64644419b76351c027957f23f61f5496e969f0f92389ca3b8d92844f038c04b891d066a54e440d966d1bc218ac3558699123257bc11385d11c0224542ef8440844f1854113491991322284430968f0fa25ae400080b31a81206e48e83352a72025c1a6834b01c60b246b5966d01c635d42ef8bd91846099c6ae89150b66191c6b796b927d6229219ac91d069a0d2c07182c90d320d0419a881b123235ba40dc335123a0d341a580e305921a641a0834f103609b402e89af1b72246633f88f91231206e19a891d069a0d2c07182c90d320d046928d2305620f2e33f88f910350cd604b80e3066a29e469283cb1a062a9630a8633113222848fb87d1242a00040594a7984da01744d78d492cda250a19acd751a0e0cd46968a3f944e26768f893d4923b038c350444181c6378415884b50c2a196c45287c91136110469892891a79025e07186a1069a0d2c1648699012e19fc4d189199b8659b440dc81b1232307c63f86470bea31ea48cc5f70bf630943238c8a903731f46118c8d0c8e1804644409781c60d041a6828104f60d2c16486ab0d32206c2e884591b8608b407183132cda267404b82229037038c12e8341069a0a04350953924fa206c6fd8de91bee4fb46f6481ba4fa28fc48e89192bde4fb44508d6b1036532251fd27d069a0d2c1a0834f1b72) (ReplayFast.packedGroup 6 0x20cc5cf849f0ad6252424f8bb697b7031c4d74bb787e215a25cfc8b9135e20d48339559018e3b8a419c549035e24a426780c7019220cc7404b81803e00c44a484f5106a0a14a5e88b9008a1f2c2ed813929ce053475b4b51ab862c7e4f981e7261129c60e58172935f22e41428835297a1f2c4268949135e29c414f92371f8d29c64d78285106a52f43e5884d272240024d7c285106a52f43e391f7008a25249c39411036a42540b9c49f02e5268622c845b23423db43e585db22624aec0638ed092e301a49af4951a58248124a4c94905f244c24a4c8b9227e1164166844912923db4217848b143d25261668449117244fc142845912a210bc0cb8a1f12e23fb44a4881310221f248fb955d016e59fca0891a9008242d40da8a3720ad252650f845b05be18144a4497188b2065c2178027018e3b4497787cf0f9a24fc3ff82df05b6021c9da4951859a112489f8951085e287a4a8c48b117125262ff8607145a28c44c68a34926b0aa413682d69227269c4bc433b8dae0cea467d3cb14450e961d289a9075627921d2c3a50746268245cc45b22a921e69db931110e317e49be486f904e3e2a3e9c26d0fa520d622c914a90674aec89848259a563bb46768ea48f6f1b342e847a1808a52da344c011001647d48fb86888ebb02b429f97108467089411980348ea30d1c5384731acbe0e8c1db8b508e5706749c0472989ce11b20b9c03102e60f640bc46efaac651b2359d41d24a91a260db956a862f0c5c0cb819b03263c1a2a9c4cf290e386226dd00b0ab91366a3f8e1889af005c283848489ab14fca9344b78dc21462239d13f051a44c2223c5d5264e08fa211cf7f03063c92207c291135e0ac4000922688075c1448643d58c921e7c3a9439b8e021b143ca874a85fb0df417e8abc86c71c1c3a8435f8d8e1742199c4731dfd0c864ef878713b50c5e8238d8d1ebd0bee2a0968885ef12dc58f886f09b10b8e35887850dd5058e3d08c0a82430484b3e412782c60e7a090c6cb19361b2466486c519c61bb43778121024e32cc19083a1075e32a420a8446824f1b2c64d8121160a0d943648cc901d61b1467183b719a6153c3c487268243334c17b8bb7024207a465941218d9233243658c9b05ee2edc3628ce30dda334c2a7851519961abc09394c101da2dbc1af8875106a254443c85790b2e1b7c18286c719b20b8c640840f05f6048419f8c51048e0bbc5fc42fb862e0e6c89c42f78dda1bbc3638cd90d96326c3648cc90d8a338c35782f7066632cc20c94d708960e841ea836305f50f560908d0318a231fc5b743338d92332417b812d0d8a338c3658c9b0d8e33641b083b717961cc410780e513ee2fe217bc12d0a2a332c25b86c519c6334c2a786ef0d8e33643658c9b0d5e1a64370881d104a1edc4198871119e0bdc26a8b6f06660f546408d93084633742fc8bf886671bb43658c9b0d8a338c20c841f196632a4199965a87ab1bb43638cd90d96326c3628ce307aa32cc1db83330b721ca21ead4d707420e6e1e7894886431b2c64d86c719b2338c35d8b0501d60d9419088250f6e21c44678cd30a9e136c26b85b90e550de6263851a824f048c0938b050a2a332a171c4170702302c34a86c706f22fe4171844a86f333642fc946b19b90cce1c383d119a61e24671423599c232cc1cd8c9b0d120de41ea8c51046a0e84a068cd90806338c1de8b6f020a0ccc5c0440386f20e84a068cd912e22e0211ac3d518a20e6c64d868906f2338411a897107da24d45fc423587aa3144670839b193608d445c88671966334c3c58ce30f4e1ac489f83d307d632a45b785530eb90f563448ce10736326c11a88b7106632cc669878b0d66100c67187a7227e07bc5b783d5195210049264403817e100a359c3bb0772338c05f8b6e8d13334c3448cb2846b32cc66982350d1307c4582423599660db4669878b2986332417386b317f208d4628860319b20e841b686eb0d121ac42fe8ce319ba0f5cb648ca923d23202359ccb306da1e2ca618cc9021655d43598cd8873733846698cb30f1656146598cd30736100e0f78b6e873723044228ce103e22c141cd878b06da244c20181e90872211c6408bb707fe32a40968b9e922733841b686b7073622e44a8832101ca0c7c10381f1160a0b34a7b8bf91226082c66c8c510c8e0a8a5cfc1630186074a1cdc3a1076a0edc1d18b6f19c632a41cd81e9176d08d6a6186031992336411a8c3094f3058c20f8a7892e30fb462c439787b20e5a4a4d24f195124d6a06860319b1100e20184389227180c67042fb85f62fe23f0c6c72cf91bd629a856c8cf31adc3bf9535064116263648c0a8a071b7c19f88790a0514ce01480190229147629980c4884b106c180879d08960df428e920b126a10945ed86792b661c2433588fb0fc2009c00f86f4884b0c0420d879d1b3a367c1f283e724161474225837d070224d421285890a3d109621284a119b510962548027003e244c0518693019a10943f04935804200640518970922712a4018801f0a420454663451d9b3e0f941e6879d08360c04225834712921474332891316d62e7c018858d0951244e28e866b08360c043ce844b12920df41a3920b1b3e0f9c1f283cd1b3a36a43b8858d1b16244c6dc4829905206446da49138cce23ec2b68031003e045413a89350bfa244a0abc157209e)))) (q (q (ReplayFast.packedGroup 6 0x1dfc30389a70cce266a0abc17307ce2edc018849f079a05dc1f382f507be05cc00f856d02ae045408e85172416106c5a8415788b2055a5dbc92d127a10943bd8940973f249c8a34b5196a22e7c54d8779152d2e7e3bf878515852d4655d8abf0ef62a4a538c6cf09f1288e22f845b0cd2478a105d25b041608344fa4a0f93922b0c3c18a96888b1114502cabb0f162a5a49bcd5d1f99236e219843722d51f863c28a28888b1e1c3c48a9286431a0c22f845b11b61f8419086490c8a24dc22286030c0227ce52889a712f924de22f84590066007c22d8aaf154626fc2f589a70cd2264c11e89db041a0b3c87349138cce17aa27ac45f08b6244c51844458c8a025c0b9845f08b62a7c37285eb0bde199c673834506a22aac222878114590c863f088db0d0605cc22f845b09ea24dc2f585ef0cce0c844f98603154e1de455549f386a20d140b98abb157e1df42258a3491bf18143038aa28643116c22f868311b61f8427a89370bd619a432385ef0cce05cc22c89df0642237c48549df86a20d142254937955e181c52844f58fc2236c3418173126e2abc27a8ab3131e1de41be8abd156d24de22f845b126e17aa4c6c45f08b62a7c4d3898a926f117c22d89a70cce264c4cb877913351f86341845f08b61f842f589a70bde51ac333898d068a0d441e88937089625e45168605143d24de4c1801f006608fc0b98459126e27cc55389df05a6439c1078a0093e705cc4e4c7890efa2a6a49bc9970efa266a3f0c9830dc2025c46d84590066007c4fc87e10c92191447386c519ce08f44dd898f02c6082c49b8a308fc3236c0b98ab30fc22adc3bd8a8e8fc3236c55984a1139228c43f084250c9927260b98789151d26be371870114d9268651a85f5145925261b08bca8ddf2a9c2fb8a5882131bbc0848a4c8ddf17dc3774937876643ca494c917132e264c3c28986922f17f42ff8a5491bf0b3c89248db8cee20ca2a5c54b13550c8619089c89173116422d91770bbe45ba437c5df1ed520d622c845b231a177c8c8483388b2116c8a085df2291209622f84590066007ca3686c70bad1bbe2fa8a548d5700cc00f86ee8d33558c11c455d86821a6447c44f589ea2aca2a5c9bf0bf626ea27acaaf0f0e28c2211c1b527090f664f88783140905ce22c914b084605cc7c483d90d0644c21ecc3d902e6396401f84231f1222e4af381e38cee3e2a0b9c45b07b2588c21188b9093e13d489881e302e63bb495d87bd2c0a1f24a4491d082e70f649b18097084622e40b9854b126e209467389150cee38fa2a5c0450b6611a442987c525223ada27ac45b07b2588c21188b908be19f434185eb122e476a211c3d908b6108c7a588352c463eba227c1c12709108e45c83d908b244c42118f6d29663962211d13107b2116406684231da226848f0442387b2116cb118a8922610f6622d9155019644c441a83d9018e19dc7ec82c522d20ac424589cc87b305cc7a5913105e2122c4d542f18522459a0f1c473226205cc89f844903c506861be82ea82e705cc4a4801f006221bc17884f502720682178c83313e63dfc2cd8f85106a116c7bb89490742113c78784cf032a237c49483f107d60f941ec81af14de27ac5118a0f02aa29c42a586bd03d2100477b9411072212bc3ea882d109618b470c41a1906627cc7bf886f02e620d422d8f771292007c01884f5135e05342118e59007e1234a7387bd1096119c2a78033003e009c018892307e229620b9c83313e63dfc22d8f7712920a1400f8027098e157472c81a10272031c77b80a304ba0bc489886ab1e4a05cc0da94110fb624fcad2886f88b620cc7bb883509162922355c1830a5659fc3ea87db152224fcad28558834320cc3558f250aba3964263845b1eee20d40638ef710de0534787804903411aae419855d1cb220d44f9845b1eee252422c8033003e11740b981b510de053427c86d30dae031c77b80a1282208fc3ea86ab1e7121be419883508b63ddc24588f28abb131c41a883308b63ddc01f848d08ce214c3e2855d1e4a2e7c4198949093e007c0188139027e3c3ca6681a52bd91576419845b1eee27cc7bf8835007e131c246846710a61f14427921d0fca212442a91f51aa2353c250849f030614ac5a8931d0ab215747878f850e2a13c45368b9f03ce236c1c587130ed221ba5cfc45b10663ddc0318835091a52fa4f9c83308b63ddc41a848b093e252422f845d106635446a78495173e15a4263883503563c3c02481a91e4a0f9422d8f7713e639640638ef71492287c0f881a093e7012409f924713e52e7e4a4845f08ba20cc6a88d4f092a2e0624f856c90672f6c41949af893e007c01894cd034a0f4c08e4833970225244d7883314e20a1441a94bd0f9a487422f8d2b1a523ba45cf8d171dc606a46964b9f929226bc4198a7117023ba46948d2b02e606d41428835297a1f343ff801f0062131c5db8ee30332133c2cd8e81173e07d25dbc45f08ba12549304b81929226bc4198a7111720a1441a94bd0f9621342ed8045003e00c4246955929ce52a42348139098e13d4181906c906722e44d78835050a20cc5c094a9018e131c748883311720a1441a94bd0f96176c0228949003e00c4aac94e7202e2e7e09c84f4970312340638e90906720cc41a8285098e34c445c483382fe22e44d78285106a52f43e585db1702) (q (ReplayFast.packedGroup 6 0xc8425084590ea61d2480e81892055082617980ed041e05ec00f8031041204721dfc3bf01da1b141ebc55d135d0efe076820f02f6127c00f803105e60f5c28b856f023a0efa1ebc20f02f60bcc00f8031022a2e041dfc20f08b20b02179c98301db05cc1eb844507ae083c17980ed02e50bce1eb83d905e60efa1ecc69907af055c0b98a3507b2055c51a83e1012e26bc3668a2d0c0617d427a42f3841e05ec00f803105e60f5a1f0c17302ae250495c43d98fc228e2179c32105e6083c0ab8173006205ec24f817708b20f641f083ed0656572c4d443e188b2422422c818122650f6618686d1135e25021ebc11d09d6083c0bd801f006204743678157064205cc3a48701128224b451443bf82e6117c22c845d077e1b3c27c89410dc61c0404b89b8877f083c22c83bf0581062622c9143031242221dfc20f02f6063a179c6d10e0e0f5c3a540ed82f6127c22c801f0062250454986e30e02025c53686cf0da215ac08e8a6b13fa1544076904e841f0c8422c8173082a083c22f85d10d9a0f82107c3d9041e00cc00f8241047e0efc1f2817308b21a9c1f882f28d4f10544934699888a05ca2ecc45f08b2500a1ecc17307ca0efc1ec820f08b224841f585d887b30c8422c8173082a0f941df83d9228e083c11782290d561e1c551862f137d176617c88da882b083c1908033003e1054b0f835f88be11641af4415882a083c1df817308b2260c1798698882b10541f2820f0642117c22c8033003e0d7cacc44158d4e176420a46998066007c34c8240841f10541f2820f132e55b40d58b2a932f083c1df83e5064205cc22283d982e60fbc36890771281083e1ec820f124f05cc1f0c445077d083e0b983bf07b210544a086e307c2117c22c845d012e12544cb878b13fa26841078211124e26fc179c2f311b5268622c843321e5265e54989970c06261a4cbc45f08b6269c2fa8a8e9283250454d8781152525063c58783157d249e4c3878b13250f661df832102e6249c36283d90d4e0e6c4d189870f06266a353c6e1082a117c22e855d09290f6649386c507ca10541f085b3077e0c840b9845907b21a9c6d5874b07e2082a1ecc6c50dc2117c22c845d092a29b41cd870707b2083c87983a314261e0c50d492787c216cc493894107bd249e1f083bf02e6249c4e485f90c0a0cb45284927877e05cc3c48415130e176624f89b287c30efc20a832102e60f844cb85d9124d265e22c844d154e1e1c55143e188be11641f095d7127b2a2c3c58aa287c3117c22e86e10bb22a2c3c183e11555249e553878915150efe1908459077e11340ab845f08b628b44938a39127a25e44d392e1134228c249ec157145a249c51c832108b2451c04b83bf082a0f9422f845d127a0fc44cb8495041636b249ec3bf02ae249c51c8a2913862794107893c9387055c19081730da255b43a58a350e0224b63bf8a3c924f055c19083bf08b2451c31788cd13510efe1f28033124e007c1df959902ae28b420a8321093e11648a3899704820fc44968a351367268c3648568932f0fbc1f58a390c5e26a21dfc157124e28b41908459132e28e48a3862f13520efc51a892d0452180c4bc492d945a117c019801f08b608fc4d3892c877f265c4938415093e00cc00f85690d920efc4d1823e932f249c0ab8a2902ae28b4019801f132e28d4473961e932f055c0b9877f147a0cb4496c5f51461249e20a832108be11643db832108b2127c22f923b0ad110561f2815706421164019801f082a24b451c875307de0fc44d98157125a28e4190875307e226a41f789e508b243dc4938a2c925b055c190817308b224b42268a2d16761c6c8a3492d925a05cc0ab87e1146924b622c832108be0d7c0b9832108b2464c0ab8033003e28b4acc825d09ea17dc50f4415882a05cc1908459228e1c6c8a1441587ca0c8422c8033003e1054496875307de0fc44cb89b3a4ca09024cbc3210ea60fc40b984592b9626fc3c589b2927b116486b492d882a1aaa490c32108be1164019801f047a500c11c46ab940a05ca20ac3e5082a1aac496892107d655b2490c92d127a0c842ec89209283117c22d89a714b217dc559493d94020c842ec8aa708b2265c10790fb02e6167c54b45d988be11642ec492d8642117c22c835f0066007c4c1823f1243117c22d89a712271bbc55946ab8066007c48986ab13060902489c41513860c8448945d98d8e1762489c4592b9510561f283210ea61b14489892115160fbc4f883ef07e200cc00f86c51242090422c892725c210544b7492788b2084486b492188be5ca2489c6c506421d24019875307e21c040b98459003e1e0c4e3914725c251b49a543e582ae0c840b9892107ca244c49c892d0f121e0c49e89410d8a1c043a4491382ae2484489817287cb055c490817307ca24e4489c78b12590f960ab892117020c840b9845f08ba1b84496878312820f8604b849507350cb622f845b1225055e0ab928a85eb3cfcb97913282af0c84250845f08b6055c1f283e907c20c0417a89a706fa315217ac32105ea510c19683df124e25bc317898a924f116420ac20b21ad0f7e4cb8a590c0a2a9a196c459228d055e180815685eb117c22c8033003e11342e8832d0471055e0ab83df064205cc22c91470d0e249c17a89b287bf260c1c083d107f6105422542f59356117c22d89bf0a96) (ReplayFast.packedGroup 6 0x426038845f08b6237c08486fb131a269c3008992825b04b454d857912d504b609689590aee2552096c57b0afe29da093c9a911ed042e24f812c817f01c404b80bf0f3a0bf4085832d024e2acc2fd8aba825b1b4c66340bf80e202fc51a832d0bf628c205fc071031201c404b82e302e61e5c0f480bf12ca2484096845f08b219fc91d8518825b02fc03881e912ca07c4484812d03de24e40c58aa3020e27dc3028992817f01c404b82e302e60bb422f8459017e19fc91d40bf80e2181c05f42ed80e2025c17181e902e61e5c1968519124217ec4b0418b80e2025c17181730f2e07a4176818a85c711144d789730d9a24f42318a610f1629aa0c4ca93065a17ec54741278d9a26ba085c07111be02fe19686fa80e329240388a1f0312042c52a878b02e602fc3cb8a59143e29541b6878b0066007c013803103de07a4491894f084e0b8c4608845087228343868126817f287c524810b14aa1e2c0b9836d0066007c01380310f4e07bc0f481f11246253c47980bf14f227a435a8a0d12ee211a085ca1f05ce042c52e42e7812e0b9a0c4c09700e205840c482e78f36265c179418980e2058450f8a4914aa1e2c0b9879705ce0cf4019801f004e00c40f781e91246253c083812d13ee25f41698188867b287c52481e9129e0bb6490851885cf29241738a1e83130bb44e64161943e292452e878302e6042c52a87a702c20624173c1f111e506265248a5d0066007c0138031031229044bc81ef124506261b687830066007c0138031298607bc45b892303d2253c53c87b1141905865248a5d021629541b68783012e127c22e845b02c2062452094c3116e492c17380bf13d20e8c5068a790b2a253c45a973114890b9e1d0849f0066007c0138031124615ac1da83b9074e27a44d58a0d0da219241b14189874200cc00f8027006225e41738923076a27a20b0c45f0066007c22e80270062148436788230d5a1c1c50683a3074e27a44b7892282171e0c0b98033003e009c018879f14b2042c1d083bb077a0edc1d489ab124627a4506886911e6079c1cb894e82171e0c0b9879f14b2042c46a88670dee47ac52081f10a2e23ca085c40702c215cc2bb894f124e2912038c0710602042c20d87992416025c4d786cf0d8a1482085c071149229743d181730efe058c52a407194b20bf43ce8a5905fa01c44be8189021629420c4c18914b20bf43d28a5d149229142bb8a590dee0bf43bb8a5506e2288c17189cd116e1044b15418994b2297437b82fd0eee29240c48a510f4a29541b88a2305c6273445b841115061d840b08573124e253a0c4ca5905fa042e3d2891680e3296452e86f705fa1ddc524825d06fa025c3d2818914aa1ac40858071116e2a0c2008161139a1cb44a74071ab0a0dcc4f488f3025e01c2085ca550d620bf43bb8a450aee104c46b88bb10ee0b8cac28373067a04244f488f3295a55d40858a4088271bdc17e87770802104ca7d89cd129e193c3554413882615fcac049a991e6118c48049a588be5c921d9c3b313492686516878315551ad64bc95850dd61ad44f5496f822225ba4cbc6c5135d25e608386cf12dd25ce36789ae92df116422e856709f12576366972292a7357c7a44941883204b45b5492d8ae615dc4938a7e8d6f01149e643238d6e0c8a3dacdff0f6a530a143d13b21ca0a1c6144929868e53d2191c36706465612493c45d08b604d609a850e86e70dcc37546fb821226345288601155d100632a9466871f1bec20083a9071d2486179845d08b604d4a97850e85e70bcc17e8a38830f0bf40c38ac28af315e4543443988020ea421c45fd8a6e17f22f9c0470be51a260bf868891b700fca73482588ba31f2176c2ed19110d961b289ec87630eec1d847f58a6a55423f0c04508d105863bd81608d570b94b5841638d8a058a353c41b2b750bf638a82fc8d3305fc9c1461d80761fd2298c6bb0a6117f635294528be70a4c854456f808257aa181c48f0605154622893f8882b00ec953437589621872190c17d24dd0bf620a8301082a05cc2a88b5105fa0c8433385fd12522aba190c1730aa22d4420a841b157a0d14b8983750ade0bf422f845b0be60c842fec785130e17f4547456f882a05cc2a8842516a10c8619089da8abb17ec4c7420b8416262c4b9821112dd055e0ab8a608aa310540c38c0b041e0e0407686930d920efc20d8abd0cfa1dba20ac18705e628f420a820f065a28b451885f705e6287a20ac2f3146a1f840b943e58c0a25e21efc45908ba1b2427c422d8c8e08b4226418782e61d540c38b50864326fc4fe8033003e264c11c82cf1571061e10783df041e05cc3bd8a8b02e61dec0c383210b122982190c1730ef60c8407641878eaa061c0b942f385e61aac10782f307bf296455380ed08c629bc36489a307bd0f864c583d98bfe2a7a1dfca5d1556118c53942f38d3205cc3c48a0f077e0f64545820f841e0bca1ecc987065a17e454743bf82e61e24076956313462a2c3648a610643118c52442f3aac62092107c64706bd08264eb8463139d062e4ae846312a5062622f845b13e5055e2318a8a81db05cc0ab83bf01da061e5078a3d14721dec51440ed841203b4370820f02f6127c22f845908ba00c43628189012e29b424a870702ee062c0c88f5b030e3c620c5d045201a062c781418981da1b14104820f02f6))) (q (ReplayFast.packedGroup 6 0x10ac3aa81dc8bb33d4c96e8f4e8b1b109c630457fa12e40e475c8da322e115ee36f84808af30c6c0ce80f28abb342c891454b81ba046a27ac7c9289d055e1368156896f18942d844a98c4a26e2250c6251a59117e136845e893f48bc187445f84ce39b222ec523061d116e29f830e859f0b3c63a4459853e4dd2227c53f0c4e0c3a222c69709d253a2209cf15146e3bfa203c449078232b2200c62107350f061e091310866448a1f2c35b06aa074cae043e18e82323a1efc49b25490f660ca8efc87af00448f643d581ba4fdc1b643d3827e51321e6c01b28510f0621796ce815702aca1b423386e6151a00fc01f04650efe00f875c877b007c63643bb803e34621dcc01f14a5094600f8250826f007c09b43b3803e5bf21d3c01f1aed0e9600f861e8737007c9ac4397803e19c21b9c01f0e050dc600f945c86db007c9dc4363803e50821afc01f27410cf600f9210865b007c47d4223803e088a187c01f0951040e00f81028617007c8ee4035803e00d2184c5412ca63312183cdc51bc61cbc4dc856a85fb133c2ac42e58b76099c17242f38e220e72176c04b19a90b9e0d192d085cb18e400383b705bd0b8e184830b0f51096e5d78bb508c62ec20efc1df03d207940f08ace84ab02bc2a2925884931b4c949420faca254e493e88ff27a2144cb7140f78a562322079c0f7000a03ca105c069095e4c140029386841320f43a3943a831f0ddc117925e830f007c12a8259006905de1a88c5f0ee905ce00f92b72dc21dc20b0c1d70a39055e1338ea2825b05fc997967e824f016c9c2412582fe2ad2085c58d256d0426242968b090503b6136826921d902fe05682c4806300e43799682803f007c076867b1066116400f80ed0cfe042422f845b0cf617ac05f825d0df61134103822d0a9648ec2ec80310eee2acc55789f914ce0d9c1e087b48213117c22d801f01da19ec2f5867f0f4a0b9c1af8161021218141ec4109803e03b43d282e702c219fc1af8459228e1a1433d8109024a049c2fb88b90216262c1d0828f173626da093c01f01da1e7c250849f0f4a0b9c04b86e1021204943658a6d0e26049c33f835f08be116c33d85eb08b2451c4c78a9f0c5e26ec1e98b9a8217007c076879f0942127c3d282e7012e1b843658a6d0e26058433f835f0d0a19ec22c85f7106a0f4c5cf89b68213007c07687a50cfe0d7c17381610216049c1db8108824f007c076867f06be1e7c22f845b0cf617ac4894125803e03b43d282e702c219fc1af845f08b619ec2f589f50bee27e2085c4f50bee28b2084c01f01da19ec41986bd003e03b43d282e708be116c33d85eb02c219fc1af810b08b2451c54784f5153e4dcc2dd8948817f02fc0848607122e2aba084c55d132502fe00f80ed0eee116c4be8a55122e180c5288a4d14460cb4a9b89cd14ba193c33a84110062176452c89e928c2368446b40718332113a019c2e524e1009e37384b6803f007c01982f308be116c01380710cf617ac05f89870bfe2a3a05fc027017e117c22d801f00660bcc33d85eb00e20f841f281f10211009e0848033017e009c03888cf03e2055a013c45f08b6269c084801f0066009c17380bf0a2201c4245810b024a2acc5188a8f11b229fa092c0710916042400f8033017e1bbc2fb8a8b145a236453d410b955617dc55b4109803e00cc1798027017e117c22d867b00e217ac0848517120217dc4824109824a042c22f845b003e00cc179867b0bd601c4342802705ce02fc24f83bf024e02844688515049e1644104848b1db23b5432a81090259049624880708217117c22d801f00660bcc33d85eb00e2009c085851711d217fc482410b88be116c00f803305e619ec2f58071017e0f842318605130102fe00f803305e6117c22c80270dda19fc2e84033860200cc6d280268067007c0c387a5004d007e00f80268063117c22c87b6803f058c12d879f02e6007c17e86e108be117404b92e1041e125403880310a2e14441ef80e500662aac302899a80671b6c0198a13145229dc47e8987060e1034043836b024a05143f482cb048e09244e98a23151d00ce4d0878307c900c605f8070803f1e7c105803105fa4b84107810b0066007c11f82a5061d042e1058753093e00cc5b88b770216281a018c0310f3e0f42084c92d151d00c6064820b07360bf400f8031068e0d0c1bd83870de21d4c0848567022a05dc5b582f90a220bb45b4410984160e6c3a9818f041e0422105c67f05c600cc00f845b0dc20bf403880970c92191497081631306339ca36820b05da122c87a430f85da082c86a42fd861e1c1c17e4177893e1174018845b02ee2dac2ca850f025a44e40c9818120210bf637086c514d90bb61d28a090766278212dc6c50f2a0f5a05fc157017e233a085c02704b6083c085425b87e2159c1ea410b804e1b1404b89af0213061c0b98071077e055c3c188cf07d24a2a05fc783077d009e22f845902120b8c05f895d004d02fe22c82f905fe1a0422685d92885009e04b82e3021202fc24f845f08b200cc00f845d004e00c422d82ed0cf619fc3d385d1089a48ec2f585d90d22510c290851906fe04bc6a384192b262b041ae811d079a096c061845d0062116c4a0810b2e4253a2176c2e30cfe1164084845f08b601c491d852101424a02171c109017e061c36689a483170ac40c4c04526e1) (q (ReplayFast.packedGroup 6 0x26ca555c5bb1d2d2a9e9748520812700ec049809095471c54ac14a9b9536308254fc541061d2a6e9de8c3a95330a7c19b4a978f924782526c5b326c102f69f280bc937710bc4dd4a3da9b606dc526497d82fe3a0a218c43114790e4ea02807f002e008c6878c0d034a0e4c690897c87ab14ec0d383d495270494a384a8f919e1eaa545c9650d592a1e0da96ea94ff014c3dc436186c2105253dc03d0076407a53cc17f246929de829965d236513f61ab84fc94e71a549314a6f915a49c22ffc623264617fa536c7c90fde5634a274a6b80b64e7a07bc1b701ed1c46387871090b71724535439987321c3c42d44d789ae1d72535d35d0a85259e14c896683470a640d14a678a4a5b5a388c711061d298606980490a56060c17e8e1924f2079c9244a5d8a82366252cc2670b7651ea516ca2d1fdd259e4b3849b0345288e5118a0c813f0a5c04f4a55851a4afa18dd4071e89067618d819d01dd294e14884a6945b46e4a8787cf115228b48dc4a518522288c0594a4da3f25022524ca9922760a447ae48b1916230bc7a34a458b664c6a520c5bf26f10bb624582ec947b0a34020819d244928e615891528b83542c70c409f8b82027a51ac2b122b528c6a03917c945b276c8dd4731890a54f439844d98b721362514d5152971274e2dc89d29447283c3e7476589461d949174965865e259250fc0430fd5286eb3280b4813f027ca5e4a138b36068a507c8a913b5283614894348293591c05a413b82760522504d4ed0f8e4b5a502c6190c2e233a500c5211402147a4ebc45113ae5bfa500c4bf026d27f601c8eaa936727f44d9492f89662482316c62d125d248601c892085cb0a3c17249fd932215f4a0449f9a0ba037485d421784ce16ec10b49f5a9b257148ef48d1827e0c82173c25311a1068e0d1952905cd27ce34b96d093e307046fa49ed93ba0044a8049eb8a4a06642cd949084870ab412149e9807254124f3c13f12752796ab08d1a898700bc26149e18b7616e487e422380ea144c09982232dc52776148826728a9276e30a82b1096a2a9420785f90cb5275e3ee891893a7011414895952a1d0c4e25a8312939f14ac84749cdabfa49b4a6d49c9808a541220bc2eb082e4a724e3d6fb0eda1c2c18749c39252065ca2b49bf8f9251c2493c289124d26ee14692ad29792556283848290b7255491f80af061d1c5e29487168eeb0a3c3ba461f8962187a33cc4ad10b50d9e1b386788987006c26149598dc6256237bc5390ded092637382488aa3029c2a843658d860d922fac5c50be91b7e27595f68d1f1b7c34749b78c5635224d9c0a91a5d247e029891e8e67025c39944c98dbe132243cc48f10f110161468d6086c30d842024919815224624d7cc252a711a0634080fd16e126ae34a86a30e9925e611a89790f03333c6568781046926a62188c410efe3112167d57b059e2f8a4d3cc3f0bf22f0a4d2c69511f1268689a9127051a3d02261c4c3026d266e11a89972d5e54fa4cbccd319a21de46674137826e143a29ec53d1fd206dc857453d838206e47d5414980ea257462f81488613072c18444d58a7a1352192c37d0649264e62f898f9a1e25f24c6d2af0ef61e1460d498b9306268c11d49879e4a064480b4981883e53e24bed397281e0d724bcc77f2a7d25de00d952a92e712449b04731826600d21d4c731168e2d341d48b4892df4abcb8d8c0492d7109c0b9496996fa2ccc5c58b8692cb13c408c41c9839231824b0ccf72d5e33d43be8cb892bb1b9c68e43af875e328465543af92ba0edc1d78ca492bb32441d48c9492b31b3c93a43b189c2549a1d5c959184e0ec464b83ab194d25662158c93184d25563888398929f04fc02e96a28c2318443e1493d927a2f8a4a0c19b224524f6603877d181124e62df8ce4925b53cc05a49298382065c46f4927a62a289a491c91d289d06360c6852b13b9248602e8070922f099c6fc491380824082484c0cf0069241696e91789203002c9af48fda4d2230247dc7fb0ff21fbc8fb89e691ef01343dc48f3885e3702478c8f11e81220e86c88f31e810bf670c888305f9136626784d891e70a4c89a48f18512449a474c3b304f50c9614f8324874f14ec1d348df8b3a36da38bc59f0e2e156a46cc5f908fd233e26584d310d5230621b859f03f122ee0219386917301040c8932b272522d62458f4c90d30a7c434486d886e0b6c9d981f890d30cac9354795925222b43ca48678b3e524a423c6a50d2613e23dac7b50f9d211605c80cc906b1e5c1338e44906703740d2811c8f7302bc06e80348a8702bc2a1830e8f6b24fc6fc47b184d243ba3d1d6d322451e7636783730e991e660f88ad88f2f09b46ca479598ae09023c7c18d1d051e361488ea68e274cdc48644ef853657ca117c17b029a08bc277918f1b46428a277c14d2baa4eec436422f89de25a438988f1045e0f323bac71d25291d7626f92c88eb713ec9b2472f83321ee2396c19903224192389c4ef029a046225bc203096d1c360cc8197232d1c1e14691328e070a3489e46fb851a44da37bc72f0ad113de27b93c28de7549c377c29f2c811ad60c195d88d5709ac21a82de89c7138c99646818036533a22dc62308b517d631095a283c31c6c3c6878f0bea07841ef86308ce31ba43074627830e35ba30fc2af0eb6197a2ffd3f308d917ae96e8f4283bb) (ReplayFast.packedGroup 6 0x594427d864f16360a5c04f950d287206b41d09637172a2ee614b898504ce02ec1568df9295e33ba5cad131213a16060e0859d0b012c6ea9c86631926501c68d8901a1da5bb483a489b838251ba402cb8313b918b614b890113b90bbe09d8e471e7e594427d953905de3c2ca038f810966339c7bd867b1f12198c2ce8c9311223c82177cefd0b72594427d844d01960bbca03862d100a0a2c44d8f7904ce4f6433d8f84913712cc316828b0382339c133867b1efe16746fc88131022226c42f934d09361602402ccf51ea518b67998ce71e610bbe2dc80a52a72179403a895d0172152433d9407012e198c3338c9329ba075429c92cf13721abc31688051eaa3e1478f828b04ce2b6421b817d173a2e5412d82ef163520162dc81c117722eec5e084cb0db612cc228859d22623534792828b02fa28443f988991022201430b86192b120b94463462d817207547998f3915b216745dd431b83824d5209dc67d063604ec7558eb31d4e18b467b867b1d5e3394740871b13a518b67378ea71a523ac46a087cd243a1f1c2288eaf033e133c9bc862d183d34a66a087cf120e0a4491086131d622ebc98f8e8299ef501401095470a6a0cb209dc31b0cfa04ec5cf9651280e13eca9c902b228a4c7ca05908919ee450a68ed1732072502c98f9171212e33de3318bae82770c6c33e813b19ee40ca681d1f9285933de1ff940719ee4564673915e99ef501ca9c867b0cc6324c0c894710f9a1ffc681915e9707002c20143ffa80e594427d9539230e502cb769183213e198c649413baca2501c27d8cf702760ffc817940b20610ffe6a087cd0ffe501ca9c867b0cc6324c8188b831a0504ee14896b31a821f1c8fb87cf127e241c14896510a1a501c03a895d009e346c8ab8dcf1ba6374425984030b724884355813b2a82019c52986170c320ffc5474d1ba80e54e433d8663192634660c88d410f9a1ffc3e789070522340c84781b71192126c9104d03adda0704a37909499ef5944a0384fb19ee3094a05903e984b133c6124cf7a252501ca9c86631926309a676c5b9263528163d58a0526352206a0092ff11010c6e33e8e4719da3cfc18d8ce71df933d62a48f551dfe0ccc2dc85250b360bf2676d4071e8654e433d866319263c4c77e8f451e763d2c0db852f02fa12cc47d946e99cf246c97b4ce58b724de266eca891d850bcead682f3061d336e8e89677219d335634b961c8c631c6c3184ccb8c26324a654c67d01992ebe057853b061d0f565d783d4992f06dc5368c96981b430c9c391ba903f303440f4b138d9a169c2eb4ac583be2b146548b1299930064051423384660c3a663c683019924862598ed9124246ea27bd1c12d2e46ea104c53b015e0c3c27b8208998b0a448b24cb9898e23fa63ecf7d1972286c8dd4b17962e060c0cc8f229767066463e4b9397660b4c5c94b4596ae2d141698b2c9973473c1488f7c995743348d896ed23a932a609c81f115ad329e86891d92dda46d2652c1b703824322606c19102fa3c8a53ec3d50892364453e41a781723abc7588eab1c8e344c0d38c0c93e33d144f88f3c9943099c5ca4c9b836e21fa64bc7fb118132064ee90f890ff060ca63887f11812ebe29d964d034e28846404b1997222e8c1698bae95af2b5c5d981eb1631325682c92fb20bd324e0579700925b3c0c414892d201932462a09514946f10dc38d94a289cb198ca9c43958356037c24a86f4834f14ec0d380dd146e36fc9fb836d03b60e541ad84e4990302bc6404c8f81da3afa644c03d00763bea640c44f09cb14ec05784e52d3131fe139918898fb49dc05a419da0d6067488c4c7ba43e557263ac04f00ea1cc2636c07527b5316680496ed207d315e0bf8191201131562a48199066530fe0da9411224d30a629289d6984f44acb769084984b3cecb4b912a93cb12d40e089e52dfd3086b7f91c898373ac4606d6ed1d0506760ce913897b7209c8dc4bcb8f7a1eec3e491f7189224345509024976f267405a4bb5a69253725d8c5c725792e2e9f88f72970f15046eb935097034e6c8f34b7d904a0252055c0ab0faa51125a8c0692d892abe528917294f715e40208e7494b3185432d4a47ad1a3a120f0c59f03c1023e01e808e93670a2c52c46a5808659e220bc48b25cd0ba6174841684ab1a9412a48b1859a22c2261c03f14f500a601484c284ab1a6c12a499186e61d224adc99f0eda1c2c2b4472b948e33441b989b10e921b3c23645799d72294476643d7aa1e1f3c3e388a923ee12d44c889b328121d545a88aae833b0a4c39587cf0f96202c3f1857912b60f5c0ce4b77a1ce294487f419d808606725b8c03f0fa712443e94b6b8eaa2d460da9556969b0d5c2f694a088cb16e444d884b08ca586a5a3c2b114864f94b5c4ad983822b624e5c64f005a02fc15889ca88cb1194599c7152c712b660db8f1e95875bfc9f28c7a957b0ac479d4a9b8cfe19643ab91308c232af47a2408f84d216ec308808e859f0b3c54d4ac18b6657c255fc1b727092176835937923950cfe42e833e957b1d5c7a5414b829623a2530c4cf14c12aee2958f1895733bcc1478ef4852b3cac14a44ef835613ba39cc4e90e7102eeaad87c723ee1f3c49f829113ba099c00582df03d202ea55bd40720d12ad6a0391169227010c4894ab39e2e4f449ca4aaf9cca288c73d49b3a3ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x501c33d804b07463c6c7bb8c9b1ea10e8e257806907463c4c0db930513e200441459216874744c42cf848b1999012e798804b09950d9e64d8f76852b029407280b90a6a13ac43987f50cf60bcc227832d0e9629f414a82a7186a1b143688c3d185a316c6338c6507460d9a00ec0850cfa0eb404f801d0cf63d0c79d8f13036e21fc7a5401d8a6a13ac43987f50cf60a947238053029a53ac9708983003a51b21d6c67d010a027c05c854107aa0eb472a8f7b280e3dcc24595150cf621247c493330b3e3cd4b218406875b02e404f867d17765a9422683ad052a0a9c33d8449078230f21d6c1a50546299459f8c5b03da0eb45784bbb810a02e404f867d019a025c2a08a2101ba569c0a695c706bd021633b808494c700fc5319182810b02147a28aa10faa212c8f28f46977311449784b95a3ca3d5a042c67701090de638d8cba834f19ec75b4085834e2c6c723808515b20de47bd8f571e423e042928183096623ec460867b1f110de60428ad91e860de479d49f19e2221fc79c43799e2621fc33d8f4a822f13ec1bc40859e8e3d1404f80851e8627c40e084b32246546c43e91f710be110427d965128223d42042c0dd029a013405c93bb034a55f40429367022e131c2708f45038234d479386ad282634cc424942b1e812c6e0658e46855b307c15641a78172027c1ea81a70cf6033405c81d509d601340a694eb1306531408d8449079a558c56c83c104b5069e04f85490196069a530c183118128de0db88c0945301a42019156813f19dc04f4a19aae61f1a39ec48f2e2a1cf2502c6050111278602e8402925b124407380cc918f585406648b1a80a01f401092f90bca343c284844f012e199c33185972d22209455886ad02a6146c364851e9103167c51b4805a74e3cea36cc48d1edd027e04f808102750bf6248937e83c301742489340813f078404f8eaa855b2264318409f813e0784759409f83c2027c156862d03c2027c17e82ad03c202e4b6d8ea68c5b579475642fd8cfa3aea156ce4703c30ab48a3809f055a032c79f82fd03c245bc8cc92fb0cf646820f0c2fd0c5a078433d914325f6452a0f0c069095e2ff481c917128ee010410587cf0f8e1f349c29097120e219442a921d036a150433d85930b2a44c427d875503c21202316c06905fa2ff42f98291143607048a242fda2820bf429a8b9f205604b40c88a1b036a555c19680af211117ce81c840322e50bf6034902b05df100c8a242ad813e0bbc15680cb205a40cc17e95e52a1240f217ec09709a60bf4148897120610bf6022938700d2360c804903f094249449af42ad813e0bbc06582fd22a2064415685f319ca45322f9d6bd0b724c6c5999438855b17cc3168ce5052224343e391f70f9e24fc4838191236e385470b84b3080650b42dc92210d56550403382ad14091abe8db889b237918b68bc917b099e5a5a2f9c67b121a1f3c48396bd2442184c8938baf1a310bf6177938b121a1f1c022938705fa134c45a970f2181134e245827285fb01a4201915e85df027c77e804905de0bf47b98f7b095e01a4267970d2caa3e047908541091628a217ec04905de132c267819505fa19ec26988811eed134e0ca84cf0b72122c5308e191092213c90e940119223c9217ec4d305fa166c7b844d3899e01a4b868f4489973dbc03485b9091611a442491f710aa59fc9c9941129963c747bc81b509f615042c942fd9ede3dc40ca85250b720bf2177c0cb1dfa3d1c7a0804905de132c45882a50cf611241e0848b1871132e0248d3500d212bc04b84a11e2616e42458a19288912865d781a909410bbe03485b9091611a442491f72c324e4c7aa41fd870e054a04fc09f027702e4654409f85de04ec04f91472a72594427d919503fa032cb56940717fa347405b87cf120e132c827940b20a1132e10d88052346278498082e58cf646ba10dd0fd281643ea0fed65109f654e48ca80b90cf6032cb5694071a3a198ca878c930f9e1f1c3e688290a7a24fc8fa87ff03fa24b482841fd83fa086c48b91ae84374d6ca3790b483fb43f49ad9078813f594427d813b089a0bbc065809f280e0ffc0fe815d20d2502c831415d84360a24172815d23910b96144890d0f9e202c9068402843744446738ab483fb0ffca0395390cf6198c64981fd20d25bb480941fd832251c43e3885f2ca213ec0fe82890436148ca6e85bf0149086eb1b90c7219e12cc2c041fd956a5bb483f409f82760bbc065965109f601d44ae844d2a724654a0381fd013e086c121862d20c24bec33d906c848740fca05903c8437408ca059024813f16e405285e50c9e152404b86630cce324ca6e92cf0d5e086c04f81ad0742516c3e789072a1a24fc14b94391772316210dd0052dda40920fed4070b7254e42ee8b1b0486516426584d3052e27fc0c8821b28b61f3c4058deb0f5e24fc4838297025618cc17289d304ce07f430c8df90c161b64463421b8322516c3e7880b1bd61f343ff890728b2132c269829713fe46046f881c10806002c2f9821b01d650e431981f50c2e18642ce88c6848716e448681910f9e1f1c9bc931b120e24fc8fb90eb1b6236cc88784d309960a4431984b3080650b430b86190d5655040338242963754e43318c93032251c43e3885f0f9e24fc483807512ba179404b85b9014a537496786af0a46199c33d8549280e) (ReplayFast.packedGroup 6 0x19ecb4f918120c2473421b804107b207540d790bf121e4e1c4228223236d0f6641a80cd015e5a7c8308e232302389447f867709be13b48e4922f01f6283418787cf0a8a24fc5d882df04ce443a01bc13b0cfa007433d84b307b224bcb4b84c711fe4b2401b8071289e01a43e387cd12361ffca53889b1db50f6605c801d027619f441a867b2d3e1abc1ec422391fe13b493e969f2ca254e462f822311790f664af9067201e0f6481e495f8082100c48680090f9a54043ff909b11364312357c67d0276007405c96c7019a1abc057801d0cf65a7c47f867709be13b4831918323a238a4713922f0082226c18787fb0a8a1f245d88e67016d1abe0e084b3003a19ec07d9307016a286c3e387cd23ee1ffc9c9805b0d5e257c771889b1d79257e68780af11fe257c26f84ed1a664d2492c46af8d5e45e24a7c05d027e1264044826920f9247673d80f71d1523f62d9863091d3432c07b906c893f131c26f84ed0ab250042918e37093d17660658eb08277007405c813b0bb219f4442d69f106a09d23f6c88528011e5e73d8ee91d7e3a2c2cf8437036e1fb498445d9803a5a7c33d813b0bb219f456c88450f2e3c7c7aa8f091f0a23f49844797803a19ec47f84c70f2d176609d801d0cf619f405c85d91ef220d696e80cc8bb302e4066846125ba176478e8f7f07b3226c50887f8827704ec00e969f07b20074b638f428eeb347c41a413b8eea04ea400ce55129e3c2a3bacf45003a19ec47f84c701961dd43cbc59b0a4a07049f4855900d221f4443891b10023d444608f768eeb0074b63877522ae007433d969f0f2d20d642d8ede8f2f07042598f071efe39442ce813f17011dd600e92dd1ef2007447f84ed09be4b7433d801d0cee032c2308d451a861dd412a8bb1135d1dd60e08f7f0bb23dbca37939928210ffea0887d50fde4e1c0bf956885ef2a741b586bb05ed007600e813a85cb3b7c772891d2911096e05c96de840b19f4a4d41178dda538200ec25b003a027e33b9146803b096c08b965109f6027cb1f825d18be34cca03801d0172081429e81d501960b9492881490f9e1f1c41d91f507fe032ca9c963f029a013427595dd0cf653ac33486670892260c97083852ce6046c439899302f6033c291842902b60e2c84b90a30eea42d2172c25b013e045c6998d0f2ca2141c4b280cb09f6501c00e9143281645cc97d82e4840b58fc12e8075280e368c47b820501960ffe1ff940b11d245ca1ffd171080a463a102c14d2776081212dc01d008a045c04f883504b60ffc4b3944f0f9a1ffc33b965109f6501ca0581990f2e19ec8638a3723ad0ffe06596510a0e58fc12e8d0f1a66259433b83ff080a44ea4b3d40712ce19dc8e44967adda19dc8604965abba125436f4835803a045c04f825b0f2e20d40a6963f0196052cb2884fb280e0974a0588e8906b19ec0a6963f0196052c3cb8da304ba501c4748677106923a62029138906b44ec4e191d082970374057804d02951e5e065867707fd096e08b95390bba027cb1f825d029a007412d8d410f9e1ebc2dc8a530c160f1e263928484b7027c00e81170196096ca9c85dd2c7e097462f8d0f1a6605346e18663078e20d409287cf0b721ebc98d860b098e1ba4a7543c7815e037418793492c06571c13d425b81725944283963f04ba343ca9c8d33029a0134a0384eb1b46577433d94eb0cd2199c0ea87971306558c970838508924944b39811b10e6264ca5e817b019e148c21487cf0f8e0e2c49f91f502be0f0416f825b0382427208bc67d0172033408b867b2296027c00e8677022e451c33e867b01722ac41e389f125f605340269131005a2a040cc859f01ba259c89181a527762594690844d2d5a23e447482a3165e2ce21e3c1170cee19ec05c809f1562450a08bc67d0172007404f8117019a19f433d867701722ac45e091c522fa46e4a4484370332167c3e787cd10761ffc0fc889b036a06dc8df90b90a824d44943838b14920f1c89d4bc1817219dc33d8ab10cfa307a558cab1187918c6952849b0c61045e08b813a9777427cb769186822f007404f8bc1013e053400e8bbb0916045c05c86770cf62ac48ac4bbb813e007433b867d0cf602e455895e5008a44c45dd918309164e1c0cc859f16ca427c0d28406956313ac6d192670fea574c1e886c51562429a5e0c67b187a19dc33e848b17822a240a69159022f52243e387cb10aa2134a6581172a2d2f0603484af008a2eec8c18071230d2eee245814d101a2f049bf8bbb024930f60a6804d09d6574cab389830052046a265ca8d099530d68bc8ebb125e45ea616c19910f1307e2dc814d009a4534a4481990f8e4c6c8fa84c70a42260c08d80cf01ba547484c8bfda5f642f25e0d2512bc52eee9dd90d2829706949dd814a967f124476b4af1a502039a549c1c1260d278e257806913c52a0684b820b22e129f6148829721d129868bc90992c9245ea4f8d16f23324bec8d04835808a543c549479783561b7c54084948997053402684eb2c7a574a1eac17b098e4c6a1d6c48f1ec50e8e41a8d94852b10bc39189b2810b13ac3fa401d9e7e19dc33e80b9253e0072025c0810f2d007633e8085013e0eb400e8e551e423d5ca03814d036e3dcca08848b0fae1f6433d88590ffe3e24a6584fb2ace29847bd401d810a19f41d6809f003a1134b528295108a)) (q (ReplayFast.packedGroup 6 0x3b4a038c04100d2067425a84d1145201c49f885d8833b067426881910082134c00291bb0196513c76c87cf0f961f34341868500ba04fc48385db243a470c8e393410112181431844d3800a01a4065970b1d690676139888509a609cc0c88005033a470476c84b3152506760028191008203942578069270e139c96992c90036100c9c290c91dce06d409f922d03520672269d2dd04e71344139801d122e134c27b80cb1d9d13de00e8041270e42cc27b853b00d21cf420191ac89ef00740209387216601a425791a7289e01c43e391ad0a825454065848f1d9d134e26880cb04e63aac9f8891689a309cc2ff91410bfe13dc48984d304e601a425a819100820394389944f270a1f1c0da91f710aa48542f985410b2613ec2ef848086330504268831912491c4e38991708bff13dc25a89130322010405c85ff00d21fac211894e8fd717fc03484f7096a134c02087eb00d21c4c20191808fd7513c03887c723ee485489545ff89ee244c26980410bfe1faca2788e30f8e30d48fb92f52dfe3b523f5c4d3000a244c27b85ff0322010405c9179236e28b4b7f92db0faa44143e487ea91c723fc263891309ee17fcb4b914e8bff010405c85411442033404b93bf120a449a27bc913015e00142698273008202e4495944f0f9e241c4af917f233e387c70e84f711c62a7c06686130bfe49f48e185b3052218ca27bd1c109ee32e4490495f808224aca2787c723ee47ec002891304e602e449b8041289e1f1c8fb9411036a12bc0348071017245844a7c0af153e1504ae080cd012e165493e88ff0e1216a4990492b800a134c8ad4913800a134c0208913181a244c00280f72125244e0208913289e03dc3e391f7210a290c845491389a609cc0c880411226426c85b90ad14a2290c86087d525b61f243f5907a9227134c02093872299134e002827309a6244c38980b9106a4502389c2b10e25245e1399140922709cc05c8835229119768d692d32231134e13980b9106a4492139c27309a6449c269865d04e624343e38461003a2154034840300d236bc2458c7e84e7197448687c710aa118400e891300d255642018daf091609cc0658ee69227197448687cb0bb61f3c4838461003a064405c8a4b1226032c76c8cc71dae16e4b0d8b332635244e8a7890d0f8e47dc550890f81963ab232ec0b90cba243cb6d84d3225222d4487c65d229a4de42dc91508cbb197448687c710aa10ec2698683224d19762698461003a1a0c8bf88b52309134e230801d1226245c2678a350322118400e890d0f8e47dc3e687ff0cba243c48b84c7099e24ac4898a3909a64582495c1c12dda51bca0890bb238e470c8dd853b2879245e48687cb109a0104233891308c200742458a38921f06449c4890e8af71b742bd4913921a1f1c8fb91fb121f118400e91530cbb24343e391f7281206d451e96ff14860ac432e490594a2454232ec4b5121a1f3c454914f211615040578a9f0b2a184c32e46538b3614940e0865314cd23a60c88041157d238e26f8dd4917b4be4a02969d06e122eeb6f91468ebb015c3ae8bb0911f00148a44159896a18540ac9306910b14d427392d308da4b2493380190d9a314c187487f911e5842433c48d04e51b9e01186e7005226e4b508bae8fdb14d49338aa3061d1f960028ec689b7067c26d4797800a3ad23b4c0051dd51abea3887cb0fc601042679379158203d22f5cb512721171e2dc8aa4876f509c52143b5876a0edc59a4589808611f614b85bb133a02da23cc7e5050a45b21ffc28d25dd0f961c5966a87b3176c3f193fa86cf2c7ca3a406b88fa11e403584c883b316744b040bba59211b4290851b002e27cc36388f925d20d1cb8b4037a55e307460385890f062faa002c01d006e025c33e83670172033447f84ed09be127c1f2922f106a5a7c0d78885098e49f42d98677293619ec0ec8bb10176001485c905b01ee46e2002c91314fa02dc3e789070c66126c0028c952c6e2ff485b4005a13224140029130817702ec1ec820b21210f6686088bb222102ee25783d9052204b405a87cf0f9a241c49f921d0c66126c1ff92fb0ab202ec84143ffa18a245c83d43d9805a44c4187852307b24024433909a87b306dc1ff43678cfa02e4066803707b2152400e969f11fe137c04b84ed093e06bc05c867d110a0f94263927d0b66501c33b867b03b2171c2f58f1b1ea20d9c7b945eb895e01a42f586af1e42595478546af8d5e06dcb2a887f1e1d1abe7a58f1105161fb22f5c069095e3c54b2a8efe83b31da422781d90d1625d4471892a87b319f405c83d90199127e2a08a2106bd0f662f5801c851f0a3c16f40058a5606642cf871b2bfe4c6443e800523ea5472111c541027706a454a40378276007401b80b90cfa20d40cc801d2d3e2e6201bc01d027619f433d969f006e088c1ec88e90b3e1abc0209477093e1f1c3e584c723ee47d42ed88ff25921e5c02b894e8d5f40fc64b9010893f273ca4943d9844600dc09d867d01720f64066445d827e10dc94143d9815e007433d969f11fe19dc26384df09da0f6483491d71c6238bc2cf922f08ba524a1ecc01d2d3e0f64a3b80b5052240fa1ecc01d11fe13b426f84c724fa16cc057867b0f9e1f34483921d280238d48988e37093e0a44917830f0a8a2ec4319911b092e02ea111c037027602e400e867d106a) (q (ReplayFast.packedGroup 6 0x44c41cd82b10e82224c58e90b482ef382c70491af22e60ac421b8c7117422f4c0bb84928377006433f8b4d01ee05a423b80b9023e54e40658a1728d217b4122834506a2112c0ed84031c1638248d79173056210dc6388ba117a6124c0dd8177837e09ac19f411f88063b2a07bc16903c2017417740f5803205a407284c701ea020497580f7169a047c50b85ed068a09640a98485291e13ec2838177247604fc02e82e32681047e00c816901ea03dc5a684c725d6255424184fb0a2614440bb923b010202e406682ff17e903de040801901ca02e4354869509f2033417f80f70b5a16a4241851117e903de02e8019192603da07ac019096a039407a9651090a120c00b805b00fe23a42f696312a06324c2018e8a81eb05a400c8d0f0322039405c84fb0a0e1434289851101ea19fc3418097019a01d4a9c817702aa06dc0ea80bf03b217b408f834506a206bc2258ac483b3039434a85ad0b4e13e4a6e85230ac2512c14288b282ef006405c8683019a54e40b480e503b205dc14986950b5a169c27c8c93213a42bc15889bb130a44e4377907c852702e4072801902d21a0c066953900ea025c33f8d0f142e51a42f6811f068a0d44981844b22560ac4172829319062be40f88c7685cb2bdc0f38c788527181426041778172039400c819102d21a0c066953900ea025c33f8d0f02ee285ca3485ed023e0d141a8930303b6112c89582b116322e343028ba683b3006405c8683019a54e403a809702d2343c0c8804101ca0704a058177142e028c027811f168602dc3e391f7281244a208fc4e9023d05dea9c807501721a542d685a709f2324c0ea80bf29ba1cc42b1809d16cd02fe01680bf0562251a08fca1719920e6a07ac0190a1a14442898507098e343c0c880e5017205dc274809702f21a1406582f906020bfc47789c7023e075456285670ac606b4a6e82930d5a1c3c1fa831501ea3a440ec8e8a81eb064402080d3278e03d208fc01902ee141c286851302f20bfc2888c93023e0a4e2d685a917e9047e00c8d0f02ee025c28384e91926144c2868179060223bc17f82f90196131ca9e81690322039405c86ad24760eec1b9870f0352047c1a28d070bda58240118486823f047c19c8eab07564c6c555913a82f3006404b81691a1e039405c80cd0d0e54e40bc8c930b7a58c42d693fd06a2094c1cc81db079a576a0bcc17904e7451c4868bbb0f8e0ac451e91f7285a431a0bcc0192a72177425a804101ca1854989890d0f9e22a432d82b1005a31d44808b7682ef006428685110a26141c27d84c702d2064402080e50e4a29c427c86930d2a1b5c13981770af233b4172417784e605a434380190322039405c95390bda285c1a2835102ee0f349d181db0f4e110c0bc81af16cd05e60c88b670322006402083cf02f2148c53280b70f8e1f448fb829328160ad6b7f912885274514228891922bd09ce342876d0d0a006406582f906020bfc15a823b281609ca0b4c019017254f408484fb0a12141c107829309ce13b42898511019a0c04342868311de271c4c88169056a502c774859f12c10ad676e81d91dc505a6341868505fe0c0417c84c7032204fc0b4805704720c5449280f30fbe47dc550915682d323bc4c88169027e010415a82e307a6266c8eb42e385c62c343028ae485c718043038ae2856b04fc02e804101ca4d045e58af30c0e02220b4c13f098e064400c80e525fa490462985a729ba151c59881b302d20fd418a892521b60ab66469158852700640848509041e141c27d8d0f0322039405c92c908da005c02b84870d424c9c9e883452dce0acc1568293027e0ad42e4885b11f206bc5668ac70c0e2b4215ad2c900ae02ea159c67f154d0a4e00c92c900ae11b468780e501720ab41498edd04e6216c48e4293896a0064a058ee30526038e2ce80e2855b4b2402b80d501750a4e7448e9d191a1dd2139cee51dba3a7c3528ee8833b083c066414181720b34066413b8082067c99d40d58d0620d2038c6150559006606a827300e201a400c92dd1d5901c606a8071003209cc09d92d325ba0504201913905263a7a0a0d2dd11723ac209dc2730032050429d813a8283067425a88e901aa01c400c827308064b7474540f7896a23a4201908e81ab067402e807127e2100c8a7407180322214139401989a2006403880cb1d5d01c60ce801927e2453200cc0710ae6067413984d30632123c2b98041289e1f1c8fb91fb056a0acc42a84b500d215ec054845305c65044aa087cd243a064400c814103ce20c443d85df090213fc44484bb0ab10066020944f0f8e02a43e880f7096a025c06a84c711fe4b2423680190a52114c90487bf0c262a7c4128e8d1a1a025206ac5730082513c3e38855096a01a42bd80a908a60b8c8fb91fb2a821f2c3f187d10322249407880d50a52136c3df86f90d7a186c328886b28821202294c855096a01a4229849b0bbe120427d949686330104a2787c723ee47ec15a82b310aa12d4034857b0152114c17195410fa2538c6fe86510bc61efc293852909fe21d443d886b063220c2269c4d109a60174487459381961a0c76b44d38082513c3e585db0f9e241c0ce84d101961a0c34291511d5a455409f9341140a507a038c19d008201c4269944f0f8e453c27bc85f23ee12d432944d380e246dc0e0819d096a13440c893070196) (ReplayFast.packedGroup 6 0x54e408f85ad192609cc64680be81df2e0c09540a38032032c04d890d0f9a1ffc3e391f70f9e1ebc49f80a103220194a9c85dd0cfe028c08f85ad192602fcb668c26817f2404b7f8a3d20f9028e05f80ef0512099c6fc80a303824762077d18922625bb44e1855d214102fe88c90f111364482051c5bf2636182c26386e90a4204e40fa81f30f1645a204dc019041e452400c80a30196083c050953900ea039405c80f5023e19fc34a85ad0b4e179c649853d03aa02fc398809d0136148447c8343059224dc5c68ba70c0a2e8a051c019041e01940209147019632345bb40a181420064a038065121a1f1c8fb80a32226032c12c40a38142456c05082ad01420064a0380652ca213ec065867f04d5028600c940700ca594427d940b01420544520911881430104a2787cf127e0064b2884fb2816501c10780650142032c33f80a31e9a4de407790ed223618141588d7481df0064a03820f01962904051c0192ca213eca05806504365b348b940a18032594427d940b00ca02849bc85b914822ad2050c019280e01048d580cb155d019600280a1014606440328019019602bc0169407041e32ac50687c7212628448b040a383220064a9c953d0142013c0658075017200d407785ad2c62285c0518139033a18a4020827908f24f22077c0192ca254f40278075006a0394398819101420194a9c94dd153e324c0b3816f02d603bc0798a1704ee1a540a8813b11f214543d28ac482a30064107965109f646b4a0591a682770194072813b10ba16e48ea413b8322070458a40f3a6722d9a077c019041e06440508065009e032ca9c8075008203942d985a727a217443db80a30daa04e44bb8285054a02dc1fb87cd08561ffc0f981c110ba46b2050c0192ca2039403292db003a03bc0978139019602e4a9c86a12a7a013c03a895d280e19fc0a880a101e617b41a881db0276172c31d815d194e0b1c398415d815e2ed209dc1910082039411e8285053e02dc1cc83c10f961f343f187ff279207ccb8e95db06da3292079c6950b4e0572077d53925b60074027807501464f4450b8695280e19fc4d180ef015e4b8c0528ca512c618044a640efaa7201d402780a3142e19fc2d686950e62324ca8184cc80cb0064327940701de03cc00c864f01ca04eca9e940701de013ca9c9651025e01940a886950b4e27dc0aec23d153208fa09dc64f0032594427d8169280e05dc0ae940b027645120aec15d228505de32781910032032c02080b9041e05dc8a28b9f126e340c05b41778c9e00640659539121a1f1c8fb813b2dda5bfc8428c930b5a06da077c461003a24343e587e302ee0574077813902f105de00c890d0f8e246c09d415d921a1f1c8fb80cb056a04ee00c890d0f8e47dc3e788a9127e54e42ee84b5032204ec1588a3d242a00240ae867f211e458c21b84312272196c16e829f0c26097464986af22ad05764868019096a1f3c454813b2a7217741588a5922bd04ee065912a81e705e400c80cb023e1a5407a81690322010407980b70f8e47dc0bb40f3809e032c5cf867f099903be02780190196047ca9c85a700ea54f40b48191008202e409d828504820c5407780f3019e00d405789cb25c6029405f84630a7904ee02080190322047c34a95390b4e179c0ae825d019603d4a9e8169016e1f1c8fb80a102f204ec0bbc17723465bfc8b8413b809e006403a813b030d05e6027801901965944286811f0d2a1aa407a84cd0cfe05e209dc4cf027623d44844187832254c4065912882bb013c03a953d01ca111c11e80a326724f3c1f58b66823f0064a9e81910082019448687c70f9647dc3f1884d023e01d4a9c8a170bda06dc0df80cb02ba013c051813905ca0a4c17782f90632191c11c831501de033c0048187242a00b218ccc2123050be605293c90f650bbe2d984632792272c0c3429385264c6a172c4cf1c320a4e4e080f282bb00640338065023e54e4a3481b7037e032c2f68351068a24343e587e30f8e47dc27d80f502ba19fc225826b1236133c89582b1242a5024639800903ca04ea135c90d0f8e217c8fb84b504b25b3489885872301096688796ff21d507865c88bef03d22f820aec90d0f8e00640ae91831236461a0dfc1b7023e01940658a23184a44a20dbc019023e54e43508065121a1f4422880670a0e03d468780cb036e18ac48c86870a4607620dbc019023e032ca9c86a100ca019c28380f502d2343c0df81b704e61a1c29d81d98dee1ce435641b7803254e42ee890d0f9e22a425a81b7056228f432d86131926423a0dbc02d07361d042b48b1d0a4642740db88c8837f047c00c80cb2a72177448687c710be47dc3e788a900ce13ec25a96ff037e19fc54d9131093616020dfc90d0f8e47dcb7f811f019644b208fc065121a1f1c42f801900ce13ec07b80f5096a02e408f8cc7019a1a1477285871dd9047e48687cf120e1f4422886151232148c08f81bb8b724de4757411f8ad21c54b61406581ee05a403280cb1d5501960b480f700ca451c30a8019023e121c2ee890d0f9e22a425a865b056244920bbc91b2289047e00c805b00ea047a033d3f50909019605c80650196331a032c0190cfe06ec02d84870bda0d443b98b4d0172076c1a284850a0e13eca348a170d420194033800901ee03d40b48d0f032211dc22581770382502c05f953b2352)))) (q (q (ReplayFast.packedGroup 6 0x25403295390bba006409d82b101362adcb7696ff20261f6c64988a92a95026e6a088ab14b1019604a80192052011400c80650136011400c806901ef33e4819406588c20074032409b94a2416a04ac01902d25a7c814816924fa16ccb4f809b00322a948198169013649f447f800501ee083cb4f8019205a0ac426f969f000a006405c84772a6e0b142ef89d9206235f46bd809482d30064815912502d2495402d8025013648543ed88a902d6276c8a3867f02de0a14144828d22664e5486b416fa42a1f6c49f87d50f920ac416d955d086e0f04b4291a882d703dc8a24169813603dc0b4914702d6368c27580f52ba6097425a80b925c2499c8b9853d22720ac4146943282d705a48a3809b000a03dc05c867f02d645cc8b89131280e167c8b782830bbe0b1449b8c8482d709740a680f7228a501c8a18405228244cc105814b211105a612e809b081e449204dc0050136452207bc005010200640b581c102d25a7c8bb80f703325a5c2cd80a309ee00043fc887d11a64e7417b81f881ef15cc07b969f22ea00640e084b302f245c4297817f11f603d433f9123125244c20b5c57301ee00640b781a3051205ac96e902a82d700640b588ff098e5a5c831930b2045068e05f80f702de001400c81a303b65a5caae84c70f8e23fc27b905483b70014831904f20ca4c2c107902320b2099c32541a382de001400c92dd20aa414c15881a31a16403441493348347006400292dd20aa0ac40e084b3208a10bca18416f83465bfc3ea87c92d3e556c0b787c92ab65a7c383969f029a070486b95d52776450c536908882df02d4aae817f032e08bc86b40f7896602fc07b8291038251e4454816f03460ac42078aa50bf229620d1d69f111d061eb1f93d12a7105be00c902b038218ac00280bf041e49f447f92dd0b66131c55296970e5a31f207bc005010205a4b4f80f722ee14bc50486152dae448c97287c722e2516caea90e682d3006481c88ff25ba131cb4b903c81ef001400c969f0afe425c8bb852501465a5c2cd8043098e068c8739519224502fe422817701ee02e4b6f80be82bb148c50340bf817e05740b78d6b02d105be07b815d2d3e05bc07b817704b5057605c80cd030e05dc07b8019017205748349027125e418c96981bfadbe414a0aec18701ee057400c9019125e2a8481787d525a6212c8f2902a830f006481880f700ba061c0bb81b7803240ca0c3d705189105e684b90391ad645c20bbc0b9198d05be8a2892f228505ae00c902a82d35a7c84441678b6612443f0415d803240c205fc0f7017e057418987c682bb29e407b415990461ab20a8d0410fa6414a09dc019205103de75880f70276011405f80a31d5e5bb46b58e82827704ac09d80bf003239ec73a8019191a39b402b92d325925b6473c413b803202e40958cc71cf904aeb4f8eaa823f02e42f596db0916360476040f7803239ba05fc005013602fc8a440f58e8e1b7a05fc005017e456c0029161000a01946b596ed212502fe0028019206a1e5c497809b0f2e001402e91ad017e06640298797000a026c8d6805d28e21f2c2ed80f523aa124443c937d132a47042d9825d04da54f49d2918881eb1e5c002809b05fa46b205fd34f2231026e002809a813b5a7c80a409bad3e019681a80198172006403280051a1e027404d8097019a1a1405080bf090e121427d850701ea3b9c77784b30b3a243444887cd1d1e1ffc64989290b5a1f940d493fc81eb006405f8487000a026c03280a1013a05a408f85ad1926306c75540bf8032001404d80650142027402d84031d610286a0280211179026e04e8019000a019404d80a10a1202fc0848ece817f0014050890d0f8e47dc00c940500b647d424c809b013a06440328041096a05a49c28a871d0d028604d809d000a019402080a102d23b2476580a3a89e13dc3e340a1813a006400280650141026e05f809d0032019448687c70136028c1c68ede8147027403281ba8137026c002890d0f9a48743e391f523ee114405f809d0032064403280410a12501402d8499014612d49c29497036a1854b758e8c8147064428480e51dd6028c7478541039a03cc2c840bf8172019466340a180823b844918ee6813b02e40328cc713c202748af8019000a0194072850925f25014010807d00fe042403396310d521a541b884f929c207f428d409d800a017448687c723ee47d424c8019013a028405f40f3a80a005c97c85091a1e1a8403396112a06280ca7040efa5f2343c04b868510fd02fea02807f00424be4b188a9f2125028e86f89c52dd6148c8618685254a4342050c90d0f9e22a400c819102b1027600280f7000a278448687c723ee01748fa84990f96176c00c90c9013a472c649861314964c4c32e409d813600144f0809d0d0a476204ec00513c224343e6921d0f9e241c0c8871b2bfe500424d84c7099e46b4964846d00ae16cc870863681372114032c0050032501c05080650032026c48687cf120e028c06580bf013a4464878911d143a5bb414886331996420204ec0bf0196028c04d8191013a4754077918a813b02fc00c80a10146032cb28850d00ca083c226809b121a1f3c483953d032201d407280b90b720a5c31c945911861c54263849b0ad22c74b1b96f32e3a32940ea90a1013a328205fc0190142032c051809b121a1f1c8fb820f00ca) (q (ReplayFast.packedGroup 6 0x19c01086950d4616b42d3837100e615043428b1705fe01f41a188f929c2147c0838b6680fb501403e850901de074c2cb4073a80a01fc6878509138a1644213876f2c22051c4bf40658172006400380bf00e60274032919f09225b2a051c0b90032001c05f8073013a019482a8cc72dbd0276b4f905d012b1424084407380ca00e400380bf00324e1c03984612d3e0274051854114325142039c007017e019401c8095270e18ac257805d003202e40398d2320aa42cc6b58541234e06649c281b52ddd01ce0328095136a001c05f806500724e1c00c9043214245dc6b58541091a01cc8c24095800e006405c80952d3e331c8374095800e025405c8cc72361028e82a888520c902560328007017e006443380a3012a4192051c06500724e1c00380bf10ce0174ad380951c5a473c71590c3015e2a7c9ae934f10f213c488995190e1902566168065800e02e40328cc70ed101ceb5d948880cb001c00c8e7f2d3e3b3c05f80b90b7200ac76c940525f2008403f963106e23b84a4481990f9e1f34483921d0c623bbc34280cc8057308c2458cdc800f032c003401d808a2afa003c09508c2007400c802b00ca001c09d90350032062c1449018800f019400c800700e640a2003c065000e0254230801d00324174a03867f2ca241ac83984fb2dda502c4e1901520ca342c825407380ca00ac00c96cd2031019606e814d0056025403980650296118400e80a300d2122c09681591b02434a0acc04508c200749c39080825b122c9549363225d028e230801d21b205ac893406580e6097406e802b012a028c032840502b1028e230801d12a6028a039c09508c20074003802b01ba01cc0a6804d24aa495c1e6802500b604b40ad8883297a1f1c8fb816922fe442c0b5ca39130905a606e921500c9056e0a683cd0056025406e8461003a01cc26582a10916056c6c0806482b7254c3868bc510e2312a096c16f025a056c26384e109e205a408a817b28e24b1c3e391f72726025c04d848b0b7e441a0b4c30d064e026c33f88f91401056e08d8327065e05a2096c0f5025a056c193832f02d505be07a8695026216cc096832702b605ae26381698cfe59c20add31b094e06645a1412d822a0f5408d4073850617c4039925481bb01d4015953927ba23dcb1f8253012a118400e8187000e19fca03814d04f64dbc50b9631070a1a5435180dd01ea5bd4477830e81bb0a8432695d30e9900ae003809508c2007405c802b00ea501c06e963f13f60b141388c6d0cfe54e40c385ed03aa1a842ea8ceb131e1a8c224839d0eda10a206ec02b280e001c04a80190cfe54e42ee902908c2007400c9035003240c45619036805700ac04a8019027640b4230801d0032122c6c09034805700ac04a80dd025a0ac44dd8159856244d451e83b70312421c0cc8da30df504b6230801d0e06028ea5e87c723ee118400e915312e204b4a0891610146424a06ec02b012a118400e8065225d028e0da8b8680cb448c04a8045096a449c9c3819700d242149c281b503822e1c895402b800e013c14f809508c2007419596130bea053403295a70cfe025c05184c709e2026c01585331e2e05ec52240a3829a54849dd8869123e14842e589a307990196032800701720254230801d058a0534a9093bb053e028c263891f0052146a051c04f08c20074b09814d2a420cac9dd80a31e2e16cc465931a814702e40ea814d08c200740178025293e49540bd825d28e24b1c98d87cf127e122c51c85f705ba2bec0f28ba880cb001c027829f012a118400e96130bea0534a9093bb069a04940328ceb10d200ac26384e109e24b1ca3887c70136122c530409b88b60562032c14d2776548404a85b3024a379c8934007812a118400e8065029a0374142815b000e494404d80a32a42029489490850416449a052d5392a7a2aca051c06501ba001c04d829702b602540229075270e2404a038a7c813749440a693bb2b99001e0ad80dd000e019404a804502d2368c8c180a32912461c3e394070a8247dc8be9411014a06d404d90e482d3056c04a8045213e2eec9c38a3082b703740038065029a02541488a55147a42449dd8a6481bb001c032809501ba0ac4a5e87cf0f8e24fc8fb921500b6495412e82d881bb44b4003889f0129029661f9286800f025400380a508c2007466240a5812a118400e912e813705349dd8b86800f025400380dd297a1f2c4268461003a029404d40dda97a1f1c8fb8461003a25c4a168a3922fd02960038095297a1f1c0228461003a02948e193870916324486640a5a97a1f2c42687cf120e118400e939118d2488204dd1c127224752003c095297a1f1c8fa800708c200746ef8065009a006405c963f00ea501ca9c81872ca2094c27d8c6d2a7a17b465581d5194a16842dc84a7014a00d4067809b231238cc86489d302fe14c40ad409b8b72129c5ce825d297a1f3c49f8461003a0064b76940b2102428411489d31bf22eb420286ab0e4d001e04a8461003a081c50e8065029a013404a8461003a006404d94bd094e47bc3e787c70f96131c0058689101621349af8007062a046c06e90c9280e48dc4fc409b84ba0194b1f809508c20074a5e87cb109a48dc8a94065812a118400e8019206a025403295390bba594427d9407003205a412184b5008a0064158809b156e028c8314169896a) (ReplayFast.packedGroup 6 0x2e433f814b1aa23ddc050953900ea5944a9e8f85058a05440ac81c103aa251c398414b800a00040a5815b81423d020a5c01d000a00047a0813b8cfe013ca9c80752ca2343ca9e815102b2052c398813b27a20b1a0acc097015e14ec5d78733006a188c373856882a301d4275814d24aa133434a8a16829754f409981ad0e625c74472856c827703d43a38d0b053e304c39841078d521a542e28d3c803b041c00e4127820e000458d410780e6020496d8001020e1a0c79d411f80023c9a079c7570b3a32f2078c58f08421c12055c13f01e1027630a867880ff14fc384830e80cf1d5c2cc8c088043019c065800500023d240108615096a02ac04e845100ce0004054807f280e594427d80f306363d52079c021015602740008c291e8901fe03f80eb80023d02055c07f00ce0014000820f1e81027603f8067000a00047b18f6b280e59447b384fb0b3627940658f4e80ff00040028f49004201fc033800101962af2038c0011e8d019e07580011e7e019c01080730c2a01c40938001015211448f280dd10921c6c41c86851f09019e01080730c2a01c400080eb012e00142a480f3109202ac2a0801923ca3d8c2ef848f013a19e200cc5410a125bac0338591039a0062055c0f3109201cc038802123ca02aa079c07100e612d48fb91e7036a218401080f300e201cc42a8001104e3d02079c6151379037606e923323c902ae01080eb000202ac78c4071800203ac7268d05000a395c04b80210b7201c407985230a56390c09d811f1132215421d8e4f0a124be4a6a821882771a1409340f3800201c401080eb1c9a001472b84510c2a12d405480f3105a393c3ea88a5280a29ac4de4071804200040758e4d0b7211440028e57024e394c038812d8d0a3962093c0210002391c40280eb000d043608682a300a64972086c3f507f2043407e8034823f395ca0f8e58821357847c44021800200847a340eb80420014000969f01d63e1c72a8f0b021202545c5410980420004075969f10023e02075c0732d3e001400080b901d6033434280950212007438d8021000a1a1404a85490b3e1cac000848f1e8104267bb8e5927e23c3a075c00101d63d1207bc685033903aeb4f8005000202a429280eb1c825c1c4c484fb02123c12075c4f710fa1fe40e0859b0c2a12d4b4f80a9032a4c740fa84c7027203ac96485210a36015c59584fb13de4d52010c005004103be0008f448043000407b8f450d06000479d80210d06000455e80b9058a331ca03867f1e963d042cf85df1b02321424580ee820f000479f8b711c8d03de2cd868300023cec01085250ae612d400096ff03821f6444685850cfe1842079c453096a02a4417843a81df3cfca9b927c81cf123c4f140dd8b72586a055c0ab001a12d406e80ab8a56185425a80ab123200243fb951c81bb004c98240bf827e4f7c20a40bd891a11a203fc069096a02f4b5c4073800a00860008f48803b000472340198d4601cc07940079e7e0006000800702ed0006010801d0002001c05f80190172221403f8d6b01ba3b047668e8d008a4e1c10e859281bb02e4003892d0002001c05f8021110a451a03fc8851cfa06fc8204021800201fc00380bf0a6a281c0bd88730e2a037414c808524a20084327868505fe44fc163830f06e60dba06ec0210c2a255c05a407f803a006403f9029000e02fc0008885003202e4b6f902a80ff001c05f8001110a008432780191cea02842f58e76803b000401084b5000e02fc05c82cd05620074148823700fe22141eb804514f501fe00e8021000e02fc00085350522281c439817b0e2a01f605a91f1293100760008021000e02fc00c801d1cfa22146b58ecd147a3a3200ec039059a00040108007017e006400e888502a1007601092f50faa1f240008007017e289c0428a548003008400e800100ba00e403e807f25ea33e43eb85db2d3e037453191a481bb0084000807f25ea1f543e4945080ff01f4b4f8001003a01fc89693b1224901fe00e912880fb007400c9029000200e4010805d003203da000c01d0042001c00c80011cfa39c4552840f0b8e16cc22f92bd14f5000601080072d3e01f403f8001008a48547668a0f0fb501fe03e969f003a008400385790b8e3aca03ed69f000e02fc00e8021096a3ae46e18ec11d7a011430a811f26d63aec8918393148d0076003801d003202e403e807e813b1d54a2389e280ff450cb6f8eae80fb5a7c817401d80fa008400e8615000e01fc9728e8280ff001c00c807f014611dc00380b915e23aaa03fc09d033201fa04ec00700320274051d69f1cdd027602280071d5501fe03f8007017e008425a94052dd6016c211407f800e3ab200ec007003202e473e969f1d9a039c00e81b50332011400380bf004212d42458b3f024e501200ec0b9000e006473e969f1d9a039c05f8021096a01fc3c78e8d09162cfca02805b003901fe00380191cfa5bc405f407d81725b7c03f969f00fa451a03fc1b700fb008430a803900fa5a7c03f944f0f8e02749729088813b008430a805d096a001c05f80b908a25a3469194970a12422a03fc007017e008425a96f1036a0664983407d800e02fc0108615096a00640cc945125ca4c1c3e39007036a2154b75882720590086002802080cb514493688c0804302e400380cd0172001c05f80a3012e0194284940525f2))) (q (ReplayFast.packedGroup 6 0x189c00f89a6890b053cace435d805e080452d835c89074b04a4444799512119633b80e688c71244526445f827e4a0a225c4d727e5111e09692090229107620e839f083e0312221c96f181624f221dc25b290a08e221cc0ad045d10c65f6877b17d5109e21b859f04da2f8a211d69f04e1011e0238265084304fca0d805c8827166c570440f89e64792201c6cf13210f5e354950687ab505c323863b12da4d4a009c1a50231003e009800f2b6d0f4e14881c4879f11243ce83aa8777144cad843b7ad2a345a1d7c6d318c50e76056837087274c54a3841f7945606e42ce81f680030004b0b438d8002581a1b7c0011f290db60008c36869b00046ab433f8002356219bc0011ae10cd60008d6c865f00046b9431b80023ed218cc0011cd10aee00082ba856f000415b431380023fca186c0011fd50c060008fe085f3000473042f780023592177c0011ad10b960008fa285c300047cf42dd8002354a164c0011f350b160008f9c856b00047c642b180023e4a156c0011aa90a860008ff4853300047d5429380023e9a143c0011f6509ee0008fa884f300047d6427780023e92139c0011f9509c60008fcc84d700046b1425b80023e6212cc0011cc5090e0008fb8848300047dd423f80023eda11ec0011cb908e60008f8e846f00047d8422f80023bc2114c0011f2d08760008fa0843700047fe421980023f8a105c001200507f60008fd683bb00047fc41db80023f920e9c0011fd907360008fda838b00047e441c180023f3a0dfc0011f2106de0008ff0834700047ef419d80023f4a0c5c0011fd106260008ffa830f00047ee417980023f9a0bbc0011fed05be0008ffe82d7000472d415b80023f620a0c0011cbd04b60008fc4823f00047e3411580023ef2077c0011f7d03ae000900081cf00047ea40e380023f0205dc0011acd02e60008d5a8157166cafc40a985220b8431c40a18eae12c42ce904880fb0e3c979843880e7008c00b811480d3072cb78405d807602aa014c29100f9008600280c70c9e008401480010a6a00b41878d65069a013c3434029800200b4779864f0cfe3f846468fb9005216f439f8fa90dea05fc0d58c751fba4b749c48fda805300046468fb9224649440cb8bb72c6a16cc95e8fda8043008489880011fbe00a47d4800125ba3f6c22884b10cfe3f8430a87f32b923e4c44c965d2bde494455c4029800216f477992dd1ad63f6c7ca867f1fc24944b1a402180023f7c258864f0eee1d5c2ce802103aa3ea40dc80e3177e3e4c275895a804300046b58f931de6064400e899f0ee64ca43b695b314160d0c3499123066e0eba00ecb7f035211241e08cbc800f00047e8400580023abc0638fd08003047c00081410051000600280011e92008400e940700ba001c03480ea80430084077405d8052008400e800500024b744428f831ca64b4c6458f3280530084000805d1eaa00a4a4d8f508053000402e811f00423d544428f4f003a00a4034c06900e5027605d80172dce4c9c243405d804200047a2811f00520074002800101960284a5a805d013a01ce2458072813b017408f88850052007400280011c9a21bc04e8b6b01cd01ce955846510ad0176000800502b6047a014c11f004200140008f591f0600a40508f748053000400e800500423e0c4428f6b0196395c8f297091091008602e802100025a7c79f40218382008442087d51096479400e40218052008400080731ea6032c728407380ba5a7c01484b3003a001400080a91ad601cc7268e571c92390c22886150a5e20b444581c5025901ce02e8d6b00025a7c0728573003a001405c81d50196104c7a78f590a5e114448c87dd157a4db2014c05d2d3e017400e80050002047c6b580291c9a395c0b58e42805300140008f49023e01740a69567038215cc00e82b128121f6c45496d50bba54e40148a8d003a0ac425980012dfe1f6c49f88a9252e29642ef8f5c80bb05bc02e807300023cec0008f41168e00720b7c05d0966007400080b9019a54e42ee80730c2a070455e93e680bb000402e80211e8501763428005000201747a441698f12334a02ec169019600040b78e5900ba00ec09f8aa10fae176c0448a4b04d23db49698f3882df16740b487570382032c2b98005000202e418082ff058e271c19a8cbd03aa341c2199627161607ac09f8b7f0352392a0b5c52f13ad05a60008efc809f128c31086230c7a580200ec001009e00147c380211ef600740b48f5702d63dcc1768f692d3e4b747858e55008e579a0b5c01d009e00040b48f5704ce00147c382b1096a00847bd820701421a1c7c0816b25ba54e4b5485dd285a07043ed9433127e22a43d7828705ba197c3058d0903b905ae4228169809e00040108f7b000a3e1c00e81691ee6028434282ff01963e047c482c71caa1d5c2ce89c704d230220b4c04f000200147c3801d0196521472a412786b60d240a98822809f1a0c027411f804200047a1404f800a00047a480011e76013c33f82b10002526c7a296ff024e3d2a027c02100023d0c05c88350002013c7a0401d803a047a0acc5fd104901c62fa82030b8a584c2f387950479007600e8070829759740c241278fb222343ed88a9096a1d5c2ce81c11f864b7a00ec02100023d0c09380011e7601cc96d801d009f00046c0848b1e7d007603982b1003a013c09380050002) (q (ReplayFast.packedGroup 6 0x5c20a0c141098e00ac28480711d7e39247608ec3039e001411e8eab0332088a11ec50900563afc2928e492d3e52ac73842238a4a12c430a80a708a201145dc95b7093a1f4442480b70c5e11aa0e7c50900e23b040a08ec309ce3aac72484eb1ce206440ab9634828319ec0b58e4702ae025c26384e709d2137475584a71a2a48bc5d78e830b7205020b5ce47098e055c0158eb113d63aba0abc50900e21e347594141805614240388ec11dca2734776402b8056391a078d2232ce900ae284829d0f1a00aa02ac1cf0a1500ae02a812b00aa00ac14e850901e253fc0a08ebb0b72122c35b817b145e25f20a0c02b028203c614e850905f20814544848b04b10156284805501e23aac0668141a9fe18b414e40f18282015414e80f129162834aae80b51d0639e4111963a81e300ac1df80550cf613e40788097024e1d72078c885053a3a9497d8e9c80ab00ac14e850905f239c4a7f8191286a3aec3e587cd109a48749c88eab110a19ec75e913107be15ba015c29d0a1200ac76182f929fe3aec9f68eab110a5a7cb068c8d176e274474a402b853a015418c80ad1a4e3494a7f8ed900563aac442969f000a5834aae87cf0f8e24fc8fa80f11d060bec54f807f0c261d749898ea281e35a7c73f8d27110a001403885090d0e34940aa9309035e06d43b1875d04fa055c16f81e91659015614e805512fa02d43e789072c6a3aac3e38e8301e2221400240f1853a3234053852b24120a7430a8315047a53fc74d4055853a323430a82950a1201543e787c7120e22a442a95ef1d56025406695b105f60c540e584fb0eaa3a6c2ef839a80ab0a745068d412aba02d4755800502f601542de816b2b6203c417d4295853a142414a83c9019a0e743098475032e101405a87cf120e1814319447587921424066839d0c260a747638c8d1d2e0c5445087d12916283474195f51ce50c5614e86332bde16cc18a43c9852a0a740028ec52aba1f3c483893f07923b1cb1a8bb71d5616cc95e8aaa87930a74217828f0c0a56fa14ac29d08ea0014aae87cf120e0a549ea92b50b6616e45558315a57a3aaa14ac0052aba1f3c41d89071d8a0a74284807119ba3b1c7558295080a10bc39183c92b7e3a8c12e83150b66015c9654475853a11d493393c10e2a05ec01480b506321f3c1ce89072b0511d626394a9110a3aaa1cfcb01159e2c1c585844907d21de458441d183a21d9c2ca439b895a1204a318660853b01c475940af8e220e7a038c141019214bc2988e470cfe3adc0578eb100e200142928ea7053a3aa40cc859d086e14bca4496f9139a1f347378e830ffe55149dd40718cee3ad40578eb10cfe3adc3ab859d1d4e391c68a8d13096a01c475589cd1d0608247378191003901c633f8d151a26391c0a080ad0cee14bc23a805709c614a4038839a89ef188c18744b5815e0504056867f138d10ce2ce875719a502be27f80af1d250a7638f828d09ed02be723867f0282150c29e8ea9032e19fc75b8433015e12d429840af853a02ba29ec67f0282150c00281990a79150e33b80ad0a6a28840ac453d8a620a7c75b84b58d063a9ca3887cd0ffe050400280ad0b3e14f441284b50b8a172caf080970272026a29ec6771d6a51c43e387cd10aa1ffc46081b529fe01a448192810eb512d6187864d0a4612d2299c1cb05f629d452e4531a5b63aaa297ce9309ff19fc723814109fe14bc7578199051213e450f452f8cfe142475380971c8e14bc25186230c4218f468a96008a5f0a240218baf12fa02dc27cc7cf127e13e4b3445299d4e18fc27c80af175e25f2284c0c9028113fe0648ea6815f3a9c33b864709fe3adc0578e571dce1674142850904ba09f46fc92bd102626fc75540af8cee13fc75b80af1ca61d5c2ce8439138e32f4aaf8b7e815f13fc75386770c8e3adc1428529000a167caae87cf0f9a24fc43287ff1bf23ac43ab95fd0f223a0c3038603015e271c66c452989fe3a9c31f8eb7050a02d43e687ff175e3a0cafe8eb089ff191c31f80cd015a0e7454f80051d6e167c27f829f04fa1426284955f195a32d43028be28a132cb45bc860516c913fe22481b116ad13e621b8eb689ef167c278c19918f6156a1eac37324350c3e056830e8337056439d96008097066c0cc826d00963154891952719d501a627094ff07aa4b6c8a084e129fe01a406480c709e23d0401f849104ba1384a2887c70f9647d42ed808d00b6002453780c52c1606d4a4a908a80d3138406494ff224e1384a7f8f4109e21384a7f83d525b64504248933104da15240cc937d0b6640b4034845903622ca21eac4e129fe436427094ff019213c427980c704fa02b422d854907aa138406488f12282124449c43d5812e5a7c33f812711e20f5423691fd09da4c8c9908a9f026209d40d785f116ce0d1447c44f384d209b487444f189c2031ca7f8eac89c3331ca0381c089b701144fe43e18a6a28841f04401910a0c321f0d3c1097e4ff20acc3e1012e14d418781590801135e7b98e551e6a4c347c344d384da1ec2268c6c50e91132e0c981971e1d13062dd85bf236512eea3892c1258512d638a89c8886310c43c48783183912ce8c091b7122a3de2244c4890b86488c5a685ed0d42477c1a8854303ad12be05687330ad112666748607170a19144b7449383520e62243d55d243e2a7200fc05301fa) (ReplayFast.packedGroup 6 0x126024802b03fa0084969822f08764fc40c881150e6e03541894049a5ba0086138802100920334158806d04b608bc02280e305c20a44a8787cf120e047c33d95ef0439047e036825b045e0ac4071953901a60b1417289cd056a324c331868681c7034c16282dd055a19fc02782e51926273415a406d8562034c162847700da0b8433b822f043a19fc172811f139a0dbc68582b480db0ac42458a89045d0126065802b04e21a0c02440218042032c13880e3004200ac024d6df045d008606680e304e2034c010822f009204ac0c894710f96213403682912c6a4e44150406d82560644a3887c723ea01240c48335066e0c4c0b78a2b046e0644a3887cb0252029c22887c706ea21543e788a9127e177c6d7848b0d0e187c036937d258e16f42db88cf14aa1aac3d540498256025c024867b045e064405887cf0f8e1f2c48391f5109a04ec0c4832f062603ac515848b0b3a08dc250840682770a4491093910c2606dc5d78a2b04f104ae1808187091616e4b12822e804301240698549045e064405887c723ea04ac0d1802114561394649827a82570124117819101621f343ff87c723ea1f3c49f8907025619ec2728c93027628ac11b834d067e0c6c1488a3328de48842dc86ab1bf2091c0e181bd0c32185c5478ea08277034c0ce412b809208bc0c880b10f8e47d43e7890701a604ac09d95a9031104ee0698049045e064405887cf120e1f1c8fa812b0f9a1ffc45496510a0e54e4687845114560a4c2ee84b1014e025c5d786130b5a200c32c93fd0afa15d40d488f304e504ae117816f04360a445158287175e184c91040e384e2034c2a4822f032219dc3418cc7004251c4095867f0f9e1f1c49f91f5012e343c0278c93045e19dc0ab9163086e04ec0718159851259a20abca2b052500860408021043104ae069819d045e0644a3887c723ea19fc06981c10cee28ac08f820b050e122c2ce8d0b080d047e11794710f9a1ffc3e7886502b6167421b875703f61e4409c86e90a3e148425f850f06a61d443b98cbc81a7034c442827081a708bc069802b280e0704069802b023e19dc065848b02560ac45548300825711e408fc0d30056032ca0380450a92047c010812b02ae096c17284170cfe0b820abc02b280e032c095819102b619fc0e08141a712039a095c53514421ddc343815903820b1c24585df0506293a08fc0d30056501c29a8a21043a0a840c8848b27124b1c0b784c70cfe056493388e50415034e0408ca900cd02fe148960e81474ea498b4095a26205dc10582ed023d019e1178019000e0334033802b198e5b7c2004067910a00ac46382708033028c0ce81fd005604ac1178039289e1f1c42a88270f961f8c2ed8199019a019c9d8936b0a92025412081db02f20a6c17792f9003250142ea8ab30532005c02d822901a602fa04ac1fd005604ac1178039289e1f1c42a88270f9a48743e789070332033403380950d0a04540bb88fd257904ae1178067191a07f2041c0090332149c3758503097a153c0fa80830c1d036629384550072029c04487a903e212e4a7e40d78556097c16c40bb85a610d43d580b9827a5552051c1fd00ce1854117802b0072029c25880a323c20a444bd87cf0f8e1f2c3e887210e32241c45488390bb62ee431995fb08ae003422a85b3191a035c05d92bd0171035e01c886b04da250c9598089055e0aac1b5959a814700ac0fe822f00ce514411780a301ae08bc06c812b0d0a074a095c7cd243a066455640d98f9a487411780a70a4a1f1c904969f01b2096c07b95ff05c9036611787c70f9a4874292819f155a036426392c900ae162411780a7088e03dc08f40d9a48608ba06bc1cd2d3e0ac40cf80d70f9e241c39b8243257a16cc1e993d481af5a7c15883d325d9028e05384512b6e56ba033c0e70cfe036406b802b03fa028c2b98067115a1dcc0ad85990eae09c42488cd281b3035c01581fd01ce028c96d827d0cfe019e0ad8573058e271c03381c481af1a0c073406784da019a051c0e7014601a40ce40a3805608bcae781fc80e3124401c944f03325c0a015c0a31c8e06640ab80b50f9a4874015829d00e23ac4a8d8ea880e3391c05185090256035c0cc8157028254641118071054606942cd8b3c81af028c0158d791c8e1e3c0ab850900e23ac47538eb31d0605ac007d2fb0b3606e4a4584f114da4cf43e387fb1116035c06c91f5001e07e4109838f0dfa20dcad5858310ee12ac280416b80e23acc0158eb1014635e47238157142505763e387cd23ea1ffc34c40a381463aba095c0a31d5e39bc14e815d2b42028c723960d02563aac0ab814108da16cc461415d853a391c0ab802b034e39bc0cf92ed0f9a48745568eb0825701c47598e6f014606ec72340a382d639bc095829d0a123a9c0a080a329763adc723802b1d62055c4e694bd1d061f3c5d79519120e184c9a68e928147050441e8e470146055c4be8e83016a1f343ff815d0cf600ac75895d91d6d05762848ea6814701c47598e4702d6055c053802b1d6a3ac473784b101463aac22885b92c6a20ac0bd815c8147028c0b5c2231c8e01040a08071032205ac5d78b1d0c261c547598e4702ae520a111c02b1d6105ae723815724263a0a078c0f108d905060388eb302d6391c2738eab0282131c2dc8a52839f12c4b3a89f50bba0aa452c4171a9ca))))) (q (q (q (ReplayFast.packedGroup 6 0x16ec881409d815e0fd204ccc2f136e3d1a04acb971872079457640759ef604247ab406da6822dca035caef15a607a45754067803200042a0827f0396555c1b895b10ed60e5c3128d8b09260f82028cf771e724c347c5404d800200641ce862108b614d451080970335010e00080c700550106a7f80008043031c0004019815a0002007c291147d001e91882ba8003000400780190196001c00780210c561a1a010c22f00420714000800f00d90086000800f00320084b4f80410086014418640438086011400a800f000e00040cc80b70f9e1f3449f87ff009a10dc0ad404d82b600040cc8019010200840728df91182578435582db04c2048c0a287e904d60262021c2cd0002003c00380212d3e074c21b955d126e4ab2020c0212d3e0a14144828d01ce09cc138800129121f2c4268045002a0b34010800f003205340268007008211dc24584692a2e16cc2db84c710d2512409682770bbe12b404a94890f962134a8b87cd243a1f1c42a81990e2e273403540418002006411f8021014a0702007c67701ce003c021822f008216e4000871b008a06641e993d70c71003e021822f008219dc003800100425a7c0759131023e0a444b9802b009a05340cc93892872129c0bb87232d821534263820522c65124007831a808319dc021822f2dbe032c015400780425a7c02080070cfe0c32003c00700560104232867f00a308bc000948903321f1c42f805102820c4a028c16f00020084a03965118da062427d80ab046d001e0008081000d010602080cb045e00acb0a804388460082020c22f00425a7c13883d3008a02cc3e789072bde19ec0fe40078cf60062000c00700020104021868500a2032c03340518086010411780212d3e014401586831175010e021867f01cd010e0208043019a0146010804d187a0544a9c4043804213ac0339267009a0534ae9879f1306239c3594041845e00846b5969f0cee0c3411b867d060219ec07589cd0312021489d8405004213ac933808504ba09b4163802b089e4b34ae94001800e010400081fd0cfa08bc0108d6b09d6025c33d80cd009a0534ae980511306112408c811b02f6033c1e680b504ba4b844d183850f9e1f1c43992670d2a24fc8fa852303aa30f4a9c899328d6199c214838b02be0c6c6fc827a800308bc0008051195207f2020c007045e00846b584eb2d3e193c30a804329761fd436f895b0e2a014426d897b05220104010862b2d3e0bfc277838c80a3008436f874509d61fd4a5d804d029a133461e40438c2a193c003822f0c5600846b584eb2d3e025c00080430e2a21cc9338571094a14dc0bd8051009a0534ae980cb1046559c34380b50dda1f3c96789070c6616cc1b68203026e01d4152836280a3185401584db2c1e062c0518298808708bc0108d6b2d3e18d445087d1297a0522020c1d504f6068c1e59130805b2b140ef8ad703da07bc56a40218042001c0218097005a019c33d867d0cee010402882ad05c20b94158871b25f610dc21c89b3089e1d7411c4051808600b4033867d00a200ac04e8187287e08ba04ec0431162019a028c195005a00ac09f803b005a00ac02180670cee19ec02880eb2bc21ff42ed929111620c4a028c02d0086019c33d815b25f608ba020c02d005606fcb748270805b06fc04b80410d0619fc0288043013a23fc93e863b067a035417b802d16f90356263822f28ee1f3c3e6893f243a4b6c117815b0b3e10dca3a815904ed0276117937904e101460df85b3008608bc93e84e1116a09c2020c09d0d0a19ec02082e10562087407b822f052258d45db81750451010604e80d501ce010c11788ff24fa16cc26380e30cf61a140e294770f961f8c3e391f50f9e241c020829100a2230c24d861329220cf458f828681ab010c04e8271280e08bc09580e30cf61a1406a82190f420a8206ac0e30d0a0f4cb1a409d81de0274021811501aa04a408f871b280e08bc095c8b50625035606a830c8253038c70c88530fa251c41174115822a047c138859f01c6133c2af88870fa251dc117411f81d616e40e9411581c604542cf80eb03a6170424d84d8822b038c2a98270813b010c17082e50452501c117825b2db6027207bc199045d03be07780f705ca032c04e822e81ef03bc47f927d0da6131c04b804301c6032c26f822f0d0e0104a3b849f0f9a48743e587e30f8e47d4a008367063503be02182e101d6167c19788ff24fa1b4c26380970196137c117868706be524c295823681c7067c11740d58e36074a021c0210086001a036c0cb0031010e0ce8043037e09c4ac5822e80a30a449ea4043833a01b402180510032083c117825b003223fc263924280a30354015805111fd03560408ca880db008400340438042001c021806d00a3131c028822f01aa032c92182b081ab00ac069c039076d014633d84c7045e014492182e480a314942cc92fb29260b844f592db051208e2021c06d045e131c010804300a20b2400293f103b9014622985250b360144a49821c80a3345c43e859b0a4a029cadb949305c1010e0288471098e00842e680d30086490c11c4043898e010c1db40d381a60012028c02100a2015c015801901a707f4a4280ee80db01b40df409da5f60ac2036c8ff045e0126a1f802a80430084024867d1069012601080d30092083c96984e701ee11bc3948cc70139) (ReplayFast.packedGroup 6 0x64a6e42578192557a123d51f0001090e00c8372848300641b1423f80320cb211ec0c9247108e6064918a818b03140004237819234e2117c0c91a6d01e603c800080ef01dc000422981924262113c0c91ead088e0649040843b03248c1421b819245f210cc0c9230d083e0649180841703246f941fd819246120fdc0c91ea507b6064903c83d303248c441038032040a0efc0c9207d07760648d8283b703246bf41d58192410a0e9c0c90585073606490088397032484f41c7819241d20e2c0c91e29070e15f800083830af400041bf80320c2a0dec0c9054906ee06482a6836f032489241a9819240a20d3c0c922f1068e064917a833f032481d419d8192449a0cdc0c9050101be03780008317032413e4189819243ba0c3c0c921d905e606490ea82ef032480d4175819243c20b8c0c921d100d600c803482df072c00040c181820002061c0c3000105b60648f5482d7032479d416581923d620b0c0c91dfd057e0648f5080f701ec000403d807a204c40a880713a9056e3e794810f950566064945b121a406a0abc60d104d05460648686829b0064201414980d6026c215814c828b41cc82f89151e1d05068848f35122a447209dc5bb05162f2209bcbff182215dc600412d8192134a04ec01927c60272095c0c912823d4a091c0c913bd02d606491311eee4714506905e815f47440698f8881372f1c5e787851799025606482f12261006e00c8001019249f404b969f257a11c4236801709da137c273801b0cf602544c8809b093e51cc0d7827505460064064827d0056299405780ab028204ec3d18c31079d026e00c80c900024af493e801b2d3e11b4238801709da137c273867b012a2994151827d1322131c8fe80970056049c917830f013606bc13a8547167a05045a08b210e16145caa181448137000400c80c9245e09f40e493492a3e16c492280c5026e059409d833b062e0f3c3d18b20812b19dc00dc019000211c400b846d2d3e025c93e801b0cfe049c991830f012a56f44e340958002032404b846d003649f4b4f812726460c3c33f84df09da11c400b91fd01360254a02853f0d5a0ba409880c5016a17c204ac0c90002006c04d867f0ea211c400b812305d20314aa480c7135a0dfc324809708da49f4b4f8127264605242768c0b257a09f427384df23fa02544b4804b12de4abc0f6877b15d1012e064802b00965bda091c0c9003619fc04b846d24fa5a7c0939323013605242768c0b257a09f427384c70246025681b809516cd048e064827d02460e8c7a2859d02562fba091c0c904fa048c0968b6682471674091414981921124aaf83e90c99026e00080c9012e11b400d927d2d3e049c991830f257a09f433f84e709da131c238801723fa00ac04d81af067a05949a480c502624914a6c948f0a260524898916304da0784171813f1e1e034c8334149819206bc0b2827d0056089c064827d00560524076903f03c204fc1714149819201ac324827d0b3a1e0409183a3025712646024123819209f401580d32dee2d0c5e3409b8002006404b846d003649f4b4f812726460c3c33f84e709be13b4238801723fa4af4095814902462e2428885171656523c47c8347068a0d0c2f8813126424d2404d871106e6075c1d483f716d10526064827d005609d419e81490b3a2fec064827d074604a421b8be2829304b409484271ef104b60c888ae825711b400d969f0cfe139c0958095206d04ae064800100364af493e802b0cfe44c4136809708da5a7c0939323061e09f42388017024604b4061812b16562d9a096cb2d03d22c42095c0c9003200045929131018a2c8c1688b210c920ed489f83f70e2205b420e4095832204aa035c96100d61e143bf878b198501ae03587830f1233fa035ccbf0ef6330200dc0c9257a299415186870036032495e927d04fa2f1c236806b0f4a145c3cc8bc280d7032495e927d04fa052200dc0c900021a1c95e82a314ca04b423684e7098e11c400b969f24fa00ac13696f70746034c647806b00361e942888b2b0f361e7c63595b10d161072035c001167a311c0d7808707762bba00dc0c9000249f401592bd14ca04b423684e72dee09b413e82a308e2006cb4f8151028206cc0d7859b191e072c1848095010e01aa0a8c00101924af493e827d08da5b9c28994d92b7105360a69543189e021c57a414d8192311c043839e828b0324898916304ca44544f58f3882832c8459c8087159104b6064927d257a09f400080c908da139cb4f831704ea05ec93e812709be13b4238801700364af404b802b0d0e050409680c5026e299415181450f3e05241368c552ded05265e68bc50c022f220a2c3f907f610fc19c414181922fd43d28b2b0f3e0ff209dc0c907f2363c1fd413780321c440b696330d5904b600080c90186095c0b8412b832a3dfa094c0c90665048e064846d257a49f40158b5302462d7428b8acb010e09f4593412396a618045ac411f81920b9a08dc26d085e0ffc14692b0814705fc051411597b6473a084d1bb091a469a07bc00100f65014075899281df058400040eb868e4eaa073c52513d1038e000834706a6071c28e40d592a25142066c98329a1004e19380128193032400040cb9f124714aac9070818f00042a284f6816b0d144d640ad967616e4b2b40ab8546299459040a5814a130488f40a58b72)) (q (ReplayFast.packedGroup 6 0x4f4c03e81c90ee223341568bd1179e2f343bc8f4a80fb006c04b80490cee490413e85e504ee0924020969f0042050203ac28b0191015e33b803100920084015969f191209b490787c3127e012415680210cf600ac13680311bf23d2a024c0572592131c969969f004200ac136801b0b9a00c42d98efd027e01247bd819501ee3dcc247815707b23e1c3fe867b00e90126010802b2d3e006c018826d1dfa04fc01d80572592131c9698f43032a22047a5867b1e924fbc7a0827d04ee01049e8851308263d12018d69f004200ac018826d009201f40cf81dd012e02a402b803925a61d7496481ed098e513c06987c703be215415e882703a901f60248021005600c413680a900ae11dc9648297098e4b4c06981ec809300840158031012e006c05480572592131c024807b1a1e09f413b948f0eba144c0e782432d9209ac0da813f032209bc136803901621f2c3e683d90ffe181c0f981f5161e2bf43c4807c80930084015803104da06740108048815302a40188021005609b41348177004200ac018943f04aa0ce2054c031004200ac1368097003604b492081590f8e47d41348177287e0ce413e82770b4e09249e980a924ce03b451596c7038d02a600d8031004200ac096826d04d205dca1f833904fa169c2e99241012e09dc124819102b21f3490e87ff0f9e241c2d9828d0c620a04054811701d902a603d8021005604fc0c8859b03ea06d433d80f1018900c60188021005600e40d487cb0bb6483c0bc80a92d3e006c2d992d309ce2214b638141033e086c0b8813f078a056a0d4d69f006224340d4417981525a7c0188021005600e400d85b302f20664a2787cb0bb61f8c907829500ae4b2426380d308420a5e0cf804103bd0a56010802b003616cc018969f015205e40d48021005600e4a2787cb0bb6483c3e6921d0f9e241c3e38199015200c4053801b0b6604fc044800d052a06240b8863100820a040c3867b2b6e05d214ac0a9004200ac01c801b0b660ab40ad4179807208740f68191027e24343e585db0fc60224004805d098e4b2402b8179052e056a054d69f0062025c010802b007202a4a278127052a4fbc33b81fc824f006c2e485c30042049c967831906290a5612a81a681531f2c2ed8021006200ac01c920f04aa0672018c0a90042006c04b969f09ce049c01885c30b924b3c18a403181525b1c44284e725a65a7c010801b0062050613e92e92d92148413580eb2c4d00c605496c72d3e0084015801b0b66050414489e7052a289482d8063091e00c214ad69f004200ac00d85b3001e0cec4da905d0cf6417a0a0c0a92d8e2214969969f004200ac00d85b302820a44007833b136a442c33d910c828300840158141204e445c83f867b11a210dc88f4155836a09aa054c0a902aa095613b827d1a1e006c2e480970082141c9ae867706350556b4f801b01521734010802b007216cc0aa8255289e1f3c49f829520420a2433f8df920bd0a56010802b0072513c3e687ff0332006c2e685b3027e279caf0867f2219095682c89e72209055601c80632522123c3de87c9289e40bc0c88295006102a6054969f0e5e00840158039003616cc0aa825500ae4b2426382a70f96513c8ac42a78072176c3f192bb0842416a12ac25513ce50fc8844255a0b64d0c8134155ad3e02a4010802b0072006c13e804102aa04e409f906320d2513c06987cf098e24fc9648057204e0acc1448df920e1055602080a92d3e1cbc010802b0072006c2d9893b01ee409c88891171b7a513c292859b0f961f3498c845f0bb61f8c3ff80b9011247fc004806106c103de00d827d0b4e025c68782770a0e0cb401080570b9e1d7496481cf0a22144cb64826b01ee2b1c5738add15c22b9456d81b3035e10243c286b1074205541c840f7a7a20a9c12a80f681535a7c010802b23c21f2c3f185db05220cec00d85b3001e00e419e8191027e279c044800900c210549598943015210b44a4880f05750cf6010802b003616cc00790370cf640d219dc7b523c1032609f803d1bf102ae06480aa8133032404c4075819201d2036c0c900d9006600c896a8673032427941cf80321c42000c1cf000103c60788000861f0c3c000405580aa000200fc019003d0cde0648a84866b107400041d183a20002199c53300010cbe1ce8000865b00641ea431b8912000218cc019075d0c56257800086270324259407f803201fa00ec0c900390436064801902190c360648b94861700643f6430980322642180c0c913590bce00c82f28467006411942ff8192101a17dc0c918a90be60648c5685ef582c00042f180321cc2177c019138d07260e4800085db006450042e793020002172d4f900010b8e2c6800085c303244d042dd90da0002166c0c924a10b261d38000858f03241e04173803205ca092c0c9024903b606480ec858b03245cf42c385f6000215fc0c908e50af61df8000856b03243a842b180320ef2157c0190c4d0ab60648a64854f032445642a58a3a0002151c01907710a86064920a84a30064128429d8032209214dc0c907450a660648cfa81f7032407d429581922d8a149c01907650a3606496f6850f03248914281819244c213fcc61000109f6b3a800084f700641d24279aa5a000213bd4d9000109ce9e2800084e3362c000426ba3be0002130ccd70001096e00c839684b3) (q (ReplayFast.packedGroup 6 0x124496384c726fe02349e086770cf62d9410c859d05010236045807d09224dfc00a80410cee087410c859b16c9022e00a8041011a022c047807d092219fc14082ef012207a42ce8b64812310cc107859f16c9023e046808b00fa0e4c248937f00da4b1c263937d0b6619fc14082ef16de544c5b286ef0f064a2c5a9408d811601f41c9849126fe01b4a3887c710be4b1c263937d0b6600546878081012e08e4020827704fa086427d85d5011a08740a8857129be1e7c2f38521047a2d9a045c07d072612449bf806d28e21f1c42f91f5258e131c9be85b3002a343c03d8081012e022c11c804104ee09f4283821909f61754046821d02a2023c1118a2b0396324c29d85ad03b1023e0298103133206ac01a811f0d01023600a807b00fa4cc42cd82232bf229fc0e5408b80fa0e4c248937f00da01f4a3887cb0bb61f3c3d78491258e131c9be8015008209f433f85dd05de022c33f828103d21674177807d28e21f3c3d782ff053e54944cb83e90f01022e03e8491002a19fc140843304ee143413e85b30102022c048825d0c06023428a8d9b199e338411d877b0c92337a046c5dd16062c1429087832a4a2bfc14f8a688117005413e8477010204e409f8521052e047c066406d80fa124400a818902ea010433f818700cf0a041778432803f04ac0cb8286802b01f4033816b002a007c0d393b10435007e03e848d003e08742dc807d01f61eb200fc07d28a21f2c2ed88db027a57a40cc87cd243a21343e3885500c615449c88daf00da023411c401582d6019c047801f033e07b4045807d28a21f2c2ed88db027a1f3490e87c710aa0bec03180151b5e01b40ea808d8e2e19ec140408b80fa123406a816a803f19fc033801f04ba022c0d386770119022e00f825d00fa05aca2887cb0bb657a40ce401f80fa05ac033808b003e123490287bd0cee1f24a28808d80fa00fc9f781fc803f05ac03381a728a21f2c2ed8199011601f401f849107264b1c9be808d012205c426385b300b604e422c94d125160b1c170801f164d022e140816b00ce01f404581a728a206642cf849106721f3c9be88650b66180c22c8287058e1c7c3c9408b82d6019c040808b03320494063809704160a340cb828708b20ec4a8c408b80c601f4246828102d6023ca3892c726fa1f1c3e586bf10aa176c46d813d011617e4181894508fd022e03e94710f96176c46d87cd243a005438b813d00db51c43e38855091a4df496380630b6e17e418184c908fd019e033815f011e067c03e8d6b045205fca6d87cb0f9a21343ff806d0436013407a81a3050e06e446f867f050101b68f2807c80cf023c03e803f091a018c04987bd10ae022c0468139027a05ac12e80671ad6097403384eb04ba019c03e848d014616cc03694a9258e0a14106817b02fe4d1c0e340a380fa1f849be885302f6065c3e881190ae20a1ca5e832b0e8e0ab2036c07d091a01b42558a5680db1afc031807d091a15244a288d880cf018c03e848d0a9205840ed8067039a0be4a6d92c726fa1f1c26385b30d7e47d4036853503be12ac680821308f6169437f868e80db058403e856b0ad206b41f883ef0e8e08ec111880d02ed019e031807d091a019c42987d128e252f40cb82871a1601b41114067975e184c29d807d014e076c246854908a2545c3f088a70d7e1f1c05181df128a019c68881d481471afc03184ab2a2211ec40185a30a5a1a3a049c07d091a023c3e4809302c2536cb4d81cc8127212c3e4807d091a00fc6b5816b29b651c4a5e95170fc205ec0cb8285098e16cc1438d8901d2072c40681c6811f023c04980a30152018c03e848d2ab24dec0b687bd109601f4aac804d061902a603e955903f5028e04781a70126068c03e815f121a1f2c026884d23ca086a049c19d011e01f4aac806300fa12340fd937b27e21ef40b287ef109628ac18682c90389023eb74807d802206da026c27b009901d630a80a280af06ac696965d048e0542028c12503f6060c0e2404980f609f42ea8034807b22fc3754031836606c4029854a804310c449e401b8b521eda008c011006205aa008c01b012e015c00880211a1e09f4020844b0c460c6a010c0972d3e0044093867f0036172402b802100560124136818b0062014401e8f6f0b3e01a432282ef088500f6010802b00620124b4f8057002219fc0288097024e3224136818b27de123c7be859f17dd004602b803100920084015969f191209b400d85b300ea01f409f84d7002200f479793ef1e6d00f6145803d05bd0046018802100560124b4f805700ea01f409f84d701521ddc00d9537191209b40c585b300223dd4797828b011e1ef410a800b042e202444e408f8062008401580492d3e015c03a807d027e135c0c5826d1912006ca9b80a90eee0044797828b12223dd2008c42d086a10ac09f806327de123c79b8bef03c2023c5f9828b240607bc06185e10022024c5ea82bb117e530a054c05702a101f677d8f05290a3c32028c051027e051203ac0490036490402b8097004209f413b85a70bda0924b7382b302a1015e010802b009209b4018801b0b6619ec02b867700ea3ce47978f3500fa5b1c79882ad27b101d633b80570cf65a7c010802b04da00c400d85b301523ddc78280751ee502a6024801b0cee490433d8031004200ac136818b00f609f402085e525d2) (ReplayFast.packedGroup 6 0x1347b382ef0b3a1d5c0798c09024605c207bc0f7007e04360088f3e81ef005433b867f020a03dc248804d1eea3ddc17784331ee103de33f8677012e028c0488f8b1a961f0421b87ff01ee3c341048f23009a03d47c18f610b3a48a207bc13f0cee352c33f8f8b012e01340278f83175e03dc791410580223d8c0518f6a81873d8cacf8f6a8133093c08c402b80f200aca328a3b06ee0462013c67b012e026412180c30e96009c37088f9094203aa013c099048619ec061874b0086025c08280270a421464a7484a1025e1aa40758081035637ba082c043012e13ac2b084dd026e48bc18740c38d8a111204cc0c10cf6030c04c86910d261a5408681050946040a086c6950d261a4429d81028187073c20f833514160e6204cc0990186010c33d8019012e1524327810d06920d1407588dd175e12a458e410d802a007418088f9121612446278c4d186630e462886b1081a10bca5740998182030c021867b0032004446681bd141603ac27e8119060223e446e806b066a02642e88b7481331aa431282030ce623ac0868135013102d63358173003203141a98343002e009428782ed0a3613a447c40778a76128c021867b016a0e1c28a88f904ee1a543638105028e19ac03b80c4828f145413b838711f21b1c34a83d10dc2025c08e81c103860bac0a3811902d9047604b82a50ce60d442f74105818613f400c85ef0ce502d633d853b0a6e010c04b80b506a60d541a8834303860464040805309d653a403d826b048e0b9c02b82e32a924b3c0de8331047625dc08e832d00d6041205ac67b0a7614dc021817310860a840bb94e9098e13ac2b0806b092202d20bbc27d04d6091ca3540ef812e0d5c0e080ee80ef01e403b80810232534c1958336816b00fc23388530fa21f1404880b482db0264065c05100410266065916300a20262034c06d00d104de1ad83490102208a05ec341069624ca04cc5b9026d00760b682ad013200441628177003a456402194890f9621342ed82852dd240cc19580bd22a2010413b915f0096424402884910372063205ec045091a4814a9180bc803b026400882c502da05dc0a28ddd012e05e48af818122ce00744e684a1212106060b6809900220b14022817702f2457c2de965d21225054819417981320044162816d02ee010c0428041206655648a8401d80220b140b68177028a459c8b2915f05de16744e68757212200746b58191206505de148814482db05b47a3417597de32b40b8c37d023105b600882c5008605b40b08f4082db004416280a9008505ae0548f4082c3058413e416581ba3d1a0b0c5dd0125057e1a4838314b6571ca124159839e0cd20abc4910581054e0288042828b007c02141418706046209dc253070a0462082c1bd227e0eac4c1810502221482095cc4518821dfc61d412994fe4eec1008146824f2a243974125868a0d0c0e9411f80a24794a4e828e810302040a940598102016208cc081033501be040818a805701bc01541178eee110a01bc777006d041e188835c8207025cb0040058626001207dc267027503de0be81f681e3066424340ed8976007a074d2b3003d038e4a1801e81bb103c00f40d582fa481a066c70700f9032699f801e818f20fc00f40b1a586007a054d4b3003d028e02893ee8127014444a409180a2483a00dc6410035023e1a780e2811b245400f408b936a007a036d2bb003d019e0b7870480a309b400f404baa32144c9dd403d8b5a4ff200fc03d0c56019c03e8491002a343c03d808108c2025c020827704fa141c00f867f0baa0bbc140808b00a202340638a7f0096062c0368bf90b7e2fc49938b1302462fdc3be8be08117005413e801f02f6343c03d808100fa118404b804f1926023c14380f501160bc40838058811f06040cb81c4807b019c00a803d04fa054400fc01504ee141c0bd8d0f00f6025c2f285e9003e022c02881c9011a55f40a38a8a811b04a417d819103d9022e68780970989007e00a82770a0e05ec6878097050e007c0c0819727fa324c0e2403d8cf60054033804104fa01f424884770baa022c01e821902da228c4068191050a0b340c38ab3052d022e2ea807d04720594451880d03220a1416681751566075201ec4b10eee019c00a807b00fa17742ea808b02fe0644462803d0312072c53f8222807b01f424885b923ca037430a889510a209bc13188a90f5e196c32c860908220adc358803c811717542ee807d092200fc0408451044e0c346e580dd0c2a225442482850786572414d8287038a2acc2de812880cf022c0468165002a01040b6807d0922023c33f8066811f022c00a804102da02340b284b104fa17542ee822f046e01f4248807b01021144113830d02a216e444a80dd0c2a214442488530eee09bc14d95c911521ebc3e281c50cb619643048a7f08221ac43758161116e017c9bd408d802a09f42ee804102da08bc11b807d0922193c33d86770cd2199c1408227061a09ac2ce8895109e06d46698c7904de098c3ff81f50eb204f415c408b80fa1244a38937f0f9a1ffc045808d011e01f4a3887cd243a12449bf8015008209dc13e850d0cee087410c9331153a166c11180150cf619a43338cd305fe0a04135877d034a5524656408f802a010413e86770cf6198c334866704320a0412c826b0b3a15940da8cd324323342046c08b00fa)))) (q (q (ReplayFast.packedGroup 6 0x2847ad402b80361ddc9458c3b00421c74621824305461d2c96a86c5005626a428c823f05c6038201ec491008500ee21b801b807a0164103801b010a0154052801100fa010c02880751a7634fc7818f67007604fc05f8f190b7a2ebc7ad842f051e064c40a88170bb61ffc04881f31ec606d413e866f04d502fe09f803b064228ac94d842d086a10bc3f885db0fc6022406180d480eb01f40218051002200e48f080a1080a1f2c21684350bb61f8c05f807520a242bc7048e0b027e035450a808901871b0c9ff4075808600e4008867b0186403403a9054818701f41489213211102fe00885bd2265029602a808500360044021803d00fa415c7b691630522022c90991a1216a04d46494055810a006c02c80970022010c01e807d004201547098f6d0142022c163805723410156b2e80531ad6004479f807d0086014400880390116101489c918d214601ec13e95010cf61754067803480370164008803d0042029400d91b300220104021803d00b2029405f801b80220cbc29a88730036281c27587f51442015401081d1020e06f40158240814b02140208011008600f405280bf9eda022c8d040a58a6a2884020832f012e004402187390eca030c04ac08b22810216008803d0042451a02cc011007a00848a380a50022010c010803d00de025405f8059010a130c19786132b9601f413691e10f9e1f2c48385db0fc603d4989901e81eb010c09f81910112002418584c700b9029602c80410042010c01e801100de025405f80851eda19ec06140598042010c01e80112b9601bc04a80bf00fa09b405280f500b23db4796964b1ece16f430e8f1880b30084021803d002201bc04a80bf2b96029407a80e500b204fc01d807d04da47843e585db0112002c07d89dd220503ee021803b027e01f413691e10f96176c044806300b6002c07280110b7a19ec1788c8081eb004401e80211ed246cc8d585bd242642c205fc44d00fa06ec89d80fb21e50296008803d004229dc021806f00420044226803d00fa09b405f80a51eda440c600803923c202840f8815a817f004403e80430b7a59742618f03201a407c4f69050812b0084008807d074210bc17a81bb009f01f4021826d00de00842268bc905be204c8a38a972d5100f604a817b017e13ac6b58571007a59743cf8a5f009d00f601e8161028902fe01e8021012a025c0218137017e132c89f80f5130e12840a840f5812a05fc0be812e817f010c01e80950cf603d40a2881f017e051c09740f58042010c5d78613003a4b6201ec021012a05ec04b804301ea052c09b83070d5205b45d785bd007a19b413e816682db2894785817d1e41052e0108d6b029503d60108f89032205fc8388d6b219d0256010809504fa177407a8f4728e21f3c3d7804300a21244076860f258e04e41e3409581ea008404a816d02ce3e220b6c043007e51c43e585db0122010c010811720b5059e010867b1ee60084021803f01463e1a04ac0f5004202547a380212cba010c00a8a5522a203240214095808600847c491c5012a032207ac14501ea0586021803f00a2124405485b91512225c08fc0f71eed03d602180f5028a59740b0849101522a247ae842f023d05860b08042826b008413e866302a103d602180f5026a04ba0a3c043026b04fc06e412f8086046e05481611e0903de2ee827c81eb0bf402140cd8d864eb2050c2912565013e021802101ba0612026c17f2c5a57f201bc0970a6a28841ca40218086008468786e10d3e013409b84eb29d1008605080f7025e00dc2b1856502f619dc026867f05de010c29d85370a72025c02794710f9e1f2c3e6893f109a1ffc066801f00421bcca9381ad25160b1c17982df05b60974154848501ea06d40f98139010e53449be8603130632ba07ac4290549008601b867f014219dc07b804d025e010c2b2817b28e21f3c49f87cb109a033407a825700de0bbc13682df00420b1c36f8117206d03d6231944a819b0a140b3944a814304bc01b817b008619fc008853b0a6e14e404b804f01ee028407a82c7019a01f440c9682814303dc03e817b009a19dc04b81ad0de609b40508289143e1f3c3e3893f23ea0b7c21b916320ae28ac85a40a1a03e41e488090fd0142440a01bc037002204bc29d80f70236591c07a8828823704d401b867f002203dc08d905701ea13ac94582c7057e15c43248b36823704d402180f7006e01f40268011028e414407a811b2271051e01b807d086e04d433b804d0cfe0bbc008859d16ae2dfc94587570e8e1b7c82a4135808619dc07b804d025e14ec33f82ef006e06440088147026a452a0a3c67701ee0134097853b008600dc072807d0022025c02791ad011a466c03d82f10236016489c93450ddd04d603e843711a21674a3e90b2806f010c07b80370322045ea3887cb0bb604fc05840378086007c02180f7026a19dc026812f0cfe0bbc29d85370a72025c02781470e8e1b7c69686f30ae240dc34a806f04da00dc01081170f0a302cb8c4147a2724a2c89f82c7139a03cc855413581ee010c08d801e825f025c027830e81ef010c00f812f0cfe124402880f70cee09f409a814702da2f8421b8f4a82db19dc94581230602342cb18832f01d5051e03d80c505d2078209ac67704a658c408c832f175e0494075826a825f014400f8677002219fc7b58f6d086e) (q (ReplayFast.packedGroup 6 0x10dc026805b2db9013602680c480af010c00980570076005412e804f0022451c02cc013000a010c01d8015086e167c01b804302761ddcab18cb70bee32d202bc04300261ddc035801b008600ec00a801304ba013c008809e800b001401dc04300261ddc03d803b00d60154171820502e50156177826100a900ee09d827c800b010c00a8437000a008e01b8043012e004c3bb8023195a32c43718785195e0e1404c815100420a94085823e806f010c00987770cee008c00dc02100a9001602b80170022010c00a801304ba00dc027803b086e006c3bb86770212008402a806b01e6558c4c18005013a24c202bc01100860054009825d006e013c01d801b053e01ba027c291067500de00b8036809b0aa400e82d68077005c03a40378db23d9200dc01700361ddc0d88369058e010c009877716ae2d7c3c28b5d2ac604ec5ac8b5b0bee015a00dc0170666006c0098777008605cc010c3510686046200dc0130eee01ac370838513461a5c364804302760264037811904fa023c03c824d0a1e29fc4fb851a8027010c009804f00a2006c0108c190f16301a010c7870f12301200dc04f17d22fac3c28be28027004c021801b0082005200dc01b0086013c01d804f084a0074136809a8037016402187770cee006c03f804f04da00da009c043009e1ddc00995b30075006e02187770101004e33b801700263d0c00b801300b200742158043003e004400d91a5297a1f3c49f80c9237209ac15482da803710ac05040138086007c0098f450072007405987cd0ffe1f3c49f859f25f6066400d8085237d006e00e80c88027009c00e8043003e149401080131e8e013c00d841b02a600da00dc0430eee0ad4091801b05425744026881300a237e2026ca91254a05ec0ca80731df9004e2158059008614943bb928b003a02f400d80c504fe0aa417582a1009a28cc4098a91254a155ca638195098e3c4c0098efc809b0074027804d119a3cd4132809a809b00447b489351026205c54887ff275e3c2c09486b51e41008602194510f9a1ffc3e7893f0b32034c2638199003e008401c804d25f600443bb928b003a021405280712a32069409680aa80e3414c038905a814b42e403890b0810b01ec16e4081802a0ba4135407f8836015202cc059008501de7b4848d1ee501960cc806480b301440278037002e1ddc20c810b06020dfc15a928b002201640b788ed0ee25334423852080b3075c2c7851e80af2db45a9878916c9013e02c804f00ee010c3bb86770cd6199c332801d04fa0c3c4c1801500fe03040a9808100ae534c466855481030e1c21b8be3171e079c56f407f85c6042c0624077809e032c021404f80b21ddc1c08da7009e0c04175807705ca0e043708c0b0d2a047203bc0590c4a369c02c83810eee19dc00e8043009e0c04172801504fe048c60589830bde1b1ca6988cd04da2f1c03b8bce80eb46e424691a480b301641a8877700ea0ba420d841904d6010c00a8777181617c4363826d00fe01dc6078c150bee2fda03fcc03180217dc5f740778eee302c363877b0242305c2fb8c1080eb0164021877700ea09f400a834300ae09b403b8bf717c21e245f7407780ee2f9c2fb8be480ef010c21b801480eb0d0c1a889a50bd901660218777009e015406540578d8e23e2011c0571962008c659405780ae33443c18ce280af1df40b4405582e601fc3b7404f870224ca01ed35d046500ee0288037931a25ba015c0170d221a6c3a440218b3e117200dc34906aa24ca00bc01b0042005c013c77702a1008e3bd8cac803309b42aa4017804e05140158011006e00f400b803b004e00440a28043006e00f401580192a42025c41184a11052005c010801d00361ddc011807b04ee04d40bb82470a1a141c62f825902b255240758495259e04640a486cb07e900f6010801d003610dc0274023806e00440108027228e0514015801d0036010c00b803d00460eb201bc0110042009c8a381450056007404b8043119a081c00b803b0032208ca908036803300ac00b803b012e010c01080191a1e09dc0bb850d00ae128407580808077025c197853514420af4a7785050c4a12540814019840e00440108027228e0514015801d012e010c00c8137006f128402880231e323c0c69d8d3f017e3d9a011c04300a20cec00d401980361ddc27586df01be053c1e894e8802f006c3bb80430cca199c11f832f04fa14dc95b80b500320d4c1a1827f0102008c00b84eb03565232013c043028a00ac010801d0022006c02884910076015401e802700b22fe4116822b043e00dc67e8385046900de04b804302320d641298251094212dc01b40278036008400e8055007a00440218bef045a08ac10f807500ee046404c807904a6094406284b7006e0bdc013403786b20d44042803701dd02161a88043026e03bc09994ee80ef33f41c2878080eb025c010807b1a1e09dc02b8035094204ca02cc0430922014401f801b00421dfc3c182df102620543e4884b0bb6218ca5e91e50122183c07b8f72807b311c01e8c5080ab006c3bb80210cca199c11f832f04fa14dc03b80b4807b1dfc3c1877b189a30e40b18c4e8077008400e8043119a01bc5e2402b8086007c01081bd00361ddc945801d002200ec0218c39005612448a3402b804200740de801b0eee4a2c008803b1872010c01e804f0056) (ReplayFast.packedGroup 6 0x55342cd8e0a8053005c012807d0522010c07182a904d606d40288039289e1f2c2ed80b908ee00441608013001e001c044813f0cf64152003c42d086a0184003400f800a0a4407180510072513c3e585db01721f343ff87cf0f5e24fc3e887c7014e10b421a80290c2a003c23e80d70e421c642da80bb059621ac0ff88b708aa149c06c95b71006195c04140278e321ae2012c0430026009433f80170922009c06e8f7b26623c2a013c13f02363c2a012c01700861244028801f1512009c093802501da51c49639331006e04e43e784c720b61ebc13e85dd0ce21482013c67f0025009600b84911512049c08b90628027010c00280251e1e004c0128017000a5ba47bf4025800a004c140842d085e10d4022802522c6009c0cc94890f96176c3f18043005600148b180410122417a015c4cf027e00ac02e82d5283500ae002828129121f2c3f185db0332011447084cf13fe04fcaac804700ba249400480d10d82022418f825f103a0b2c0208e20804f005c0029067008246f4aac8042804b004c00c958b0047001481b4019800a005c8ae4013800a00448a54005800a004c3bb82c6800b005c00280130eee090c3a686c5251a010c9458051004a005c0098777000a1d4c1218e6b261e010c03780230e9a1b149458097135619dc324801916c206cc01880f900ad00965f28be90c022f82011c01702f60da418b8053251d004e00b802500460a140218027005a004c21e821c802700b40098023050a00940218027007202dc3e6921d0ffe00141ed83f107da00ac1d087150b3e03c438b8d970abe00bc21b80652bc22d245a7840b2b2e0d92017c1cb00ce0862016c01300460a140218027007202dc3e6921d000a1c5401695ff093625ea016c0170026008c1428043004e00e405b87cf120e001400887150c7216e48a14027802e004c0028777004a009c3a486cd0d9e008c00883f1005600bc0fd802d1ec900be021859f003e10dc5ab402d886e2d52009c017004a004c01680050eee009c3a486cf005e54643a7402f805e06540168efc805f005c7a1802d802e00143bb8025004e1d243678013033205fc0c8902f2a324232013c2430009008e00b8025000a1ddc01186d10611008e009802f28ca00143bb8023004e01344cf4027802e009400e802b000a1ddc12184d1028a10dc0954023802e00940218013005e08ec0158777000a008c121814d09a20b0c0138f1724d608040a04023802e00940218097002600bca32802b00761ddc0028cd50e022564130876f0476013c08c838324d6008c1f9802d02de08c2011c017004606bc2a0825a809f08eca32824d049e3c5c17b802302b20fca026c2e328bd00be0128005007600443db402b802e009401d8777000a00ac66a801307c60f9c04b802f065a519411d81a1018900be00b8097000a0f9c1f1802500761ddc0158cd500260c041be832d04750096002802507c6004c14f802f064a5194026402f8c8a0012012c0050c8a005c009829f0cee00640218011000a1d0c3bb898b12f2009411d845907de055c5b0402580260a7c33b8019000a1d0c3bb898b004a010c04b8735009e0a0c2fa805519d600bc02bc0530526057c08c40558086025c01381372691013e00b8013053e00143a18777131619dc02180112a7a09f46758a1704a60f5c08c83830a410096002863d061d00660218097000a1ddc371899f1d3201540108a3b09aa0ac2009c145002619dc00c4023802e0f7413881ae8033005c021826d00de1ddc008800521ee233400e8bc71792167c05640138086007c028801100ae10dc16f88130f92004ca2880228027004c00c8051004a001402b8437009e0b7c40987c900b6004402c84911ed5016600b94bd28a2469a02bc05100260064012805700b2016e7a2859d00b50166144805921ba016e3ab8c0880b3005c2ce859f221d015e01280050e2a3d2414480570b3a446202bc017051244640739112809f2f841f38bc4804f005c0d7827516c1009601380050c8a00140098019009e00941a2805706f60e0400f80410be20494324801704da0b3c21b859f17a62fb45f28bdd17ce2f0c32a82112225015e0028013009e009402b807b0c7a0c3c13b858b024a031202bc013009e00941a295b8809f004437286910d3a1b842eb8bf4804b0094013404d8eee013201dc017000a1ddc5394025800a1ddc1e88025000a1cd43a18097002600ec35685ab0b5e2fd201dc03b0009009601380050c7a00143a18735012e1ddc14e86ad07a20104012404d86020bac0624025802e001439a801900261ddc00a826d136216c42f881231035006600b80050eee267c3808e9904c20d4403d802500321a543a485f10c8a04c200cc6e3000a1ddc4cf8e9906961c0400c88cd0e86190c14e86ac80331ddc0028e99133e098403d86e30696005438086a7002600643a186ad007718f414e4019803a006201bc4832bd1008e00b94bd2285004e0378042800b004c002837d0eee24cc01080428037007416c4005800a006c021803b0022008c01b83ad008612347a04005808600ec00a8437000a167c1bc40238036010c01d8015086e004403b80228037010c01d8015000a004c12e804f28a21f2c2ed80572bd24544026804300261ddc02c801b00d5013602b803b000a004c12e8677008651443e585db0f9e24fc00a8065036a))) (q (ReplayFast.packedGroup 6 0x166c000400b80060012004c0050006001413e85dd012619ec0094007800a007c0018005001200fc003802900a216e424880f7112d002603e800500060042003c477002a0014001801100c6031c002c0090cfe001c009803d007251443e585db000a02440224005800e004c01e94510f9a1ffc0cc803500960104002859b01a6013c00b84c7007606d40dc826b00660aa402380370049001e00380090cee00c2003c0090096003c015849126c6001c026800d004e002c016400d801e001c02682850922193c028803f04fa54f42ee88970b66003400c96e90045003678b800c808f0994915403784ee143403d962914fe0124a9e402b80a2023433b8037008d002e00596e90055000e00180a0809f000c22f4005800a458a026c005057d012e00282808093025c1394017800607e2008c01700223d92023c005002e474a022c0050022468201ec011002e00148d4403b8022001482b4035800a00447094033800a004485a4031800a45a2017c00305bd00b6002910c8057001482f4029802e3dba013c005002e46f2012c011000a440a010c0111ecd006e0088f6a802700440028f6c8013000c004801d01d1002600982270012005c001801b04fa3dec7c0859b00a22fbc1298174803700442488f688027089c02080099ee6007400880031ed200fc0288091285e1f0a003c0e90007005c00280090856010c00182c7000e004c029832b003601ec68782770082141c0259163004200e401291d1015e336c867859b098e0572012c017012e00943a1803c804b0cac0ac966a8043001400b8003003601048b182c70026002413b804b09f60cac0038f7f1f123c942cd8021111657e40f14021830614942cd842b15221fbc2ad82130e2a0f9200dc00500063d2c0048003058e004c00380430072006ca2787cb0bb60244005c005008600e4a2787cd0ffe1f2c2ed87c723ea0cac02991c50016458c33b80688037005c00280430072001c00191d1237a19dc05191d28027000c006c00d001f00147a5400d800a00448a58005001a066487183930085003600280170502010c00891a9124e4452005c017000a46f42cd83b7098e20cc34c90bc800f001400180430022001c7b680a9023e024a003c017000a000c140804300a20044216843500720a448f0808b12961f3c3e387cb0f9a0aa4483885f0bb6213490e80b923ca46a47088e0f2342066413b804104d613ec8b181b50b3614941db80f10882003c01385830d76125c003875f0c66235446b85b510d61f9c12580d880070034021805100060aa433d867f003e252c00d80111026204440a884b10c2002c8f2827d00823dac2ee96d51ecd003600182a9008619ec33f8011228e003400e80e2801b005c0218491007e01447c38f7b01463dcc0208f810b362fbc01080328007005c00480430cf619fc00f8013085e004400680250082000c8a3803f01621ef43dd87c910aa0454a278f8701463dca001c01701ba00a47b58f651eb604147b1827900062aec4c4402981ba0252012c025228a00fc05880dd0f7a13d47c04025802e468c06e91c8801b005c021867f003e004c008800d2286005c06e9158801b0044021867b0cfe007c0098025001a0594086400d80a2029c01c944f03321f1c3e580ed0bb6451c044800d2b6d009601480390056513c0cc80250f9603b40da85db04d601b48cf402b802e469c06e91ce804b166c01240299ed603747c34025833203b45d982912361004e01281e503d607c40048043027a050c09c867f01ca025c008842b085e10b4014882300560464010806f002604ec03c8245049a0a9410380530f3e1e6c01a80db0ae600b4168802f006200ec40e831d193230ac11685f7193900ee0028a8305960c143468761194500c60028cf319e2327cac788212b0100be36d86dd19e500b66378c85060a0c7436e9200805710ac004867f027207c40f581e5004a10bc0218029168a00ac5eb808718f100ae216842f03ca07c40048043027a050c09c867b01ca10ac1698b9317de2f7c060802b0a42301407f810f009217ec1578c0280570014182879f0f36301c604958f0db6207454182cb05565182014c04300521484015832b00de0b3c1f58b44805755b45ec802b059e2d1411280fd006a03045c98ba4805755b408c8b9b031e088403c824105322cf2014c113020204445a28293023100960f881390cfe0024021842b0de200941c483270652007c0dd82ce804b1bc41a183470cf60024021837700de014c009801500f60104a9e826b0f72075a009c009008601bc0f281eb03e204e40728521004a004c6438b7b177a0b4407f80c1037e3172012c1e503d607c45d58b4b18de030407f82d1037e30aa009c0050646081c037400b909a002c7b991e51ec5002e42c85db0122209c94c4009804a043400b804300a2009403e842d085e10d400882c1002600e40058029289e1f2c2ed87e3012200b48268e03027e19fc0448009233900a600b80392332022c05191a50cea469a005c017008600e4028802500fa10b4217843500220b040098029209e3814703813f0cfe48d48d287cb0bb61f8c04480098016002402f89dd082a033402e4029804a004c01480110cfe451a014c0170022010c01282c10072513c3e587e3005a1f343ff807d052200a4071802b05520552016c8e11b0900ae0088d870082) (q (ReplayFast.packedGroup 1 0x2c00a4003800200540028003000205ac0024001803e0004002862b00390006004800b000e001413e80410bba0144049802f1022217c430801b0042) (ReplayFast.packedGroup 0 0x430002000c08640018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38040 : (runProg 6 (evenMask 217) (s38040,get4 s38040 0) p38040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3938 := (m.poolC true [41] [4, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 20] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h70 h72 h80 h85 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u103 := (R u120 (R u104 (R u72 Z2047 72) 104) 120)
  have u102 := (R u120 (R u104 (R u72 Z2053 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2056 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2057 72) 104) 120)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38040 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3475,Z7171,(R u1 Z3 1)⟩,⟨(R u65 Z859 65),Z4464,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1554 27),(R Z5397 u112 112),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2661 52),Z6534,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z141,Z3745,Z7318,Z141⟩,⟨(R Z1040 u116 116),Z4638,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1791,(R Z5550 u100 100),Z1791,Z1791⟩,⟨(R u120 Z2900 120),Z6763,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z495,Z4100,Z7529,Z495⟩,⟨(R u120 (R u72 Z1247 72) 120),(R Z5005 u112 112),(R u120 (R u72 Z1247 72) 120),(R u120 (R u72 Z1247 72) 120)⟩,⟨(R Z2194 u44 44),Z5890,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z3132 121),(R Z6906 u70 70),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4280,Z7673,(R u16 Z674 16)⟩,⟨(R u91 Z1427 91),Z5180,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2404,Z6187,Z2404,Z2404⟩,⟨Z3271,(R Z7028 u70 70),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3566,Z7206,(R u65 Z24 65)⟩,⟨Z911,Z4518,Z911,Z911⟩,⟨(R u91 Z1592 91),(R Z5424 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2732 101),Z6599,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u72 Z184 72),Z3817,Z7341,(R u72 Z184 72)⟩,⟨(R (R Z1142 u70 70) u85 85),Z4682,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u101 Z1899 101),(R Z5636 u112 112),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2938 121),Z6803,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z512,Z4148,Z7566,Z512⟩,⟨Z1330,Z5073,Z1330,Z1330⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u112 112),Z6009,(R (R u108 (R Z2275 u100 100) 108) u112 112),(R (R u108 (R Z2275 u100 100) 108) u112 112)⟩,⟨Z3175,(R Z6929 u70 70),Z3175,Z3175⟩⟩,⟨⟨Z690,Z4320,Z7740,Z690⟩,⟨Z1500,Z5224,Z1500,Z1500⟩,⟨Z2488,Z6269,Z2488,Z2488⟩,⟨Z3303,Z7051,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,Z7235,(R u1 Z40 1)⟩,⟨Z934,(R Z4556 u100 100),Z934,Z934⟩,⟨Z1647,Z5461,Z1647,Z1647⟩,⟨Z2784,(R Z6714 u70 70),Z2784,Z2784⟩⟩,⟨⟨(R u72 Z331 72),Z3864,Z7385,(R u72 Z331 72)⟩,⟨(R Z1195 u85 85),Z4730,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2100 121),Z5751,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2955 57),Z6826,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u16 Z577 16),Z4188,(R (R Z7588 u21 21) u85 85),(R u16 Z577 16)⟩,⟨(R u91 Z1378 91),Z5100,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2317 101),(R Z6066 u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3201,(R (R (R Z6962 u21 21) u70 70) u85 85),Z3201,Z3201⟩⟩,⟨⟨(R u16 Z733 16),Z4362,Z7789,(R u16 Z733 16)⟩,⟨Z1518,Z5302,Z1518,Z1518⟩,⟨Z2560,(R (R Z6401 u21 21) u85 85),Z2560,Z2560⟩,⟨Z3355,Z7090,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3663,Z7278,(R u1 Z91 1)⟩,⟨(R u52 Z996 52),(R Z4596 u112 112),(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1712,(R Z5493 u112 112),Z1712,Z1712⟩,⟨Z2832,Z6736,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z450 65),Z3951,(R (R Z7499 u21 21) u85 85),(R u65 Z450 65)⟩,⟨(R u72 Z1230 72),(R Z4945 u112 112),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u108 Z2147 108),(R Z5787 u100 100),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6872,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z645,Z4236,(R (R Z7625 u21 21) u85 85),Z645⟩,⟨(R u27 Z1395 27),Z5147,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2361,(R (R Z6118 u21 21) u85 85),Z2361,Z2361⟩,⟨Z3234,(R Z6990 u70 70),Z3234,Z3234⟩⟩,⟨⟨(R u16 Z780 16),Z4424,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1538,(R Z5363 u100 100),Z1538,Z1538⟩,⟨(R u52 Z2604 52),(R (R Z6442 u21 21) u85 85),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3413,Z7115,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3491,Z7176,(R u1 Z9 1)⟩,⟨Z885,Z4472,Z885,Z885⟩,⟨(R u27 Z1564 27),(R Z5402 u112 112),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R u52 Z2668 52) u56 56),Z6549,(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩⟩,⟨⟨(R Z162 u8 8),Z3750,(R (R Z7322 u21 21) u85 85),(R Z162 u8 8)⟩,⟨Z1107,(R Z4650 u112 112),Z1107,Z1107⟩,⟨(R Z1815 u100 100),Z5572,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u57 Z2915 57),Z6773,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z499,Z4112,Z7536,Z499⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5040 u112 112),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2201 108),Z5963,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3142 121),(R Z6912 u70 70),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z678,Z4290,Z7680,Z678⟩,⟨Z1446,Z5191,Z1446,Z1446⟩,⟨Z2420,Z6197,Z2420,Z2420⟩,⟨Z3280,(R Z7035 u70 70),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3572,(R (R Z7215 u21 21) u85 85),(R u65 Z28 65)⟩,⟨Z920,(R Z4528 u112 112),Z920,Z920⟩,⟨Z1603,Z5432,Z1603,Z1603⟩,⟨(R Z2748 u85 85),Z6664,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3824,Z7350,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1148,Z4690,Z1148,Z1148⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R Z5671 u100 100),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u121 Z2942 121),(R (R Z6807 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z534,Z4156,(R (R Z7572 u21 21) u85 85),Z534⟩,⟨Z1347,(R Z5078 u100 100),Z1347,Z1347⟩,⟨(R u37 Z2284 37),Z6026,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3182,(R Z6947 u70 70),Z3182,Z3182⟩⟩,⟨⟨Z707,Z4328,Z7758,Z707⟩,⟨Z1504,Z5230,Z1504,Z1504⟩,⟨(R u121 Z2519 121),Z6353,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3317,Z7056,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,Z7245,(R u1 Z44 1)⟩,⟨(R u27 Z945 27),(R (R Z4564 u100 100) u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1656 u80 80),(R Z5467 u100 100),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u120 Z2794 120),(R Z6719 u70 70),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z3874,Z7390,(R u104 (R u72 Z389 72) 104)⟩,⟨Z1199,Z4906,Z1199,Z1199⟩,⟨Z2122,(R Z5760 u100 100),Z2122,Z2122⟩,⟨(R u121 Z2975 121),Z6842,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4202,(R (R Z7595 u21 21) u85 85),(R u108 Z600 108)⟩,⟨(R u91 Z1382 91),Z5116,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2329,(R Z6094 u70 70),Z2329,Z2329⟩,⟨Z3205,(R (R (R Z6969 u21 21) u70 70) u85 85),Z3205,Z3205⟩⟩,⟨⟨Z764,Z4380,Z7834,Z764⟩,⟨Z1526,Z5321,Z1526,Z1526⟩,⟨Z2584,(R (R Z6410 u21 21) u85 85),Z2584,Z2584⟩,⟨Z3373,(R (R Z7095 u21 21) u85 85),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3670,Z7284,(R u1 Z101 1)⟩,⟨(R u52 Z1005 52),Z4610,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R Z1735 u38 38),Z5506,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 Z2839 120),Z6746,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z472,Z4060,Z7503,Z472⟩,⟨(R u72 Z1235 72),Z4951,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u108 Z2155 108),Z5805,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z3052,Z6877,Z3052,Z3052⟩⟩,⟨⟨Z654,Z4250,(R (R Z7632 u21 21) u85 85),Z654⟩,⟨(R u27 Z1399 27),(R Z5152 u100 100),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2376 u102 102) u112 112),Z6130,(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3251,(R Z6998 u70 70),Z3251,Z3251⟩⟩,⟨⟨(R u16 Z787 16),(R Z4432 u100 100),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1542,Z5370,Z1542,Z1542⟩,⟨Z2639,Z6454,Z2639,Z2639⟩,⟨Z3432,Z7132,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3545,Z7183,(R u1 Z15 1)⟩,⟨Z901,(R Z4486 u112 112),Z901,Z901⟩,⟨(R u27 Z1571 27),Z5407,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R u52 Z2673 52) u56 56),Z6567,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨(R Z166 u8 8),Z3757,(R (R Z7329 u21 21) u85 85),(R Z166 u8 8)⟩,⟨Z1111,(R Z4662 u112 112),Z1111,Z1111⟩,⟨(R u52 Z1834 52),(R Z5591 u112 112),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z2930 121),Z6778,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z504,Z4126,Z7554,Z504⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5057,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2252 108),(R (R Z5977 u21 21) u85 85),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3150 121),(R Z6918 u70 70),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 Z682 16),Z4302,Z7695,(R u16 Z682 16)⟩,⟨Z1470,(R Z5198 u100 100),Z1470,Z1470⟩,⟨(R (R Z2429 u103 103) u112 112),Z6216,(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨(R Z3289 u56 56),(R (R Z7040 u21 21) u85 85),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,(R (R Z7222 u21 21) u85 85),(R u65 Z32 65)⟩,⟨Z925,Z4536,Z925,Z925⟩,⟨Z1621,Z5443,Z1621,Z1621⟩,⟨(R (R Z2774 u38 38) u56 56),Z6680,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3835,Z7359,(R (R Z269 u8 8) u38 38)⟩,⟨Z1158,Z4702,Z1158,Z1158⟩,⟨(R u37 Z1972 37),(R Z5715 u100 100),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2947 57),(R (R Z6813 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4168,(R (R Z7577 u21 21) u85 85),(R u91 Z550 91)⟩,⟨Z1353,Z5083,Z1353,Z1353⟩,⟨(R u37 Z2294 37),(R Z6046 u70 70),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3188,(R Z6953 u70 70),Z3188,Z3188⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),(R Z4342 u112 112),Z7766,(R (R Z721 u70 70) u80 80)⟩,⟨Z1509,Z5259,Z1509,Z1509⟩,⟨Z2537,Z6377,Z2537,Z2537⟩,⟨Z3331,Z7065,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,Z7252,(R u65 Z65 65)⟩,⟨(R u91 Z970 91),(R Z4572 u100 100),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5472 u100 100),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2819,(R Z6725 u70 70),Z2819,Z2819⟩⟩,⟨⟨(R u1 Z408 1),Z3880,Z7397,(R u1 Z408 1)⟩,⟨Z1203,Z4918,Z1203,Z1203⟩,⟨Z2136,(R (R Z5772 u100 100) u112 112),Z2136,Z2136⟩,⟨(R u121 Z2979 121),Z6847,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4218,(R (R Z7602 u21 21) u85 85),(R u108 Z611 108)⟩,⟨(R u91 Z1387 91),Z5136,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2342,(R Z6100 u70 70),Z2342,Z2342⟩,⟨Z3209,(R Z6973 u70 70),Z3209,Z3209⟩⟩,⟨⟨Z770,(R Z4394 u112 112),Z7841,Z770⟩,⟨Z1530,Z5326,Z1530,Z1530⟩,⟨(R Z2588 u116 116),(R (R Z6426 u21 21) u85 85),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3380,(R (R Z7101 u21 21) u85 85),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3713,Z7291,(R u65 Z116 65)⟩,⟨Z1018,Z4618,Z1018,Z1018⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5532 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2847,Z6752,Z2847,Z2847⟩⟩,⟨⟨Z481,(R Z4082 u100 100),Z7510,Z481⟩,⟨(R u72 Z1239 72),Z4960,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u108 Z2159 108),(R Z5845 u112 112),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u108 Z3097 108),(R (R (R Z6888 u21 21) u70 70) u85 85),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z665,Z4262,Z7646,Z665⟩,⟨(R u27 Z1403 27),Z5159,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2381 u102 102) u112 112),Z6159,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3260,(R Z7004 u70 70),Z3260,Z3260⟩⟩,⟨⟨(R u16 Z796 16),(R Z4444 u112 112),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1546,(R Z5376 u100 100),Z1546,Z1546⟩,⟨(R Z2645 u116 116),Z6471,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3445,Z7140,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,(R (R Z7202 u21 21) u85 85),(R u65 Z20 65)⟩,⟨Z907,Z4506,Z907,Z907⟩,⟨(R u91 Z1585 91),Z5415,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 Z2708 37),Z6581,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z175,Z3810,Z7334,Z175⟩,⟨Z1115,(R Z4670 u112 112),Z1115,Z1115⟩,⟨(R u37 Z1881 37),(R (R Z5610 u100 100) u112 112),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2934 121),Z6796,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z508,Z4134,Z7559,Z508⟩,⟨Z1323,(R Z5066 u112 112),Z1323,Z1323⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u112 112),Z5990,(R (R u108 (R Z2270 u100 100) 108) u112 112),(R (R u108 (R Z2270 u100 100) 108) u112 112)⟩,⟨Z3166,(R Z6922 u70 70),Z3166,Z3166⟩⟩,⟨⟨(R u16 Z686 16),Z4310,Z7735,(R u16 Z686 16)⟩,⟨(R Z1495 u85 85),Z5214,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2438,Z6237,Z2438,Z2438⟩,⟨Z3294,Z7044,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,Z7228,(R u1 Z36 1)⟩,⟨Z930,Z4548,Z930,Z930⟩,⟨Z1628,(R Z5454 u100 100),Z1628,Z1628⟩,⟨(R (R Z2779 u38 38) u56 56),Z6702,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z300,Z3859,Z7367,Z300⟩,⟨(R Z1170 u21 21),Z4722,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u57 Z2074 57),(R Z5735 u112 112),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2951 57),Z6819,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z565,Z4180,(R (R Z7583 u21 21) u85 85),Z565⟩,⟨Z1357,(R Z5092 u100 100),Z1357,Z1357⟩,⟨(R u101 Z2310 101),(R Z6055 u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3196,(R Z6958 u70 70),Z3196,Z3196⟩⟩,⟨⟨(R u16 Z728 16),Z4350,Z7784,(R u16 Z728 16)⟩,⟨Z1514,Z5279,Z1514,Z1514⟩,⟨(R u52 Z2553 52),Z6389,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3341,Z7083,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3645,Z7259,(R Z87 u70 70)⟩,⟨(R u91 Z982 91),(R Z4584 u100 100),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5487,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2827 u56 56),(R Z6730 u70 70),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u1 Z424 1),Z3885,(R (R Z7492 u21 21) u85 85),(R u1 Z424 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4937,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2141 u44 44),(R Z5778 u100 100),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6854,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z639,(R Z4228 u112 112),(R (R Z7620 u21 21) u85 85),Z639⟩,⟨(R u91 Z1391 91),Z5142,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2351 u38 38),Z6107,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3221,(R Z6980 u70 70),Z3221,Z3221⟩⟩,⟨⟨(R Z774 u80 80),Z4402,Z7848,(R Z774 u80 80)⟩,⟨Z1534,Z5335,Z1534,Z1534⟩,⟨Z2592,(R (R Z6438 u21 21) u85 85),Z2592,Z2592⟩,⟨Z3386,(R (R Z7106 u21 21) u85 85),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,Z7310,(R u65 Z126 65)⟩,⟨Z1036,Z4626,Z1036,Z1036⟩,⟨Z1786,(R (R Z5544 u100 100) u112 112),Z1786,Z1786⟩,⟨(R u120 Z2889 120),Z6758,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z486,Z4090,Z7522,Z486⟩,⟨(R u120 (R u72 Z1243 72) 120),Z4973,(R u120 (R u72 Z1243 72) 120),(R u120 (R u72 Z1243 72) 120)⟩,⟨Z2168,(R Z5852 u112 112),Z2168,Z2168⟩,⟨(R u57 Z3110 57),(R Z6901 u70 70),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z670,Z4272,Z7654,Z670⟩,⟨(R u91 Z1423 91),(R Z5172 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2389,(R (R Z6181 u21 21) u85 85),Z2389,Z2389⟩,⟨Z3265,(R Z7022 u70 70),Z3265,Z3265⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4452,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1550,(R Z5381 u100 100),Z1550,Z1550⟩,⟨(R u52 Z2651 52),Z6485,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3469,Z7161,Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3479,Z7172,(R u1 Z4 1)⟩,⟨(R u65 Z866 65),Z4466,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1558 27),(R Z5398 u112 112),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2662 52),Z6535,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z150,Z3746,Z7319,Z150⟩,⟨(R Z1041 u116 116),Z4642,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5566 u112 112),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u120 (R u104 Z2901 104) 120),(R (R Z6766 u21 21) u85 85),(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨Z496,Z4102,Z7530,Z496⟩,⟨Z1254,(R (R Z5014 u100 100) u112 112),Z1254,Z1254⟩,⟨(R Z2195 u44 44),(R Z5954 u70 70),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z3136 121),(R Z6907 u70 70),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4282,Z7675,(R u16 Z675 16)⟩,⟨(R u91 Z1428 91),Z5181,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2405,Z6188,Z2405,Z2405⟩,⟨Z3274,(R Z7029 u70 70),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3568,Z7209,(R u65 Z25 65)⟩,⟨Z913,Z4520,Z913,Z913⟩,⟨(R u91 Z1596 91),Z5426,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2734 101),Z6654,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z191 u100 100),Z3818,Z7343,(R Z191 u100 100)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4684,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u101 Z1901 101),(R Z5637 u112 112),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2939 121),Z6804,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4150 u100 100),(R (R Z7567 u21 21) u85 85),(R u27 Z518 27)⟩,⟨Z1331,Z5074,Z1331,Z1331⟩,⟨Z2276,Z6018,Z2276,Z2276⟩,⟨Z3178,(R Z6930 u70 70),Z3178,Z3178⟩⟩,⟨⟨Z691,Z4322,Z7754,Z691⟩,⟨Z1501,(R Z5225 u100 100),Z1501,Z1501⟩,⟨(R u57 Z2490 57),Z6273,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u120 Z3305 120),Z7052,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,Z7236,(R u1 Z41 1)⟩,⟨Z935,(R Z4558 u100 100),Z935,Z935⟩,⟨(R Z1653 u80 80),Z5462,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2788,(R Z6715 u70 70),Z2788,Z2788⟩⟩,⟨⟨(R u72 Z334 72),Z3866,Z7386,(R u72 Z334 72)⟩,⟨(R Z1196 u85 85),Z4732,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2106 121),Z5752,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2956 57),Z6827,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u16 Z582 16),Z4190,(R (R Z7591 u21 21) u85 85),(R u16 Z582 16)⟩,⟨(R u91 Z1379 91),Z5101,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2320 101),(R Z6078 u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3202,(R (R (R Z6965 u21 21) u70 70) u85 85),Z3202,Z3202⟩⟩,⟨⟨(R u16 Z734 16),Z4364,Z7794,(R u16 Z734 16)⟩,⟨Z1520,Z5316,Z1520,Z1520⟩,⟨Z2573,(R (R Z6402 u21 21) u85 85),Z2573,Z2573⟩,⟨Z3357,Z7092,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3665,Z7280,(R u1 Z92 1)⟩,⟨(R u52 Z999 52),Z4598,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1726,Z5494,Z1726,Z1726⟩,⟨(R u120 Z2833 120),Z6739,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z455,Z4050,(R (R Z7500 u21 21) u85 85),Z455⟩,⟨Z1232,Z4946,Z1232,Z1232⟩,⟨Z2148,(R Z5788 u100 100),Z2148,Z2148⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6873,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z647,Z4242,(R (R Z7626 u21 21) u85 85),Z647⟩,⟨(R u27 Z1396 27),(R Z5148 u100 100),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2362,(R (R Z6119 u21 21) u85 85),Z2362,Z2362⟩,⟨Z3240,(R Z6992 u70 70),Z3240,Z3240⟩⟩,⟨⟨(R u16 Z781 16),Z4426,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1539,(R Z5366 u112 112),Z1539,Z1539⟩,⟨Z2606,(R (R Z6445 u21 21) u85 85),Z2606,Z2606⟩,⟨Z3415,Z7116,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3495,Z7177,(R u1 Z10 1)⟩,⟨Z894,(R Z4474 u100 100),Z894,Z894⟩,⟨(R u27 Z1565 27),Z5403,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R u52 Z2669 52) u56 56),Z6551,(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩⟩,⟨⟨(R Z163 u8 8),Z3752,(R (R Z7323 u21 21) u85 85),(R Z163 u8 8)⟩,⟨Z1108,(R Z4652 u112 112),Z1108,Z1108⟩,⟨(R u52 Z1821 52),Z5574,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u57 Z2924 57),Z6774,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z501,Z4114,Z7537,Z501⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5041 u112 112),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2203 108),Z5965,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3143 121),(R Z6914 u70 70),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z679,Z4292,Z7685,Z679⟩,⟨Z1447,Z5192,Z1447,Z1447⟩,⟨Z2421,Z6209,Z2421,Z2421⟩,⟨Z3283,(R Z7036 u70 70),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,(R (R Z7217 u21 21) u85 85),(R u65 Z29 65)⟩,⟨Z921,Z4530,Z921,Z921⟩,⟨Z1606,(R Z5436 u112 112),Z1606,Z1606⟩,⟨Z2753,Z6666,Z2753,Z2753⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3825,Z7351,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1155,Z4692,Z1155,Z1155⟩,⟨(R u37 Z1969 37),(R Z5691 u112 112),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2943 121),(R (R Z6808 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4162 u112 112),(R (R Z7573 u21 21) u85 85),(R u91 Z541 91)⟩,⟨Z1350,Z5079,Z1350,Z1350⟩,⟨(R u37 Z2285 37),Z6028,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3183,(R Z6948 u70 70),Z3183,Z3183⟩⟩,⟨⟨Z716,(R Z4332 u100 100),Z7760,Z716⟩,⟨Z1505,(R Z5240 u112 112),Z1505,Z1505⟩,⟨(R u121 Z2523 121),Z6362,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3321,Z7058,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,Z7246,(R u1 Z45 1)⟩,⟨(R u27 Z947 27),(R Z4566 u100 100),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R Z1657 u80 80),(R Z5468 u100 100),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2797,(R Z6720 u70 70),Z2797,Z2797⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z3875,Z7391,(R u104 (R u72 Z398 72) 104)⟩,⟨(R Z1200 u85 85),Z4910,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2126,(R Z5767 u100 100),Z2126,Z2126⟩,⟨(R u121 Z2976 121),Z6843,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z605,Z4210,(R (R Z7596 u21 21) u85 85),Z605⟩,⟨(R u91 Z1383 91),(R Z5120 u112 112),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2332,(R Z6096 u70 70),Z2332,Z2332⟩,⟨Z3206,(R (R (R Z6970 u21 21) u70 70) u85 85),Z3206,Z3206⟩⟩,⟨⟨Z765,(R Z4382 u100 100),Z7835,Z765⟩,⟨Z1527,Z5322,Z1527,Z1527⟩,⟨Z2585,(R (R Z6413 u21 21) u85 85),Z2585,Z2585⟩,⟨Z3375,(R (R Z7096 u21 21) u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3706,Z7285,(R u1 Z103 1)⟩,⟨(R u52 Z1007 52),Z4612,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R Z1737 u38 38),Z5507,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u120 Z2841 120),Z6748,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z475,Z4062,Z7506,Z475⟩,⟨(R u120 Z1236 120),Z4955,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u108 Z2156 108),Z5814,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R Z3075 u44 44),Z6881,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z657,Z4252,Z7633,Z657⟩,⟨(R u27 Z1400 27),(R Z5154 u100 100),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2377 u102 102) u112 112),Z6134,(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3257,(R Z6999 u70 70),Z3257,Z3257⟩⟩,⟨⟨(R u16 Z789 16),Z4436,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1543,Z5371,Z1543,Z1543⟩,⟨(R Z2641 u116 116),Z6457,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3433,Z7134,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3546,Z7185,(R u1 Z16 1)⟩,⟨Z904,(R Z4488 u112 112),Z904,Z904⟩,⟨(R u27 Z1572 27),Z5409,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2700,Z6568,Z2700,Z2700⟩⟩,⟨⟨(R Z167 u8 8),Z3763,(R (R Z7330 u21 21) u85 85),(R Z167 u8 8)⟩,⟨Z1112,(R Z4664 u112 112),Z1112,Z1112⟩,⟨(R (R Z1840 u40 40) u44 44),Z5596,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u121 Z2931 121),(R (R Z6793 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z505,Z4128,Z7555,Z505⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5062,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2253 108),(R (R Z5978 u21 21) u85 85),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3155,(R (R (R Z6919 u21 21) u70 70) u85 85),Z3155,Z3155⟩⟩,⟨⟨(R u16 Z683 16),Z4304,Z7696,(R u16 Z683 16)⟩,⟨Z1476,(R Z5201 u112 112),Z1476,Z1476⟩,⟨(R (R Z2430 u103 103) u112 112),Z6222,(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨(R Z3290 u56 56),Z7041,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,(R (R Z7224 u21 21) u85 85),(R u65 Z33 65)⟩,⟨Z926,Z4542,Z926,Z926⟩,⟨(R u16 Z1622 16),(R Z5444 u100 100),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6683,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3840,Z7360,(R (R Z270 u8 8) u38 38)⟩,⟨Z1167,Z4704,Z1167,Z1167⟩,⟨(R u37 Z1973 37),(R Z5716 u100 100),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2948 57),(R (R Z6815 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4170,(R (R Z7578 u21 21) u85 85),(R u91 Z554 91)⟩,⟨Z1354,Z5085,Z1354,Z1354⟩,⟨(R u37 Z2296 37),(R (R (R Z6050 u21 21) u70 70) u85 85),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3192,(R Z6954 u70 70),Z3192,Z3192⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),(R Z4344 u112 112),Z7767,(R (R Z723 u70 70) u80 80)⟩,⟨Z1511,(R Z5261 u112 112),Z1511,Z1511⟩,⟨Z2541,Z6379,Z2541,Z2541⟩,⟨Z3333,Z7066,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,Z7254,(R u65 Z69 65)⟩,⟨(R u91 Z971 91),(R Z4578 u100 100),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5474 u112 112),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2821,(R Z6726 u70 70),Z2821,Z2821⟩⟩,⟨⟨(R u1 Z411 1),Z3881,(R (R Z7489 u21 21) u85 85),(R u1 Z411 1)⟩,⟨Z1206,Z4922,Z1206,Z1206⟩,⟨Z2137,(R (R Z5773 u100 100) u112 112),Z2137,Z2137⟩,⟨(R u121 Z2980 121),Z6850,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z612 u80 80),Z4220,(R (R Z7603 u21 21) u85 85),(R Z612 u80 80)⟩,⟨(R u91 Z1388 91),(R Z5138 u100 100),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2345,Z6102,Z2345,Z2345⟩,⟨Z3210,(R Z6976 u70 70),Z3210,Z3210⟩⟩,⟨⟨(R Z771 u80 80),(R Z4396 u112 112),Z7842,(R Z771 u80 80)⟩,⟨Z1531,Z5329,Z1531,Z1531⟩,⟨(R Z2589 u116 116),(R (R Z6427 u21 21) u85 85),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3382,(R (R Z7102 u21 21) u85 85),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,Z7292,(R u65 Z117 65)⟩,⟨Z1026,Z4620,Z1026,Z1026⟩,⟨(R Z1762 u100 100),Z5533,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2858 u103 103),Z6753,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z482,(R Z4084 u100 100),Z7512,Z482⟩,⟨(R u120 Z1240 120),Z4963,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2160,(R Z5846 u112 112),Z2160,Z2160⟩,⟨(R Z3100 u116 116),(R Z6889 u70 70),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z666,Z4264,Z7647,Z666⟩,⟨(R u27 Z1404 27),Z5162,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2382,Z6160,Z2382,Z2382⟩,⟨Z3262,(R Z7006 u70 70),Z3262,Z3262⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4446,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1547,(R Z5377 u100 100),Z1547,Z1547⟩,⟨Z2646,Z6472,Z2646,Z2646⟩,⟨Z3446,Z7142,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3551,Z7203,(R u65 Z21 65)⟩,⟨Z908,Z4512,Z908,Z908⟩,⟨(R u91 Z1586 91),Z5416,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 Z2712 37),Z6590,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u72 Z178 72),Z3811,Z7337,(R u72 Z178 72)⟩,⟨Z1132,(R Z4672 u112 112),Z1132,Z1132⟩,⟨(R u37 Z1885 37),(R Z5616 u100 100),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2935 121),Z6797,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z509,Z4142,Z7560,Z509⟩,⟨Z1324,Z5067,Z1324,Z1324⟩,⟨(R (R u108 (R Z2271 u100 100) 108) u112 112),Z5993,(R (R u108 (R Z2271 u100 100) 108) u112 112),(R (R u108 (R Z2271 u100 100) 108) u112 112)⟩,⟨Z3172,(R Z6923 u70 70),Z3172,Z3172⟩⟩,⟨⟨(R u16 Z687 16),Z4312,Z7736,(R u16 Z687 16)⟩,⟨Z1496,(R Z5215 u112 112),Z1496,Z1496⟩,⟨(R u16 Z2439 16),(R (R Z6241 u21 21) u85 85),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨(R u120 Z3295 120),Z7047,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3603,Z7229,(R u1 Z37 1)⟩,⟨Z931,Z4550,Z931,Z931⟩,⟨Z1634,(R Z5457 u112 112),Z1634,Z1634⟩,⟨(R u120 Z2780 120),Z6704,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R Z322 u8 8),Z3860,Z7368,(R Z322 u8 8)⟩,⟨(R Z1174 u21 21),Z4724,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u57 Z2076 57),(R Z5736 u112 112),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2952 57),Z6820,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 Z566 16),Z4182,(R (R Z7585 u21 21) u85 85),(R u16 Z566 16)⟩,⟨Z1358,Z5093,Z1358,Z1358⟩,⟨(R u101 Z2311 101),(R Z6061 u70 70),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3198,(R (R (R Z6959 u21 21) u70 70) u85 85),Z3198,Z3198⟩⟩,⟨⟨(R u16 Z729 16),Z4352,Z7785,(R u16 Z729 16)⟩,⟨Z1515,(R Z5292 u112 112),Z1515,Z1515⟩,⟨(R u52 Z2554 52),Z6390,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3351,Z7085,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3649,Z7262,Z88⟩,⟨Z985,(R Z4586 u100 100),Z985,Z985⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5488 u112 112),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2829 u56 56),Z6731,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3886,(R (R Z7495 u21 21) u85 85),(R u65 Z434 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4938,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2143 u44 44),(R Z5780 u100 100),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6855,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z640,Z4230,(R (R Z7621 u21 21) u85 85),Z640⟩,⟨(R u91 Z1392 91),Z5143,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2353 u38 38),Z6113,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3231,(R Z6982 u70 70),Z3231,Z3231⟩⟩,⟨⟨(R Z775 u80 80),Z4412,Z7852,(R Z775 u80 80)⟩,⟨Z1535,Z5337,Z1535,Z1535⟩,⟨(R Z2593 u116 116),(R (R Z6439 u21 21) u85 85),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3388,Z7108,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3724,Z7314,(R u65 Z127 65)⟩,⟨(R Z1037 u116 116),Z4628,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1787,(R Z5545 u100 100),Z1787,Z1787⟩,⟨(R u120 (R u104 Z2893 104) 120),Z6759,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨Z488,(R Z4094 u112 112),Z7525,Z488⟩,⟨(R u72 Z1244 72),Z4974,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2170,Z5854,Z2170,Z2170⟩,⟨(R u57 Z3112 57),(R Z6903 u70 70),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z671,(R Z4274 u100 100),Z7655,Z671⟩,⟨(R u91 Z1424 91),(R Z5175 u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2392,(R (R Z6182 u21 21) u85 85),Z2392,Z2392⟩,⟨Z3267,(R Z7024 u70 70),Z3267,Z3267⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4458,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1551,(R Z5383 u112 112),Z1551,Z1551⟩,⟨(R u52 Z2655 52),Z6486,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3470,Z7164,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,Z7174,(R u1 Z5 1)⟩,⟨(R Z878 u85 85),Z4468,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1559 27),(R Z5400 u112 112),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2663 52),Z6545,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z151,Z3747,(R (R Z7320 u21 21) u85 85),Z151⟩,⟨Z1095,Z4646,Z1095,Z1095⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5567 u112 112),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u120 (R u104 Z2905 104) 120),Z6767,(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩⟩,⟨⟨Z497,Z4104,Z7533,Z497⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5020 u100 100),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2197 108),(R Z5956 u70 70),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3137 121),(R Z6908 u70 70),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z676,(R Z4286 u112 112),Z7676,Z676⟩,⟨(R u91 Z1429 91),Z5184,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2406,Z6193,Z2406,Z2406⟩,⟨Z3276,(R Z7030 u70 70),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3569,Z7210,(R u65 Z26 65)⟩,⟨Z914,Z4522,Z914,Z914⟩,⟨(R u91 Z1597 91),Z5428,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2738 101),Z6656,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z194,Z3820,Z7347,Z194⟩,⟨(R (R Z1145 u70 70) u85 85),Z4686,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u101 Z1902 101),(R Z5656 u112 112),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2940 121),Z6805,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4152 u100 100),(R (R Z7568 u21 21) u85 85),(R u27 Z522 27)⟩,⟨Z1344,Z5075,Z1344,Z1344⟩,⟨(R u37 Z2278 37),Z6022,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3180,(R Z6931 u70 70),Z3180,Z3180⟩⟩,⟨⟨Z703,Z4324,Z7756,Z703⟩,⟨Z1502,(R Z5228 u112 112),Z1502,Z1502⟩,⟨(R u57 Z2493 57),(R (R Z6349 u21 21) u85 85),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R u120 Z3308 120),Z7054,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,Z7238,(R u1 Z42 1)⟩,⟨Z936,(R Z4560 u100 100),Z936,Z936⟩,⟨Z1654,Z5463,Z1654,Z1654⟩,⟨(R u120 Z2790 120),(R Z6717 u70 70),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R Z352 u103 103),Z3868,Z7387,(R Z352 u103 103)⟩,⟨(R Z1197 u85 85),Z4904,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2112,(R (R Z5754 u100 100) u112 112),Z2112,Z2112⟩,⟨(R u121 Z2973 121),Z6833,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4194,(R (R Z7592 u21 21) u85 85),(R Z589 u44 44)⟩,⟨(R u91 Z1380 91),(R Z5108 u112 112),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2322 101),(R Z6080 u70 70),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3203,(R (R (R Z6966 u21 21) u70 70) u85 85),Z3203,Z3203⟩⟩,⟨⟨Z739,Z4366,Z7795,Z739⟩,⟨Z1521,(R Z5317 u100 100),Z1521,Z1521⟩,⟨Z2574,(R (R Z6405 u21 21) u85 85),Z2574,Z2574⟩,⟨Z3359,Z7093,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3666,Z7281,(R u1 Z99 1)⟩,⟨Z1001,Z4602,Z1001,Z1001⟩,⟨(R Z1733 u38 38),Z5496,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u120 Z2834 120),Z6743,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z459,Z4054,Z7501,Z459⟩,⟨(R u72 Z1233 72),Z4949,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2150,(R Z5796 u112 112),Z2150,Z2150⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6875,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z648,Z4244,(R (R Z7630 u21 21) u85 85),Z648⟩,⟨(R u27 Z1397 27),(R (R Z5150 u100 100) u112 112),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2365,Z6124,Z2365,Z2365⟩,⟨Z3245,(R Z6995 u70 70),Z3245,Z3245⟩⟩,⟨⟨(R u16 Z783 16),Z4428,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1540,Z5367,Z1540,Z1540⟩,⟨Z2632,(R (R Z6446 u21 21) u85 85),Z2632,Z2632⟩,⟨Z3417,Z7118,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3539,Z7178,(R u1 Z11 1)⟩,⟨Z896,(R Z4476 u100 100),Z896,Z896⟩,⟨(R u27 Z1566 27),Z5405,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R u52 Z2670 52) u56 56),Z6562,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨(R Z164 u8 8),Z3754,(R (R Z7326 u21 21) u85 85),(R Z164 u8 8)⟩,⟨Z1109,(R Z4654 u112 112),Z1109,Z1109⟩,⟨Z1822,Z5578,Z1822,Z1822⟩,⟨(R u57 Z2925 57),Z6776,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z502,Z4118,Z7538,Z502⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5044,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2205 108),Z5968,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3144 121),(R Z6915 u70 70),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z680,Z4294,Z7688,Z680⟩,⟨Z1457,Z5194,Z1457,Z1457⟩,⟨Z2424,Z6212,Z2424,Z2424⟩,⟨(R Z3285 u56 56),Z7037,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,(R (R Z7218 u21 21) u85 85),(R u65 Z30 65)⟩,⟨Z922,Z4532,Z922,Z922⟩,⟨(R u16 Z1614 16),Z5437,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2758,Z6668,Z2758,Z2758⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3830,Z7356,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1156,Z4698,Z1156,Z1156⟩,⟨(R u37 Z1970 37),(R (R Z5710 u100 100) u112 112),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2945 121),(R (R Z6809 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4164 u112 112),(R (R Z7575 u21 21) u85 85),(R u91 Z544 91)⟩,⟨Z1351,(R Z5081 u112 112),Z1351,Z1351⟩,⟨(R u37 Z2290 37),(R Z6030 u70 70),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3184,(R Z6949 u70 70),Z3184,Z3184⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4334,Z7761,(R (R Z718 u70 70) u80 80)⟩,⟨Z1506,Z5241,Z1506,Z1506⟩,⟨(R u121 Z2525 121),Z6364,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3322,Z7059,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,Z7248,(R u65 Z63 65)⟩,⟨(R u91 Z964 91),(R Z4568 u100 100),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1658 u80 80),(R Z5470 u100 100),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2804 u102 102),(R Z6721 u70 70),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R (R u72 (R Z400 u70 70) 72) u80 80),Z3876,Z7395,(R (R u72 (R Z400 u70 70) 72) u80 80)⟩,⟨Z1201,(R Z4911 u100 100),Z1201,Z1201⟩,⟨Z2134,(R (R Z5768 u100 100) u112 112),Z2134,Z2134⟩,⟨(R u121 Z2977 121),Z6845,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4214 u100 100),(R (R Z7599 u21 21) u85 85),(R u108 Z606 108)⟩,⟨(R u91 Z1384 91),Z5125,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2335,(R Z6097 u70 70),Z2335,Z2335⟩,⟨Z3207,(R Z6971 u70 70),Z3207,Z3207⟩⟩,⟨⟨Z766,(R Z4384 u100 100),Z7836,Z766⟩,⟨Z1528,Z5324,Z1528,Z1528⟩,⟨Z2586,(R (R Z6414 u21 21) u85 85),Z2586,Z2586⟩,⟨Z3376,(R (R Z7097 u21 21) u85 85),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,Z7286,(R u1 Z104 1)⟩,⟨(R u52 Z1008 52),Z4614,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5508,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2843,Z6750,Z2843,Z2843⟩⟩,⟨⟨Z478,Z4070,Z7507,Z478⟩,⟨(R u120 (R u72 Z1237 72) 120),(R Z4956 u100 100),(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,⟨(R u108 Z2157 108),(R Z5841 u112 112),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u108 Z3090 108),Z6882,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z660,Z4254,Z7640,Z660⟩,⟨(R u27 Z1401 27),(R Z5155 u100 100),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2379 u102 102) u112 112),Z6157,(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3258,(R Z7000 u70 70),Z3258,Z3258⟩⟩,⟨⟨(R u16 Z790 16),(R Z4442 u112 112),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1544,Z5372,Z1544,Z1544⟩,⟨(R Z2642 u116 116),Z6458,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3441,Z7136,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,Z7186,(R u1 Z18 1)⟩,⟨Z905,Z4490,Z905,Z905⟩,⟨(R u91 Z1580 91),Z5410,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2703 37),Z6577,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u72 Z172 72),Z3795,(R (R Z7331 u21 21) u85 85),(R u72 Z172 72)⟩,⟨Z1113,(R Z4666 u112 112),Z1113,Z1113⟩,⟨(R u37 Z1879 37),(R Z5601 u112 112),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2932 121),Z6794,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z506,Z4130,Z7556,Z506⟩,⟨Z1307,(R Z5063 u100 100),Z1307,Z1307⟩,⟨(R u108 Z2259 108),(R (R Z5980 u21 21) u85 85),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3158,(R Z6920 u70 70),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z684 16),Z4306,Z7720,(R u16 Z684 16)⟩,⟨Z1483,Z5202,Z1483,Z1483⟩,⟨(R (R Z2432 u103 103) u112 112),Z6224,(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨Z3291,Z7042,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R (R Z7225 u21 21) u85 85),(R u65 Z34 65)⟩,⟨Z927,Z4544,Z927,Z927⟩,⟨(R u16 Z1623 16),Z5448,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6686,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3854,Z7361,(R (R Z271 u8 8) u38 38)⟩,⟨Z1168,Z4706,Z1168,Z1168⟩,⟨(R u37 Z1974 37),(R Z5732 u112 112),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2949 57),(R (R Z6816 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4172,(R (R Z7579 u21 21) u85 85),(R u91 Z557 91)⟩,⟨Z1355,Z5086,Z1355,Z1355⟩,⟨(R u101 Z2304 101),(R (R (R Z6052 u21 21) u70 70) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3193,(R Z6956 u70 70),Z3193,Z3193⟩⟩,⟨⟨Z724,Z4346,Z7768,Z724⟩,⟨Z1512,Z5262,Z1512,Z1512⟩,⟨(R u52 Z2542 52),Z6380,(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3337,Z7067,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,Z7255,(R u65 Z70 65)⟩,⟨(R u91 Z977 91),(R Z4580 u100 100),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5479,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2824,(R Z6728 u70 70),Z2824,Z2824⟩⟩,⟨⟨(R u1 Z415 1),Z3882,(R (R Z7490 u21 21) u85 85),(R u1 Z415 1)⟩,⟨Z1212,Z4926,Z1212,Z1212⟩,⟨(R Z2138 u44 44),(R Z5774 u100 100),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2981 121),Z6851,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z618,Z4224,(R (R Z7604 u21 21) u85 85),Z618⟩,⟨(R u91 Z1389 91),Z5139,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2348,Z6104,Z2348,Z2348⟩,⟨Z3211,(R Z6977 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R Z772 u80 80),Z4398,Z7846,(R Z772 u80 80)⟩,⟨Z1532,(R Z5330 u100 100),Z1532,Z1532⟩,⟨(R Z2590 u116 116),(R (R Z6429 u21 21) u85 85),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3384,(R (R Z7104 u21 21) u85 85),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,Z7308,(R u65 Z118 65)⟩,⟨Z1027,(R Z4622 u112 112),Z1027,Z1027⟩,⟨(R Z1763 u102 102),(R Z5535 u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 Z2887 120),Z6754,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z484,Z4086,Z7513,Z484⟩,⟨(R u72 Z1241 72),Z4964,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2161,(R Z5850 u112 112),Z2161,Z2161⟩,⟨Z3105,(R Z6890 u70 70),Z3105,Z3105⟩⟩,⟨⟨Z668,Z4266,Z7649,Z668⟩,⟨(R u91 Z1421 91),(R Z5165 u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2385,Z6162,Z2385,Z2385⟩,⟨Z3263,(R Z7007 u70 70),Z3263,Z3263⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4448,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1548,(R Z5379 u100 100),Z1548,Z1548⟩,⟨(R u52 Z2649 52),Z6473,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3447,Z7143,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,Z7204,(R u65 Z22 65)⟩,⟨Z909,(R Z4514 u100 100),Z909,Z909⟩,⟨(R u91 Z1590 91),Z5417,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 Z2714 37),Z6594,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u72 Z179 72),Z3813,Z7338,(R u72 Z179 72)⟩,⟨Z1134,Z4674,Z1134,Z1134⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5632 u112 112),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2936 121),Z6800,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z510,Z4144,Z7564,Z510⟩,⟨Z1328,Z5070,Z1328,Z1328⟩,⟨(R (R u108 Z2272 108) u112 112),Z6005,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3173,(R Z6926 u70 70),Z3173,Z3173⟩⟩,⟨⟨Z688,Z4314,Z7738,Z688⟩,⟨(R Z1498 u85 85),Z5216,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u16 Z2445 16),(R (R Z6242 u21 21) u85 85),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨(R u120 Z3299 120),Z7048,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,Z7232,(R u1 Z38 1)⟩,⟨Z932,Z4552,Z932,Z932⟩,⟨Z1636,Z5458,Z1636,Z1636⟩,⟨(R u120 Z2781 120),Z6706,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R Z323 u8 8),Z3861,Z7369,(R Z323 u8 8)⟩,⟨Z1193,Z4726,Z1193,Z1193⟩,⟨Z2086,(R Z5737 u112 112),Z2086,Z2086⟩,⟨(R u57 Z2953 57),Z6823,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 Z570 16),Z4184,(R (R Z7586 u21 21) u85 85),(R u16 Z570 16)⟩,⟨(R u27 Z1365 27),(R Z5095 u112 112),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2313 101),(R Z6062 u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3199,(R (R (R Z6960 u21 21) u70 70) u85 85),Z3199,Z3199⟩⟩,⟨⟨(R u16 Z731 16),Z4358,Z7786,(R u16 Z731 16)⟩,⟨Z1516,(R Z5295 u112 112),Z1516,Z1516⟩,⟨(R u52 Z2555 52),Z6391,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3352,Z7086,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3658,Z7263,(R u1 Z89 1)⟩,⟨Z989,(R Z4588 u100 100),Z989,Z989⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5491 u112 112),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2830 u56 56),Z6734,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3891,(R (R Z7496 u21 21) u85 85),(R u65 Z437 65)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4940,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2144 108),(R Z5782 u100 100),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6869,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z642,Z4232,(R (R Z7622 u21 21) u85 85),Z642⟩,⟨(R u91 Z1393 91),Z5145,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2354 u38 38),Z6114,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3232,(R Z6983 u70 70),Z3232,Z3232⟩⟩,⟨⟨Z776,Z4414,Z776,Z776⟩,⟨Z1536,Z5341,Z1536,Z1536⟩,⟨Z2594,(R (R Z6440 u21 21) u85 85),Z2594,Z2594⟩,⟨Z3390,Z7109,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3742,Z7315,(R u65 Z129 65)⟩,⟨(R Z1038 u116 116),Z4630,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1788,(R Z5546 u100 100),Z1788,Z1788⟩,⟨(R u120 (R u104 Z2895 104) 120),Z6761,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨Z491,(R Z4096 u112 112),Z7526,Z491⟩,⟨(R u120 Z1245 120),Z4999,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2188,Z5862,Z2188,Z2188⟩,⟨(R u57 Z3118 57),(R (R (R Z6904 u21 21) u70 70) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z672 16),(R Z4276 u100 100),Z7657,(R u16 Z672 16)⟩,⟨(R u91 Z1425 91),(R Z5176 u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2398,(R (R Z6184 u21 21) u85 85),Z2398,Z2398⟩,⟨Z3268,(R Z7025 u70 70),Z3268,Z3268⟩⟩,⟨⟨(R u1 Z840 1),Z4460,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1552,Z5388,Z1552,Z1552⟩,⟨(R u52 Z2656 52),Z6489,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3471,Z7165,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R (R Z7175 u21 21) u85 85),(R u1 Z6 1)⟩,⟨Z883,Z4470,Z883,Z883⟩,⟨(R u27 Z1560 27),(R Z5401 u112 112),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2667 52),Z6547,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z161,Z3749,(R (R Z7321 u21 21) u85 85),Z161⟩,⟨Z1106,Z4648,Z1106,Z1106⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5569 u112 112),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 (R Z2907 u116 116) 120),Z6769,(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨Z498,Z4110,Z7534,Z498⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5039 u112 112),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2198 108),Z5958,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3138 121),(R Z6911 u70 70),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z677,(R Z4288 u112 112),Z7679,Z677⟩,⟨(R u91 Z1430 91),Z5190,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2407,Z6195,Z2407,Z2407⟩,⟨Z3277,(R Z7034 u70 70),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3570,Z7212,(R u65 Z27 65)⟩,⟨Z918,(R Z4526 u112 112),Z918,Z918⟩,⟨(R u91 Z1598 91),Z5431,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2740 101),Z6662,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3823,Z7348,(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1147 u70 70),Z4688,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u101 Z1903 101),Z5661,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2941 121),(R (R Z6806 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4154,(R (R Z7569 u21 21) u85 85),(R u27 Z531 27)⟩,⟨Z1345,Z5077,Z1345,Z1345⟩,⟨(R u37 Z2281 37),Z6024,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3181,(R (R (R Z6946 u21 21) u70 70) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z704,Z4326,Z7757,Z704⟩,⟨Z1503,Z5229,Z1503,Z1503⟩,⟨(R u121 Z2516 121),(R (R Z6350 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3313 u112 112),(R (R Z7055 u21 21) u85 85),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,Z7242,(R u1 Z43 1)⟩,⟨(R u27 Z941 27),(R (R Z4562 u100 100) u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1655 u80 80),(R (R Z5466 u100 100) u112 112),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u120 Z2792 120),(R (R (R Z6718 u21 21) u70 70) u85 85),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3873,Z7389,(R u104 (R u72 Z386 72) 104)⟩,⟨(R Z1198 u85 85),Z4905,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2117,(R Z5759 u100 100),Z2117,Z2117⟩,⟨(R u121 Z2974 121),Z6837,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4198,(R (R Z7594 u21 21) u85 85),(R u108 Z595 108)⟩,⟨(R u91 Z1381 91),Z5115,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2325,(R Z6090 u70 70),Z2325,Z2325⟩,⟨Z3204,(R (R (R Z6968 u21 21) u70 70) u85 85),Z3204,Z3204⟩⟩,⟨⟨Z761,Z4368,Z7796,Z761⟩,⟨Z1524,(R Z5320 u112 112),Z1524,Z1524⟩,⟨Z2577,(R (R Z6406 u21 21) u85 85),Z2577,Z2577⟩,⟨Z3372,Z7094,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3668,Z7282,(R u1 Z100 1)⟩,⟨(R u52 Z1002 52),Z4604,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R Z1734 u38 38),Z5498,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u120 Z2837 120),Z6745,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z471,Z4058,Z7502,Z471⟩,⟨(R u120 Z1234 120),Z4950,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u108 Z2154 108),(R Z5797 u112 112),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6876,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z651,Z4246,(R (R Z7631 u21 21) u85 85),Z651⟩,⟨(R u27 Z1398 27),(R Z5151 u100 100),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2374,Z6129,Z2374,Z2374⟩,⟨Z3247,(R Z6996 u70 70),Z3247,Z3247⟩⟩,⟨⟨(R u16 Z784 16),(R Z4430 u100 100),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1541,Z5368,Z1541,Z1541⟩,⟨Z2636,(R (R Z6447 u21 21) u85 85),Z2636,Z2636⟩,⟨Z3425,Z7128,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3540,Z7182,(R u1 Z12 1)⟩,⟨Z898,Z4480,Z898,Z898⟩,⟨(R u27 Z1570 27),Z5406,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R u52 Z2672 52) u56 56),Z6565,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨Z165,Z3756,(R (R Z7327 u21 21) u85 85),Z165⟩,⟨Z1110,(R Z4656 u112 112),Z1110,Z1110⟩,⟨(R u52 Z1828 52),Z5587,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u57 Z2929 57),Z6777,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z503,Z4122,Z7552,Z503⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5054,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2222,Z5974,Z2222,Z2222⟩,⟨(R u121 Z3149 121),(R Z6916 u70 70),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z681,Z4296,Z7691,Z681⟩,⟨(R Z1469 u21 21),Z5197,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2427,Z6213,Z2427,Z2427⟩,⟨(R Z3288 u56 56),Z7039,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3578,(R (R Z7221 u21 21) u85 85),(R u65 Z31 65)⟩,⟨Z924,Z4534,Z924,Z924⟩,⟨(R u16 Z1620 16),Z5441,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2771,Z6678,Z2771,Z2771⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3833,Z7357,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1157,Z4700,Z1157,Z1157⟩,⟨(R u37 Z1971 37),(R Z5714 u100 100),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2946,(R (R Z6812 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z548 91),Z4166,(R (R Z7576 u21 21) u85 85),(R u91 Z548 91)⟩,⟨Z1352,Z5082,Z1352,Z1352⟩,⟨(R u37 Z2291 37),(R Z6036 u70 70),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3187,(R Z6950 u70 70),Z3187,Z3187⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4336,Z7762,(R (R Z719 u70 70) u80 80)⟩,⟨Z1507,(R Z5258 u100 100),Z1507,Z1507⟩,⟨(R u121 Z2529 121),Z6365,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3326,Z7062,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,Z7251,(R u65 Z64 65)⟩,⟨(R u91 Z967 91),(R Z4570 u100 100),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1659,(R Z5471 u100 100),Z1659,Z1659⟩,⟨Z2806,(R Z6722 u70 70),Z2806,Z2806⟩⟩,⟨⟨Z406,Z3879,Z7396,Z406⟩,⟨Z1202,(R Z4914 u112 112),Z1202,Z1202⟩,⟨Z2135,(R (R Z5771 u100 100) u112 112),Z2135,Z2135⟩,⟨(R u121 Z2978 121),Z6846,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4216 u100 100),(R (R Z7600 u21 21) u85 85),(R u108 Z607 108)⟩,⟨(R u91 Z1385 91),Z5127,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2341,(R Z6098 u70 70),Z2341,Z2341⟩,⟨Z3208,(R Z6972 u70 70),Z3208,Z3208⟩⟩,⟨⟨Z768,Z4388,Z7840,Z768⟩,⟨Z1529,Z5325,Z1529,Z1529⟩,⟨Z2587,(R (R Z6425 u21 21) u85 85),Z2587,Z2587⟩,⟨Z3378,(R (R Z7098 u21 21) u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,Z7290,(R u65 Z115 65)⟩,⟨(R u52 Z1009 52),Z4616,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5514 u112 112),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2845,(R (R Z6751 u21 21) u85 85),Z2845,Z2845⟩⟩,⟨⟨Z480,Z4078,Z7509,Z480⟩,⟨Z1238,(R Z4959 u112 112),Z1238,Z1238⟩,⟨(R u108 Z2158 108),(R Z5842 u112 112),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u108 Z3094 108),Z6883,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z663,Z4256,Z7643,Z663⟩,⟨(R u27 Z1402 27),(R Z5156 u100 100),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2380 u102 102),Z6158,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3259,(R Z7003 u70 70),Z3259,Z3259⟩⟩,⟨⟨(R u16 Z793 16),(R Z4443 u112 112),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1545,(R (R Z5375 u100 100) u112 112),Z1545,Z1545⟩,⟨(R Z2644 u116 116),Z6469,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3443,Z7139,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3548,Z7187,(R u65 Z19 65)⟩,⟨Z906,Z4502,Z906,Z906⟩,⟨(R u91 Z1584 91),Z5411,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 Z2706 37),Z6579,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u72 Z173 72),Z3799,Z7333,(R u72 Z173 72)⟩,⟨Z1114,(R Z4668 u112 112),Z1114,Z1114⟩,⟨(R u37 Z1880 37),Z5606,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2933 121),Z6795,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z507,Z4132,Z7558,Z507⟩,⟨Z1319,Z5065,Z1319,Z1319⟩,⟨(R u108 Z2265 108),Z5981,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3161,(R Z6921 u70 70),Z3161,Z3161⟩⟩,⟨⟨(R u16 Z685 16),Z4308,Z7721,(R u16 Z685 16)⟩,⟨(R Z1494 u85 85),(R Z5212 u100 100),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R Z2433 u103 103) u112 112),Z6229,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨(R u120 Z3292 120),Z7043,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨Z35,Z3593,(R (R Z7226 u21 21) u85 85),Z35⟩,⟨Z929,Z4546,Z929,Z929⟩,⟨(R u16 Z1626 16),Z5452,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2778 u38 38),Z6688,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),Z3858,Z7364,(R Z272 u38 38)⟩,⟨(R Z1169 u21 21),Z4708,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u57 Z2067 57),(R Z5733 u112 112),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2950 57),(R (R Z6817 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4178,(R (R Z7582 u21 21) u85 85),(R u91 Z558 91)⟩,⟨Z1356,Z5091,Z1356,Z1356⟩,⟨(R u101 Z2307 101),(R Z6053 u70 70),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3194,(R Z6957 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R u16 Z726 16),Z4348,Z7782,(R u16 Z726 16)⟩,⟨Z1513,(R Z5276 u100 100),Z1513,Z1513⟩,⟨(R u52 Z2544 52),Z6381,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3339,(R (R Z7082 u21 21) u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,Z7256,(R u65 Z71 65)⟩,⟨(R u91 Z980 91),(R Z4582 u100 100),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5481 u112 112),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2825,(R Z6729 u70 70),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z417 1),Z3883,(R (R Z7491 u21 21) u85 85),(R u1 Z417 1)⟩,⟨(R Z1222 u8 8),(R Z4930 u112 112),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2140 u44 44),(R Z5776 u100 100),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2982 121),Z6853,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z621,(R Z4226 u112 112),(R (R Z7618 u21 21) u85 85),Z621⟩,⟨(R u91 Z1390 91),(R Z5141 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2350 u38 38),Z6105,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3219,(R Z6979 u70 70),Z3219,Z3219⟩⟩,⟨⟨(R Z773 u80 80),Z4400,Z7847,(R Z773 u80 80)⟩,⟨Z1533,(R Z5333 u112 112),Z1533,Z1533⟩,⟨(R Z2591 u116 116),(R (R Z6432 u21 21) u85 85),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3385,(R (R Z7105 u21 21) u85 85),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,Z7309,(R u65 Z125 65)⟩,⟨Z1029,(R Z4624 u112 112),Z1029,Z1029⟩,⟨Z1765,Z5536,Z1765,Z1765⟩,⟨(R u120 (R u104 Z2888 104) 120),Z6755,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨Z485,Z4088,Z7519,Z485⟩,⟨(R u120 Z1242 120),(R Z4969 u100 100),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2162,(R Z5851 u112 112),Z2162,Z2162⟩,⟨(R u57 Z3106 57),(R Z6900 u70 70),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z669,Z4270,Z7650,Z669⟩,⟨(R u91 Z1422 91),Z5171,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2388,Z6179,Z2388,Z2388⟩,⟨Z3264,(R Z7008 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u16 Z800 16),Z4450,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨Z1549,(R Z5380 u100 100),Z1549,Z1549⟩,⟨(R u52 Z2650 52),Z6482,(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3449,Z7144,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,Z7205,(R u65 Z23 65)⟩,⟨Z910,(R Z4516 u100 100),Z910,Z910⟩,⟨(R u91 Z1591 91),(R Z5421 u100 100),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2729 101),Z6596,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z181,Z3816,Z7340,Z181⟩,⟨Z1139,Z4676,Z1139,Z1139⟩,⟨(R u101 Z1898 101),(R Z5633 u112 112),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2937 121),Z6801,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z511,Z4146,Z7565,Z511⟩,⟨Z1329,Z5072,Z1329,Z1329⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u112 112),Z6008,(R (R u108 (R Z2274 u100 100) 108) u112 112),(R (R u108 (R Z2274 u100 100) 108) u112 112)⟩,⟨Z3174,(R Z6927 u70 70),Z3174,Z3174⟩⟩,⟨⟨Z689,Z4318,Z7739,Z689⟩,⟨(R Z1499 u85 85),Z5221,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u16 Z2451 16),Z6245,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨(R u120 Z3301 120),Z7050,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,Z7233,(R u1 Z39 1)⟩,⟨Z933,(R Z4554 u100 100),Z933,Z933⟩,⟨Z1645,Z5459,Z1645,Z1645⟩,⟨(R u120 Z2783 120),Z6712,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R Z324 u8 8),Z3862,Z7383,(R Z324 u8 8)⟩,⟨Z1194,Z4728,Z1194,Z1194⟩,⟨(R u121 Z2093 121),Z5750,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2954 57),Z6824,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u16 Z576 16),Z4186,(R (R Z7587 u21 21) u85 85),(R u16 Z576 16)⟩,⟨(R u27 Z1377 27),Z5096,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2316 101),(R Z6063 u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3200,(R (R (R Z6961 u21 21) u70 70) u85 85),Z3200,Z3200⟩⟩,⟨⟨(R u16 Z732 16),Z4360,Z7788,(R u16 Z732 16)⟩,⟨Z1517,(R Z5297 u112 112),Z1517,Z1517⟩,⟨(R u52 Z2557 52),Z6397,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3353,Z7089,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3661,Z7264,(R u1 Z90 1)⟩,⟨Z995,(R Z4594 u112 112),Z995,Z995⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5492 u112 112),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2831 u56 56),(R (R Z6735 u21 21) u85 85),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3938,(R (R Z7498 u21 21) u85 85),(R u65 Z441 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4941,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2145 108),(R Z5786 u100 100),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6871,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z643,Z4234,(R (R Z7624 u21 21) u85 85),Z643⟩,⟨Z1394,Z5146,Z1394,Z1394⟩,⟨(R Z2355 u38 38),(R (R Z6117 u21 21) u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3233,(R Z6986 u70 70),Z3233,Z3233⟩⟩,⟨⟨(R u16 Z778 16),Z4416,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1537,(R Z5345 u112 112),Z1537,Z1537⟩,⟨(R u52 Z2600 52),(R (R Z6441 u21 21) u85 85),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3412,Z7113,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3743,Z7317,(R u65 Z130 65)⟩,⟨(R Z1039 u116 116),Z4632,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1789,(R Z5548 u100 100),Z1789,Z1789⟩,⟨(R u120 (R u104 Z2899 104) 120),Z6762,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨Z492,Z4098,Z7528,Z492⟩,⟨(R u120 (R u72 Z1246 72) 120),(R Z5002 u100 100),(R u120 (R u72 Z1246 72) 120),(R u120 (R u72 Z1246 72) 120)⟩,⟨(R Z2193 u44 44),Z5872,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z3123 57),(R Z6905 u70 70),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u16 Z673 16),Z4278,Z7658,(R u16 Z673 16)⟩,⟨(R u91 Z1426 91),(R Z5177 u112 112),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2401,Z6185,Z2401,Z2401⟩,⟨Z3270,(R Z7026 u70 70),Z3270,Z3270⟩⟩,⟨⟨(R Z852 u21 21),Z4462,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1553,Z5391,Z1553,Z1553⟩,⟨(R u52 Z2657 52),Z6513,(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3472,Z7170,Z3472,Z3472⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38040 ok38040)
