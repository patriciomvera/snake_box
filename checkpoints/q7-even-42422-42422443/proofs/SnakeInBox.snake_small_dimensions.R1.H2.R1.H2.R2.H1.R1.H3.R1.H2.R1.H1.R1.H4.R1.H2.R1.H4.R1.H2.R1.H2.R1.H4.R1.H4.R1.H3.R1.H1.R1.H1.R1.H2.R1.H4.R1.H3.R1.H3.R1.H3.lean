import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s39631 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304359002305) (lf 8707863105269526151228) (lf 57349)) (node (lf 59927477755949) (lf 1135014320024813612) (lf 59927477755949) (lf 59927477755949)) (node (lf 876635) (lf 9298194936729743179822) (lf 876635) (lf 876635)) (node (lf 8121098343) (lf 8707655911099364409352) (lf 8121098343) (lf 8121098343))) (node (node (lf 9961593105864873598982) (lf 3211569) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1482805) (lf 1035951072684589152) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 9372063005305799114848) (lf 14430150867) (lf 14430150867)) (node (lf 110621361578709332299202606) (lf 8707655914397899292686) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 32437673631771) (lf 3277149) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738221977645) (lf 109963645616186) (lf 35738221977645) (lf 35738221977645)) (node (lf 1117015867253129368) (lf 1112492472388780058) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2056403) (lf 8781496937186935144468) (lf 2056403) (lf 2056403))) (node (node (lf 15100780697) (lf 13423370312) (lf 15100780697) (lf 15100780697)) (node (lf 12953526449) (lf 7822257249148155150376) (lf 12953526449) (lf 12953526449)) (node (lf 53332690051153) (lf 990900781685899334) (lf 53332690051153) (lf 53332690051153)) (node (lf 68726792364093) (lf 8781641055673546145818) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1597603) (lf 9482770504547611443392) (lf 9445669822222513602628) (lf 1597603)) (node (lf 4228243471) (lf 1008913530995081268) (lf 4228243471) (lf 4228243471)) (node (lf 1712333) (lf 8855446060660679245876) (lf 1712333) (lf 1712333)) (node (lf 13282196226605658701896) (lf 8781532959386884407304) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 29139004497941) (lf 3359035) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564857) (lf 1144040762276560998) (lf 1564857) (lf 1564857)) (node (lf 121510330785989) (lf 1112485874110955528) (lf 121510330785989) (lf 121510330785989)) (node (lf 1974385) (lf 8781532962685419290638) (lf 1974385) (lf 1974385))) (node (node (lf 33537051025429) (lf 3211625) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115557138589) (lf 138552693194836) (lf 106115557138589) (lf 106115557138589)) (node (lf 14698569883) (lf 936847140595564592) (lf 14698569883) (lf 14698569883)) (node (lf 16980582645) (lf 8707800032884510294036) (lf 16980582645) (lf 16980582645))) (node (node (lf 15369347241) (lf 878307490654584856) (lf 15369347241) (lf 15369347241)) (node (lf 11953868501719538221060) (lf 8855473075661373751336) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 17248821471) (lf 1062970470351863900) (lf 17248821471) (lf 17248821471)) (node (lf 139104127525053) (lf 8117450194722365145136) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 11208351879) (lf 3162383) (lf 8191345269503022563398) (lf 11208351879)) (node (lf 26941189365801) (lf 1026927930309902400) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449731087) (lf 9150593972437638709312) (lf 7449731087) (lf 7449731087)) (node (lf 1126030764565946594) (lf 9445723832432693313544) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 954862087519248530) (lf 3227973) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362543145) (lf 138548935098396) (lf 4362543145) (lf 4362543145)) (node (lf 14967038163) (lf 806225706689396750) (lf 14967038163) (lf 14967038163)) (node (lf 62129722499121) (lf 9445723835731228196878) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1548445) (lf 3391859) (lf 1548445) (lf 1548445)) (node (lf 4362592287) (lf 139654889193596) (lf 4362592287) (lf 4362592287)) (node (lf 12839492374438441811996) (lf 1112497972228702268) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2023655) (lf 7674638252865355120666) (lf 2023655) (lf 2023655))) (node (node (lf 11745419399) (lf 1026927927893983260) (lf 11745419399) (lf 11745419399)) (node (lf 8486466157489772093634) (lf 9150449846254446313516) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1876069) (lf 8117206978352254140424) (lf 1876069) (lf 1876069)) (node (lf 141304358756543) (lf 8191345257408394657840) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 109962438189190) (lf 3522841) (lf 8781713142954398154832) (lf 109962438189190)) (node (lf 132503030833321) (lf 963886881576763476) (lf 132503030833321) (lf 132503030833321)) (node (lf 1513271052884099144) (lf 8855464086054305038408) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 139104396091621) (lf 6493947546356924235790) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1261038683667218452) (lf 3178833) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4094124059) (lf 126455380754476) (lf 4094124059) (lf 4094124059)) (node (lf 14430052505) (lf 846775146168942612) (lf 14430052505) (lf 14430052505)) (node (lf 9445818464107209818288) (lf 9445426601454356086804) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14966579355) (lf 3383707) (lf 14966579355) (lf 14966579355)) (node (lf 17114325151) (lf 9298239962830412316700) (lf 17114325151) (lf 17114325151)) (node (lf 69825498701855) (lf 1112497972765573188) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114833147) (lf 8191237158922709663770) (lf 17114833147) (lf 17114833147))) (node (node (lf 3959808045) (lf 954870334661230632) (lf 3959808045) (lf 3959808045)) (node (lf 114912455614661) (lf 8486367060699206123566) (lf 114912455614661) (lf 114912455614661)) (node (lf 6913024071) (lf 6493947543058389352456) (lf 6913024071) (lf 6913024071)) (node (lf 70927023743073) (lf 9445615774628938547260) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 155655) (lf 141304224751857) (lf 9445795918614033694780) (lf 155655)) (node (lf 12685025453) (lf 954870335063883822) (lf 12685025453) (lf 12685025453)) (node (lf 1794253) (lf 7379535397975390371892) (lf 1794253) (lf 1794253)) (node (lf 8121016361) (lf 7305757404690416893960) (lf 8121016361) (lf 8121016361))) (node (node (lf 113261375774854) (lf 3375413) (lf 113261375774854) (lf 113261375774854)) (node (lf 103916265447573) (lf 1135030264486920288) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 9150666049822886068324) (lf 14430134419) (lf 14430134419)) (node (lf 132507192058031) (lf 7305757407988951777294) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10404369013426366930962) (lf 3211615) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723839311901) (lf 131953878499386) (lf 68723839311901) (lf 68723839311901)) (node (lf 8255152219) (lf 936847139119169562) (lf 8255152219) (lf 8255152219)) (node (lf 1728691) (lf 8191237155624174780436) (lf 1728691) (lf 1728691))) (node (node (lf 123155906789528) (lf 15302418532) (lf 123155906789528) (lf 123155906789528)) (node (lf 1597507) (lf 8412616109902717845544) (lf 1597507) (lf 1597507)) (node (lf 1585337444088922204) (lf 1062958371697426502) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304224768221) (lf 8781713113267584204826) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 4630683653) (lf 3227907) (lf 9445723865418042146884) (lf 4630683653)) (node (lf 105015240155279) (lf 1135014320561684532) (lf 105015240155279) (lf 105015240155279)) (node (lf 1810637) (lf 8265006138411358617658) (lf 1810637) (lf 1810637)) (node (lf 7449976939) (lf 8191246156226359771144) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801122309) (lf 3195197) (lf 46732801122309) (lf 46732801122309)) (node (lf 1564851) (lf 1144046255204073539) (lf 1564851) (lf 1564851)) (node (lf 16443482325) (lf 891787497708085256) (lf 16443482325) (lf 16443482325)) (node (lf 62129856946225) (lf 8191246159524894654478) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10537361557) (lf 3244397) (lf 10537361557) (lf 10537361557)) (node (lf 139101174472861) (lf 126458870415456) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332555817045) (lf 1112510066051481648) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980549861) (lf 8707854076080038838292) (lf 16980549861) (lf 16980549861))) (node (node (lf 125355869667490) (lf 1008913529116033048) (lf 125355869667490) (lf 125355869667490)) (node (lf 125908377215173) (lf 9372026945722454507560) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101305041) (lf 1071986465699643500) (lf 15101305041) (lf 15101305041)) (node (lf 9445872513899808129212) (lf 9445615768031868780592) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 7305658333200028598407) (lf 3293455) (lf 8707863110767084290118) (lf 7305658333200028598407)) (node (lf 62126769446959) (lf 1135014321366990912) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027448463) (lf 9150620994035402981440) (lf 14027448463) (lf 14027448463)) (node (lf 59930565189677) (lf 9445795890026731372552) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 5838725143) (lf 3162439) (lf 5838725143) (lf 5838725143)) (node (lf 8120639513) (lf 98967321215016) (lf 8120639513) (lf 8120639513)) (node (lf 14430036119) (lf 846775145766289422) (lf 14430036119) (lf 14430036119)) (node (lf 70926083956785) (lf 8781713106670514438158) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 14832345237) (lf 3252619) (lf 14832345237) (lf 14832345237)) (node (lf 4228243487) (lf 9297996766251510611992) (lf 4228243487) (lf 4228243487)) (node (lf 139103053717661) (lf 1112503469786923068) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249018101) (lf 8781442897289941483546) (lf 17249018101) (lf 17249018101))) (node (node (lf 3288670217) (lf 878300893987373086) (lf 3288670217) (lf 3288670217)) (node (lf 1646665) (lf 8855464070661142249516) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 9445372551661757775880) (lf 7315693637) (lf 7315693637)) (node (lf 9445881521099734106302) (lf 8707863098672456384560) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1409180) (lf 3277083) (lf 8781650099156684619868) (lf 1409180)) (node (lf 1080961229026328744) (lf 1080980471888609364) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 132505178579145) (lf 9150666034429723279432) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298240007368016167116) (lf 7674539167076483022862) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10268893333) (lf 3293521) (lf 10268893333) (lf 10268893333)) (node (lf 1126004373065261234) (lf 123156980039726) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15101239449) (lf 990873288056397844) (lf 15101239449) (lf 15101239449)) (node (lf 1007699) (lf 7674638249566820237332) (lf 1007699) (lf 1007699))) (node (node (lf 14966579343) (lf 3178881) (lf 14966579343) (lf 14966579343)) (node (lf 96718788228421268288241712) (lf 6862972514117985091624) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 105784551419033653416149022) (lf 990899682174271556) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114816747) (lf 7674737332057157451802) (lf 17114816747) (lf 17114816747))) (node (node (lf 3959808035) (lf 1080971124227833896) (lf 3959808035) (lf 3959808035)) (node (lf 114912455614601) (lf 8855337970971087274030) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407143526599) (lf 7674539163777948139528) (lf 131407143526599) (lf 131407143526599)) (node (lf 70926889590881) (lf 8707755018878469062716) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 548883) (lf 141304224686273) (lf 8191246189211708604484) (lf 548883)) (node (lf 1941677) (lf 1080959575597277230) (lf 1941677) (lf 1941677)) (node (lf 1925327) (lf 8855274923874838855732) (lf 1925327) (lf 1925327)) (node (lf 7584129065) (lf 8707709954294892953608) (lf 7584129065) (lf 7584129065))) (node (node (lf 1812111379) (lf 3506485) (lf 1812111379) (lf 1812111379)) (node (lf 134702859460757) (lf 1080989267981631588) (lf 134702859460757) (lf 134702859460757)) (node (lf 51132995625029) (lf 9298276037806919712880) (lf 51132995625029) (lf 51132995625029)) (node (lf 140203773452463) (lf 8707709957593427836942) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 120407194837147) (lf 3375457) (lf 120407194837147) (lf 120407194837147)) (node (lf 95509714830349899516968988) (lf 136352327729216) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8255135771) (lf 846775148047990832) (lf 8255135771) (lf 8255135771)) (node (lf 8121131093) (lf 7674737328758622568468) (lf 8121131093) (lf 8121131093))) (node (node (lf 123158188490904) (lf 16643981379) (lf 123158188490904) (lf 123158188490904)) (node (lf 811075) (lf 8265096200508301541416) (lf 811075) (lf 811075)) (node (lf 123710025212113) (lf 990906279244038224) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304224719085) (lf 7674692308155511570480) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1543626759) (lf 3514795) (lf 8781713136357328388164) (lf 1543626759)) (node (lf 131404458745999) (lf 1026927929907249210) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376005711) (lf 8855337977568157040698) (lf 6376005711) (lf 6376005711)) (node (lf 909419) (lf 8117504215927661133832) (lf 909419) (lf 909419))) (node (node (lf 99516071190675) (lf 3350935) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564823) (lf 1144052856904466556) (lf 1564823) (lf 1564823)) (node (lf 16443416725) (lf 1112503466297262088) (lf 16443416725) (lf 16443416725)) (node (lf 70926084202577) (lf 8117504219226196017166) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10537361557) (lf 3162479) (lf 10537361557) (lf 10537361557)) (node (lf 139100905906333) (lf 139653010145376) (lf 139100905906333) (lf 139100905906333)) (node (lf 68725987057749) (lf 1062947930162167856) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443547829) (lf 8781650059574266019860) (lf 16443547829) (lf 16443547829))) (node (node (lf 6912548903) (lf 1116999920173121560) (lf 6912548903) (lf 6912548903)) (node (lf 1026937276964839618) (lf 8486285994806401679404) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2105569) (lf 1153052358504087662) (lf 2105569) (lf 2105569)) (node (lf 70927023726687) (lf 8707755012281399296048) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 9740205152082650513412) (lf 3227925) (lf 9445795924111591833670) (lf 9740205152082650513412)) (node (lf 11216124835161333678124) (lf 1008916280780783688) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16040845519) (lf 9372026958916594040896) (lf 16040845519) (lf 16040845519)) (node (lf 68726792429613) (lf 7231790287708884205582) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10671546515) (lf 3342663) (lf 10671546515) (lf 10671546515)) (node (lf 16711622837) (lf 123156577386536) (lf 16711622837) (lf 16711622837)) (node (lf 15101255893) (lf 1112497969141694478) (lf 15101255893) (lf 15101255893)) (node (lf 141303419363505) (lf 6936669407425293664276) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 34636696870927) (lf 3449251) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953575599) (lf 6641584557038233780252) (lf 12953575599) (lf 12953575599)) (node (lf 9298167940976811278492) (lf 1112518862949941308) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2056315) (lf 7674692296060883664922) (lf 2056315) (lf 2056315))) (node (node (lf 11342766217) (lf 954870333990141982) (lf 11342766217) (lf 11342766217)) (node (lf 5436416071) (lf 9372062976718496792620) (lf 5436416071) (lf 5436416071)) (node (lf 15906676963) (lf 7231790284410349322248) (lf 15906676963) (lf 15906676963)) (node (lf 2105473) (lf 9445795912016963928112) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13691617436) (lf 3490079) (lf 8781713150650979549278) (lf 13691617436)) (node (lf 434227) (lf 1008923977362178134) (lf 434227) (lf 434227)) (node (lf 1080978823360118984) (lf 8855464099248444571744) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1957999) (lf 8781343811501069385742) (lf 1957999) (lf 1957999))) (node (node (lf 12416393365) (lf 3359063) (lf 12416393365) (lf 12416393365)) (node (lf 1548349) (lf 136351119769646) (lf 1548349) (lf 1548349)) (node (lf 16711950537) (lf 1062947928283119636) (lf 16711950537) (lf 16711950537)) (node (lf 2007267) (lf 8781442893991406600212) (lf 2007267) (lf 2007267))) (node (node (lf 122606218043535) (lf 13087604776) (lf 122606218043535) (lf 122606218043535)) (node (lf 11806492703664571351088) (lf 8264925063722461151272) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 140202699579551) (lf 1112511166905303108) (lf 140202699579551) (lf 140202699579551)) (node (lf 16846119099) (lf 8781541976481743814682) (lf 16846119099) (lf 16846119099))) (node (node (lf 1342130966160048162) (lf 837764093187670060) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 13490495625) (lf 8412724199592309817390) (lf 13490495625) (lf 13490495625)) (node (lf 1108016365720846502) (lf 8781343808202534502408) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 70926889394241) (lf 8191291220809935880252) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1335431) (lf 9482770506747171700960) (lf 8117504248913009967172) (lf 1335431)) (node (lf 4228259887) (lf 878307492533633076) (lf 4228259887) (lf 4228259887)) (node (lf 1053962173398220994) (lf 8412580087702768582708) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 8121098313) (lf 7674728314962298044424) (lf 8121098313) (lf 8121098313))) (node (node (lf 7748434236364146507923) (lf 3424567) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466967) (lf 1080990367493259366) (lf 466967) (lf 466967)) (node (lf 12544308438262509879316) (lf 806222407751811080) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8855513644349823500462) (lf 7674728318260832927758) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 981886983952629915) (lf 3539297) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916399599773) (lf 125357748158536) (lf 103916399599773) (lf 103916399599773)) (node (lf 14832853147) (lf 882802291974373424) (lf 14832853147) (lf 14832853147)) (node (lf 8389566517) (lf 8781541973183208931348) (lf 8389566517) (lf 8389566517))) (node (node (lf 1859747) (lf 878288798956634136) (lf 1859747) (lf 1859747)) (node (lf 1859779) (lf 9298167911833444024360) (lf 1859779) (lf 1859779)) (node (lf 17248821471) (lf 1112518864292118608) (lf 17248821471) (lf 17248821471)) (node (lf 141304224522429) (lf 8781496952580097933360) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 10134560903) (lf 3211529) (lf 8191291226307494019142) (lf 10134560903)) (node (lf 1071961176731410574) (lf 900827140743299136) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7449731143) (lf 9298185936127558189114) (lf 7449731143) (lf 7449731143)) (node (lf 15906726115) (lf 9445669789237164769288) (lf 15906726115) (lf 15906726115))) (node (node (lf 117110136348821) (lf 3522881) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361316282518) (lf 102265050841116) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1761367) (lf 1062924286836965384) (lf 1761367) (lf 1761367)) (node (lf 7584194641) (lf 9445669792535699652622) (lf 7584194641) (lf 7584194641))) (node (node (lf 121508719730843) (lf 3285391) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401632412) (lf 136355548954736) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 12839492374438441861204) (lf 1153019922709741616) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 974951) (lf 9445804903823055896596) (lf 974951) (lf 974951))) (node (node (lf 11342766215) (lf 878297595318222876) (lf 11342766215) (lf 11342766215)) (node (lf 98531217785703672605851654) (lf 7084360466799689891884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504023779) (lf 6936615357632695353352) (lf 15504023779) (lf 15504023779)) (node (lf 141304358985967) (lf 8191291214212866113584) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 110512261111943) (lf 3408153) (lf 9445723872015111913552) (lf 110512261111943)) (node (lf 106114751783081) (lf 1080973874818842696) (lf 106114751783081) (lf 106114751783081)) (node (lf 53331750412361) (lf 8412670170690432434248) (lf 53331750412361) (lf 53331750412361)) (node (lf 13429788191944845590572) (lf 8191020979543525720078) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1253401) (lf 3244363) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 138549740404776) (lf 12416524441) (lf 12416524441)) (node (lf 15101255881) (lf 1062947927880466446) (lf 15101255881) (lf 15101255881)) (node (lf 132507057660081) (lf 8117261028144852451348) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10551960982613777399830) (lf 3219847) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819325087) (lf 6420241642551826022428) (lf 12819325087) (lf 12819325087)) (node (lf 69825498701915) (lf 1153024870713393212) (lf 69825498701915) (lf 69825498701915)) (node (lf 8389615675) (lf 9445579727140221845530) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416524425) (lf 1116999920575774750) (lf 12416524425) (lf 12416524425)) (node (lf 44535120437257) (lf 8486313017503677579310) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 8191020976244990836744) (lf 15906676933) (lf 15906676933)) (node (lf 70927023841345) (lf 8117450201319434911804) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1215997190170861574) (lf 3260715) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1482931) (lf 1117010368419266646) (lf 1482931) (lf 1482931)) (node (lf 1728595) (lf 9371981940512506298464) (lf 1728595) (lf 1728595)) (node (lf 69826438291503) (lf 7305703364793423233038) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12416393353) (lf 3539287) (lf 12416393353) (lf 12416393353)) (node (lf 33539064504365) (lf 105565196386356) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117015867253227720) (lf 1112519959777230868) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2023651) (lf 7674692292762348781588) (lf 2023651) (lf 2023651))) (node (node (lf 12953313437) (lf 13087653934) (lf 12953313437) (lf 12953313437)) (node (lf 12953559225) (lf 9150368779262130241576) (lf 12953559225) (lf 12953559225)) (node (lf 9371954918371161129118) (lf 1112519962998456388) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889492573) (lf 8707800036183045177370) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1417261) (lf 1026927928967725100) (lf 1417261) (lf 1417261)) (node (lf 745551) (lf 9298185929530488422446) (lf 745551) (lf 745551)) (node (lf 7584145509) (lf 7305703361494888349704) (lf 7584145509) (lf 7584145509)) (node (lf 70926084087873) (lf 8191345264005464424508) (lf 70926084087873) (lf 70926084087873)))))) (node (node (node (node (node (lf 155653) (lf 141304358969585) (lf 8781650081564498575420) (lf 155653)) (node (lf 12685025453) (lf 837765192699297838) (lf 12685025453) (lf 12685025453)) (node (lf 1486246157188972610) (lf 9371981913024715604014) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 7584145481) (lf 8781442887394336833544) (lf 7584145481) (lf 7584145481))) (node (node (lf 96217938911367) (lf 3244337) (lf 96217938911367) (lf 96217938911367)) (node (lf 11363716799950966136882) (lf 1080987063388209219) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14698586323) (lf 9372081019704308629600) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735787) (lf 8781442890692871716878) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10404224882845128286226) (lf 3293533) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738221977629) (lf 123157785346106) (lf 35738221977629) (lf 35738221977629)) (node (lf 1117015867118911640) (lf 882803943590625306) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2056371) (lf 9445579723841686962196) (lf 2056371) (lf 2056371))) (node (node (lf 15101075613) (lf 14228676692) (lf 15101075613) (lf 15101075613)) (node (lf 17248559289) (lf 8855274917277769089064) (lf 17248559289) (lf 17248559289)) (node (lf 70925010329693) (lf 1112510067527876678) (lf 70925010329693) (lf 70925010329693)) (node (lf 114852675792889672658419772) (lf 8707863086577828479002) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 106663500726406) (lf 9482761497348356702400) (lf 8191345268403510935620) (lf 106663500726406)) (node (lf 7449468943) (lf 1026927929504596020) (lf 7449468943) (lf 7449468943)) (node (lf 14832738501) (lf 9298185932829023305780) (lf 14832738501) (lf 14832738501)) (node (lf 13282160192310947151912) (lf 9445615746041636225032) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 46731190542357) (lf 3440955) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515687) (lf 1117024662070427760) (lf 1515687) (lf 1515687)) (node (lf 121510330785941) (lf 846775145363636232) (lf 121510330785941) (lf 121510330785941)) (node (lf 7584211053) (lf 9445615749340171108366) (lf 7584211053) (lf 7584211053))) (node (node (lf 51129237069845) (lf 3309929) (lf 51129237069845) (lf 51129237069845)) (node (lf 139101174472885) (lf 131955757547606) (lf 139101174472885) (lf 139101174472885)) (node (lf 16846119067) (lf 936845487502917680) (lf 16846119067) (lf 16846119067)) (node (lf 16712114405) (lf 8781587009179482718228) (lf 16712114405) (lf 16712114405))) (node (node (lf 15369412777) (lf 900827138058944536) (lf 15369412777) (lf 15369412777)) (node (lf 11953940559313576148996) (lf 9150620980841263448104) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101305041) (lf 1112518865097424988) (lf 15101305041) (lf 15101305041)) (node (lf 9445872513900345131228) (lf 8191237171017337569328) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13355835527) (lf 3211535) (lf 8707854103567829532742) (lf 13355835527)) (node (lf 35737416622125) (lf 1035935129564659776) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027448519) (lf 9298167925027583557696) (lf 14027448519) (lf 14027448519)) (node (lf 1941613) (lf 8707863076682223829000) (lf 1941613) (lf 1941613))) (node (node (lf 954862087519273109) (lf 3260741) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4362543129) (lf 138549069316126) (lf 4362543129) (lf 4362543129)) (node (lf 14430134471) (lf 806229005224329230) (lf 14430134471) (lf 14430134471)) (node (lf 8657969233) (lf 8707863079980758712334) (lf 8657969233) (lf 8657969233))) (node (node (lf 1810589) (lf 3424627) (lf 1810589) (lf 1810589)) (node (lf 8523358271) (lf 6420223625954293252120) (lf 8523358271) (lf 8523358271)) (node (lf 123709890978005) (lf 936852081955274803) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023639) (lf 8117360110635189665818) (lf 2023639) (lf 2023639))) (node (node (lf 15503581351) (lf 1080971123422527516) (lf 15503581351) (lf 15503581351)) (node (lf 7896134315035445444742) (lf 9298023798844391161900) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6778806341) (lf 8190993954647226564616) (lf 6778806341) (lf 6778806341)) (node (lf 140204578824415) (lf 8707854091473201627184) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 900812294652502150) (lf 3162395) (lf 9445795929609149972560) (lf 900812294652502150)) (node (lf 132504104607917) (lf 1008922877850550356) (lf 132504104607917) (lf 132504104607917)) (node (lf 1513271053890756686) (lf 9150611991234194735176) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507057823917) (lf 6936669404126758780942) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10330428896601853558792) (lf 3211601) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8254873627) (lf 131952938975276) (lf 8254873627) (lf 8254873627)) (node (lf 16711868569) (lf 882803943187972116) (lf 16711868569) (lf 16711868569)) (node (lf 1153054011731607728) (lf 6936768486617095995412) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10671546511) (lf 3408255) (lf 10671546511) (lf 10671546511)) (node (lf 1581121) (lf 8855193846986918133790) (lf 1581121) (lf 1581121)) (node (lf 52232909938719) (lf 936856486645727300) (lf 52232909938719) (lf 52232909938719)) (node (lf 16980599019) (lf 8707745992987516633114) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959791651) (lf 1008913530189774888) (lf 3959791651) (lf 3959791651)) (node (lf 13490512069) (lf 8265042160611307880494) (lf 13490512069) (lf 13490512069)) (node (lf 7449927751) (lf 6936669400828223897608) (lf 7449927751) (lf 7449927751)) (node (lf 70927023743041) (lf 7674737350748855124028) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 286727) (lf 141304224751841) (lf 9445804925813288452156) (lf 286727)) (node (lf 15906250925) (lf 1008913530592428078) (lf 15906250925) (lf 15906250925)) (node (lf 1925325) (lf 7896044232040197341236) (lf 1925325) (lf 1925325)) (node (lf 6912811049) (lf 7674692286165279014920) (lf 6912811049) (lf 6912811049))) (node (node (lf 113261375897743) (lf 3391797) (lf 113261375897743) (lf 113261375897743)) (node (lf 12416622741) (lf 1144037459110920259) (lf 12416622741) (lf 12416622741)) (node (lf 14698569875) (lf 9298240002412830916708) (lf 14698569875) (lf 14698569875)) (node (lf 140203907735759) (lf 7674692289463813898254) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10404369013426501148690) (lf 3277151) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 68723570810925) (lf 138550948364346) (lf 68723570810925) (lf 68723570810925)) (node (lf 6241869851) (lf 1112503467505221658) (lf 6241869851) (lf 6241869851)) (node (lf 9224480056518695862450) (lf 8707745989688981749780) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1008911880251736216) (lf 15436636262) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 565315) (lf 8486403086197690269736) (lf 565315) (lf 565315)) (node (lf 1585337444088922192) (lf 1112518863621029958) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 139105067180253) (lf 9445795899922336022554) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1105927) (lf 3318163) (lf 8707863109667572662340) (lf 1105927)) (node (lf 131404458762415) (lf 1144021519816441908) (lf 131404458762415) (lf 131404458762415)) (node (lf 1941709) (lf 8486367067296275890234) (lf 1941709) (lf 1941709)) (node (lf 893035) (lf 8707754990291166740488) (lf 893035) (lf 893035))) (node (node (lf 83417800140907063963435012) (lf 3277117) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466535) (lf 1144046259834699888) (lf 1466535) (lf 1466535)) (node (lf 14832803989) (lf 891811141637423112) (lf 14832803989) (lf 14832803989)) (node (lf 8657969263) (lf 8707754993589701623822) (lf 8657969263) (lf 8657969263))) (node (node (lf 1286299) (lf 3260781) (lf 1286299) (lf 1286299)) (node (lf 103915996946589) (lf 131956428636256) (lf 103915996946589) (lf 103915996946589)) (node (lf 68725987057755) (lf 999897535378866224) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549845) (lf 8781641052375011262484) (lf 16980549845) (lf 16980549845))) (node (node (lf 125356406538402) (lf 1026927927625547800) (lf 125356406538402) (lf 125356406538402)) (node (lf 8412670172896167502018) (lf 9298275998224501112872) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17248821469) (lf 1112519965682810988) (lf 17248821469) (lf 17248821469)) (node (lf 9335178535360133824700) (lf 7674737344151785357360) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1122313) (lf 3326223) (lf 8781650087062056714310) (lf 1122313)) (node (lf 62125695672361) (lf 1144021520621748288) (lf 62125695672361) (lf 62125695672361)) (node (lf 14966972615) (lf 9298194946625347829824) (lf 14966972615) (lf 14966972615)) (node (lf 68726792478765) (lf 5682263785514463297550) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10268893331) (lf 3211591) (lf 10268893331) (lf 10268893331)) (node (lf 12953526453) (lf 102265856147496) (lf 12953526453) (lf 12953526453)) (node (lf 122609976631495) (lf 1112492471583473678) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507192107217) (lf 9445795893325266255886) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14832607389) (lf 3375481) (lf 14832607389) (lf 14832607389)) (node (lf 8523341871) (lf 8855401009271242670104) (lf 8523341871) (lf 8523341871)) (node (lf 9298167940976811344076) (lf 999902483382517820) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16712114361) (lf 9445525683944693301274) (lf 16712114361) (lf 16712114361))) (node (node (lf 3825541129) (lf 878304192522305566) (lf 3825541129) (lf 3825541129)) (node (lf 44535120453701) (lf 8855473077860397006892) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564549) (lf 5682263782215928414216) (lf 7852564549) (lf 7852564549)) (node (lf 9445881521099733975230) (lf 8781650074967428808752) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1671324) (lf 3293467) (lf 9445732885811436437596) (lf 1671324)) (node (lf 1080969475564880044) (lf 1117009268907638868) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132506252353737) (lf 9298239987019668127816) (lf 132506252353737) (lf 132506252353737)) (node (lf 8855504637150434525356) (lf 8117261024846317568014) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268893321) (lf 3342673) (lf 10268893321) (lf 10268893321)) (node (lf 9224227824150620029082) (lf 125356003328046) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711852233) (lf 990873289868673044) (lf 16711852233) (lf 16711852233)) (node (lf 111830139851395718072385586) (lf 8117360107336654782484) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14966841503) (lf 13087473688) (lf 14966841503) (lf 14966841503)) (node (lf 11806492703664705601592) (lf 7084333443002902364200) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 105785658228184424664121374) (lf 990899678147739716) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816731) (lf 8117459189826991996954) (lf 17114816731) (lf 17114816731))) (node (node (lf 7181033507) (lf 1116999921246863400) (lf 7181033507) (lf 7181033507)) (node (lf 13490512009) (lf 9150485876150976970798) (lf 13490512009) (lf 13490512009)) (node (lf 131407143526567) (lf 8117261021547782684680) (lf 131407143526567) (lf 131407143526567)) (node (lf 70926889590849) (lf 8781541995173441486908) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 548899) (lf 141303956250849) (lf 8707755023276515573828) (lf 548899)) (node (lf 15906349229) (lf 1080971124630487086) (lf 15906349229) (lf 15906349229)) (node (lf 1794243) (lf 9297996781644673400884) (lf 1794243) (lf 1794243)) (node (lf 8121000009) (lf 8781496930589865377800) (lf 8121000009) (lf 8121000009))) (node (node (lf 10134659219) (lf 3522869) (lf 10134659219) (lf 10134659219)) (node (lf 16443154581) (lf 1117018065000661092) (lf 16443154581) (lf 16443154581)) (node (lf 64327672045637) (lf 9372063014101892137072) (lf 64327672045637) (lf 64327672045637)) (node (lf 140203773255855) (lf 8781496933888400261134) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 120407194820755) (lf 3440993) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115557187765) (lf 138551351017536) (lf 106115557187765) (lf 106115557187765)) (node (lf 14967087323) (lf 1112492473865175088) (lf 14967087323) (lf 14967087323)) (node (lf 8121131061) (lf 8117459186528457113620) (lf 8121131061) (lf 8121131061))) (node (node (lf 1335331) (lf 16644595832) (lf 1335331) (lf 1335331)) (node (lf 1614019) (lf 8855392010868080934952) (lf 1614019) (lf 1614019)) (node (lf 141302345490653) (lf 1112510068198965328) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224719069) (lf 8117414165925346115632) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 9445795923012080205892) (lf 2617368583)) (node (lf 855780697969049742) (lf 1080971125435793466) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7449747535) (lf 9298059835337991585850) (lf 7449747535) (lf 7449747535)) (node (lf 876643) (lf 8191291192222633558024) (lf 876643) (lf 876643))) (node (node (lf 117108525670547) (lf 3375425) (lf 117108525670547) (lf 117108525670547)) (node (lf 2023615) (lf 131951596797976) (lf 2023615) (lf 2023615)) (node (lf 121510330671253) (lf 990890333439754248) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926084202545) (lf 8191291195521168441358) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 103914386186389) (lf 3211631) (lf 103914386186389) (lf 103914386186389)) (node (lf 7084401006900703232156) (lf 131956697071716) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332555767837) (lf 1062946277069520944) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443416757) (lf 9445732846229017837588) (lf 16443416757) (lf 16443416757))) (node (node (lf 6912598055) (lf 1135014318682636312) (lf 6912598055) (lf 6912598055)) (node (lf 1630279) (lf 8855220876281263800364) (lf 1630279) (lf 1630279)) (node (lf 17248821457) (lf 5460875831733246869512) (lf 17248821457) (lf 17248821457)) (node (lf 115457138711704186634747998) (lf 8781541988576371720240) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 79791760605869319544422404) (lf 3277077) (lf 8191345275000580702288) (lf 79791760605869319544422404)) (node (lf 11216124835161333678120) (lf 1026930679290298440) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14966972559) (lf 9298276011418640646208) (lf 14966972559) (lf 14966972559)) (node (lf 13429788193594314408036) (lf 7305577264003856629774) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14429642899) (lf 3457353) (lf 14429642899) (lf 14429642899)) (node (lf 12953526441) (lf 126455112319016) (lf 12953526441) (lf 12953526441)) (node (lf 14430150857) (lf 936847138313863182) (lf 14430150857) (lf 14430150857)) (node (lf 132507191877809) (lf 7231817312605183361044) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 52228882915343) (lf 3506553) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575583) (lf 7379454319987958022172) (lf 12953575583) (lf 12953575583)) (node (lf 9298154428528259072156) (lf 1071960077420576828) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8523849851) (lf 8191201130125690634266) (lf 8523849851) (lf 8523849851))) (node (node (lf 97318121824393) (lf 1008913529518686238) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120453641) (lf 9372080991117006307372) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369789637) (lf 7305577260705321746440) (lf 15369789637) (lf 15369789637)) (node (lf 70927023841401) (lf 9445804919216218685488) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1171471) (lf 3457321) (lf 9445795937305731367006) (lf 1171471)) (node (lf 483379) (lf 1026938375871692886) (lf 483379) (lf 483379)) (node (lf 1080987069898670284) (lf 9371972933313251541088) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856929839) (lf 9445426598155821203470) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1253525) (lf 3408215) (lf 1253525) (lf 1253525)) (node (lf 35738222026805) (lf 138550143057966) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101141145) (lf 1062930883906732052) (lf 15101141145) (lf 15101141145)) (node (lf 2007251) (lf 9445525680646158417940) (lf 2007251) (lf 2007251))) (node (node (lf 122608365592719) (lf 11543273516) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575613) (lf 8412499016312405999656) (lf 12953575613) (lf 12953575613)) (node (lf 9371954918371161194702) (lf 1062957276212330564) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9372081034554964132026) (lf 9445624763136495632410) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1342130966965370924) (lf 900827139401121836) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14027399305) (lf 8486511175887282241582) (lf 14027399305) (lf 14027399305)) (node (lf 1108012517094375590) (lf 9445426594857286320136) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 70926621089889) (lf 8707800054874742849596) (lf 70926621089889) (lf 70926621089889))))) (node (node (node (node (lf 1597575) (lf 9482770506747171700928) (lf 8191291225207982391364) (lf 1597575)) (node (lf 3288719375) (lf 900827139937992756) (lf 3288719375) (lf 3288719375)) (node (lf 14027432133) (lf 8486367063997741006900) (lf 14027432133) (lf 14027432133)) (node (lf 8121098281) (lf 8117450172732132589576) (lf 8121098281) (lf 8121098281))) (node (node (lf 1220629) (lf 3473719) (lf 1220629) (lf 1220629)) (node (lf 516119) (lf 1117019164512288870) (lf 516119) (lf 516119)) (node (lf 14832804051) (lf 1112467182413004808) (lf 14832804051) (lf 14832804051)) (node (lf 9372026984762365821102) (lf 8117450176030667472910) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 981886983818403986) (lf 3539301) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139100906021037) (lf 131954818023496) (lf 139100906021037) (lf 139100906021037)) (node (lf 14967070931) (lf 1112496871911751728) (lf 14967070931) (lf 14967070931)) (node (lf 7852564565) (lf 9445624759837960749076) (lf 7852564565) (lf 7852564565))) (node (node (lf 11611218083) (lf 878297595049787416) (lf 11611218083) (lf 11611218083)) (node (lf 1613893) (lf 8486529186987256873000) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 1071971072536854608) (lf 1843423) (lf 1843423)) (node (lf 139104664527069) (lf 9445579739234849751088) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11208302727) (lf 3227913) (lf 8707800060372300988486) (lf 11208302727)) (node (lf 8781505959783715618958) (lf 954870336271843392) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5302181903) (lf 9298194943326812946490) (lf 5302181903) (lf 5302181903)) (node (lf 16846266603) (lf 8191345235418162102280) (lf 16846266603) (lf 16846266603))) (node (node (lf 810733705035423890) (lf 3547567) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4362543157) (lf 109961632350236) (lf 4362543157) (lf 4362543157)) (node (lf 12618104422856248672278) (lf 1112518859460280328) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7584194609) (lf 8191345238716696985614) (lf 7584194609) (lf 7584194609))) (node (node (lf 1286293) (lf 3309935) (lf 1286293) (lf 1286293)) (node (lf 9298010295745849426076) (lf 138554572243056) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 12839366271999406669852) (lf 1153057306105086000) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 974935) (lf 6936768489915630878746) (lf 974935) (lf 974935))) (node (node (lf 15503532199) (lf 900827138327379996) (lf 15503532199) (lf 15503532199)) (node (lf 98531217821735768159698950) (lf 9297969755648862617644) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772475619) (lf 7231763262812585050120) (lf 15772475619) (lf 15772475619)) (node (lf 141304358985951) (lf 8707800048277673082928) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 110512261243017) (lf 3424537) (lf 8707863116264642429008) (lf 110512261243017)) (node (lf 132503030849705) (lf 1117002671837872200) (lf 132503030849705) (lf 132503030849705)) (node (lf 62128917192783) (lf 8412724213885960978504) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429788193594314358828) (lf 8707529813608332689422) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13745439023113) (lf 3260747) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622825) (lf 95669054717996) (lf 16711622825) (lf 16711622825)) (node (lf 16711950551) (lf 1112518859862933518) (lf 16711950551) (lf 16711950551)) (node (lf 141303419117745) (lf 8191048004439824875540) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10671579287) (lf 3416479) (lf 10671579287) (lf 10671579287)) (node (lf 17114325179) (lf 8855220867485170778140) (lf 17114325179) (lf 17114325179)) (node (lf 53332690034719) (lf 1153024867290767420) (lf 53332690034719) (lf 53332690034719)) (node (lf 8523833435) (lf 7305793443383040573466) (lf 8523833435) (lf 8523833435))) (node (node (lf 101716705222793) (lf 1144021518340046878) (lf 101716705222793) (lf 101716705222793)) (node (lf 4899512329) (lf 7084387489496965791790) (lf 4899512329) (lf 4899512329)) (node (lf 16443547845) (lf 8707529810309797806088) (lf 16443547845) (lf 16443547845)) (node (lf 70927023808625) (lf 8191237177614407335996) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1216014782356905990) (lf 3309867) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1532083) (lf 1135024766928781398) (lf 1532083) (lf 1532083)) (node (lf 5839167571) (lf 9150666047623862812768) (lf 5839167571) (lf 5839167571)) (node (lf 110621361578709332567834702) (lf 7674638246268285353998) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1253513) (lf 3178845) (lf 1253513) (lf 1253513)) (node (lf 68723570860085) (lf 131953475846196) (lf 68723570860085) (lf 68723570860085)) (node (lf 1008923978503880856) (lf 806241100657721370) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2023635) (lf 8117414150532183326740) (lf 2023635) (lf 2023635))) (node (node (lf 15100797085) (lf 13087703092) (lf 15100797085) (lf 15100797085)) (node (lf 12953559217) (lf 9297942731852075089960) (lf 12953559217) (lf 12953559217)) (node (lf 9371954918370892693662) (lf 1153029268759904324) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889492541) (lf 8781587012478017601562) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 4094042157) (lf 1035935128222482476) (lf 4094042157) (lf 4094042157)) (node (lf 876623) (lf 9371972905825460846638) (lf 876623) (lf 876623)) (node (lf 8121016421) (lf 7674638242969750470664) (lf 8121016421) (lf 8121016421)) (node (lf 116061638510497148659695712) (lf 8707854098070271393852) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))))) (node (node (node (node (node (lf 286725) (lf 141304358969537) (lf 9445732868219250393148) (lf 286725)) (node (lf 1450157) (lf 878307492130979886) (lf 1450157) (lf 1450157)) (node (lf 1695949) (lf 9298239972726016966702) (lf 1695949) (lf 1695949)) (node (lf 7584145449) (lf 9445525674049088651272) (lf 7584145449) (lf 7584145449))) (node (node (lf 95668115988614) (lf 3309873) (lf 95668115988614) (lf 95668115988614)) (node (lf 93091568025198314593337364) (lf 1080987068958376032) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 8855473108646722584676) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090799) (lf 9445525677347623534606) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10404368998033204142098) (lf 3342685) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723839311925) (lf 125356808634426) (lf 68723839311925) (lf 68723839311925)) (node (lf 1794139) (lf 1112496870435356698) (lf 1794139) (lf 1794139)) (node (lf 1859795) (lf 7674728321559367811092) (lf 1859795) (lf 1859795))) (node (node (lf 15101075609) (lf 14362894422) (lf 15101075609) (lf 15101075609)) (node (lf 17248559281) (lf 8855301938875533361192) (lf 17248559281) (lf 17248559281)) (node (lf 70925010329681) (lf 1062958370958917683) (lf 70925010329681) (lf 70925010329681)) (node (lf 114852675792889672658288700) (lf 8781650062872800903194) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1409359877) (lf 3162371) (lf 8707854102468317904964) (lf 1409359877)) (node (lf 97318524477583) (lf 1080971125033140276) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906480325) (lf 9298239976024551850036) (lf 15906480325) (lf 15906480325)) (node (lf 13282196226605658472488) (lf 7674737322161552801800) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 46732801155093) (lf 3506491) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515671) (lf 1135039055815114819) (lf 1515671) (lf 1515671)) (node (lf 117112149942421) (lf 882803942382665736) (lf 117112149942421) (lf 117112149942421)) (node (lf 70926084202605) (lf 7674737325460087685134) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 51131384569883) (lf 3178861) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557073053) (lf 136353804124246) (lf 106115557073053) (lf 106115557073053)) (node (lf 9224371956933029675162) (lf 1112503468981616688) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712114389) (lf 9445669795834234535956) (lf 16712114389) (lf 16712114389))) (node (node (lf 15369412781) (lf 954870333587488792) (lf 15369412781) (lf 15369412781)) (node (lf 97926681115941660810297348) (lf 9150666016837537234984) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17248821469) (lf 1062971569863491678) (lf 17248821469) (lf 17248821469)) (node (lf 9445872513900345131196) (lf 8707746005082144538672) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13355901063) (lf 3244303) (lf 8781641079862801956934) (lf 13355901063)) (node (lf 35737416622121) (lf 1080971125838446656) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966989007) (lf 9371954901322555981888) (lf 14966989007) (lf 14966989007)) (node (lf 68727060930667) (lf 8781650052977196253192) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2080579607) (lf 3293509) (lf 2080579607) (lf 2080579607)) (node (lf 8120705081) (lf 94569274638376) (lf 8120705081) (lf 8120705081)) (node (lf 14967038151) (lf 806241099852414990) (lf 14967038151) (lf 14967038151)) (node (lf 8657969201) (lf 8781650056275731136526) (lf 8657969201) (lf 8657969201))) (node (node (lf 14832607389) (lf 3506547) (lf 14832607389) (lf 14832607389)) (node (lf 4228341791) (lf 8855193843688383250456) (lf 4228341791) (lf 4228341791)) (node (lf 123709890928797) (lf 936852088599216188) (lf 123709890928797) (lf 123709890928797)) (node (lf 2039929) (lf 8191147086930162090010) (lf 2039929) (lf 2039929))) (node (node (lf 1384489) (lf 1144021518205829148) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 9371810775139363586092) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930162520133) (lf 8707502788712033533960) (lf 59930162520133) (lf 59930162520133)) (node (lf 140203773386943) (lf 8781641067768174051376) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 109962438312073) (lf 3195163) (lf 9445804936808404729936) (lf 109962438312073)) (node (lf 132504104607913) (lf 1026937276360065108) (lf 132504104607913) (lf 132504104607913)) (node (lf 1513271053890756680) (lf 8855473093253559795784) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 139104396091565) (lf 7231817309306648477710) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1261038683667218440) (lf 3244369) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 94905178124558541550665754) (lf 138550008840236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101239497) (lf 936847138716516372) (lf 15101239497) (lf 15101239497)) (node (lf 1153054011597390000) (lf 7231916391796985692180) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14966579351) (lf 3441023) (lf 14966579351) (lf 14966579351)) (node (lf 70922862567473) (lf 6420241649148895789096) (lf 70922862567473) (lf 70922862567473)) (node (lf 69825364451359) (lf 1112503470323793988) (lf 69825364451359) (lf 69825364451359)) (node (lf 16980599003) (lf 8781532969282489057306) (lf 16980599003) (lf 16980599003))) (node (node (lf 7181017123) (lf 1026927928699289640) (lf 7181017123) (lf 7181017123)) (node (lf 110514274869385) (lf 8412616113201252728878) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 7231817306008113594376) (lf 6912794663) (lf 6912794663)) (node (lf 70927023611969) (lf 8117459208518689669180) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 548871) (lf 141304224751809) (lf 7674737355146901635140) (lf 548871)) (node (lf 1548461) (lf 1026927929101942830) (lf 1548461) (lf 1548461)) (node (lf 1695939) (lf 8264979113515059462196) (lf 1695939) (lf 1695939)) (node (lf 8121098341) (lf 8117414143935113560072) (lf 8121098341) (lf 8121098341))) (node (node (lf 927837191354310790) (lf 3424565) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12685058197) (lf 1144037463741677664) (lf 12685058197) (lf 12685058197)) (node (lf 8043744303020015894674) (lf 9150666050922397696102) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203907735727) (lf 8117414147233648443406) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 87421711769747) (lf 3318163) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723570810909) (lf 123158187999296) (lf 68723570810909) (lf 68723570810909)) (node (lf 6376087579) (lf 1062947928685772826) (lf 6376087579) (lf 6376087579)) (node (lf 2007157) (lf 8781532965983954173972) (lf 2007157) (lf 2007157))) (node (node (lf 123158188507292) (lf 16107044931) (lf 123158188507292) (lf 123158188507292)) (node (lf 581699) (lf 8855337967672552390696) (lf 581699) (lf 581699)) (node (lf 1585337444088905808) (lf 1071965574978715718) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 139105067180221) (lf 7231970450385677025328) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1006706695) (lf 3326211) (lf 8781650085962545086532) (lf 1006706695)) (node (lf 131403519221903) (lf 900827140340645946) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 9298023806540972556346) (lf 1695823) (lf 1695823)) (node (lf 7449960547) (lf 8781541966586139164680) (lf 7449960547) (lf 7449960547))) (node (node (lf 83418980732527781374738436) (lf 3309885) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466519) (lf 1135043458626453624) (lf 1466519) (lf 1466519)) (node (lf 16443416773) (lf 1112497968739041288) (lf 16443416773) (lf 16443416773)) (node (lf 7584211025) (lf 8781541969884674048014) (lf 7584211025) (lf 7584211025))) (node (node (lf 12684861595) (lf 3309933) (lf 12684861595) (lf 12684861595)) (node (lf 139100905971885) (lf 136354475212896) (lf 139100905971885) (lf 139100905971885)) (node (lf 68725718605909) (lf 1112511165563125808) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980549813) (lf 9445723839029763080212) (lf 16980549813) (lf 16980549813))) (node (node (lf 125356406571170) (lf 1035935126880305176) (lf 125356406571170) (lf 125356406571170)) (node (lf 954875284611965122) (lf 9372080988917983051816) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 17248821457) (lf 1153051258992459884) (lf 17248821457) (lf 17248821457)) (node (lf 9445872510601273245884) (lf 8117459201921619902512) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 40134926082057) (lf 3178773) (lf 9445732873716808532038) (lf 40134926082057)) (node (lf 91882494649641645491191848) (lf 954873085252239432) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 16040714439) (lf 9150666030031676768320) (lf 16040714439) (lf 16040714439)) (node (lf 68727060930661) (lf 6493920524759159963662) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10671562903) (lf 3227975) (lf 10671562903) (lf 10671562903)) (node (lf 12416622761) (lf 105564391079976) (lf 12416622761) (lf 12416622761)) (node (lf 122609976533143) (lf 882803942785318926) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507192107185) (lf 9445804900524521013262) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1302559) (lf 3408249) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 8855446045267516456984) (lf 8523341855) (lf 8523341855)) (node (lf 8265136760400524181660) (lf 1112511166368432188) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17249018041) (lf 7231970438291049119770) (lf 17249018041) (lf 17249018041))) (node (node (lf 10920724719606218145800) (lf 878307491057238046) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 4899528773) (lf 9298239971626505338924) (lf 4899528773) (lf 4899528773)) (node (lf 13134604257418382426180) (lf 6493920521460625080328) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 9445881518900173848766) (lf 9445732861622180626480) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1671340) (lf 3326235) (lf 8781713149551467921500) (lf 1671340)) (node (lf 1080969475564880040) (lf 1135023667417153620) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8855446076609906966728) (lf 8855446078252865290324) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9298240007368015970476) (lf 8191048001141289992206) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1253527) (lf 3227987) (lf 1253527) (lf 1253527)) (node (lf 1126003273486450842) (lf 126455514972206) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14295834777) (lf 1112510064172433428) (lf 14295834777) (lf 14295834777)) (node (lf 2023669) (lf 8191147083631627206676) (lf 2023669) (lf 2023669))) (node (node (lf 105014032031887) (lf 13087506460) (lf 105014032031887) (lf 105014032031887)) (node (lf 11806492703664705601584) (lf 7379481348182792060968) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 140202833862871) (lf 1112510067393658948) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816699) (lf 8191246166121964421146) (lf 17114816699) (lf 17114816699))) (node (node (lf 7181131811) (lf 1135014319756378152) (lf 7181131811) (lf 7181131811)) (node (lf 14027399365) (lf 9298059828740921819182) (lf 14027399365) (lf 14027399365)) (node (lf 131407143297191) (lf 8191047997842755108872) (lf 131407143297191) (lf 131407143297191)) (node (lf 70926889525345) (lf 9445624781828193304636) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 9518817198302440767492) (lf 141303956250817) (lf 8781541999571487998020) (lf 9518817198302440767492)) (node (lf 1433647) (lf 1116999921649516590) (lf 1433647) (lf 1433647)) (node (lf 1925315) (lf 9371783757939645825076) (lf 1925315) (lf 1925315)) (node (lf 8120999977) (lf 9445579717244617195528) (lf 8120999977) (lf 8120999977))) (node (node (lf 10403094675) (lf 3359031) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759956) (lf 1135032463510175844) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51132995510293) (lf 9372081028500401651824) (lf 51132995510293) (lf 51132995510293)) (node (lf 9372026984762366017742) (lf 9445579720543152078862) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 837756402579759250) (lf 3490145) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916399665325) (lf 139650862661696) (lf 103916399665325) (lf 103916399665325)) (node (lf 14832853203) (lf 882802288551682096) (lf 14832853203) (lf 14832853203)) (node (lf 8389566565) (lf 8191246162823429537812) (lf 8389566565) (lf 8389566565))) (node (node (lf 319523) (lf 16913031292) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 9371900844932887904296) (lf 1630403) (lf 1630403)) (node (lf 15101321437) (lf 1112511167710609488) (lf 15101321437) (lf 15101321437)) (node (lf 141304224719037) (lf 8191201142220318539824) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4764852231) (lf 3383707) (lf 9445804930211334963268) (lf 4764852231)) (node (lf 1071961176731410598) (lf 1116999922454822970) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436465167) (lf 9298122885732774887482) (lf 5436465167) (lf 5436465167)) (node (lf 1007723) (lf 8707800026287440527368) (lf 1007723) (lf 1007723))) (node (node (lf 99516339658901) (lf 3408193) (lf 99516339658901) (lf 99516339658901)) (node (lf 1368215) (lf 94568469331996) (lf 1368215) (lf 1368215)) (node (lf 134704470204565) (lf 1062924286098300936) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856716849) (lf 8707800029585975410702) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12684861595) (lf 3244399) (lf 12684861595) (lf 12684861595)) (node (lf 9298023808194401697964) (lf 131956831289446) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 68725987057693) (lf 1112518862144634928) (lf 68725987057693) (lf 68725987057693)) (node (lf 991351) (lf 8781713109969049321492) (lf 991351) (lf 991351))) (node (node (lf 11342766243) (lf 1144021517937393688) (lf 11342766243) (lf 11342766243)) (node (lf 56630687899719) (lf 9150368781461153497132) (lf 56630687899719) (lf 56630687899719)) (node (lf 6913040483) (lf 5682236760618164142088) (lf 6913040483) (lf 6913040483)) (node (lf 115457138711704186634747966) (lf 9445624775231123537968) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 9740205152083657170950) (lf 3326229) (lf 8707854109065387671632) (lf 9740205152083657170950)) (node (lf 11216124835161333661736) (lf 1035937878545055816) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16040714383) (lf 9372062987713613070400) (lf 16040714383) (lf 16040714383)) (node (lf 13429734148749317144620) (lf 7674512145478718750734) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10671546503) (lf 3162443) (lf 10671546503) (lf 10671546503)) (node (lf 12953526425) (lf 131952670539816) (lf 12953526425) (lf 12953526425)) (node (lf 16711868629) (lf 990890333842407438) (lf 16711868629) (lf 16711868629)) (node (lf 141303419347153) (lf 7305604288900155785236) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 52228882882575) (lf 3539321) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114341567) (lf 8855193845887406506012) (lf 17114341567) (lf 17114341567)) (node (lf 9298167940976408625308) (lf 1112519962461585468) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8389615723) (lf 8707709964190497603610) (lf 8389615723) (lf 8389615723))) (node (node (lf 12416589993) (lf 1026927928028200990) (lf 12416589993) (lf 12416589993)) (node (lf 4899528713) (lf 7379508373079091216430) (lf 4899528713) (lf 4899528713)) (node (lf 134706081079493) (lf 7674512142180183867400) (lf 134706081079493) (lf 134706081079493)) (node (lf 70927023841393) (lf 7305793462074738245692) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 43432789794823) (lf 3162411) (lf 9445804944504986124382) (lf 43432789794823)) (node (lf 417827) (lf 1035945575126450262) (lf 417827) (lf 417827)) (node (lf 1080987069898670280) (lf 8855473106447699329120) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856897071) (lf 6936768483318561112078) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 101715094446217) (lf 3424599) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738222026797) (lf 139649654702126) (lf 35738222026797) (lf 35738222026797)) (node (lf 16711950489) (lf 1112518860265586708) (lf 16711950489) (lf 16711950489)) (node (lf 2007219) (lf 7231970434992514236436) (lf 2007219) (lf 2007219))) (node (node (lf 8191210140077751713934) (lf 13087637548) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575601) (lf 8486285992607378423848) (lf 12953575601) (lf 12953575601)) (node (lf 8265145767599913156766) (lf 1112518863486812228) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2072701) (lf 8117504225823265783834) (lf 2072701) (lf 2072701))) (node (node (lf 1342130966965354530) (lf 963877534184423468) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 936859236700815496) (lf 8486529190285791756334) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1108016365720617126) (lf 6936768480020026228744) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 70926621089857) (lf 8781587031169715273788) (lf 70926621089857) (lf 70926621089857))))) (node (node (node (node (lf 1335443) (lf 9482770506747171569856) (lf 8707800059272789360708) (lf 1335443)) (node (lf 7449485359) (lf 954870335466537012) (lf 7449485359) (lf 7449485359)) (node (lf 14832771277) (lf 9298023803242437673012) (lf 14832771277) (lf 14832771277)) (node (lf 7583899689) (lf 8191237149027105013768) (lf 7583899689) (lf 7583899689))) (node (node (lf 15944596496403) (lf 3506487) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123072213014) (lf 1135033558256894019) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295916741) (lf 806229004821676040) (lf 14295916741) (lf 14295916741)) (node (lf 9372026984762097385646) (lf 8191237152325639897102) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 981886983952621714) (lf 3457383) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139100906021021) (lf 138551887888456) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846151899) (lf 891811144321777712) (lf 16846151899) (lf 16846151899)) (node (lf 7852564533) (lf 8117504222524730900500) (lf 7852564533) (lf 7852564533))) (node (node (lf 15369347235) (lf 878300893584719896) (lf 15369347235) (lf 15369347235)) (node (lf 55531042054213) (lf 8855464068462118993960) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345490641) (lf 1153035865829670992) (lf 141302345490641) (lf 141302345490641)) (node (lf 139104664527037) (lf 7305793455477668479024) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13355786375) (lf 3293449) (lf 8781587036667273412678) (lf 13355786375)) (node (lf 1071961176664227982) (lf 963877535526600768) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449862223) (lf 9298239979323086733370) (lf 7449862223) (lf 7449862223)) (node (lf 16040943843) (lf 8707854069482969071624) (lf 16040943843) (lf 16040943843))) (node (node (lf 954848893111279762) (lf 3178821) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3825639449) (lf 123155772080156) (lf 3825639449) (lf 3825639449)) (node (lf 12618104419007622332438) (lf 1071955126732570632) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 70926084186193) (lf 8707854072781503954958) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 12684861589) (lf 3342703) (lf 12684861589) (lf 12684861589)) (node (lf 4362592315) (lf 139654083887216) (lf 4362592315) (lf 4362592315)) (node (lf 12839492374438441861148) (lf 1112496872717058108) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2040055) (lf 7231916395095520575514) (lf 2040055) (lf 2040055))) (node (node (lf 11745419427) (lf 954870333855924252) (lf 11745419427) (lf 11745419427)) (node (lf 127008023060679) (lf 7084387488397454164012) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504007331) (lf 7305550239107557474312) (lf 15504007331) (lf 15504007331)) (node (lf 141304358887647) (lf 8781587024572645507120) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 92369178402950) (lf 3473689) (lf 8781650092559614853200) (lf 92369178402950)) (node (lf 132504104607919) (lf 1135017070347386952) (lf 132504104607919) (lf 132504104607919)) (node (lf 12396716473473078771784) (lf 8486511190180933402696) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 132507057873125) (lf 8781316789903305113614) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 31337759285257) (lf 3293515) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711622809) (lf 102266124582956) (lf 16711622809) (lf 16711622809)) (node (lf 15101255833) (lf 1071955127135223822) (lf 15101255833) (lf 15101255833)) (node (lf 1153054011731837104) (lf 8707556838504631844884) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10671579279) (lf 3441021) (lf 10671579279) (lf 10671579279)) (node (lf 12819226783) (lf 8265042150715703230492) (lf 12819226783) (lf 12819226783)) (node (lf 69825498701911) (lf 1153057306910392380) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523833403) (lf 7674728324857902694426) (lf 8523833403) (lf 8523833403))) (node (node (lf 828759099802173576) (lf 878307491728326696) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436416009) (lf 7379562416274619760686) (lf 5436416009) (lf 5436416009)) (node (lf 1099008066820260036) (lf 8781316786604770230280) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 70927023808609) (lf 8707746011679214305340) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1216014783430647814) (lf 3326251) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1466531) (lf 1144031966183538774) (lf 1466531) (lf 1466531)) (node (lf 6107619411) (lf 9298240000213807661152) (lf 6107619411) (lf 6107619411)) (node (lf 110620845065368920025317422) (lf 8117360104038119899150) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1515673) (lf 3195229) (lf 1515673) (lf 1515673)) (node (lf 68723570860077) (lf 138550545711156) (lf 68723570860077) (lf 68723570860077)) (node (lf 1117015867253227672) (lf 1112485875318915098) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2023603) (lf 8191201126827155750932) (lf 2023603) (lf 2023603))) (node (node (lf 15101075615) (lf 13087752250) (lf 15101075615) (lf 15101075615)) (node (lf 141300197728433) (lf 9371729708147047514152) (lf 141300197728433) (lf 141300197728433)) (node (lf 9371950412022486253726) (lf 936857586157355078) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889361469) (lf 9445669799132769419290) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 7315267629) (lf 1080971124496269356) (lf 7315267629) (lf 7315267629)) (node (lf 745539) (lf 8855473078959908634670) (lf 745539) (lf 745539)) (node (lf 6913040457) (lf 8117360100739585015816) (lf 6913040457) (lf 6913040457)) (node (lf 141304359002353) (lf 8781641074365243818044) (lf 141304359002353) (lf 141304359002353)))))) (node (node (node (node (node (lf 548869) (lf 141304358904001) (lf 8781713131959281877052) (lf 548869)) (node (lf 15906250925) (lf 900827139535339566) (lf 15906250925) (lf 15906250925)) (node (lf 1679555) (lf 7084387492795500675124) (lf 1679555) (lf 1679555)) (node (lf 8121016393) (lf 7231970428395444469768) (lf 8121016393) (lf 8121016393))) (node (node (lf 113260302033030) (lf 3326257) (lf 113260302033030) (lf 113260302033030)) (node (lf 11363716797751741530132) (lf 1117015865977405536) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14698602707) (lf 9150621013826612281444) (lf 14698602707) (lf 14698602707)) (node (lf 140203907735783) (lf 7231970431693979353102) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10404369013426501156891) (lf 3162463) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723839311917) (lf 126456320278586) (lf 68723839311917) (lf 68723839311917)) (node (lf 6376104027) (lf 891811142845382682) (lf 6376104027) (lf 6376104027)) (node (lf 1859763) (lf 8117450179329202356244) (lf 1859763) (lf 1859763))) (node (node (lf 105563720745112) (lf 15033983072) (lf 105563720745112) (lf 105563720745112)) (node (lf 9445602264933595545776) (lf 9298023796645367906344) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 70925010313297) (lf 1062958375723958342) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224768237) (lf 9445732849527552720922) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 4630585349) (lf 3195139) (lf 8781641078763290329156) (lf 4630585349)) (node (lf 131403519221927) (lf 1116999922052169780) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679557) (lf 7896071256936496496698) (lf 1679557) (lf 1679557)) (node (lf 1925227) (lf 8117459179931387346952) (lf 1925227) (lf 1925227))) (node (node (lf 46732801187861) (lf 3178813) (lf 46732801187861) (lf 46732801187861)) (node (lf 2023609) (lf 1135039060579942512) (lf 2023609) (lf 2023609)) (node (lf 14832804037) (lf 1112496869227397128) (lf 14832804037) (lf 14832804037)) (node (lf 62129856946257) (lf 8117459183229922230286) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 51131384569877) (lf 3195245) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472877) (lf 125359358771296) (lf 139101174472877) (lf 139101174472877)) (node (lf 1810525) (lf 990890336124108848) (lf 1810525) (lf 1810525)) (node (lf 16712114357) (lf 8191345242015231868948) (lf 16712114357) (lf 16712114357))) (node (node (lf 98967590600866) (lf 963877532842246168) (lf 98967590600866) (lf 98967590600866)) (node (lf 11953940565910645915652) (lf 9298239969427482083368) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1843421) (lf 1112518865231642718) (lf 1843421) (lf 1843421)) (node (lf 9445872513900345000124) (lf 8781532981377116962864) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13356032135) (lf 3260687) (lf 9445723866517553774662) (lf 13356032135)) (node (lf 62125695688745) (lf 1116999922857476160) (lf 62125695688745) (lf 62125695688745)) (node (lf 16040730831) (lf 9298185939426093072448) (lf 16040730831) (lf 16040730831)) (node (lf 68726792478821) (lf 8781713103371979554824) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 5838675991) (lf 3342661) (lf 5838675991) (lf 5838675991)) (node (lf 3825541145) (lf 95668786282536) (lf 3825541145) (lf 3825541145)) (node (lf 14967038103) (lf 1112485874513608718) (lf 14967038103) (lf 14967038103)) (node (lf 7583965233) (lf 9445732842930482954254) (lf 7583965233) (lf 7583965233))) (node (node (lf 12684861589) (lf 3539315) (lf 12684861589) (lf 12684861589)) (node (lf 8523341883) (lf 6862999526919656341528) (lf 8523341883) (lf 8523341883)) (node (lf 139103322218653) (lf 936852084572684348) (lf 139103322218653) (lf 139103322218653)) (node (lf 13872528070710259515448) (lf 8707655920994969059354) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 2751782921) (lf 878297595452440606) (lf 2751782921) (lf 2751782921)) (node (lf 8486466157489704943750) (lf 8855337969871575646252) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852630117) (lf 8781289765007005958152) (lf 7852630117) (lf 7852630117)) (node (lf 9445881521099734106334) (lf 9445723854422925869104) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13758734493) (lf 3244315) (lf 8707863122861712195676) (lf 13758734493)) (node (lf 864788446912544936) (lf 1035944475614822484) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 132506252353743) (lf 9150620998433449492552) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104127590573) (lf 7305604285601620901902) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1261038683667202056) (lf 3260753) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 855787295844221082) (lf 109962840309806) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711950549) (lf 1112503467102568468) (lf 16711950549) (lf 16711950549)) (node (lf 958547) (lf 7305703368091958116372) (lf 958547) (lf 958547))) (node (node (lf 12819095695) (lf 3506559) (lf 12819095695) (lf 12819095695)) (node (lf 11806208975238779568176) (lf 6641611585233067819048) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 69825364418591) (lf 990899676335603763) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980598971) (lf 9445615755937240875034) (lf 16980598971) (lf 16980598971))) (node (node (lf 7181131821) (lf 1035935127954047016) (lf 7181131821) (lf 7181131821)) (node (lf 14027399367) (lf 8486403089496225153070) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563297027211302) (lf 7305604282303086018568) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 70926889590897) (lf 8191246184813662093372) (lf 70926889590897) (lf 70926889590897))))) (node (node (node (node (lf 286739) (lf 141304224686305) (lf 8117459212916736180292) (lf 286739)) (node (lf 15906349229) (lf 1035935128356700206) (lf 15906349229) (lf 15906349229)) (node (lf 1794255) (lf 8486340042399976734772) (lf 1794255) (lf 1794255)) (node (lf 7584129097) (lf 8191201120230085984264) (lf 7584129097) (lf 7584129097))) (node (node (lf 1204243) (lf 3473717) (lf 1204243) (lf 1204243)) (node (lf 16443220149) (lf 1035953271707844708) (lf 16443220149) (lf 16443220149)) (node (lf 1744981) (lf 9372026979807314968678) (lf 1744981) (lf 1744981)) (node (lf 140203773485231) (lf 8191201123528620867598) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 102815008792731) (lf 3342687) (lf 102815008792731) (lf 102815008792731)) (node (lf 95509714830349899919622172) (lf 131954281152576) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6107586587) (lf 1112518860668239898) (lf 6107586587) (lf 6107586587)) (node (lf 8389599349) (lf 9445615752638705991700) (lf 8389599349) (lf 8389599349))) (node (node (lf 123158188507288) (lf 16107724912) (lf 123158188507288) (lf 123158188507288)) (node (lf 680003) (lf 9150485872852442087464) (lf 680003) (lf 680003)) (node (lf 15101321437) (lf 1112519963132674118) (lf 15101321437) (lf 15101321437)) (node (lf 139105067049149) (lf 7305757426680649449520) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4764803079) (lf 3416479) (lf 9445732872617296904260) (lf 4764803079)) (node (lf 131403384938639) (lf 954870335869190202) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465223) (lf 9371810782835944980538) (lf 5436465223) (lf 5436465223)) (node (lf 8255299691) (lf 9445624753240890982408) (lf 8255299691) (lf 8255299691))) (node (node (lf 83418980840616371454885892) (lf 3326269) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564839) (lf 1144050657881211000) (lf 1564839) (lf 1564839)) (node (lf 14295802005) (lf 936847137911209992) (lf 14295802005) (lf 14295802005)) (node (lf 7584210993) (lf 9445624756539425865742) (lf 7584210993) (lf 7584210993))) (node (node (lf 14832345243) (lf 3342701) (lf 14832345243) (lf 14832345243)) (node (lf 139100905971869) (lf 138553498501216) (lf 139100905971869) (lf 139100905971869)) (node (lf 68725718605853) (lf 1062946276330856496) (lf 68725718605853) (lf 68725718605853)) (node (lf 16443547861) (lf 8707863083279293595668) (lf 16443547861) (lf 16443547861))) (node (node (lf 3154452519) (lf 1080971123154092056) (lf 3154452519) (lf 3154452519)) (node (lf 1026932878649893058) (lf 7379481350381815316524) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1843409) (lf 1153057310131617900) (lf 1843409) (lf 1843409)) (node (lf 2089087) (lf 8191246178216592326704) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9740205143286557491204) (lf 3195157) (lf 8781713137456840015942) (lf 9740205143286557491204)) (node (lf 11216124826914795126824) (lf 963880284506996808) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 13893165199) (lf 9298239982621621616704) (lf 13893165199) (lf 13893165199)) (node (lf 62129722662957) (lf 6936642382528994508814) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 14429659287) (lf 3293511) (lf 14429659287) (lf 14429659287)) (node (lf 12416622745) (lf 109962437656616) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 891811142040076302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419363537) (lf 6493947549655459119124) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 17044242358287) (lf 3424633) (lf 17044242358287) (lf 17044242358287)) (node (lf 12953575611) (lf 8855464059666025971736) (lf 12953575611) (lf 12953575611)) (node (lf 9298167940976811344028) (lf 1062952878165819452) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1153058410315284664) (lf 7305757414586021543962) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11879653543) (lf 900827138461597726) (lf 11879653543) (lf 11879653543)) (node (lf 40136939708425) (lf 9298276000423524368428) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307497681093) (lf 6936642379230459625480) (lf 130307497681093) (lf 130307497681093)) (node (lf 9408965512754617893054) (lf 8781713125362212110384) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13691617436) (lf 3440927) (lf 9445795936206219739228) (lf 13691617436)) (node (lf 1080969475564863656) (lf 1144030866671910996) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1008921229322191048) (lf 8855446079352376918102) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9298226494919463764140) (lf 8707556835206096961550) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10268876937) (lf 3490133) (lf 10268876937) (lf 10268876937)) (node (lf 1126004372998078618) (lf 131953073193006) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711852185) (lf 1062930883168067604) (lf 16711852185) (lf 16711852185)) (node (lf 2056437) (lf 8707655917696434176020) (lf 2056437) (lf 2056437))) (node (node (lf 122606218076303) (lf 13087522846) (lf 122606218076303) (lf 122606218076303)) (node (lf 11806492703664705568816) (lf 7822203205952626606120) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 140202833862815) (lf 999906881429028932) (lf 140202833862815) (lf 140202833862815)) (node (lf 16846250171) (lf 8707755000186771390490) (lf 16846250171) (lf 16846250171))) (node (node (lf 1342104577880981538) (lf 1144021519011135528) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 114912455598217) (lf 9371846805035894243374) (lf 114912455598217) (lf 114912455598217)) (node (lf 1108016365720846534) (lf 8707556831907562078216) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 70926889525313) (lf 8117504244514963456060) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 1204359) (lf 141303419248833) (lf 9445624786226239815748) (lf 1204359)) (node (lf 3288719399) (lf 1135014320159031342) (lf 3288719399) (lf 3288719399)) (node (lf 1925339) (lf 7379562419573154644020) (lf 1925339) (lf 1925339)) (node (lf 6778593321) (lf 7305793433487435923464) (lf 6778593321) (lf 6778593321))) (node (node (lf 14161191059) (lf 3408183) (lf 14161191059) (lf 14161191059)) (node (lf 516153) (lf 1144039662764933220) (lf 516153) (lf 516153)) (node (lf 12544308438262509879364) (lf 9372081032898448162936) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9372026984762366017710) (lf 7305793436785970806798) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 981871590655615122) (lf 3514795) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 139100906021045) (lf 123158724870216) (lf 139100906021045) (lf 139100906021045)) (node (lf 16846135515) (lf 882803945067020336) (lf 16846135515) (lf 16846135515)) (node (lf 8389566549) (lf 8707754996888236507156) (lf 8389566549) (lf 8389566549))) (node (node (lf 1368227) (lf 17047249022) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 8855446054063609479208) (lf 1728707) (lf 1728707)) (node (lf 15101321425) (lf 1062963873282097232) (lf 15101321425) (lf 15101321425)) (node (lf 141304224653533) (lf 8707709976285125509168) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 9597689991) (lf 3178761) (lf 8117504250012521594950) (lf 9597689991)) (node (lf 1071953480082833550) (lf 1144021520219095098) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6375989319) (lf 9298167921729048674362) (lf 6375989319) (lf 6375989319)) (node (lf 16040960235) (lf 8781587002582412951560) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136316053) (lf 3440961) (lf 117110136316053) (lf 117110136316053)) (node (lf 2023591) (lf 95667980976156) (lf 2023591) (lf 2023591)) (node (lf 9003002017000365523092) (lf 1062947927477813256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8657969261) (lf 8781587005880947834894) (lf 8657969261) (lf 8657969261))) (node (node (lf 14832345243) (lf 3260783) (lf 14832345243) (lf 14832345243)) (node (lf 9298023808194401697948) (lf 136354877866086) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 68725718556701) (lf 1071955129416925232) (lf 68725718556701) (lf 68725718556701)) (node (lf 1040503) (lf 9445795896623801139220) (lf 1040503) (lf 1040503))) (node (node (lf 11745435815) (lf 878296495806578716) (lf 11745435815) (lf 11745435815)) (node (lf 98530627489893313900199942) (lf 6862999537914772619308) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6913024035) (lf 6493893499862860808200) (lf 6913024035) (lf 6913024035)) (node (lf 115457138711704186634616894) (lf 8117504237917893689392) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 9740205152083657170948) (lf 3375385) (lf 8781641085360360095824) (lf 9740205152083657170948)) (node (lf 106114751783085) (lf 1080973869248479299) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 9372081002112122585152) (lf 1712209) (lf 1712209)) (node (lf 13429788193594314407980) (lf 8117234003248553295886) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14429708439) (lf 3195211) (lf 14429708439) (lf 14429708439)) (node (lf 16711688377) (lf 136350717116456) (lf 16711688377) (lf 16711688377)) (node (lf 14430150809) (lf 1112510063769780238) (lf 14430150809) (lf 14430150809)) (node (lf 141303419347121) (lf 7674539170375017906196) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 52231030431759) (lf 3187075) (lf 52231030431759) (lf 52231030431759)) (node (lf 12819325103) (lf 9150341751067296202780) (lf 12819325103) (lf 12819325103)) (node (lf 1826911) (lf 1153024867290284083) (lf 1826911) (lf 1826911)) (node (lf 8389615707) (lf 8781496940485470027802) (lf 8389615707) (lf 8389615707))) (node (node (lf 11879653513) (lf 1080971123556745246) (lf 11879653513) (lf 11879653513)) (node (lf 5436416069) (lf 8412526041208705155118) (lf 5436416069) (lf 5436416069)) (node (lf 16443613413) (lf 8117233999950018412552) (lf 16443613413) (lf 16443613413)) (node (lf 70927023841377) (lf 7674728343549600366652) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 43433863667727) (lf 3195179) (lf 43433863667727) (lf 43433863667727)) (node (lf 417811) (lf 1080981571400237142) (lf 417811) (lf 417811)) (node (lf 1080987069898653896) (lf 9150621011627589025888) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 61030076833839) (lf 7231916388498450808846) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10268876937) (lf 3490135) (lf 10268876937) (lf 10268876937)) (node (lf 68723839311931) (lf 102266661453876) (lf 68723839311931) (lf 68723839311931)) (node (lf 16711753881) (lf 1071955127537877012) (lf 16711753881) (lf 16711753881)) (node (lf 2056439) (lf 7305757411287486660628) (lf 2056439) (lf 2056439))) (node (node (lf 10671595673) (lf 11677491246) (lf 10671595673) (lf 10671595673)) (node (lf 17248559295) (lf 8855220874082240544808) (lf 17248559295) (lf 17248559295)) (node (lf 9371954918371161194654) (lf 1071964475467087940) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 68727732019293) (lf 8191291202118238208026) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1342130966965370914) (lf 1008913530458210348) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 647235) (lf 9150611976940543574062) (lf 647235) (lf 647235)) (node (lf 9076870067985174806694) (lf 7231916385199915925512) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 70926620958785) (lf 9445669817824467091516) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 1597587) (lf 9482770506746634698944) (lf 8781587035567761784900) (lf 1597587)) (node (lf 61026184060943) (lf 963877534721294388) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906513101) (lf 8265105214304626065460) (lf 15906513101) (lf 15906513101)) (node (lf 8120770601) (lf 8707745983091911983112) (lf 8120770601) (lf 8120770601))) (node (node (lf 46730922074131) (lf 3522871) (lf 46730922074131) (lf 46730922074131)) (node (lf 1515699) (lf 1135033563021803622) (lf 1515699) (lf 1515699)) (node (lf 14295916693) (lf 806241099449761800) (lf 14295916693) (lf 14295916693)) (node (lf 9372022478413690945710) (lf 8707745986390446866446) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1286173) (lf 3178857) (lf 1286173) (lf 1286173)) (node (lf 106115557138605) (lf 123159530176596) (lf 106115557138605) (lf 106115557138605)) (node (lf 14967070875) (lf 936845484885434416) (lf 14967070875) (lf 14967070875)) (node (lf 7852433461) (lf 8191291198819703324692) (lf 7852433461) (lf 7852433461))) (node (node (lf 12148121769) (lf 878304192119652376) (lf 12148121769) (lf 12148121769)) (node (lf 11953940565910847266882) (lf 9150611973642008690728) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15101321425) (lf 1153057308252569680) (lf 15101321425) (lf 15101321425)) (node (lf 139104664395965) (lf 7674728336952530599984) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 10134610055) (lf 3326217) (lf 9445669823322025230406) (lf 10134610055)) (node (lf 1450033) (lf 1008913531800387648) (lf 1450033) (lf 1450033)) (node (lf 6375989263) (lf 9298059838636526469184) (lf 6375989263) (lf 6375989263)) (node (lf 16846282987) (lf 8781641045777941495816) (lf 16846282987) (lf 16846282987))) (node (node (lf 954862087250813074) (lf 3195205) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8120639541) (lf 131951865233436) (lf 8120639541) (lf 8120639541)) (node (lf 12618104422856248573974) (lf 1153019920025387016) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926084186161) (lf 8781641049076476379150) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14832345237) (lf 3482023) (lf 14832345237) (lf 14832345237)) (node (lf 4362592303) (lf 139654620758136) (lf 4362592303) (lf 4362592303)) (node (lf 12839492372788973043740) (lf 891816092325429308) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2089207) (lf 7305703371390492999706) (lf 2089207) (lf 2089207))) (node (node (lf 15503515811) (lf 1008913529384468508) (lf 15503515811) (lf 15503515811)) (node (lf 127007083520135) (lf 9297996777246626889772) (lf 127007083520135) (lf 127007083520135)) (node (lf 8634112179769926238370) (lf 7674485120582419595272) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358887615) (lf 9445669811227397324848) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 109961364447366) (lf 3490073) (lf 9445732879214366670928) (lf 109961364447366)) (node (lf 106114751766697) (lf 1144024269602144328) (lf 106114751766697) (lf 106114751766697)) (node (lf 1513262256791076936) (lf 8855446071655795523656) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 130307900350637) (lf 9445399576558056931342) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1261021641035644936) (lf 3342667) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1531963) (lf 109962706092076) (lf 1531963) (lf 1531963)) (node (lf 16711868617) (lf 1153019920428040206) (lf 16711868617) (lf 16711868617)) (node (lf 1085498367919390896) (lf 8781343814799604269076) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12819095707) (lf 3359103) (lf 12819095707) (lf 12819095707)) (node (lf 17114325167) (lf 8855446047466539712540) (lf 17114325167) (lf 17114325167)) (node (lf 53332690001951) (lf 891820490371940420) (lf 53332690001951) (lf 53332690001951)) (node (lf 8255135803) (lf 8117450182627737239578) (lf 8255135803) (lf 8255135803))) (node (node (lf 3154485283) (lf 900827139132686376) (lf 3154485283) (lf 3154485283)) (node (lf 12101424440460528091144) (lf 8412580084404233699374) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1892455) (lf 9445399573259522048008) (lf 1892455) (lf 1892455)) (node (lf 70927023808577) (lf 8781532987974186729532) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1216014783430770703) (lf 3178801) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1466515) (lf 1026943873429831776) (lf 1466515) (lf 1466515)) (node (lf 102157552558725185994768402) (lf 9298276029010826690656) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 110621361578709332567638062) (lf 8191147080333092323342) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1269787) (lf 3244381) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 105565599039546) (lf 68723570860061) (lf 68723570860061)) (node (lf 1117010369560772760) (lf 846775146571595802) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2056419) (lf 8707709960891962720276) (lf 2056419) (lf 2056419))) (node (node (lf 12953297049) (lf 13087801408) (lf 12953297049) (lf 12953297049)) (node (lf 17248559293) (lf 8855247895680004816936) (lf 17248559293) (lf 17248559293)) (node (lf 1843297) (lf 1112503470458011718) (lf 1843297) (lf 1843297)) (node (lf 68727329366109) (lf 8707854079378573721626) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7315365933) (lf 1116999921515298860) (lf 7315365933) (lf 7315365933)) (node (lf 876611) (lf 9150620984139798331438) (lf 876611) (lf 876611)) (node (lf 6913040425) (lf 8191147077034557440008) (lf 6913040425) (lf 6913040425)) (node (lf 141304359002337) (lf 9445723861019995635772) (lf 141304359002337) (lf 141304359002337)))))))
set_option maxRecDepth 524288 in
private def p39631 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fa42189049110a047c09281271ede3c5c8d5c0950a3e045a442c4351d5610b41fc853d1206243444282512353085404551a79fda1ef47f5519b87f641248cd8fe6a34b10a4875519b8402195a8cac46504aa45ee8be88e8a2f31d0c39f857ca0eb1024202902f8e861cfc2b943c585561c1c2f842e785ce40bc1e2917b08b6116421984350afe1024203840520ea466c8ca507585ce40bc8bd8043080e101483a42e7a05e108c1e2917b05ce10ac218845b08b210cc21a84571d7641a402183e3234a1b9458d502f878a45ec1738431086a45e4214902ea34b10148bfc22d011145e62bf8409080a13142ba816908523a6a1e2d17b05ce10c422d8459086610d42938587078a45fc81743c58afe0f148d2507587c6248a1e2c0430afe101c202917920ea0f8c8c083c4a2f310242029178a34b102420384051d9a3b1c8cdc4c507c615cc1e08687163545ee173842f22f6161c2139016a2f710bc2138429201d0b9e213917b05ce10bc21984350afe10242028e9723364052434c93910d1468e4ab886323430b84083519f82d20584735517b85ce1314173857f081210142ba85730f7a109c219843522f546760b48578a33705a48ccc7bd0af1465e119869ea32b3a842118ebea3271d3428042e7884e0b9a8c8c0f3095e463e04a80bca31b1014043518b8d16240a8c4c37707060ae28c3c407230b09fc13e8022a3070724567518181121a2458d47498e921c2a6b7c74d10450b9e218842f202210d474e80431ade35c4219902d085640ac2bf84050112021c1ae822f045a05748ba8fa31ec203f41c181fd032205040338fdb05ce0b8456e517f885e10d42bf8409080a161c7519179202d40be8178587204545f64868884a2f705a47505179898a05a42ba517788be0fe429d517582c6059c15c468b921a24b22bdc42700e115de2bd840f0aed1a0e3458683083143fe39f835b21fd1f2e39f87caa2e70c6c3b387a4a2e30b6c0ee40b584f202d41678294a2c709ec8b1516f8d9e11ca8b6c81b09ce207a420c84112ae20da8b5c0f3032145a615282a102e9459e2ca855091bf237c2015165a2a2238a8b1c35905cd44ae1aa83869077252441d495fa256257a8b0c84322bf2564493515d8a0213ec401915b8e4a1d3a172c27302020b928acc27305c925864b0895ea2af14340a98104a2ab02440825153800604128a8c959117d453e86e83a2a29b12ac2a6514b871a10ec01a83b900f645264668949108922364a8888ca28f029414248a192c222828a2c1bb0be5450e1a891428adb1cfc2b687cb0562133a417c82f0509450e0db825904651ace36486bf0d6641828a0c0fb00bd22ce39e88b2a27f13142ba513d87e6077289dc49b0e1544e60db8232a26f0d7c34681b7047944d639e82db116544ce1af8698a2630abc15081dca25f0b4c1aa8265070d1d3e39e82db0e9d434e39e874e816f02dc2a648f1a25623c2449c159053a434c43748339066224a142c271050944b639f87610f8d44063a09100a25725844a54873927e21ca894c27b0eda0bba893c2cb0355449633287a8916f22dc4a7c951129d448e39487a6a24320c44a9510d84f6443288fc7610f49447613c82cb0529446e33181aa929b222c4a651198e5219842ee86ff0f45445e39687a6917320cc45c511581e602f2889c5a70a99444607d805ca21f16e42ee485b92a2216a886c34f05cd247649f891ca2171cf4391910105461d3a884c73d0e4e0b443a75107814a038241ac8f1106a215c0705105a1e6215a881c88b10b144062dc85f29117256c44550ff8eda1f2a44ac835112a0a72417c88b105e216407050fd809a37441e68dd2a1f7070c34485f491671c843a7485f8e060ae21b3c8b306cd20c6418885ea1f309ec39f876d0e1543de7d287791f4143d607b8062a1e7258447842398ec21f2211bc237055e08e2878c5a701e604fc0c848539272214a3d6c519022d1ea63d686ef0f5143be13d876705d943b613d82e699271cac3d54c918e8206fc2de85f0989b313464887d9192543ae0a1806aa1d31cbc2ee50e785b20772872c13b00d5248e26283c2905720ac49150e384224386215806ca1bf42ec85e90dd9252436e4a488c0a1b30b4c0ee90d7855e0e1a25fc73b097d4356214814900d5434e4a88898a1a30e541e250cf884e01b2866c2d305b2063a865c20500d943260dd85f4a18f167c2bd50c5838616e42f85083810e0224030805f01ae0d7416c9082a1570f5485550c38d7642ea860c95710e942fe0e4824ea17b0e2c2e48027074542ee2e48654a17324e448050b7905621ea85ac0ef01751b6636c847290ef256443b50b3806a42c610f807ca15f01f4845d08b10ed42b628f8418a15700bc02850a98c6208740f850a789761bac47990a592b62502464c9571191428e4ac8838a1431aa432a509f8c56195284ec29d1112258444a509b842a1a841345099806a01f284bc41f0d9642562238470a1270fec0f8509192ae2102075c0eb0571423e4ab8862a11b2194845c95910854226210806ca10f1124044447788161044237447588ea101423b4915922e2452842c47b0975420e3a081bb057142061ad876d05d541fe21383ae86df0d041b7507d838617da646d07d191a18445d1507d8bf217fc5d2507b837617c283cc4cf019e140a1b4c2bb05e60da283bc19b0045) (ReplayFast.packedGroup 6 0x1064902c63f0c7a1c2a901c02b009d48060b49198a3ff1dec8fdc77d2085479681d8781206d3c5675587811d4d21e68de82e110f221a4083492d90f640f421e903890f710cc218904a88b310b41fd83f908b221ec78a8e891fd23f8c21f8fe70842167c872846f1dee43ac7f291e323b214fc481890d125a474432b51e3892a478a8f0c21b00f147560fe86569e2b11648e68f14a33710742d4846e9e2b21ec21683f923f6108487291ff087e47f48ea919b20823c5449581271272240429e853f0afe125423783ed202147568fd8421085a167c23991fb10f647fc8fe842121ca110421f92010d9e0fec035811f0256475432b8f6f20a247941b291caa3ab110449389591102086c128836523c24752900c42d07f60fe4827904b208a3c6432b859f024e24ac2378939120214fc24a83ed2029428e02890a3124d47fe21090e5085a0fec1fc8eab1ca6195c4958939120247f475381270a7a14fc2bf849508de0fb474b51fd884243aa8fdc87b08b208fc1fd83f920763a9432b8441087e249c495903d2072256449c88391202469481b91fb21ca3c44093853f091e12548068393075a0fc41e48e25005a00948e151fba06e10b41fc8409084e40348fd8f69024a14f429f857f091e125478880f30276030c0c4819115822afc165816b10220e1a8fdd03702c204ac8cc81170f52025456081271e2147e606c80bca3ef04ac8fac51f023146662d09198a3e71f142bc51f18de21bfc3d551ef8f7a1a6a8f6c7210f5547ae3b382e8a3d30e6438551e7843609428f2c21b1d55478e1f68fd499a304ac668806aa3c30fec82891dfa37a3dcc32b48a992b222a28e5c2e1237a0c3c43a8957114d47262c1853ca37b0fec8de51b5a312063a7b9d0c1124921ee22c887b1fc610848ec887b08b23f8c21090e51dee3fa41fd8f73029a05747a791dd236a21b432b88b1125d3dce21683fb211207e432b892712b222048e4487b88b210b443d811f23ae3dcc0ae8f69024a048481b90d51e213dce08f91a5010e40dc00b812500d63da4668c409022d21ee22c91cd085a0fec43d814d02d2057466884211ee6466c32b843d209e413482891bf8b6645ba7b9c459239a21ec0a6816902ba334421090e5085a249c4ac8881209a3dcc01b808900d608540bb91cb049d413621087d106ca469403587a902f22c4a7b9c92512ae218c216904d087a46fc8ee91d5239e3dca8eec3f922a946fe8df8f1b239f16cc23951bf9e321b3c78d504d924e256441c892512ae218c21683f91eda38a482691df020a16cc0018009239d33461fd83f9207623f47b4487b88b2473421683fb07f246b48d2808b042a3344210806b027604ac8ee86571ede3c5c04891bf10f60b84486886b021147761fc89271256256449c8881120209441b291dd0afe16cc29e9046a3bb10b48ee846ea3bf072471451dd87f2249c495895912722204480824f0392374c713853f092a0fb470b4cd1885a46948d691cd07f60fe481d8cd11c4a40dc32b8363124a24a44958957129224e44318851120214f42bf818d031e04ec09580d91e223da48edc091004a042417980aaa3b3047c03551d7884201aa8eacf710d9e3dca668d1cd085a0fec668903aa3a708540f851d183f242228e4d1ad0116472470451cf80a20f2423751cd83f20804844903a99a3195c0458cd1124d42fe44090bea34324ac18789391155341e170830e88b30fec21a91b508b2341c7558e890cae24944ab8863086a10c475481611cce468409281211d4e435472951a1886a10c475481611cce05341fc91a0a373036402751a3894e1532683c459029a10c40b4815d1fce466c7b6892512ae218c1fc82e1020e0494090904121aa3c5247ec8fd0cad33464ac82151243220412848fda3462492442c95911f9116621a8433236a10c421683fb07f222146838ead1d563aa47578e89236e1ef432b8ea7124e24a44958959129224e44408921118224042d085790aee104c20484170a3e399c092853d0a7e116424784c719a2333c21691b91b7a03ec0c783632312095401d91cb838a01728dcd0bf042a1a7c2ef90bd03923a5c31185c10761341e21991b5110a10c42168d071fce3fb47f58d411a7e469c8db85a11b1d341e21991b5110a10c421691ad1a0e38a47168cab195a38bc8dc85a10f7a363e2bc85770a3a021c0458041007e08c48c491c49a0f46d4218842d1b1e341c8cd892712b2220404591c9842a42fa6c7d1a508ae08fc3d486e51675341e21991b5234a10b42d080870116010401f82151b1e1ef411885790aee147428f874321da47148c486f51a0e1eac8e3c2e1161547163a1818f09c603f440e82b90dea1eaa6c7c3fb07f2363c8278d8d2312195c0c7818d124a249c49480d9023e04ec095895712b2252478c8f7110c622044288091004a02ac12882f30211470e0e48050a38324ac85c853ca37f0fec10a91bd85c207ca8ddc5130af146e67148e2d1c5e46de28987bd0b2615e28dac1fb03fa3fa2442c885236946ce2ca91b2a36b10d42188ea908663ab43e8842d0b3646cc7538b2f8f522cba8d9c4290286144c2bc854d0aa21f0c8d8c72b0f4922161fd88850cae249c4ac88810fa210c4216808b042a469412887a906ca3f9c7f2859b165f161c59751af83920952442cfe906ca46948218587110946b601b8086910b)) (q (ReplayFast.packedGroup 6 0x483434690ed0f52431c26983ed09c2137c0c78363070e436416581ab0b8223049098b811c9237bc3be91ca97032e043be8b9983922eac5cc87dd17592e067c58f3720660b8424a81c91701484e1fb8e3d204a3dfc01391bd0746484c43a48c187f6230432a51db90a210b42cf842102d2021c239914d007e010404591ad047e1b7421688510b3e108423780570872476c6d48dab2312063c91a80fd0571476e428859f211207e410a805708720fec8ed87810cae249c4ac888104a22144216859f084211bc11f8363246f063c11a923586be1384863523386be08d28edc42d084211bc1e483fb23b548369008409117d45e600281f0a29b05a4045859f083a144c90684730af245e4917835f229941ae3bd878120d5470e01b805ca3830f248e14b1187f60fe43c091c0961b2c5458687dd162148c63ba830ea45f022c346857885d709ec175520b8ef61e04760484d90c602b44ab884ca3b738fc86f83ed204d45363fe823890a3015c21c843b086e10bc11f842d10a235147458ff11fea05a48a6811f234a022c47e82310b360b528a6c057085e2144216843b1d1610dc7f88169235a382c21c8ff51fe635246a283fb07f24694043808b1fde010401f821504620ae40fe88fd1fee1de432b89271256256449c8881120214f42bf80fd031e0d8c582c1c9049923f60b485a1245d214602b843b086e10bc5828eb31d6a21440b08e6911fa047c09081251caa3ac421485950a26453247ec42f087610dc75981611cd2053410083fb07f2476c47e8eb0a3b710bc21d84371d660584734814d04020fec214814322ce1dd432b892512ae218c8ee90d51ca9214602b8439087610bc5828eb7086e3acc2168851023e46cc7588125024e39a48d58e5490a3015c21d842f160a3ad410084391d6e10dc759842d07f60fe48d98eb10f02195c49289291256255c4a4893910c6214445589010a7a15fc9058e6923b636fc91483631a0d48a607d818ea3b710bc21d842d086e3acc21c8eb7241639a42bf91db1a0d489e09d80f30311476e21d842f07f20d8c0c6818f027603648ed8e54a41704ac28f811923320b7c75c91df86ca0c3a8d9d1b723652c1602b8437085e477c582816902ba3ddc8d2812520a5477e02b8437085e0fec1fc8b05029a05a40ae905b1eee46940fd905311fb1e0447e4b0580ae10e421b842f085a0fec8d291ad010e022c00b821519a248a40fd920b238a2c1471a91df1bd1482e1fd905b20a6489c7bb4b0580ae10bc21c9229160a482a917c087007e01043de8b070aee1d0c8c4522ba39634228e2c08b0462021c01f8041238a365c6cc905505721df4915838320c5482e02b842f03f610b4043801719a2022c10a91a507f609444408959124e482c8e28656a41707ec905922d85c23de28e2c087007e01043bd87811b26364482c9189160d2c162168087002e3344045823100ae10bc0fd836306ca2c149154b07811608c4043803f008216843de92010aee14748e24b05a1da08541fd8b05160e195a915c08b0462021c01f80411b2e366483182b90b4242fe07e818e960f249c4ac90be960b0bdc1828add16122bdc344819f034a2c1c56585ff160948a62168087002e33440458215234a0fec83090571ef60804913c78123bd221e458888685ab06340c482d5070d4896240870a8b1f163c8a651c1a382195a911c1c9215548863a6881c92832504375521f85c224861fc8920a43b042400781f4a4170fec10a8251110221dc0f951ff8262025406051e385c237a26c7c1c5049935061708f7c9a7f00640d44871922e21c2490c30f020e423c45348c1924e256449044598b82195202bc42d08b2015c7f48d411a7e363c8d28fe50ef23fb42d9842108de439423983c91dee1b3c8f18feb087a11047f38e8902d247648d680871c12005c0158041007e00940e48cd123123d3c0c7809101b223028f2c179103d473600d84189b1f015c7f484591fc610c47f391a51fca1de47f685991b1d469e29d9153910a238a6c7c0571fc610cc2188fe71fd211648d28fe50ef2469c7f684351d123fac69f8d41085a05a46c74f15924e2564471405788b210b48f291a523fe015c78a8441087e482c21091530f02414445f904ea2a710848239045117f16748b74057a3ca11648d2805723fe22fc3c085ad20a122fe8ff85ad208d015e22c91a523fe4794216842108e611bc02b904320a222fc1f690129183014c0568839109f256442748bf884210b423986cf209e10f48248d871b1611bc1e483f702d243948d680871e2e38ac0158041007e125401481c923120e840c788bf01b2256441c805280af0f2422b91cd084247fc3c090470d9e411421e920b11820fb4807405580ae000402a48c1885a0fec1fc83f72176172486f89251252389c4ab8949235a218c460814d02de01ac1d18f6b023e454a8a7d0bb0b92453a90dc925217548664a48850a42f0244084521590c6484e4ab88bc91eb254447a5211836e08d2907c4d30ae948362c8841d0a26152c289859102d215d4269919a85d309ec17451e588b248348d291e4a41b11642168435086610c48d28f15241647fc3ba81690116021c020803f241e1e046c58d87209e4834828520f82d236046c19045208e48368c482310b421ef440e818f05ba0ae2905d0410f024122904c0370111459e2899166a40f) (q (ReplayFast.packedGroup 6 0x234e49f88d2920f256c4a048ad921a22b223fc94908fd20a64a48828919b2524466489b92ae226a412c957104923b64ab893091bb255c48346eb928e1baa46dc9450dd523664a186ea88ff23b423f440391b6100a46bc8d90805235646b8402913b2374201489b91aa100a14ec89d0539226644d829c912f226414e4827912e0a7200ac827002920b64168014905320a400a4825904a00528a2c38b07b6172401390a4a13310ec84c512f8e82451211cc73f047143ee3a090faa193201c89750c58e82431285ec741219141f61ed90bc878f0e541e343c1872a0f023e3c73f0f8d0bbe13d82ee85db09ec17647cf8e7e1f3a3e4c73f0f9112361cb848c875b0e4c1d647cd8e7e1f3204cc27f01310a5613c82948be71d042f9507b8e8241f22fbc7410bed17be3a085ee92031d0483d45f18e8217c22fac7410be90f0e1ca83c28b7f0e642df43ab87260eaa1d8c3930761133e3a184ce8dfb115448043c58dfa0f12922c449235941fe404913492730e4c83f49378cfe15ac49b890b9272242a921c03d01de0fac02f5241857203c491fc28b017548f68a88838a347169c8d1523b889a10620b9c51702e548e60eb805ca347108c8d15237807a0fac8a0522d8a26165489fc44b227d48ae202840f0a99487e11282b89277243449d521388460e4c25383b0a3ef1ec433f51ed88460e4c25383f10759431e07790c6a3bb0e048e5c03900760ae2863d0c70179471606c8188a37b18a433f519f8eea437e2e0865aa18f005c02e50a58746420686e8654a0cb03ec0eb8064907f22c441f4d8f884643aa6a0c3d108c12eb61e98460972b0e4c21184a7075902a61fc87810a79015e0548057172a3fca583c599104124b614e86eb214a225a02bc057085e1b047f4487987f221e2480c041045e02220b9c5150e1502a6054805702e624040b986bb2075240621b86bb20b523f64968437087241720b9c42f08621b0482440a980ae10b40b480a9120210bc21c8bad234a1ea48e2808b0462021c00b8cd121da2c2c6a086bf245902a621681690116085402b80a902e6363c8cc8b0703f623f48e2851f06c634246c8812524550c4628e8d5482e710b40b491b7062102a602b842d085e1b040b980a91b0e23f26c7c05706230c440544b0383e6227e85b886a88b70a7445d889e82e7164c02b842d085e1b0422d80a9236e05cc0b790ed1ede0b845814d55903e47b4410486592b221925d6c6b320c92e5635d80569203240481d86c920a1240635f86c1207d0c4621c86bb20c102a6054903b0866413a054c6a90d8240f202bc42d00ae10dc21d843910a202a41888e931d1e3a444808e8d084222fc74a87790b3e43942378e4f23b20f2445583ed1d0d2e461c9841b075924068fe8850862321445c083109183147c0b78d8e862302a44288057087210dc21683fb07f20c448009003084247448d28ff921ca46fc77e90050ef2195c4958939120214fc29e84950afe2eb47ed43118152214402b823f085a10841888d55117e167c0b490e508e611bc8d6808b010e0f2410a868d04620064863908909a613840fc83ed031e0d8c86c8387059606ac2e088c11ff6402477f8e111fba0724455849517221f5c5ca4d55884210e411f842d210205a40458087008200fc36e8421085a167c2378d551aa608fc8c49236a103167c239506b872e10621d7c393075d21d67ec87791fc10c46428842d229902a64288057087610dc43a83111d862e041008437087610e4762842d23fa3aec588857f0842439423791bf01510c464288b81062141368268125024e392a826ce57024239aa493c27b21010c46428859f10ea015c21c843b085a413421090e5117e11bc1e483111d96396c8758ebd0efa22ac74f83ef124e3712455c0291155249e1e4802511560fb474f48ab87f20fdc24a853f0742218e480893911850c464288057087610e443a904d085a167c210846f117e43941fd8201062205344558657124a255c43190eb0152467c8ee8e569157482c0a1906a86230804216859f084211bc45f90e508760fec8d9920b0cae24ac49c88ab120246f41b2830f05be02a48fb91ca81530fec100843b2416195c4958939115624048de83650622249c4ac883907f214fc1f683c907e6437c7288dbb014a02a401781c900a5437e24a90df1b65472e1708e6aa37b0fe47608e5f0a7e12541f68ea2a0e7144c2a6506b8eea459c905504d8b3e10b47648201084243942378e5d209a43ac75f504d87f60fe43c08657125624e4480853f092a0fb4750487590a22e0443a4d8f822e2eae00b80869703047c8eb487590a2015c21c8437085a2e045d591a510ea419c21091d723a246fc09590731f060d943be8d8f0116053490f4d8f842a472a43ac43708722eac8d2842d07f6080421090e523ae04ac8df906b0cae2494493895712b2218c43a8881209a00dc8d69209029a05dc10a921300ba0d946c7504d885a10848df91d7025643948de808b029a413490952358ed61f2a909cf8723ba3cca8dec21524260d9412681c9237a37b2909d1bd1f0d476e3c08656975b0fb42374bab885a0fec1fc90710402469483487811622195c2bf892b1272240429f842121ca11bc798849507da40b25c0c851047e10b42cf8169235a022c0438215002e00648a6842119a2422423990e508de07e41e491db0462) (ReplayFast.packedGroup 6 0xb41c5811f025604ec7a88ef90a16024446a88df108621b4416926903d201f222ccff3252a0b8c6a28d491fae109c22c8e8b08aa494c37e9199010e022c7c8806b219e3f8c01f8231023e04ac0fc838d05723d44315850b1136249447d92b724be3fdc8c490be88b33f5c22c92b5823e4a8222ccfd708b24a82856c45121594aae95590af0a0a142c16f924c88b3109c95a8e0b219e116401580351fc60f941d781a100c14ae61f883ac899b00f40114459a53e3e4495a8e0b219e07e494a812b1ea2142c09d84271fe618ac10d92a51086232c04081531fe21334009838d03e23f8c86083e50d76249422c83ae899b3fcc31590cf03f24a547a8850b084e0b8c46f889b10fa249447d81f124be064c95b8ff70f7a15dc2668417127d133625c84510726106428d92b91fc600f4266809900454ae61db83bb0792177c1d786950b821a8432a52b78ef21afc32b52b582563d4494a850b1fe600b494f8f91256707f495552b1898a0f02188c6d1127e0e142d087bd06214aae10d92a5108601f2952c8770c56086c46a801303e14a6e41688dea36718ac46a50af843642bc9174ab788a246ca171cff31fea2adc35286a91fee3e441c282e3023e4a92171cff51fe62adc3548f910d4a3fdc1c292a51fea3fcc55b86a91f221a947fb838505c63a2c8cc8fe3071a46947f78629025604ec7a88ef90a16024446f889b253e215447d8fd724be00a424a818f01b202b294cc40500d52ade1718e8b156e047c9508fd7234a3fbc94d81f9253246647f1838d1fe63fd431492aaa55f0f3c1d0525b81f6019255bcff31fea18a48d28fef05c63a2c8cc8fe3071a2adc92d92a11fae4a64955d2ab255b226c49252aba1763fca94cc50b0a0e3d444608ff0a4b72adc1718e8b23323f8c1c68ff3234a3fbc7fa8629025604ec7a88ef90a16024446f889b10aa21b449288bd11f6041432b925f0efe496c7eb8029092a02b405783a1018a0af414183cf112220c4072525b8c523a2c8cc8fe3071a226c49286550b8223ec46f887d11aa24cc4658427076224e424783c90a764a7c7c8821d215219fc00587af0ac20edc92d8ff0956f46947f78ff31fea18a40fc90cf25323f5a171cff5156e0b8a951d2a303e14a962d8818ca4e323ec29d4ab78d463fca171cff31fea4a5431492a51f224aac171811f25423f5c1c5806b08122adc7a8811905be48bc86090b7124a49c444e4ab7871611fe285847e8b6f472c02e42e385c63fd495285b71f21284632a90dd24ed16de10f8073046e2ada171cff31fea4a549528f91255604ac7a8850b0c520b8c7eb838b08ff226c49290c285c7109c7f98ff5252a4a947c892ab02563d4409d8ef9043e01cc11b82e30dbe2842171c0910a16087c3148d431a8e235446f889b11ae24cc436887d124a23ec33e867f24d2455c85486570caa497c3d782e3068e3fc42db87790efe17042bb87b7076212e44b1848f08fe241a955cff5254a3e440fe8ff2a553081494d52a59fe618a494a929d254a4a9e1028068a54b3fcc314812b1ea2142c94f8fd70716226c90d52a390fa237a950c42700d54a7e21390caa53b07e48678fd725364a66034813b253200a477c529b823e01a294cc38b1fe604ac09d8f511df2142c24a889b117a23ec93b86510a7d4a5e8678fd70716237c2858f51025601a294ad1a51fdd4a4e01690b0a52310f42208ff102d23a2a947c385031d4a36307861100a14a2e094925ca513166c2ba51d3a3a60222943c89d1276178c33e52858d3e15dc2ef84b9077549ce9398ff6a507141c46f52758ef249d42d08ff6a503065c011527f8a16041a252c4a50e1509b61c286d104d949f6094918ea4f7174c2ed870aa4f3147c49f5277892a0e9a93ac7750ef23fdc1c286d10f7a207a92fc57f24be14f2939c5050a0e24fc7f852718a5e195a937c93b0cf949ae847850b24d60412936d08f0a160424935c011113549a62859216a4cf178c1dc52658772498e33e92619276233a92fc7790b623fda92ec095022d47761ba91dca4b712e42bb525981de017292bc62b11354956016807a81d303a407882b8a4a708b422a808aa4a31f0c174524f805a088c03e524d82323d42923d091248d492e004810aa49317241d35247843601fa917c62b241f086c0f9520d8eda0d6c1745201843e42628f9c15322ae002403d51eb8c52087c33f51bf83e2002c04051b783a6076c15c5199889e010c0435181a122421610d9098a107424483cc02d1a83086c03e4bad885a022c043822d00863fd421c8fe292b71154917495988a6483a4abc4552301254601b908292931d0c83c4947885e35024a2c42f1759250e22391be9283114490648bf88a222fa49fc451233124c622a9200924711448f949178896248a2f3c7390bcd0e861c583a0874b0e2c1d243a787160e9a1cfc38b073d0e8e1c583a289771cec25d490d8e7642123a3c7350e8d12f639d84bc8f6f1cdc3db47b38e6e1eca3dac7370f690eee1c683ba87730e341dc428384e20a0a143c271050d0ede1c683b686d30cf41b448fd84f647aa46cc87b11f9230622988c090f710bc43d48bb88a246da430c8bb10c122c64a888d8912f254444b482d916220b2457c8b1115d21f6458887c90db22c4436485591622152425c8b1109523564ac88d4802b256400a48f7922e23da477c91711dd)))) (q (q (ReplayFast.packedGroup 6 0x226a970c62b2185487e043921f011108be11782310571487e1ae921ea5bf025408d52dda1b641f296dc5a50a954b6601f804105714b5e93d83b0a5ab143c288849925a723bc46d52d1895e0eb2856d20521594b3e0a6807aa59b011c15c448d89821232965c55302360d6447e52c9805a013a963d29110854b162c18538a58710ac108806ea58310ac105806ea57f10fc0a9807ea57b05a422991aca56f115437e9175235945fe22a917ea52f0dd41c091cb24714a4e1dc82150bbe1a62948c63111a9444e2479112a4eb071402852678bfe0ee292fc4251fe9478621f91e0a49f00740d45181a30220da926c43b0bc6088c835c3b9229242623cdc0fd03211486290870a8f171e6c3c5817320d61c2a924c35711f947860a9807aa3a717649094075a1c601d22eac4552359173e1c983af075a10642e785d509061474385517987e2017a854c67d126624d443b88cd2152455600583b89feb17641d7419581f606527f9c49507413fc610590ce9fdf17641d84fe386b61db43e74fd78b7217c27c8c441249d3d4621c92669df308541274e8b810e00fc15c4e0b895e0ec26a4c7750a7d351e22092929a8b21a42014d4383920f6c028923d07412eb601b8b2183ae4442579c4530af12b0e28688df10da041231dc63b0c72284624e84ad0e152156285810881d703e4075482d879245023d3c3b7074207a646488bc82a312bc95c40778e561e9a03acd491a8a01dc74581e902a24a447fa86fd02ce3fcc1fc842d234a3fbc03a92a11fae05340ae8f5102d23fc421b8fe3008620b477c80e9011245fc7c881fd042a45d41fd828b0186123c42a89251252430486d81f1000a492242acff303d210b403a92a11fae01dc745815125223fd40b48ff1086e3f8c021917f1f2207f41fd90c2905b00a42e4831190aa4a7203bc3111f22086c7f98075252e07a403b814d25423f5c1fd90c3124a424486081f1001601e2188c075254d01de0f4843f1fe211047fa8075234a3fbc1fd8ff3252e01dc77c806b081201a449f925d1fee1ea47a88779040a3e4495b8925218248bc5618101158101de7f98075252e07a421f8ff108823fd49508fd7234a3fbc1fd83f9092a01dc7c8821b00d6102449f8ff70ef24adc492892b218242e40f9853f05be048c9264077a34a3fbc03a92a11fae12540f4843f1fe211047fa8ff324ea0c443d48ac300ee2b945798b2104ae0634274818682a305440f443f78052284203ac12b02763be48d28fef03d210b41fd83f91fe601d40a6929102ee45547fa886b10ce21a434590b721b6211c4138fd70726109c86781f907ee3a2c0b481631fe210dc7f18043011245fc10a8f910d7607c432a81930b82008c1d88485890a02621fbc43b07ee3f8a413c02910590fde21381951c1600b486591e11f2106561f2803d00bd01d60f480751d1605465d6919900ae3e4203ac13b1df246947f781e907f23fcc4138fd7005201d48aa886721b620b203ac1e908823fd421f8ff102763be401491a51fde125403a83f700ee04ac7a88151029e0fec7f98d431f221aec0ca90c29a8707a421f8ff108823fd48d28fef1fe6081493a83110f522b921fbc12b1ea204ec77c8091023e46947f781e907f20fdc7f981fd1f2249d429f88fb211e20940f19268904f07a41fc90cf1a864554435868b104d350e0f4807500ee04ac7a88151029e433c0fc83fb1fe608147c886bb104e24940ca90c122f1209e7f981e908763f8c1028f910d7607e41fd86550b820f8c49c419582563d4409d8ef90122047c8d28fef03d20fe41fb8ff31a86351c4928929125624bc41292192172221c0ca925f049e09441b182c1031e209c06c888b015a02ac38f828288ff1ef42b941e9a3a611fc74581e902ba3d440b48ff10a1a4a847eb838b1fe618ac034889d0d164a5c10290c31f214a7604881230209474e0f4847f1d1605a47f8815d1ea214340a68ff322aa21a443590b70c56100c1c58013071a3f5c7f190cf0086113c0fc91d2a52b034406a8022a37f424403d50bf90d2211c03d447f83d2053494a90bf1fe618ac23f8fd70716237c436915510fa2354421929700d208147c8821b237d4a5e0fc8068a2ab047c095813b1ea2455477c50bf8a16141c7a881611fe111fe2138ff30c564a540f4814d21ca4a848678ef9023e04ac0fc8f510a16024408288690806004c006847f0436432c7c8447f8102422c0f8445982860b8e214806e83d33fcc171929508b20e2c85f840503d23a2c92980871f22005c6688f510c5607f423f527381f616c40c44647892a00a4433908f21b623ec93b86470a7d192624a80290c96192429f886324ed215690a927683d342fc204845907163fcc94a82e30c5607a4705929d252e4a9c7c8821b24e648bc0f882df001604647a8850b10aa235444d8ef9108624940778081256e06240a98ff70b423fc242ac38b005212540918854a4e7430485b8925113a4adc93948558a16024446f889b10aa23ec056925f23894aae00b805ea52f3fcc31590bf081211641c5929505c6047c095813b00ce3d4477c92970a16024424a886d1136455c47d8ff10a7e24fc3bc8ff683d33fcc3158459252a07a495592a71f214aae01681fd25554aee45e850b113542fe7f9862b08b20e2c94a90e500d63be409580291ea2142c44d88bd105b172493b41e9804e) (q (ReplayFast.packedGroup 6 0x50fe21a845e963f054c92a4b17962e2c7c1ce8b26977f11240434bbd8e221d1a5ddc56f06c21f325dcc7350592031444b4b8f8d821af47cd4b8b95f62c3c1798b088c3318645c7860117152ede5db8bc317760bcc5df4bb7976e2ef417d8bb8976f0bdc1828bb6a87b0f64013804ea87710d403e541fa83e508470c5439828a1e642a7543791c21182a1ac8bd074147ce8479091087e47caa19c5c907ae0e8aa18d215020950be0e4802520fa48f691e90aaa85b17a41e3542b8d761b1c80e54298e821cfc34f4079805a01e2a13c8330dd550962ae890ca84700d421d8080a8430f6c1ea900ca83f0f5c1e883dd1c2d319e80d81531d312e8e21a846097134594230460f8c1e2e2230cc61b0c0a319a301c6030c3218745d1541d885e1182a0dc4351cf1506620b840f282f1d0439f8694a82b00d40168df8a82700b4028541187ba00b49d34d43804e350a9aac25110a245f49aa53ab87b24eaaa07c0910242503695f9335a11a455a631ccd92132361a5d2c0c3017a09e499a460f98c62e9430e860f173d2e966318ba50c2e3222631c6190c3e184c5ce4b899712318c630861518d1318e308861b18c52e265c68b8f0c1a2e22a05c6c7128d502621b8ec2877b133c1de8502a80f111c367846ca80b18a4219889aa8071b042315401829a15d29ffc03d22814ff647193fba2a23fca9f8c59927e14fe6283843111a94fde26a83c2a7eb10d492a4555806a0ee22a7c54f081215529f9c35d04694fc6262847e81ab0354066805ea7df017c03081b701d54fb6224846ea76b1ec42b54959811615e44ac93b50a954fae0a5820900dd4fa601a83b6a7cf147c0b08574a7cb0f944a853e38122142c9f0d269015e0bec29f53df8f0214fa94ec50b25394f76431853e915f22bc48253db8b620dfc0c853d990da24129ebc16b031d4f5617088df10fa07ca078c0f1070206429e9c3a127a3218c29d53cf82ba49129e6c62b03e94f2e01783b6a79345941d05299a532482297ac42b25e9246622a920890b344240d347b590c22462373c0c7057a038442b885921e6222c25d86e705091d8e3b1876508310d2e1a587b4a78f08c40b3808aa78b08740f953c38a0e22729e0c3cb08bd4efe21481430a994ef620e85a908e54eee021844f01114ee638b82c3060a451a9dbc03d0786137402f53b58ffa0d7c3468238a2431c4407091210e8d4ece34387cca763106c1d753af865e02d29d6c341116f1fac1628747116e0daa9d5d07d228a436c1fd88e508c14ea63608944a74f10d423093a591d601f29d1c7610f95472628391c8a673054c286933900f54e8628984510831463e079918ea73f10cc3568460a6c30e349b0539d91d642629cdc58108b94e660178f510d5a4e5e9ae8944a72b0814038539386c21f3a92ec15d24b94e4622e852b0ca54dee095937aa71f15342aa85050eea4e3644d89250cad4dd69ba81a8a5ef4bdc92e538b8a520e829c4c169031d4e1e09785190a994e1620b854ca707164c23f5381829201c29bfc4b509494df69af845e81db03f407682b8a6f705840c4447f88a211fa8dfd1bf106d4de620190b90a714dde094816124b94dd60c98014a6e7114c0b48086a6e305840c6536f870a06429b6c38504dd19ae872866aa6d746fc47048eb909623aa9b4c50b26cf226c470466b8cd6432c7c7466b8cd6432c6fa53619ea218a498f535f907e23aa335d3610cd600948658ee28cd70fd41e4807526be344468993631f2e4b0c2ec8211023e04ac0a183b11e763e4c247863b0a1619ac33786a10eea251c8a9853ea6c718ac9b153658f7a15da9b1c6b9005e10bc9b1535f840a4d7a9b1c94711c62384472915f119220ec32a9347a68e0ee29b0c3f503f2433a9afd0cf07e94d3621a934ca6bb2334472535ba2fe01049a453598caa3c544a35357a2be19529aac8e908c14d4e35c894711c6457c84f535191964d3e28588d495870244561534d885e10c42198feb1f1e3a247f3934b82d2494a579c16915e54d26929822d22ea0e040ea8266a68f17fc8555345a12221fa9a1c21b21224304858934180164c4298ac39526294cfe31590a58716172435d90a4a67b42dc4248078a67707f421d90aea673212c46f51ab82de46aa99bc1d903a241dc99ac093057149be937889ca66318ac99853339a8a0422998c6bb22894cbe3ba866e85d71d9c175532d895e02fa07bc0f723854c9e31588df10da21f4993532b884e0542970c1fd25c14a4621c9290a65320fc028417182e2021a993d30902094c9631581fd26474ab432a49638a3a1062483c90712c61ed2990c035087601ea98fc8cd11ad4c768a8907ca3f3009c1d0804f091e47e22c7c5130292163a8ffd1ff034a15ea973c4af25cd4c6e8d6835d24114c662839317a4ae23ea98ac44d240d4c4e10f807ea62318ac0fe81f0a61f086c986c62b03e12546227803d21a225441e1530b807a0e541f58916a613003c0f850b1888242c2983c429026e01aa982c21f213221144668f50a607088c84c5301856a08d297ed2fd01594bfe2a8854d0e561d8c38552fd8012013a97dc76d06b61f2297cc14d24a94bde1ac811a9fe700a47f952f5841601b2979d0b908054bc641b92ef91923d42976c84322be4282975c93b10914ba625392e787c60eb2850c62921414b9631d85cea4e3423c93852e3887a) (ReplayFast.packedGroup 6 0x40aca329012a95700bc1e994aaa99f113c02191990786053425c8568a99b10849db54aba9562512a65c8110321532610d824ea97705047ee4c7780a61b7a4a8cd7307d62542029d4bb00a6407463b94c8a563112c9584ad195a201f2a64c3dd1c3d31dea5d83c918ed531e01e8060a98b0f4480954c389720f1aa60c0351ea152fe9dd83f4a4db0b84318926ca97b142ca4e54bba93e3f74029901d0d424a9c095814302763d8c8128f0b294a238c230948d128e10d4815901328ca3a7aa52c50b01222194a4e54a3a2a614f29b3d013206246fe11693baa33b4d9c22e4c91a37e013a624c20508b12c9e09d92a680a716bc02994bb1c3e1b4c81886db20661a84593901307aa10e42f194a5119e24ec318867b0f5e1ec4815844508de3124204919d1d3d2c9e221805329452b46424893b0cfd188600c8c9121a1014ea5d8e1f0da640c435083c907ce404c21c85e3294a233c49d94c100a61b4c36d903308d618841f390312026178c3ee8ad10c2a2ca4a5a8b268c431b4c81886210bc652f2a52c43912b11886a5d8e1f0c423a7c1e486d307ce3126818844120262564468884b1f21188623583c90da640c436d903300a61a84a5f9087294a00640158041202617d47a88439119e24ec41586210b8206ac0d4910904c63124a60c6310cf552fe1e494bb1c3e1b4c81886a1042a18c493194bd87ce404a931c43924c62562a5dc3f318ef014c92d4c4998921f9463b493d90fa24f2a5cc5df0bc6404ca5bc44307d200f486854b58b7217baa58c5af29471084237405380a64074130908899f3110c67c405380a6075c70f405384ca096c0e286a129623a7c9dd9013071a10bc1e9802f00a6118447188e111ca232446e883b12b2177ca51857f296a061c0a6816902ba40ac7b1850d11aa15ac7a886270f5e40c422a869ea96b4eec80983d301b20152a51cd731aea06440c682d9039e45d2029c25b29623a7c9dd9013005e0f4c217826504c20714350811f08b20504095813b204a3f747b18f0b05c249a4012886710d220ec473805308ba03642bf94a3271240aaa59c0d90afe063aa58c26100d20714350813b1e160094a57c3dd295b10d4016846129574d7c02854a9a61640aaa53c037210d52960219086a5e300bc1ea92f12155528e2c08583203a1b6c81954a18efa0c3a1fec3fd00220ffca4e82e110d642dc0fa549f82820824034549d85c20494084549b828201a2a4cc28d034d525e0eb826ea92b175c2e8870aa74b00b421a821b274a118a49bc0870112053410a8936a92705ec8cc549182d2131404683c70aee0854a47c5df0f5e1a02a46c5810862118aa45c46105ce1192a44c433086240b29a3c02711c623844729151119220ec9a383a2a90f10cc3538462a18b10ec8625485883e1e842d481450cde15442eb85d102e5520e2d79228a90325943db547f87ae2e265c49432a52700d484888c9252601f2a3ec62b03fe0b84201889d10d242dc084800f279951ee14082df0eea0ceaa3cc42b042601baa27c42121954ede2cb944ea5730fcc22193b7122d46a621392b8820f423c860810703de05348d4547783fa1b043158463220f3c5432a50e7804e0f641d050c59192424401a93e900f63ce625c94009e1b110c2d18cf987ce11ba4acc02f07710eae67c91071e460eac2d4841d085a0f9c78c843b086e397479884730a2605a44ac4cf9a20e3c8c1d5842d233533de1d088630a7113e6043818f007e01048c443ab89f20eac78c84371e6210ec72e91071e4610b467b8cf90b2e11bc23983c907e60fb43508f0d02d2021c04580190082085479c822904ba03b40c74f399bba009c77881c9215620e441e915122fa0e8c12782530b8207e41b181a921ce063a62dc8c50d16194a27cc3ab1e3210dc798843b1cba441c791842d19ee33e4204859702d215d4043808b0af2131c020835f01da0ae40c7838104690eae8838f2319ee13e4798843f1cba0eac1f48950898716b423a43ab89f23cc421f8e5d0086441c791842d075610841f383c309a211ba1d5c3ab1bb90ef684e93b8875713e4798843f1cba010c21691071e460f9c8688089077a3c3420d90c507550ef667b84f91e6210fc72e9199085a010c044835d220e3c8c1f383c3099233e486881c30572130c7959477083e3cd41de84db0e9a3ce486285830b920f6c62d43bda20e3c8c67b8cf90b5e03b41de5477a20e3c8ca3ac42d28e716bc237547188360f841d6491788420fa423744f9872a441c791842d19ee33e426283e7122e0f0402384f90be21c143789471083612daa38c7050de216e41d784b689f30f9c1ca8917098a165c27c84fb05ba01140b5857528df1024237546d872a0f8c48b546b808651a61ca8916a8cf07541375107885e3c6421a8e5d08ae10c4883946582d24662883cf1f08663cc214cc2bd220d039e064890c81bf039c14c80dea59b0afc3a34045808a4b32a31c4270759518615a81dca8bf110c22284cea8bb00b421a937da6fa013a27cc3e7098a13e2a2dc6a108c5126623d8498a8b3239c22f523b872a48eaa2bc5b512595156021844f0785502621d9408a8a71b0c23251e7a2fa479aa28c3d908bd513e222846ea89b10cc35a8460929b2534143544b88460ec2a20c4352881512628c85a7277d511e00e81aaa88b10ec9f45443843e093aa20c3d708c1))) (q (ReplayFast.packedGroup 6 0x548621986a708c1547e3699094a6ef0e34283843711354ad61f683aca3a715bc3e54ff587aa4d8231dc5d923a64b9495a863b1fda00bc212804b1c163c0c0128051039219ac7fa52938a3e4dda8e9c63b1fda4ad401788371192474c7a8900aa3a74ad431d8fed25ca01d42178837119225642ef883b11ca18dc8e98fff08be25142c086a1200a114494986991d2a08b43638f9aaa3b42446a052e587da497a95ac63b07aa3fb231dd1d31ffe547403a863b085a112c80285812a3e18ec2278e95089a402c47090911a8e3fc47cd463baa3a01d41ee91d31ffe547403a92e5084a0e4c6ae8d5907c60eb4247863b256a10642e78505200a516629d843121725162972c4251aba35642c0900507c64b941d6551f87ba117aa8ec3e124bd3fbe2128feea5d3108c974551baa2a3a52a8cc8bd118e436c848883f11ca01f4028824708c1545e2149386aa2b544ca8a8e14aa27475c03a951307924a847f083cb27fe3fb2a8ad1d700ea0f74a89d51123ae3fdaa88d2a71f3654449619008aa23086c21a8b8f08c24e9c471800b10ee4c42a87c129231d54367f980e0a7d30f3c9f4550b887e01ea849c21b21263502994d329118d54262228472aa0f42fc94e55058b5e11d2a81c50725c554061e483e11ea23fb28a7c38b229d53fe1e88f50a9fb0f547a854fb8d72251aa7ccf9b023e10847f694d502563c0c7ac8091276e401410d8c76a493087c63b4067806e491403394a68d3b0f3495c8fec8d2f024463b431b86364922208c69d08221a5a999c2e10c624cca940c09502291a4e1ca80472501131e26385748d1f1a3c3498418a9ef157c0734bbd85922ef2a7ac0d702e953ce2d78472a9e313bc05d42858e320a12a77c14529c153b63fb92cd8e264b32a75c7d929d31d4c3db54e786ae0bbaa72ce9502a6401245ac3570d350dae1a1888b116a0daaa71d0c1211e07cc0f78401001e0422568c44115a122de38788b6a9c31e642a854c58eba1eda019c0310066225aa5cc6c708c10b461688294a95310ec94953ef8e6602e488e529b9e2a195a0f1c1e303ce4a6a8c6c00d00f944ae86d88d6a1f7261c01150b385ae20148954b2982ba04ac668806b002e46324a8c3e708e91a065958b3309e217ec59c406786ba4fba029c95100ce387c0298fa50d4252a4216844708921114221846720623a7c8159013043e42cc01a8849108a24ec46694b90d020eec2ae8ae921f62ca2a58c7c102d615e2a54c95100ce387c1f994b096631ec459887cd06aa0d84a41549d8e461d3a939c84b121d31de0a99157211a508a44fc50b05c2527444f93c492a340744a891a518ed25460338e1f086a10bc74f89512025491e10d939c98ef40940298c770dca3d8c0338e1f298a40740298fa50d4235cc6ba94a911c623a4432917d0b6203ec923818f0322053409d929d1e15491e1b1838306ee09540e285b698ef40940338e1f00a604ac63b92730dc931de0338e1f18ee537c74f901d00a63e94350814d02c240aca46924711c1537e0ae85d4a98b014c7d281f903f6526c7ee54a98d4252a4a628460a73b4e744a354dd849e0b0412854a980ce387c350948d2951536609b8070a9a71e7c38554378086008a901c0d92405132626485ed057102ae098806a80cf02ac7b1812b23ae019a199cd47043e0cca033c0671d3e00b40298fa5203a10d46a094d300ce3a7ca1b901ca9af46bc6a05437886a1a848d7d091286d02ae0338e9f0d4202ac80e8435235e4244470846129a70f7480e51af80ce3a7c055901d086a014c83c8fa48157014c7d280671d3e02ac7ee94d31e160484012802d0842535c6a38b1f206240ac36784470b3e40cc237836503920f240289089107a07e48be91aea9af0244012802d10862114432883b22ae40ac222859f238211baa69d4d529a52c7e21f8b1ea9a7019c74f80531f4a534c016901d086a3502a69c0671d3e1a8484888e129aa407421a94da815702ac812814b8852052c55e53a584364d166a08333a68a093a140c5a7032102ae0338e9f00a63e9435081410156475c9d240ab8282535c2bf94d906fe019c74f94d300a63e940a0802d29ba03640798f0b1a82048c04880251086213c43280ab24d20a0416f820d06655376a6986a10316053492a909111c2536e1ee8460a9b3050481991d7203a161c0338e9f00a63e9435093a5a74a4072a6bd1d72039535621090e4a9a7110421a90310d9e4072a68c20d00d9019ea68811f00ce014c7d286a1028604ec0958141292640947858f631fba404c285809129a601b40fc82e1293a21ac43490b7115a239c9e294a1206240cc36789452039534ea6881411fba04ec7858143204a1a8421094d2a9a3019c8eb94d0820f142c170949d001e041aa68c0530b621b92a5dc4150d3d2af6106807080cf53540338069157a52ea92ec04104692af6a6a8421203a019c0348429204a1a8409d94d11e15019e2149025084240742048405041a019c7ee925d1ec60b840928ab9157a249c876858106b215e4815525d918240ac2c08abd024e497478554d580a63e94350806d00d607e4106811f1fba4694872812b204a3c2c7b1850b01220b84a4e886b216e22b49e29031294240cc36794d3a9a24072a50c36529414f1631893c4a35f014c7d286a1235d534608f812b1ec6142c04882e1021221a4473948d128a) (q (ReplayFast.packedGroup 6 0x4a72aa9c433086241a2aa8c433085e38b2aa7c56f0ae213f2aa6c4330d5a1172aa5c439279555260179346aa8f10c4aa2c50d11354b8e283863125c5550e219842f2089550628585071eed54fe13f827b023554f61e58460a9730f5ca5c553b879650723d6c12f02ba2eac3d6553983b20172a9bc3c92a6b16bc9f645218a461482a99c3a122cb45942325531879251a2a97c8e3291954b62298169011554ae01081a69d1745d474555298e86035c15c51f7887a47daa92d37711c1546e1d194b1a2ca4ad21b5c7d706d549b6092926ca67310fc99c431180520c42857c1fd215d4a960fe92a4913f07ec44f5121859244829d6c70f27594e661ee9398a3ff47fc5a0533b806a4cea9e1c4312785191e20086468c93100432451eb8d5247aa9f4c43b27d1473e21091cea8431684a5843fd80260ff2998c1fd266118661ee94208c07180c30c522f83fa48ba93bc02924ed084e21582128a87106c2a154eb868653aa2aac43b0aa953161a394c4922f110c48b542d889a50b2a1cc5ab28714fae21493eaa7df108403753c788aa4f1a246c51b0919163e214858ea4f3058493c5269824649a2840d08107454e062149380a75f0c849f74b41884e0ec259fc72d275d2c5659f8b150fd62d02a88d51108c151063639440aa2b0f24a26523b8a3248eaa89c3cd1ea154468b283a2aa0311142cf86d8a9f314640978550a227146488954e5a16e4f32a3fc6a90cf94d061eb939e8a5b14b4329531b8a0e15a2982c5832769481e094815f25020d3c0c551c3851a030a8e0c0ef24f944ce8998694a28322f41d150f588860fa48cd49018b722402802c3eb21e93ffe35c947e9fef161c2314fed827601a27f0c3ef27613e6e21783d312b1168e20e85a327d93c368b2845c9e07058428f812d022d084e109806c9d2b10747864e158b2211ca6aec0352609356692293f3294d1a7607791c303b24ada250c69d094238546ac83f31fed356634e84a11c2a356421790049ab33e6c47191510d3a0f242508e151aba35648d28fff1fda3f847f98f0301de439409d8405080e544c0348e95006e470c98d93369fdb1a7425083f11c293e6e34e83c908c23fb47cd92f5240d3fb61e494b89eb3110c1e1469d9ab2357434e8ff7094238548eb80671d2a4ae484480fb0b5e019423a826129f11a7634e91c11eb2128470a8d5d1ab2450474a8fed029a53942cd80fb031e019402f82d323ba472c7cd835104362b9a8a0c4a11c2a402601b91409fdb128470a869d086a4ffc7f68035268201ec7cd909125ea238480486b908c14d0621a869d006a01ec84888e129711a7634e8075094238541e883d71fda06547f0469d89423854210869d1fc2518c256849d01f616bc032805f08de1d3c997c03928be14028e0c12b2381480e2f1822317cd4706594951aa017238484888e310ee086c9a08d40a00b0fac7f64757a522238a250c4a121c64022322c1432585128625091a51ffd12863228e95265e12847f08d5d1ab21d5c24784951e06439409d80f3080a06240c880c3017a058c0b382cb002e487c1c347578c8a3a5499784a11fc2470403a83d9004e439c46390db107e23943ab92b5200a05a49b9920303111d5e8e0807509423f8487390db11ca22f484786451d2a0e2c08f812b02761d5c7ac8f030b02142c94e9005280a0534a32900b1fda494c9d48f9a8c8b12847f091c100ea0f641c584352a22047c0a1812b02763ffc7ac8f030a163fcc24a88bd1186436c44d90b911ca14fc3228460a65f12847f091c100ea0f642bf932f1d2a544408f814302763ffc78184950ead4cbe2bf84a11fc2470403a83d9004e4cbc8cc8fed085e117c47191510b920e8a997c57f09423f848e0807507b20e2c0b4815d200a3d64218850d08be4ca68d988e2a38316bc997842108de47040179328a3831084997846f09423f84013907d118e20fc8e0944f1f354cbe2508fe1071610b42248447088a3a548059005005a5454314812b26723d6236cc41f0db14ca61f38feca5974a3423052b58862160422f52078d7240228f4c169031146ae1cb91e8a2ef0f6c0e4932920f904de09b91d69ab710a40a480950a324b2c9454d57805647e2458c53d0c4e4cba3c2c2110cdd1d5e1ec90e71186436c85c88e522ed18ee09891aa8a57441c4a244a1a53e128403a863b20122e3c29586e50d030f7458d452b87c60f24867863b2012128403a842700963fb4017842f240e3e6c9d488e311c2457c4648959076e01d48048b8f1fda10bc1c681f91aae356c315889b0caa195c3ab847d0b821c542da88b112ba1e1429586e50d01481e11f866a8943109c25090cb1f35150e22183e108e1128625083ed1271128621392b50b82540474a90cf03f2475c08f9207088e07242a184270c7640246ae8d59091e0ea439793ed0afe12847ff95271102093c10a817b0115540690384470392150c213863b201235746ac90cf254207e408f95251fda0f84a38893908de123c39785c10afe12847ff952711025402a93c88522be14ec2008654aa4b07242a1863b20125494855883d22fa5402a92c427004a4394781550183fa5322903c1c90a8618ec804900b240e21fc10e81fd049d481e11f863b0dba402c21390911192351c74a844908e20f84a80802f1fd9150e31d86bb201112861c984a10a86481aa91c04328d9) (ReplayFast.packedGroup 6 0x38ac72394650d6a390c8d296251c79589e1c592bd234a402436383eb2092410c8279625a73631d697188e081d730c40758c752c4a565c9dd562580ae587e106949a98eb46945948c3101d656f4360838b18ea58ccb1a8e3a98eb30c407595bd234a2ca42ab963081d71bf49e3845501d632dc65d8e2b2c3e3a2c07691991c860a948d2814d02ba10c471e86c71bde1604283939b242a238c4708ddb10ca2374a678c750516589a075d62501d558ee2859576ac731b041c58e451bda38ec314821d0a1656ec0fe92a3117a2384abb800508ba14c41d056378e861cfc2bb51ad8dfa4f1c22a827905963a2a618d1a5186246b4360842f07162ca4b189633ac1e58ae1c5962b1bd558c636096332c6258d61c595552c39449e8669126ac6738ecb18d5972a5946b6ade91acac5f0804b16c7810cb546b659491a5257a1b04217838b235a583cb1695bf1f0158b6360842f071658ae286961ca35b46b4b14d6290a1656fc7c25629871658762e49324a35b56fc8344daf833e030a63ac13b197632dcab99241191e3842618cc3107660e6c63a83f50d8e36bc36f8b1a9b5f32ec65b8455278e1bf474582a5234a38f49cd88e310ca45447f98ddb027656cc59492411c2237bc647c08f297931d6b1286df076600dc07d805d2c4a42f436391a5235a1cfc6d58da30bc6160463a8c8f0b621ec46d751ad806e1b1c1d990bd2c522ca48d291ad2c3958a68c28da90bc62a62b0ec38b1f123dfc2838757273546b636391a5006e10bc1c5850d2c3a4e6c47191511fe603e40e89175235a1014206806b00da4394a68811f20ee3cd477f808f160558761c5906d0bc65872b13c2d32c09589601b91a5165217540a6918708aa1b1cb118da31a1e4e6c90a88e311c233d4432813b2b6601a46a881f9020d461e6868da1230e48548728cf0ac4717540b193c7006e03ecb10d5a100b9581609d9604ac3f469471e859b02d232ec65b8455278e1bf474580ed02e2063c0c4918906f204ac72487a91c2243b46f78c378b0e1df41708c36986310bc1d9839b18621b1c36f961f1c860fd472393730bc601042fa8c64ac3f0e2c95e91a520ce41c459485e31f06142cb0ec21d1b4f18c49374c31873611549e386fd01d632dc65d8e4307ea03b40b4859b02e21b1c0c4818f025605048c48def1c2243b437282e1186103ae37e93c7073600dc95e85d51b4e36940b180ea8d23010c3485127a24e063ab0dc50708620e2cb06550d8b0e119247cc8f910c25432b0cc13f0179585e079813d238558563c081250a791a4626281690b3615dc1e386910119584e0fc8656ac2318c4aa2560f8a0e5836994939aac1710c42839329256958269948460a73710c49cd5607871646caa9cc801047103e607c9538851304f41bc82892c0b064427280c2ac073c5432d56018a1651f2affc351070d57f639e8500abf70d4411a55f98746437432c5573828e0a34ab995f7803a02eaafac6290872226aaf9c62908722352af8c4930922429aaf7c28d028e030c06080d9003a01540e29572abdb08043c09576abd70d543e655e98a1646ca246c49f0919579e7e095451e85579625c93caabc7436c4729450820f049408355e1917a41f2aefc1ff2bbb1ae49d555db804e3ffa983c8e111c64fe4aa28dfd260e3782aecc76f05d9575e2f683c6abab048490b448d812e123296acceb19d24b5476c55d3833216faae2c42f2b89475631591d4ab2b130423f52d38d8256528d0c3652341126623d92d30931574601490a4ab9f18a432b55cd8f861dcaae5c20d028e0a34ae4c0c1003a06b204fc09f10494b7e09892deab8f10bc7ff55c5805e571298ed31d11c557169a3894490371eac40d55c39ef64174ae0c50d28f956fe10e958eab7b565c48c40ebab4203aaac7c6bb2b1d03d607a923e86570cac0d555978d76565aabdc5c9005255ec1d155bb8a165012980c2b1260156e68609310966717245994b038a1a4cca081cb03020556de13c827d035556d621784311f5d56ce10695a8ab6300a47ff55af80521254a9955ad886610bc8274b078f7a2c1a8bdc46122f6093aad5c5810a7556a60a3806881d7017407595a784f209f437a87070bba06aaad2c42f2b47178cab355a183b2074415c559f8c56551219cc363067156762e081f92101566e2e0957cab33033415c4be9843a2fa2acbc2152b1d5656ac68460ab1f172431581fd2b1e001484055938a160494a3e5591a9c62492ac7d2e11ee64c42ac6cf1525c1562e247839eaacf18c4ab355898ae22072ac3c01d034d555e2279556ab0b08048ed5583841a01d25d5c45302de2eac08e558187b638d2abfc3db1bf555f60fe909eaaf7231434592e0aaf30f346be44dd8afa13742bc467f843a19faabbc6290d524e328d0c2010d7e1dec8d08656aae355c432d4d5b8956052c6ad55759bf60f3c7d554d988525362ab9c20d293155c612a956fa2be2202099c095026602eaab6c519023155ae2d29560aad34bfc20c53f3a3324fcc9dd5567843a19f2ab2c3cd07b63892940c131250148ee214923a8f3f55842a6879f02e5558eab0879302e555862a8854f095205caaafc03723095576114808b06a609aa0b8c03f02e1556e1ca83f51301487e020921eaab3010c8cc8163243d555e3a0874300860f1a9e8c49527a23fcaaaac50b0a0e37b290acff3242a))))) (q (q (q (ReplayFast.packedGroup 6 0xdc20284551c6a43948308f21123e48547f9855f235946d607591a520aa2ca47bc8fbb071605340b4921520b63c8409d806903f246d4830843d2372085428595b300ea227c318800f254546e687284050276058c0b38d991b2e022400b8041248146d60758b291ef2469482a814d242a3c8409d806903f203cc0b181671b32365c37e9175236a085404180f91c6a009cad9828b00ea030c09282e1091e538ca1a51b58dfa4394202813b1b32365c0448017248146b60f4954aa3171aa43148ff321ba56128c3c02720fa072491e40eb87ae03aa618c62924dd1d5e6c593d92539193e314867c868f462c32d40eb81d630c43ab864f165230c43ab83470716461c8d686a7086646d422e857f23723d14add850b117a439c7f985331dda51f4ad98f94a37318ac229816926e654b4020823506be15e4204806d03f245128dac38b11c623848a895bb1fe63d1476781690b36489a8d6cf491f96142c0b494650b364dcca968fb3008210bc11a91b306be232caf28576a30f46945948fc11f8a3d0c22981690b364dcca968433008208d41af83510af20634282811f028251f47c94c31a6621d5a43dc4e3031d1d5e1a3875710f5247e7f988631b15241e0a6919890f73f3c219838b0c6221ec7e486ad07162ca48d28f471f86551c470939a90f73f3c3188169234a51942cd93732a5a3f0c7d88041165208d47a3835f0a1615dc46b84b9119a552a3aec4ed03211d5e1a38b29234a1d5c36384310716118447088dd0eba1604483804310f5241e218846111c20e2c97195c5209d21ee227919927764fcc0a681c329864c6a3aed06d2c223dfa3abc347004e0e2c8d28b290eae1b1c3ae47578eae419a3aec16928ca166c9b9952d2b5a00ac020823508c20d44472818f107646e23abd0711f0610cca26863126d10d1e43d891f068e193e35c91a51652586c8c345c5827644821a3c347007e1bf49e385c51a5a34ac076864f0d7a3f3461b814d1861193e1a380432b6a00fc37e93c7234a3f045948f450a1634b469580ed071630c48d9814d11c630dc22e85871f99171635c81690b3658dc9e386fd165246941a3803f0b8a010c00c80270c561d5c68e842f0c9d1d5e2cd81690dfa4f1c22a80ed1d16063c86691ad035656740d3464f8c560e2c83e85c9118a22f486d868b113623949c845c59a52349c7a180ed186e06247e3814121da3e4c3d482e10ef62c2a1a3c6fd278e1154338802726e6021c044814d02c6085461891b5068e586a2b5c13b03210d1e35e85070b0210c41c5862b0eae46cc9e1889b0926124448490b7117a15ac1d187370b8a193c95181f304ea0d1c3ae8906a36b4694594918787163d0c31595472bc130c68d28b291a5a34ac7e08f4501da48543158eed027601a40fc91450d7a3f342d891890321247e998887b8dfa4f1c22a838b1652469443d8d351a623f0c7a380ed1d16142c48f8fc90862160461888bd1186436c84788c911ba226c85c88e50c4e11743508d8b1dde04ec034912103f205342b587af0d2a177c7cd8fb1299e0a240838f96a243021c00b80bb0596061a6c5c50b092a048c29d4c378b6246d2618c6fd08aa34c49e38d351d1646947e190e71fe6123c9258eee923f1bf422a8d31278e34d474580ed1e8e3f0c0b4859b031e0e0c1bc8fd10f523e5c8768c3690f71b1c59480270716571443d891f186210c42c0939b2a6656bc47088e5091e237441d8d8b002e00ac021804f1e2e036409d80bc9b17123c28391a516521154043814d230e4c6c6c584b908aa021c0a6856b01121bf49e39557299e0f1c076868916562acc0be84f1018e2c3c59c87df2241362e37e93c71b163c5c0769175249704ec8f4c28b018530c69e38f83209246640a692151e5e04ecad990ed200204941708ab8923f1bf49e3845502d251942cd952d1b0e362c10a8e8b01da063c1b1837926aa07ec7f4487ba34a2ca47bf904328ca46649dd9067029a08540e484310a1a118447188e911ca219446a917d1076093c02881e724951d5e1c5862b2366226c9bc88e3117a1174326839e8c473c5422e40eb81d621ec3ab86232c4e380c353838b165246946f08dfd2b7622f44708ff308ba4e6c6e6857f1bfe03cc09d91e88c4703ac3ab887b006e4af407d91a51652402402e83eb038a56d435c838b0c56247cb078faf0d720e2c7a28fcb2b76188a48fc38b1f5a3f14af386238b92178c48f86228eaf21ec1c58e011f9e4af48d28fc920123f0c2c0850707d655343ab8fb090f721ec61891a51bfa4f1c37e8c31165237842858c9f194203b41c5862b29be37fc2188581260e5892a6fc16928ca166c0c48df9023e0504217947d1be930c69e38037257a03ec8d285d5201201740b183eb2b6a30c4a6f96298b02141cb0388e32c4b1ae422e54df9a52349cad04c31a57a34b4695962290f7380469a8d31006e03ec8d285d529be4adc804805d1f8605347a382d3059a4854b028eee81d730c4075887b2c49589e21984312aa25194722560d8c5607f4852487b90f61b041c58b29234a589cb1495552c5610c4b06562bac7210cc72256298d8238ecaa9962aac4f4694594816928ca166c9b9952d2aa238b47138de7008208d428581fd06a255dc0c687810282382243dd2bd234a2ca480483eb10f61b041c596272c1e56fc8225627ac524102b12c38b2c4e) (q (ReplayFast.packedGroup 6 0x4a3e0fc938882e3114c0b842318c6208c26d5c4e900c936a66d48dab057131a607d85b1251d217e3a184fc8f1f24ec33d46f78f1e534a251c6f710bd025e25180970179319614695c88c07180c6348c650c122e32965c843108a42448a8883b11c24b2c1d1516b827a45aab21c513227d59060ea81cf057157261d183a10b82123cae4563f87e62c62a59cff3118642e44298495242a02446c5814d296602b27acc03d07d23d629e0c42f27811b662d786d8ac7b077c00a563987e611d2b1ac74f0a0558ce17083f8aa9b11142c8954c87f30fe41fd921cac631df48e4562b88663b1294bc0ef252d15063be8540a0e716448395627812a04a405d5625887610fc7f35165a2ca0e8a84dc02d282610d45d1807d038a426a9dac4410a1a054c9da561b8f7a1282802c03d200958161aa869aa117422c0f94227844e58121bec37d04dd586613c827d034d58460a69320a98f0fa4a63560f87e64edab02c22b057157de84c86750aa9385620e8e14abcf166423f4b2d8f5e2c343ef87e516595796af2903f079e38e2af2c3cb07b238baabcc3d72af1206e37686f70e7e206a9c4c6290b921a8c8404229aa5a08a42cd81692c6e4dcc020845301da3a2c1c09388ab8b161422e55c382c244faadfc22323ed56f621f889aaa971de4aa555b587b638e2ad7d109035556b600c805eab3f00f4590559d8806565e85c853ea5774aec7f9516b8b5e45aaac8c5a9083a1542ac1c6290d46194a648c02d1921104639f8410ab03141c29c557f8da6111ca795499851a5262abac4010a7155b63bd8b3aa93357dca4c554d8a264312aa5c6a52b9d54ce247927c8f7f238c8af93de89931cf439f8820808b1134411881f0e9a1efc02283c309924342a6fc04528d1530e16f811489871b6c26154358c521a8c8a254318e9a0ae29efc6290d4e195a9ecc6290d4e19529e4d3c908c123f647e920d103d4f0e31595f8a723053489f5369881a101c239513b895244ea9b2c7370e7219ea099c28d0265355e00b8d569df3071477c535585c2538a983c6290d4642ea097c12f2ad94bc624a850727bd04b61bf812d031549be2d384ab0a9d492e07984ab2c31027e04f804ea48310dcaa2523d83924bc28e1c3990332008a8dcc59926c9462e1e6903ca29f070c2fa464f8866193a895c0f32385448617b825087d70fac80448ab886241c234ec6b9229d03ae3568fce8107020c1e480eb20121a744558da72ae922ae34e80830792402459480eb115637a41e78da71ed10c462858310915722ac34e808307924024075838b234a44841e78da72c3e44aa6d3c0431b4d44ae03a903700ae564a890ce371c6218a435481fd043a587c03a82e1024a5644ac24da7889e43449dd81c327e522ae04183c9201203acac0469d81060f248048b2901d622ac34e957e91570f6c6f4469d81d6020c1e490092b021bf49e3845507164694b0f80751b4e46640438017007e1a7428581251155369eac0838b029a05a41ed8075040238cc718850d024a51f492080568b8b002c9864231887a5512042c5950a26248a041c231010602140758b29234a3d047ba85c51ef6587c03a918b1dae4394079813b244e101489081870b6257fc04545c584622ca407580831e82021422a9597011508c6118808323320214075838b2c3e01d42e2850b024a01d44558fbd1f5610e4a3e48ab80ea015ca3e45c5a34a415cadf8fb68517567c45e423181061154043803f002e1bf49e391a523320214075838b2c3e01d434e850b024a1e04315947d0462015c1458d251dd203b42e282b88d3b587c03a8fb71b26364407682b90c560b8461b8da720b23c7409091a081070214075815d01063d040b4815d1eee0e2c8d28f750a0e1a747bd843d2c3e57b403a469d82d205747bb91a51eea141c8d28f751a12342cb0f80750c561e041188ed70d3a4cc46f4423187163fcc09388ab2255020e0b4814d010a03ac8d280830462485428581690716587c03a81250f0246e409d806903f248f47dc8fbd087a51f291ec15d02d205341c5923d11b249069dd821510f148f6abb95c2a3733ba478f8f23040210f4abb423187163edc82990570a1a18a421e889d11be42dc43682311e3a04ecad9806900ea07e48d6c2e1278908c60488105023e0484ac1806881070214075814d0462485414591ad042a142c0b4838b0106555c6928ce71afe3654ad9843703fa01d40929326851709fc91e4083a35a085404180270462142c37e8167029a45d407691b9027656cc1458da7018601d4047848f024a50c41d051b9a42a46e28d6c0830462053490a84550112005c91e91ad0e821cfc673869f247f102c872523d84f23394904c0f3236b04ec05d51ad88aa022400b86fd02ce45d40768da726623ba26d3c13b247d020e118814d242a1bf46d38215010646b4ac78dfaa35b03ec804805d235a46d48ba82cd05a658148dcd58f1dd146d6ac78d24a35b563c6904da78dfa11540b18167241202246578cb11baa005c09d9240846346947db95bd266238c2042c0eb165246947bc90550a1646d48cc8085042a08c4075903b20c210e47dd838b0d5e178c6d3423196523de48d29055010a36646cb845504621bf404380ed1d1600fc61b9063235a15fc48f85c51e4146b60c4814100ea43b43d482e10efa2c2a042d199207654b4042808b20b6) (ReplayFast.packedGroup 6 0x119c03a83d9047e1b1c0e494ad1d1e51ce8718082a307433c70790e51dfa0094a398fe707c624e423380751c1e06841ee9182a8e7119c5898074a6fb10bc1e9937c88cf119c850d0e32001119ea3984a1211207e4b628d4d1a96119c7ed96cb1fc2591c2e08e8f2d1e3f9ca938447200642848b09200aa4f51cc25084671fb65b2cb478fe707de518c2478d4d1a96591c7478fe10b824a8408f96c50d7642240fc8421234a3fe4238846f0d9e15fc801952710864802b47c3ef1fc2110c2a186cf2d1d5b2ea3984a10842383cb6583c907aa3f9c22185ad08dd5b2eb628e0f0392119c7ed908907da245a931c5e3043a498a48bc93903422b3a233c4672d96383a233c467079a4ae47f34467ad9a1724b6286bb28e6128484481f91636245c58c86cf08ce5a3c80192ef1fcd5b36b6583f31c1d245eb658e0f28e6128484481f90842245c7f392ef200645be223916ead974cc4b62547388425b1411f91a51ff21f4436285af21c640043d4877916761b74223846f07ce51cc1f98fe71fb6461c70756c988ea198c49c56c7a26608caa03c5b3280d5b16a278f94ad87174c50856c187da518ab5fc4492d7b106ca39531388824c4ab5dc3ef08dd5ae61f68b948f5b11243d65549879e5522b5bc4351ffe00049d356b58ef21e0425056b3805252caa60d4c120661b147d254c18d761adc7d45261a982498433e4f3988121014a118f39288919f635185e30c5210e433e56b19e7a3e8c0a98e7686570cac0d456af8d1a0d7c3e456ad80320182b55c25b24215aa61a8835d031d5a9664a8c4d192f325464b4c5398a6313464a96a498a71f6c3f187d518a55a9e1ae823a992f1fbc64b4c958fea1f7c64a56a58fb61f4c6274c958fd63252b51c35d2a51310e3e987dd1885096612c82d32bfd5a8607d83f300ca16bc23a825b036e5a848048232ad430d441ae9482ad3f10ec9a2569d8856598ab4dc3ed2d3551ce1f69472a11b054c94e908d26415a6e2578b90ad3317045a05697824e4bc204fc025013d5a56228869f0d321ef437256938b722842b48d09121615a3e01e90d112020182b46c13511815a2e31486a92b095a261708b08a9c70854a7156878d9611ca2dec135157906fe0df85bd0be50a1e15e80a5050d4fde2ec8fe0890b0a340d6410d89d64fda059c0d1021a02cc24256858d7a1282b41c02f085e0f649a394b8aab302241ae8086a9c3113caac448988425422069c48901a602622d2c5a529c15a062248472aa1700b4a85567395aa2b341248ac6a43b21b443e921ca72f4e5c7cd493f882e053449f5671806e0aac154955f046a103404455ab8086113c86854a5827e03cca52553f90ca0412a6bc42721c9529625580c2823b147c13d827f023947be22891eea36b09e413f91b4a41309e413f9208a86f10ac87253e385560a7c0ee932d84fa09e410881a69ae70f64a2688eb1a8d343621a8cf1805a535a631c27d04fe0e54a1b4115a1c6045422b827904fe35cc6868cb71b4a33648d284cd1b42361c1e5932d1a62086c631884322a23fcc678813b21694cb66869661196d36965d680829a1b3434b358d309a1b04546b9802707b2115c13e8279047e020c66c8435005a086c03e8843108a454441d83a3282617040e281aa822b0aac156967300e659c408a8cf11a1a593421392e700913436b388115265a33c208ad6732ce24a7c698821b00e646946d08115196e109c03584cd2cfe05046318d0d1a9e52944214115ace246946d09673253e34c410d843500e60aac156804b005a009403e8843110a213c432964d084e01241f183ad091e045408f812700e208346a7411584f609fc9f196811a1a0454a9f81610a0a56ac6d256818122142c94e9269015a02bc29f853b029a036417d857f0b0e353c0c5837f1b594f8e09581411a1a4f8c6a7567f884e598e095806aa65b03bc996420785560a7cb319681040e0772b39d29f2ce659c466c5673ace659fab40c27d04f217640d5567384fa596c155829f04f21764b39567f9a62596c65b82ab053e09ec594961f1a1a353c17081dd03922b2a08ec1610239536e127917d11d2536ab3ec71906d70dac141567b843a086c66e5679885e421484888e1297159a638386f504fa09e41069668acef0094589c6c7039252aa57fc27b04f22be657c8aff05f62c4ab3ad15f2af959ce0ee81aa98230c1417b8c10ace30844b3152478d8e491ab37c3f1127159b6200853eacd71c1c37a827d04f2081494f96698bba06b2b33c4af28c559861029660accb2384a43566384fa09e42ec81acacc3075cb0c565f8f022c72b2ec7bd0b32207a996c27904fe4cb2266c27d04fe0e542664bab8a3e2eaab2dc0372c99596684794bcacaf0034a025655a11e07fcb19926c909b213494e45bb8b7617c2b27d5bb11c14e261e8964ea5df4e24983800125de2492918c36324611e3e3c788ce832f065c0d45653a7f2238c9cd5651a7b21a2c474939eac9f0eccab283d51c3153f601794fca61b142c7fac02f08723fd20f4c02f2a2607a483e515583fe4e2249ac629087219f4499893510ee23348aa930cac9b0e4c8c2564ba73649b447056498aba19ea59ac5f51669243e436890eac8f0fbc033541da83a4d747a85645879217041d755a9841256a28a0c5c922815726499893522a223341d180011ea1534e1eb83cd2075))) (q (ReplayFast.packedGroup 6 0x3fa609f926e9b2f04546cb4937887a24da7eec44b29213e5e22892849eab083ca424eff804a4bf2748c3db268d38461ee93629aa310e49b04d4f882e4bfa4abc631263e53f20a8c15100ea3e5c0a880751d22255c2d7842127d9255e129900702a201d41f683f307ce3f747088fe9004e48f24a8c7690831094e748815100ea094c70883a5ad42529a129c15100ea16bc1d28e9102a201d41298fe907ce353c7ee83db07ce56ac02189510d42255a6a7ce9102a201d441ec41b27d90e960a88075004e00947ee969b1dfd094e0e490ab106e232441c915110ca0f54017804b047e094c233843707724f2c25c815100ea3a442248d511a9e4f1c37e8e8b01da20f41c183a4907b3a440a880750322063c08f814d02ba3d5428681050122535477f43a582a201d416b90d90a0213f456b83ed091e17ec1d28fdc84a720f48be81c91d22054403a8d511a9e05a4a9693c712821bf410a80ed0942063c362836304a53a460a880751d223e5ea278f969d23054403a94d51dfe108474883e71fd20fb47ee83f31c22009c1e481c9215620e48a88ff321d63fea748c15100ea108474852878b5e33e2748ce91250e3fa48728eff297e3e5c0a8807500d6047c9ec84670b5e598c2378f55088e02449249006a97f0544a278074a883088c34b53e58256475a9ecc151276e01d2943c15100ea110c943846ea68300b46a1528782a216bc03a50a18122048ca064ab78b723f5c508851d2629242621392e682a32adc7ee81512cfe3d520a8c9091d222adc7ee842726823844943846721423fec0a88b1f02a6210c432929d25ce3bfa484cab71fba109c8508ffb250e119c2c08507086205445948f5521ca466477f814d253a21941f18909299d4d361ee92b4a683054455b81951fb94a1e0a8844b156e3f741c98d511a9e109c1f1946d256224e41d680470b7212b424e8a110a3a106498a85baa3db102428e83ad2d260eba850c151156e4ba47ee4151956e3f749438fe907a22adc7ee90a123da3fec21381511dfe0fc42178457047e1b1c23088e310ca35446a7966301f6017c58d8f5500ca06e401c86e5253a053461b50a19fd2384455b8fdd21423bfc0128b13250f4a7c7cb50a1956e535c7ee506b81e612bc93e4d578452119a63acc7525692ade6ab934d156e23827edc02d044650ea6abc457214238447ed83d920d515ae079856a962f144c9df4ab7956e18c421993d91eaa0e2c44d850b250d2ade22b90a11c223f6c1ec900720d6115c8508e111fb64f647aa83d9004e0e6c9a688e311c2454484890e70746123c2e08d57162e4f947489093163e05342339227156e4d029f2c22d297d4d3622b90a11c223f6c11f83d928a250fc218934d1d2251942334d5788ae42847088fdb27b23d541ec859b0b4e119c7fd92b5123e238c47088e51dfe4544848883b02762c7c6ab917f1d214f6622b90a11c223f6c952c12b254d428695284670b3603ec850937b1ea942868508eff012200a422b8da51d224f947f4803507ae10d41c591a527b23fec45e850b02464aec847882503da485a9f2d2a52616119a952d2a511c645449ecc3d7214246949a0ceff1fe63fea952c3d7256a4a1e8d28ffaa14342845938f96a143439420492a511c24a1c8488f552142053494552a588ae3694a208e90a50f04ec07784571b4a3a444709091214205340a981890b36119a850c4571b4a3a4499092431fd1424e21a802d26d65142835d06b234a3fec9538587023e128409d812b070a3bfca598f54a0d700a45938efea007157c2335001806a1ef42288fe78d361a5410a85df20d53f6e7cb807501063a447cad441005a10d4a8e88e09ea7086c21f8153254a4c9c421800d01013bf62cf84889d1f0194955819f0175383e22a86fd278e3a2a3cdc3830f35193e353864e966310841f992b9276e3f542d7846f27da111c7438b31234a3f62598cfdf07e611d43508467086e0e342838b310daa1b6c7ee8f8d0c52087c9434b319fbe119c2508583166135361c695f49997332c664927a9a970004002909288cf42847078efd1d1e119c3218da51fb6433c0fc842700ea353480188ed1c1e352c77e8e8f27ca3f9c23380751a9a2eb47ca86b52b493bf623380751a9a10cc7a98f9527b23f6c77e900120164d0277ec2111df94f6677e93d9042240029ecc4271a9a3d4c7ca846700ea3bf40fc93432007249447093d92c8a548277ecefd21c2400277ecd4d08ce01d42198efc9a9b383c23380751a9a352c801962321c63a3c80084352b763bf686780691fb604ecad88efcab77119c03a8f531f2a383c87190010d82352c8018d4d2c463a3c21a81f92b76118410d83c901f6019402f81c500564d12addc46700ea10d47a98f950422402c8004ff9a1c636927a9ce0f25ea075c95390cb253e40042148fdb0c563fe41c5846700ea383c5d68e8f086a04ac09d95bb1ea64aec77e55bb9c1e0f2492d535f8c0a3e6a449c349058e06bc06d8892a30711849af92c89c1f383c8c195bb084e3f6aaddd5bb1d1e10ac800846700ea571e21a95daab7710ac80095bb2006119c03a84271fb6009c041917f0086571c7f355bb885640042338075084e10a47ed8ff907b2020c1c5846700ea1a9c219846111c6238495391512b763fcc7a981311df9549e1f1925ea307460c8658f94a307383c8c18fdb004e) (q (ReplayFast.packedGroup 6 0x76c0e98fd302d60594a9495fd236d3f4e07d9637031e477402f4fd188164e127e6c5ad19f13f1e1119260896b12d45a04c85ab2e24aa5cfc605173d2e7622491cd210d2e6e5cd8c85173a17ec5d04c858c2a18246424b9b8c3618043068b9a9f5316742444147828e51e27a5c507087e3bce01692b29d0b00b4702c02722ed33463188cd09a7748744974cd18d5e498a64ac4212c1d2e8e90e89048cef19dc7798d3b17463ea4213867721ca3bca5d1cba319a23a125d1cba31f9a19dc7798c950b1e3f1a64acfd11c0a2e8c7e6932f0cee3bcc5d18fcd25263d2c285813b086a325442188e326424f040a6857f244d3f4633b8ef3027610d40138fff25863f427dfd32111d64f027dac16b2b41258e902896324f52e8e7e98fb50cee3bcc5d18fc721e23efc2c08cd11d0a4bfc7a581532652381484991eca6533f4c7da867724863bca97fc6771de64bfc20490e4a5ff19dc77990e50cee3bcc945814d19a23a145d18fc721e23efc2c08fd31f6a109c7d49093248638128f6c9091f5143c633b94d51de542b6a0296649fa719dc7798fd30a0e14347e38d5b1e953f4e33b8ef329aa3f4c47188cb10863efc8568e0511c619dc779813b265646949618fa91f8e3f441e586b9273542b621b83d32796117c2af8cd12a163a12853c1ed002932561c68c949fa719dc7798437071a04ec64ad2c3192934eea6a8fbe99a319dc779813b29aa50dc04191ec974719dc779813f01e652947f485a721e2062419182cb06a60e1a483d35d174519de33b8fa9234a4a84b3f8fc7023e05047a584a10a16241ca31848f19a214fc3c0925f1fa1334633b8fa92cfe3d2c04892a1028212848d28d3b1f8d241e66889069a77596447d4d3987de4bfc7f04907920e3f1c33b8fa9214e2e52483c907214e16bc33b8fa9083601b423784752d92111c36e4907a14e381401286771f523efc9948907269a3ed41c683d3005e34e47e685070b02518c594848f1d0a5174a1f88e311c2221446a90910a7601f404e81eb104934e67df8907269a3ed48538e050cee3ea41c98d391a76109ca3184ad093a42b49cc8fd2a69b241c9a68fcd26c3166c28f95c2a69b38147df90a7120e19dc7d485070b02109ca31848f269a238c442853b024e16f42505329885e10d42188fb51d0a51ac7e64907920e19dc8f6d2a11f51241e7a58fbf214e4ca47da91ed1d0a51aca2a8fcd097210c42c0890726374a74487931aa3db429c702802d086a541c33b8fa91a7234ec0a681531f9a166c89f91ed25614ca67df90a71c0a0f4c33b8fa90282497c25085271fa21ea4b2f41e59052079420150a79c0a19dc7d483c9004a0fb41f18fbf1f6a0e34017842f214e3f1c9cc8fd326524d842288fcd256a238c470909108aa3a14846950b00fa3d2c0a6812b022e4d8c047963ca6c74b0c7088fd0a6c319dc7d48427004a0e4c20c86371fa238440fc81ff26c615ea994c6771f52109c1c9840f082e4ca47f792c3042217640a0866f0ec601da994c5051f7e10bc1c68fd125e34ca4a7d50a78cee3ea421383931a7234ec2d384a70286153c9df8b4124561d8c28a927a9dff106c1f693b699a319dc1f88fa898a3105ca544c13818e429a33bc677234a3f1a33bccd11f9a19dc6098fbf23ae047c9f281411e96128477f908f11f64bc46284eff81224a748ab814d248a3a12609ccd11f9a160433b94bf18260f2c9ff8fb4982733447e68507092a00a41c58ff327a6538445e467799a23f3424a8e050cee3efc21885812bc6439a33bccd11f9a52fc2108e050a0e0e2c77f8ff3117a230c85c86771b16304c7a54677919242442bf93ed08de3a1421684470886505444d8fd31f6a0edc1dc86770abe020277fc3cf250e3ed2668ceff1f7e10849db94911702334277fceff07b24d847024effa82215fca428eff1c09521666880fb023e048c0c481611e9550467f990db11ca230c85c8d8b1e962ca4a1f8e8499a35214a668fbf26c2166c07d92ab28223d2c0b08cd0a90b0f242cd80fb290952fe1e48ff3117a1254014838b297e3814a70850707924f4c2c083f31f7d5386283811f00d6475c2158fbf1fa210c492b54bf8792141c7f988bd071652fc09181271e9612845948e85087e226c31582131fa152fe28383c91fe622f4464849500524f4c2c08fbf07ce3ed4609802f086e0edc7a5855f2429524670283c91dff3bfc093961f09413bfe7f988c7107e230c42984951dfe03642cd9485a8224dec7a554119fe6230c85c8853117a423c24a80290a16024490a92170a7e02bc0a682fb27b306249b1c14109414d861e5932ea68f135c2bb532fa6163ed297fcb91093a16bc07d96bd00ca45e4a4e932e992b46cc7e84c13982631468718fd09827009c1ed812b00d601a421081f90c561a747df43718aea15dc28e96ae86db1cbc25b870521d10c2e0db96a2860309e416682b8852f0dc414b836c85fb0c2c17e8c0685eb0bd41838301182531366298c4d192a314297ec6c10d4e3e621f2c3e5007a018a3cdc5b10f354bde20d96ba98a71ebc6294c438fbe310a977c4472d0d4a461e692eea4830e34920469188961a42942c3d72ac949beaab94e0a47b1ae4a0851ff826247fa8f5c38d252143ae22091ea962f165458b50078842547a7fdc09525ed1c7e871966a850f1c7c1434e15888a3852042c16b0109) (ReplayFast.packedGroup 6 0x2bf41798b0aa2030d9457f47018ae20d8406b87cb0e02133a804c349018a22527ccc3970726101c2a884b69f271dcc8d54f8f806a544a7c6c77324f53cee2298c889dc74a14a0f4c91886a0f646484d1383ae344a73ac435230537d60418fa49a8b146428a809883a307440cb4d139a7e0182646c2b7243d19be20384150cdd3226020808685cb0d14172434d8ac20d34a7449c19382008a643c40d29752efe03a8e0707a63f525cfc17f00d5257e4af94c4973701d409381251dad184620284090af10b3e16780b10c212e3e023844d2bad2ade36d847281cf159c073496382a25a1403a48ff8e7a1cfc40c487591fe21d40a848ff8efa1dec81248bf87261772414c3930cd719842ee460f872a17ca301c5c10c1e180a308c2950de60262307c6150c1a27a2301c9eb1546184454945cf973632346448b9f190d14a629b853514c5138e33685dc884b01045df42dd85ba3e9c3538f9e85bb1b04354901e845f354470b41b589c243442674171837206d209bc22f00ea04dc7c694d71dc64a840958f3b012205c42338d8f1f26141c08f90cf084e0fb4b5e95350b5e10b422184471cea5b247c78f9922ae05441c686291a8908be09b8f8d29ae3b8c950812b1e7602445c78df5004a05c42338d8f1f26141c08f84310b024cbca31848f0a76402447d88ff1cea423c46e9217299e3e3c1c6802f248207b441441c188865af209bc17108ce46947c9813700ea16045c78df507b2009c0e083a11fe6123c77180f302764b0c93e80831e7639d40a99092838305c423391a51f2604dc03a8b8f1bea0f64a584137971e16bc09b842119f23e3a0b8c1710382535403a41c1971e37d40e08f8d02e2115c2948f8f28ca39d421a925b21ca10ac0a841db83f2069a0b8cee3117e01d40b88e75086a2e3c6fa802d004a166c0e08f8d0a520f647c781db1f26590c0a692cb00f5076e73a8435171e37d4016849503b507060e08f8f28da011c1f192b11a2634442139463127212742568ab683832e3c6fa88bf00ea0e4c6898d11084e4cbc1d683af095a12749cc8f9908a2258a0b8c59b171e22fca328f8f0a523e346fa807507a6344c6888425265e4dcca9681c108a605c40b4946505ba0774745822f2d520d7c2fa857709c6180a16ed0cd05ba180c880860e85bb0b5c16e818e884b2e3ca328f8f0a523e349b9952d0382114c0b881691a263444212866b075a173c37286df23121ef49a3818e8b9f0ebc32e85ce884b1024212895b0dbd22fe22288bf171e4ca409b8f8ea5fb0f444a3935d288949c68ae8572a49b03ec1f88064971f2e3c7c69097a19e03ec1f88065034224e2804c50b22ae16049384b8f971e39d495e8467201248dc1f98f8f00ea10bc9264b8fa34a3e4c1c58b8f0842475ca6a93e5023e3b8c79d80910a1648dc1f9960f1f1e589484b846702a2455c434864708052e3e03a8435171e119c926d1a51f26160492692fd2c52054297ed1a51f265a742158f3b21ca247c771524d87920f2c9ff8f8e971f01d45c783cb26552e3e03a91a51f264cac21a924d1dc64394949840b08563cec0a8850b2c0e238ca9e92fd086a1a848008b8ea49b10d47f988bd21b6424446488e526424264a228555287e54f42cd814d097219d42c385772c363e6284bd24d212d4d8e3468234a69b1de48e4532f884e0fb41f1866aa347144c0a191a2a12f425c7cc532ba6163e3a994c42107ce4eda97fd091113601ec2829400a49b4fdc8538f8c920f00d41e894ff0d5a241a853c035079a49324acc43b288a400425c841708fd22feb5e8f8c826f438c2948df5026e119c77e86a1079e5354771815112b222f446488c50d161084a7e85c91f3222fc8d28f932d6a196c3298e9183f2192408f806e92b33fcc8d28f92826f04dc294cdf5234a01d421780271f260f3c017838d1d22119c47c85291072232c471885580a2256430289448a5321948a883a11fe6123c29485331dc604ec94980f3017a3cec0478855214e235247cc42f004e0f3c01793c126fa238c47088e522a2232441d83a12796014424880c7058e23e425d4e91885e0f3c0178e912569255e2478b16826f438c0a88df50c56255c7c6907d117a4ddc9208f93026e3cea4abc437071a5ae47c9850712ae3e64931c4472d7942ae30290aaa4b7576c03a4fe7806a10ec7f351ed886a402ca0151cd90ee46cc10e8013262146de21a88bd21b6424446488e5264251142af845ea2ef1ab4a0e489d913a467444d868b117a194c298839e84b7016c16c825b03b906d60da8022a1e31da43e345bb808e16ec9584fd387164b8a339c1b7047518de31b92f502a118dea2780750c6e18ac94f8e07071619ca6abc3ed08e119ce33992a7219610a4706850b0256378a339c8d511c6328c03a86731c124bd40a890cb253e10a470386b91c1a0f2c9cd8d568ce74eec10a929f1c0e010c8bf8e13113622f446a8933254e432c871842902a2383432785df2b560f247f9813b1b9d18de219842f1c2646fc704424782465aca0edc38b07b2009c87388bd118e436c41f88e500a24ad422f846108ce161c25081db048e1ae40a842478f7a11441ec90e721b6239423086a1117a424431b869b042a01f46a18e7483b7117c2bf8461119242440ed807d00f6091c0a68f992bee19cc7c7889b0a0a44fa0edce75289a3a4a0e9c0fb24b6)))) (q (q (ReplayFast.packedGroup 6 0x1e0c5634a0f8d9a204c15582a904a608ec2ea87030dea0a7c65e8cb7043e1b543e490d3197e245e4ae846b15d22bc43ee8af48d9b204c12986430dba0dac15582a90476175435087070e061bd438482ad04f609e4adb85c10bba1e0cb0c964d041a00ac02483e1122e326466581c916ea2db45b38b690c0e0bec17986cd16f1245e48b8cbd194611049a190af124a21fc890865a922f07249ff481384a60f121b5c5d5053e0aac0ee83f306d51d6e69b85e31a390dae3ad82ab04a60aa411d836b0f0759ec69b822319890dae12983c50baa1bd43c186dd06d6204c5d78beb17ce068456448139026245c3038bb503422fda48bcbb103422fd2409c5fd0c262ffa1b5c2f104f609e440a88091006204c19a81a1141e245c2fe8bd917c2300c6008bf305761c741b5491797be2fe45f88bfb122e2f5a507cbd517ba2fbc5f68be3122f0aecb3e47838daa1d3c4ae475b8baa094c1e2829f05560774a5b82a904761bd43ad86d527ee1d3c3c189172cf625764ae8a0f175e2fac3318ac98bf62f92507c5fd0c0e2ed43318bf692bb2f9c5d88bff0cc6184c5fa491785560aa411d8d37198a345c68e83cd24051e0e14f82a90baa1d6c36a86f50e9e094c15583c503ba52dc0e2823b0d4211ac02c89171a6e331468e85e304461e0a48bc29f05520e1c38187c9055608ecb3d8783122e36c46a983651619245e2f18ccf0882308a3c1ca0f23091d6e2ea829f055607741f982530baa0f1414f82ab03ba52dc154823b0eb606843c18d37198a34742f1822317611e0e0d082532cf62b6a3adc6a104a617540e2829f055607741e294b71fc21d6c69b8d171a624a4468e475b9fc2245c3c1875b260e4a444978ccf110e510a48bcfe105560aa414f82ad1b5235dc6c685c9079a2c623d2c42129a11e0e66687831abd1d6e66c87831b0d175612985d50eb60aac14f967103b91d6e3d28d2104a6366c2ea81c50d42334c10f8441268a00b401a8caf099a35f203fc02d268900ce2198629124a23b49b2892f110e424410f90eb216201fc12894dd0686595c2b280330eb65202446c36504a117562ea825322361b7a3d2c2530f4909fe13c827f2169175612985d50f4a34822eac2530baa1e9608a86430dbd175612985d50dbd1e0e01a843b043e4d12366c81510122e1a2eac2531b36175412983c50c861f4415582a904f609e410e823516ce2da45b28b750cca198c5bd8b730e2a0bec3ac85fd0bf61e0c5b68b7912ba205427b84eb111a2dac5a193b916dd175612982ab05520a7c3708643022a366c6908d9d046a08745b2820f070e2b2403a42538baa094c36693e284a71754155829f0f4a365c92d86d30d9e34c40ee89170392361c6d68d3105560aa414f827d04f2069c631820d0466336410d838704a62b261b28b6a8f4b1c7c3d24ac5aafa45846a047a5853e0aac2ea81dd0f4a1c0c37a827d04f609e40d3820d2b4e469465192a119661eac0958781238e32723d2c6a10baa1e9457586e5053e0aac0ee827b04f207245628ac915962bfc106807505e60bec566881115b12bfe0e483dd12e209ec565827915921c0c37a95b72c3e569c8d291850b82535c3d5802b15b20bec670957d004a428a575c7030dea09ec64f8d212756345c9508d8f028204ac69387ab1a2233ec48cc781238d1e962ea86cf08422464a6886770e061bd4154829f04f609e41c387a51a221dec8c18afe92330a7c37a90d308420aac0ee8703055209e4a6883870f4a24640e48ad715922b3456c83050fd6128248bc2ab053e0774adb829f0dea1c1c210870305521774a6883870f4a24641f68916923332fc8808ca2922f433c0e483d5122d175638386f5099a175448c84470da61b2c6618d311a3a177468b83cd0b9258fa48cc5d50d424e146d5891915d659846624aeb8876365c8d296612c3e349c688862b0f0234aa48cc4cd2cc234722eac4cd0d421754039891915d6190c08a8d7d243e446c01a969e95d7133457588511662086c039823f05560aa4119932b184725e49a2802b23092cc68678b3103424932598d64d12720164adb4aeba48259a248cc5d50d42111c36586cf19861bd438385dd00e608fc38182ab05520a7cb3495a704660e1c3d281c5123244046d68d7b0b92086c5754919966205442e493d28bab1a842ea8919088e1b2c36791d7074a308c661ccc325ed308e66c823f0e0e1bd42ee8141184531664cb8c398fbe264a48cccd321c630e22eac4cd08ae04548d2864318b2175448c80372cb63694594814d042a46146af8d03241235a41c4842f19c6142c0919326a80b086c91e54018d1655f29ffd345049e0fec9ab8880a7a7086cabe956f049d4e1632186cd022a348288dc27d04f2071488d81a6a6fb55f478a94faa68f0774ad3532f8bf6264a995c1c52b4d308e66f8c2319994ca60eb924c9b572eb49944cc387e642247f091a9034236aa611ccc90b92308a660c607152531668d284cd0e0e1bd43848ccf19aa10bc1e88cc30bba48246668cc1096e172424a8a6518b2461402c95a699871334667838d234a3354b3f966f19861704285932498733694b2d8d6298471c0c37a82a9053e09ec13c82f10ef60e1c3d28c4718460bcc61c53299b4a596c68b525b822a32bc3658cb6a4830504950521f8436334a695c38d0cae24949bb889b1a56142c08e8cfaa307) (q (ReplayFast.packedGroup 6 0x107496d4bd9a9aa03ec2d7819107e611d4129806517ba2f6408f814d0b5e0fcc23a86a1074a422495c842123522fb60fc846f085a2fb45f9838d17ea3d3479e8f611ebe3d943c085072aed2fd65fa92911f012fd631592910b920fdc76f4bf39daa3dac7ad862b0b920fda5f6cbf30c562fd4808900f1d2e2fb47ce4bf597ea41047538fad0a1a3d4a5fad26b24352fce5f98bf52522142c1c6947d264e04dc10d8e9297eb4a441e68f2b005258347e24bf3871a2fcc8118fa11e0e409c74d809124912fce285947d264e04dc10d8e8697e303ec2d78bc507e611d45f28bef902a05040c84bed8a163d4a5f5d409079a0eda5f3c0fb0b5e2f141f9847501ae094c207806517ba11145f34be587e62f142d7847501ae094c20780fb00ca2f74281848128be5af45f284cf17cf5084ad04bc581ae16bc1f9847504a603ec0328bdd1a721d3c281848117ca3ed42674bc197822f125f2d0f5248612da5f1c5af081e0abc15482b30562063c61b835517c22f8c37984812c692f8e267945f0af12f8627d915b0a012f7e1a7835929052f763a195fc97b3057cad0440f881e51ba469c1b711a5145e28b87630aa52f5e8e5805e8f3f4244314889b001a42c23c7c5e30f1e53f237bd5610f3e126c37b4bd59eaa105cac84bd382e655a21e0c7430e820f025e8cc8119061fac6224bcf8bd2574a5e1c2d905b614025e0cbcf17861f4c5e04bcf8fbe1f645e74bc597a62f143f58bd08f3b0b2c16981aa8f231e34107866e8f0f1e1c3c891aa8f1b1e343ce91aa978f1b2c3364bb5918642e4462868b024e1e0429f84010ca52ec6283877925892ebe3968294914b024428584951fe622f4461908f10a642e49f041b58ec646c2067c0cf0369156e47188e111aa42442ad807a90e30d148ac815910e222925cec33f116d2e3628994ee970f436c47288c7107e22f4848909a8d3b0f5c34e4b7d8a0e56f25bdc00126d522761c5889c96f31604283919c96eb18acade4b73804e00bc9af805096e31a840ed41d38b36074a5b7c5810a0e516205ac1d71a265ab403281a70e6202d25b6c451117a314457f4b6b87a245da5b4c02d086a009c1ec951896cf4c8447594fa96cb20143e44b438eb20b92598d335163d2c660e494ae961b2c7c0a9850d012254fc4214aff879622f486d90c511ca15fc9e04af592725b0ca3143338d5e07241994af18436563a576c43b27492bae5e381a117192ba68d3845c926b178c10e893495b31b1c21a8acda0161182565d15f2c5909460169413108242c2019c21f0d822494497868b006623b444388e921d609443f29486959318ac0ff91da958f161ca2948f1acea238a134c6b91e1a41f201fc089007e09a4aae96408e2309c41a0909d0505039e38880e711e21d1a507c2d721a525762ae94eb12ba12fa469c35d2b310a0e38c8305050521761439103053111e628e857287bf215c42e90f311a612f41ef8479073612da072c0c701c9257647b896685a31c9c168431d821e458a071c0c708f6029425e910501c50bae18e82ea922f06e483b481387ba4e7a3c1c4330d623fda3adc48f2d311c261c2965c8e0f141c7fa44cd8c6210e446f446d8c52110446f44438b3e542220dc7bd1aa909f627584e51045081e38f805883b716bc1f6847480b301641038d21022a190c155829f0d720774b0c81f915d5016626682071a4204541298d1d0d720f4420d8d172c9a076c2e080592b6d076e68e870704fa09e422181db08d91c1e1038d210c560452236c2071a42045435c93588887081c69081151a3a1ae41e8841b1a2e59341038d21022a1ae41e8825300b3016458d441b8c86094c38386f5073617242ee95a71522318402c918487c318044c742078b5e081c64f82532c71081e025820727c634c2103c6430096081c155829f268d081e12982ab055a106c38482070eb60f14b26895d0092110c1f0947107821344236475b888e106c1298d568e134fdc69883ef0726557c20d8253212a0aac154823304a634dc1e287830d4652dc3ad8bfc8c83314cb528c568bab05f40434253a1c6175438f825303f207f40ff949b026d175612981f92112365a1b5c4530b2a05a48dd42538e3e0aa42ea825306d60aac48b829f0c820aac0ee88132b6d19062ea836b04a61c1c38182ab0552108411a8641173a46941b585d508920aa412982ab046a022c8eb81110e061c240b4852492bb34c42108d3708921c1c38182ab0552534411a864127e6475c688808b173a347408f850502220e3421c947d19f5245e11a94a68d9b0f9cad5436b86d61b342e095b68d9b1b34662895d193e00b41298d37122e34c431484410d421e0c03e935710852576129878304a61b3448b8cc506d60aac154823b0baa1a8469b8d310c520f14a5b8d1d0eb6498433e8b750c2e4d5c49949178d9a094c15582a90476175438186f5053e1b541e287c90cee434c3c189169027198cb0c46cd85560aa4129823b0baa1c0c37a829f055a204cb3d895d0d9a36a436a87c921a6245c6d846cd84a6204cb3d82ab055208ec507895d0baa204c36694b706d64cb46c3495d86d625743664a0f8bc62bb24aec643249a569a366c81306d60aac15482530476175438186f5053e1b345078cd919321b540e487c921a6337c3c18b7d12ba2de423587dd16e1283e1b582ab0552094c11d8a0f0392) (ReplayFast.packedGroup 6 0x7844be4c9d905a1a344cb8c81932a1f4c4c94a0594b629743e98a5e93e7527433086630bbe4bd441686e313e627ec3d28c609403285c50249fb83f627de1c983951f4e178c7ce49f393f628044ff89f30fd211ac4fb4c35986a27b2604cc0912e131861c983951faa178c7ef4c5787ea13cc02e485980422162628c4f700b9312e2fd8a5a988f0e541cc85ef072635846bc85e30d562a625f1c02117c53116a4e81a6916718244f44669882a101c45990d30e4619a237ac29f0dea434a61fc415080e0e64206878b0ec2448a619cc33153d27ee4ff860713f530ee2f18b64986b27743f589ea98672a6c3f58a42985f20b41c9839503ae52741328c2b87ea3b8c614ca3914b61fac52e4c278ec2305a60acc15154e2a8c3f58a449847308c5438a890fce2a12611cc23154e1fcc5564c238fda1fa45514c1b8ec2305c55587df1545305e60b87e30fea2aba60ccc190fc61fbc5584c1995561f645534c1794961f6c5234c15982a29243f38a46982b1fd43f78aac981f1d84a4a4c0d885e5524a9e4bc7882a101c3c68bc6981744bc4c54c098c12264a26ec413081a1372603c6010c0a27aa4f3c61b13cd17de89789dc837706ec2fb4c0387e60182600ca9113ca186c5494bff8bfe29525fbc61b13252fc63a082b3056e1cfc8cb4bed880e01b4192806a96431ad4a9e482d97e20e4c5fb9021105a556c5f6867700362c825fbcbed0cee2fc400d8b2117ed20b65f88393072a20b4af2901707a6388a416c01b10592ff61c983951dc6556a5f6cbff17e2101c1ca8bfd207e4694b31806b21ca0f3482c8f7d023e05045f68f2497fb2fc411f8bfc97ff2fc41c9823f20422ff6363898f17f3438c3724bf787260e54af2955a97e32ffc5f88407081a16bc239823f17f92fc606a8bf1080e10342d7847308de0f245fb86d325de19dca6a93e5234a42243d284a1224a2fe4010801b003e0e544c190fb132a14c4823918720dd2fd60e4825097e3101c20685af08e60e4ca6a93e5234a42243d2944f1e1e3d9c81484a1224a02445fa92ef17e240ca5fbc5af17ee2ffea27867697ef2fdc11f8407081a11cc5fed0e30db92fe66ef8df3114a39025fbcbf70f4a12825fbc2f117ee101c1cc8393081a11bc23992ef07921a848748bf929aa46947968f370f521724b5a8a9497f3123c06a93e5234a2fe47f988a51f162fee2e48bb497f30e548238e41005e350a452c12111492fde06a840707320e4c1cb840d072a388ca6a91d727ca4694844814108de11cc25b8f0f1ece40a489284a109d61cbc048944f0cee07245fa92ef20661e0454a8aad13da17ec8978a9e97eb19dc1c9889f20692fce079813297e31e044ca4bef9076488a5f6c4a1114b00a44524beb8e521772358c6bd0d623f3a3dac7b501bd2f9e0b091f48a83161c2a04be58b4e152a2d9c41f0daa16ca5f1d49d10b12f8624a93408b6716ccb404bdf8a0e160c67b4bdb886257125ecc6c30ced2dce1ee8b7312892f2e9ee92768c3b18743058bca97af3e9c10d8ea0978b0abc2f99132978710fc28392b2868f518c49c848f0b820d1c29f48098cca20243d44b6588724992469c2d911a50a6e2ae896121e653a414d942480ef152403b425d86462044165825d2bfd2d26106857a968f1c8c2ee4a17942e1fac50a4afd818a0d0444a482f8e1e1fa43a34719857a028438c830d105d2576190911c919f20345074299818e0a62438c54919250bae087835905d50c6618c831c907b144c2a8482b8e4a283a14ec73b053a23dc25f4101820221c2046d2d901191bce05380a31339135639c84d48c4b2d943778a0e89ab06cc804431f85960c7c1c3449f8d2a070c34d44778f7a1b4423f84df10410f7e0df85f30732008a1d2c3ed10790936a5381b71ab1057e43f824c81ab03ec2d783f317ba019406a90cd08ea094c91b8be317ad035626a862507be0fcc07d80650b5e2f0c23a850117c2130c06a840f105620540c88f590d9e42f440484fb0e4a45740a6825308ee56b45ee83a52b422f7c0af87730de616fc385849b093e050408f84750d420a540d6842117d91bce1f980fb00ca0684844462587e603ec2d7806508ea2f84280880922ba2f0c27d825308ee103c5ee8fe122f212748e58bdf1f190f7e1f980fb00ca16bc26a84750a022f8406a8f590d9e42f436a88151012094c23b95ad17ba1bcc0a883df0c4a16fc5ef81a1034647445db482b888a49c2379c5af07e611d407d806509aa2f845f7850087bf16bc1f9847501f6019426a8f5917c21b3c85e86d50a02205440484fb0e4a45745e1825308ee103c5ee96a108ae012c0a8862517be05ac3b9870b1422126c24f85dd052a1bcc57e882b05e60aec61a8c3b18662d2407283b5018e0f7a415cc47187e17f462546f38de620ac17b8c19182e17f460d482b981630246038c0d168e305460783b5018e2572379c2fb060a30bc6148c2b17b6309c33c855d20e11896ad0806489ab16bc1f9847504a603ec0328bdd09aa1bcc06b95a1246e05ac26744d588422fc42d783f308ea2f1436a80d70d9e130c5f284d5101220545f3840f17e62f640a880fb03221d1425c814d0d4201940e292ab074a3f34237840d211206840cf90771fc202fc095802b00a618947b78f172086413c048889f1f6118961e68beb119e20ac31285e31f1241b490a8f3497e7))) (q (ReplayFast.packedGroup 6 0x1b9245fc39304820e645a3882d04820e4c43a9109004208340d6424392da0e4c4168241117e21d410682428f1720b43f5899286570e4c1ca90130ef2403a121c393105a090443a802104861e2c19542438042090ca4e89e6848720b43f587750be609041c98c1513fe17dc02989eb0ca2285c549824321ee513c61748bf92da17cc120882d0726008445f89950f520cbc19881ad0e52446460d87a293ef2a542fd8c3293df30541c9839503ae1b4c61549eb86be1a34b5548bf917e26524f3d109035922fe4b6824100421ea4390832f066206b41cc88be93bb104c3928f98818320b400f80bb018206142778c2290b31054206835186a258123a5c40700d51aae062885c8be72fb42f9456f8ade43fa238c407081a4da427884708be71aac2f9840704c601b22ebc399072a175a2f9c2410d561b742f9868d2bfe0b5c416840700d646940c187a90e9517ce1cc83950c1a17cc35582410dba216420a840d0d3e42cc459cc09131521661cc8395225e32cc13286dc8d5720b41208393131e20cc42c86b70d5640c4203957e90b309041c994c1131d20ce35b86c320391e364f68a5d0c2e2a52301c60318011e2e1cc83930042177414781a68e971d2c3c58a8d0fa62a223c5c7dd0fd22ac23a5caad155e1f5c54345d5803610342ea46cb8e5612da336c399072a1a2483d466780ea0b847ae46138c262ac43f28a888c271fc43ec8a8c84bb097455687f7151117de55787d9155908e61b082388b9b20b412e87eb0fb22eec557432397ae088c10e8e76855f3e8410d8e9a84bb1fac3f88a8684b326c43f589a084834bd41cc839504b20c8c2e682410cca19842fb82af04ba18543098a55225e277a2fbc39900420e5454d912f0351097619182410cc21994129825925ea1054203839900421034157861504ba1cfc3b0878b0f1a445c0d645d78d0e17ba12ec6610cca094c41685f70fbe1f742eb8667150209742358c870dc50976010825d0359199e1cc83950e8217cc3c6860d8546435a2fbc399072a2a8489789ee8baf0e641ca85f714850abe3308253105a0e641ca8a8f0e8217bc2f986870f1a0a8c1578a97070e1f7c52042418b9a0c8c12c882d07320e4c1ca85d7038a18342f786870d9609043368667140919b630b861f15250906191839507324bd412c85cd0bae18342f786cb0d1207141c986630e9628544ff82411f3a3e7c1e8866d14b51d2e1ca839904b20c8c2e685d70c1a17bc3658687038a20b430f8a050cdb0e4c1ca866787ea006c888460d838a20b41c9801b072a2a6c54f861f0fd22954540846b18ad175e2e6832304b220b44c58399072a175c2f7460587320e54547912f13c9175e1cc8395225e1a1c4f589ed0fa627ba2e6c39900420e5488485cd225e442c0d545cd84b2262a191c25925ea20b420a8399072610341ca8667131e1b143558d171f4e0c8c33482a305ae1d2c2f991ab0d2a290c3b087ef153d0c8e1c992f5105a263c3628d170cce09641cc83950646305460b878d187e175c89786030b9a29022ebca9b0c1a2a3a191d2f5072620b44c786c50d563e9c2eb86c31f3e09641cc839506460a8c16985f313ce2a6a2ebc415073210341ca8bc486474bd43d2838684b30c8c42c86050bae20b4191866710b2181441985df25ea10541c9840d04b21b1436186011a2e27dc7cf8a47152644cc169838703422f1a12cc82d0646199c42c860510664bd4321839315222a8c522860705a6296433682590556045489e8d628cdb105420381a10cd9199e20a840d282e311a12cc66713fa1ca43c691ab04b21d9c50981e1146520ce60388b315451816334883305ae291430289dc90b30c8c4168859221220cca9589f9143218143f789e50cce27b250cc9f9152227a4333860b154e29643f884f1150927e62fc85ff13d1216619185cd0baf17ec2fc8aa28b9b0d8c97a882d0b9a175a419c2db0cd1175e1c983971546305454986c5182e345c68d8c0e8b9b0d8c321882d07260e5c3a287f50fee1f7c60a8a91150a2aac39f8761292a0aa408a8d630b2e1f2a191c82d0042094c2eb88590b9a19bc0d691350e5a0c8c41989f90bf61f7c54b89fb8e7e1d848d549f98bae21642e6866f123744d44c94833948e17ec52043238bae173442c866f226a27e401081ad0bbe4bd41918cb313f631822e6c8590bae177c97a882d0cca083c2e687450bf6328c6258a9508d61fac3718cb3148117364c98a19193e21640cf820f0cca175c4168393072a173454a8a230fe20c1453f8fd500ea13c41e88a528b9b21643a7870d1432067c33285d70c8620b4010801b003e17f42da85cd123620cc65e84f1132a1fc487d4cbd997a286c141c2bb050528662ef8859041e4bd464f86e31966067c2eb8a47148217f42da8a18996709648648c8694334bd43218415081a1d3c38687250b9a246c4198a192166096434f4a19943228e451d828709ee268264fc20f10b2175c97a882d0d9627dc63083651966327c06a90d8997b2a542fe8a5c99670fcc86c897e994717ec53f87e9152927e64ff85fb13f1312e6258cc114a5312e2fe8c4a993f29042fe8a38993b29342fe8a6490b3175c01088590bfe1824ad78a9290b300844f285fb2b5e27aa2ebc6630bae216460449f38c12182c52d45d78bae27cca4e86610cc6177c1cc8397193a321c87c897512f2) (q (ReplayFast.packedGroup 6 0x9163a9882d0fae1cdc09c839d048a294212cc73d082a104c00f84f50e4e46ac3b98313030602f4168424582720e7438a84f52212136c4d18a1b149e090623d82710b86509c14341b18f5e028409c882d14920cbc3ea84e7148a28ec14284f114820e7451c40a1827220b41b180a10f5e1f641978241183213c4273828514ba29b41ce8a94814302844ca4181952a04e41e4839d14da1c943a7878c814320b43f8878b0142060430982612d5e1bbc3a7832a830302843c5813909ce09140c084f10cda0cd426d835f0d1a5abc5dd87cd0dde1d443b6855709ea1d3c12c825d06820b044f08a67134a29840d88a2e85830e744f28a8f135629cc51881b1858206c406383b504e60a7212cc9df149a294c4d18a4f145a295416081b10e2e031c39d847b04e60cf4a2b4181848a20b43f7813905320602122c82d0fde0e641cb8395293a1c8c88584f5050a306453489e9135e2a6426d90f90e2e0b0439c81b114ee28cc0638273067a0bdc44a8889228e442451240a18f1620b409c80a1048a139c12c833f183213c41428334867f20b43f78139082a10341ca8bbb09e20cfc88582850d310cfe19f8a5913be294c3438bfe867f0a64343833f073a27943058a8e867f3274533425982725274278833504b21bbc3a7433594be2a5c1ce8a6e848b20b43f8813907320e543098a0b0e020cfc538873b048a5274884874f225e29fc5108725150209c415d8a6303660e7452884f71352031c1de4245905a0984195861281431e2c41687f10142184c1308a0b13a60914195c32b14fe0a161428be28657278c2eb85ff1501091619f882d0fe204e41cc8395293a44243a7912f14fe28843928a8104e20aec531873903660e7452884f706b626a2050c78b06c604e41cc8395048a13c405081f9060e2f8c33784e70656442489784f506ce19440a8833507120e74a698a6f0b2e43fa1c4ca07139e295450d89a30e7206cc15d80c50e210d9e5328a0d13aa2a3c51189ab067e1ce40d9827105760d6e9dc80c521390cae12280a103f21e2c5f1866f060e13c41b18139080e006c1ca84f52212139c031832b0ca2054419a835b073a4a1453793b721fd0d6e52f89df0bae2ffa195ca6513aa26ac3558a22848b1e2c41687ef07320e5c60c8a1313ae139c26d833f14d229dc39d832b1522527439189e909ea43e416081af048a26bc519827305ee2bf41b3432b905a1fbc09c839d030313c452c40a181421e2c09c80210036007c2788181136e26ec14289c1073a139c4de42858cc6151212ec9d5073a27420c0c78b09e2006c0c0805f02720e544c085af2509046e1618399072a2bf426a81af131644bc4b840a18142047c00f811b04ba4424a78425d8236026c184882d0fd60d8c1cc8397182a097412085d718661ce425884e909a243e44d88a79146a0b0c0638273067a038442b88a1112a2d0c0d989d914021a342e6425986c2474a08dc11f003e4452050c11f105a1fc43f587ef06c604e4209840707120e540508285182a0974120811b04b2154c53585370e2e175c6748f1319d630cc1e685e1185211ac78e84d9085e4b5453c919d0eaa126212cc82d0fd609742d3825909a2289c2748a791362031c38c429995220e7453442858142442408f835b02720e5414c84f1050a0f341eb91d71e210a6637a9109023e0cac1ad8309105a1fc41b185291df60cdc39e8139105a0e641cb861321f21c8c53f85c90f223ca2142c309105a1fc45288a1b149a13d415d828509b6268c4488a4f10620a62050c0a122121e2a12cc393072e1ccc25b40a1823e20b43f880a106b6151c27a80a79442029c53140a18fd60d8c12e8a270142029c12c84e914d5151e3798a1d0142269224bca69014e28921adc4e713b90cbe3098a4b14921f5c51f432b8826101c2a884e70aa509861308aa70ff22a22130c7ef0fe22a12121cabd05a1046e209801f023615bc08b42418bee1fac3ef8ab083c318ac95691d4839b1cfc3b08253235504e609c811f0e9504e619784970656090c4b685f3048220b41cc839304c217743778729182a09742a38a27155a17dc15d82830bae5abc4478c33142e21cc0e68c35034227fc0f08a35241a0d6c09c82ee839b06cc1c98395048a07344f9804b08d60fd22a3c241072620b413083990bba1ca44f34261865e125c195824312da17cc416839900420e540d5912f04c21fac4fb87f707320e548978547117e1822130c24312da104c13085470a924efa130c399072a0cbc01081ab225e125c54d81ad065617cc120882d182a097413086e508d6312a197c32f092f090401084972b5e15161cc8393168d125e884882d0a8a0cac0e287a3293a090c293896d132a1fbc3f884968a8b090c209840720fe1d3c3928be4892f28945428a910e3a0a0c2a284db112229a453b88ef08f6125a3e9c021188a06b2197c32b048625b4120882d13261fac4ca882d0a8e0cbc396911f0fa5279e19587eb132922fe2fd8a808fa71f4c54687df150d1f4e3fb87e5155d1e8e4b682430a8e0cac416913513d21fe44f1460994fe1fdc549432b8be625fa121c96d0be6090441683930042090c1958a490f520cbc19881a7035a1ca488c949d0f46309c522432b917e20b412083930eea17cc60a80530ef2291c3f48a3f0fa6292c19585d7148618242f18607186a409c51c89ef08d6) (ReplayFast.packedGroup 6 0xb2436783770036021c33986d5102a0e641ca912f04a60bbc072829b034227d2072c1a3009a0b4c22b87d102ea0392177c40703f201b2164c397072a0b2216dc063080e05e403540d7872e0e5406b84ce8593133c15a913c853729d453c85fb14e5068e1cc83930e1a1c3c38a85dd152505d60ba89b50aba26a20bac175009a1f44087894b12a6258448a81a315022a3450587530689068e02687d10aba157c2c689db0a6a05e44e24175955e157454340e5932603944d689b5034626a2072c0c701ca043e164874681cb252c4a9896121e6245425d858b0dd22a0454683451415018e02680cf0d9e115c1cc8253067a0e5c00d818f01ca207439f836100c6155c9b987bb02c219cc385870d05de01343e8817505b6264c3a38953122a162c4c34063867a033c02686cf01ca20740c78063130a1b541cc83931fc64e4c37785dd021e05d416d829b0e1e1c5454942db85920b0c523429b82ea01343e8829b0e8e264a14dc0c7031e018c1c9839712a620c4070809b09fa469425b4175934226c44cf899b05ee2e72087c1b7065d0396067804d04a60cf420a841307320e5c39e880301ca1dcc3a440e5831e06441ac810f05de0b6c203840d08de104c1f984df03ba15cc15a8174819f01343e880210036007c18387af01ca033c2d8881d09d6137c87d8983130a157414d4175803610342518175036e022214dc531053624442c440cf860e0e641ca912f04a61ebc20a8393003610341ca898b13022ff402f830b019e234c34f89790cf2040480a83d1203d033e4c587af07260e5c00d840d072a25bc26e80cf130a0ed42b3901107ae40e2185c73d069d03960268399072a44bc40a80e506a50b062038b9e81cb013440b881505a60c1c3a987d107320e5489782530726008400d801f07ea0d34025898b132643ec4b582c9105e252c4a9896110620b041a2896f12f20c2c0728984834701343e8834112ca253c96685fb133a068c4d543418ea601343e882c113320d144cd8341061619c44d3855d0f650d1633c834a860f01341a28306869b0e4c1ca805b07e90c1e1a68997009a200c89b899312fe25e45ce8307060a25d40cf897a86a7262c4c0834f8c0e264a1a6c33d081a006c04481b7065e265a1a2c807132d0d060db96a680c7018c1cb839501ae133c2cc9588867f1054203839907261c8c0d084e2867b0cf44ca804d067e0d0419d8bfc8683075c19e433f8db6075c5fe433d932a013419e899300c22ff436d847080c3006c030433d932a01344b8833d0c36263a19ec74507320e5436885ef11650186628806085f7272c17d89c8867716b49b44241824a090213fc27f252d0cbe1af936285371f5c14d432b8d921ac2126cbad04990c960fd91ac864305142d2431f8da21c22189c59317190bfe1c684cc85fb10ac3c242e588922ada16bc3d519a10b3e5d6863685970c1c17e41858fc60612160c7d70699032e06582ce84b706dc12d42b1883a41ca14cc721119d0a261f78b90850f0d54a9c404d8eea0132130c3dd2595097e09194b2808b1324022425d80863f7212cc43b2001095e21e8b02848b1024ab14107a11e041a120d0c12ca906c62058d4e830b1a8464b4181ad92433a0bec73d103504061eb918a81830e34af940bf81e60a22053c399072a44ba052c139014326244c0839d130501360268063814225fa026c04d03061d2a026c0a5009a104c1cb840d072a029c15882a906aa0d4c1a7806306e62a3451b89db0af21c9c2678a2b14fa0bec80140a78202029416b8387014e02fc192810128f21e9437240bf814a02fc19087d2817f029408080bf22120cea05fc0bf0fa5029e052817d0202029416b83870826101c192831f0aa203044ee82d7027220b450786690e46029c3f689c3092e2a4429485c91e51029e54289bf014e29fc294864d1e510406416804d020206141ba80a5030218920d4c165098d0606052839502021054206818104ae1a64885802104be56ba0c2caab0fda2a320c0c0a502fb44243e94101814a0084142826304ca06a2052c0a112fe20b44c987e9009a008400d801f21f620b43f480e3023e104c00f817d030a045c4b7899712d60404052897c820303141aa882d0fce263c139875905fe0d1417281011146155c5dc95eb27661a344c581b312f1038e071818312d9038e010801b003e43ea05fc34f05960c4c1c340a586aa44a2026c82d009a3202031c41508260acc1a78f92809b1ebc41681b100c6029427380bf0302038c5148139072a136c27884f514f629744d9839d057a2a54a4e910b13da013454f418189ce09e412c40e3905a1f5403180a509ce02fc09c8395144a136c27884f514ee29644d78299057a527488589e91532013602683b501c502fe53687d514d1029605287d50fae2a12052caa70fc22a22031c063017e13dc27884eb1366137c544910914da29ec514855d018e029415e8835121902fe142806303022972031c28504a606c43d7882d0fae090453f84e704b213d41428a2309e2139c00f80bf09ce29944d580a5057a294c09c84db14e6018c30283b507b6038a031c39300360e540e2806321f909063a9882d0fae1cdc09c8715048a13dc27884eb1352137c8848a6314e209045104245905a1f5c0d8824504ba09844158a6284c3139c1cc83950c2e278489785fd14cd097652884e71499)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe641c9801b072a0fd402e912f265e262a03bc05b009a0e64414405b804220b400f805b009a25fc4c780770fea264c39089fb0552166c9d14077804220b402d897f131e1f8c4cb402180ee008400f804d101e0f8203bc01f009a202c4c94021803e01343ff880f014e262a00fc05b12fe02e402680210036007c87d80b7105a1e5c03b40b7809a038c3fb829880ef02e402681750a92260c1cc8397105a1e4c3c480b712f60aec03b82f312fa09ec17590f90e1625bc4cb87430e7a2614073899280ef013405c87890f261e6403b417581720134209840712da15343958175105a1e643c48797016e25ec181807780ee0544129820726d2263c3608074816f013405c87890f261e641cc839704f21c2c1538baf016e12ac0c1c73d10bd02de2098407167e02da08dcff3092a2fea067c02904be3de205cc04d080e01b4035833100b6104c01083970036103400f839512fe43ec14382490cca20240c189930fa21ff439a80b912f6033c13892cd0ece0bac18d894b10e225bc2bc897921e6260ca7b811b130a25ac270894881730a1c124804d080e01ac03681830ffa265c02d897f066220244c987d10cca008400f801b21f61cb459f80b90f5625ac4c18751039a2ef2124c021003e006c87d805b12fe101c036806b009a4da44c787f9105a1324124897b167e067c02e8bfc8493016c4bf898f0ff220b4026840700da01ac198824904ca1c8414b4249809a101c036806b06620924179824b00e90a5e02d897f009a0e641cb8207026e1c2c179876712f90a1e20390ca84cb016c4bf8993058a1fdc02692cd12aa22e41b7836912de25f4175896d06060a5a125c6c102a204543c34249809a25f44c7831b049225e206bc2e11e81033e010801b003e43ec4c9899712fa033c4bd895f259902e605c80d6839b0d0c4a58961019e1eda0c1c331224905d6071898681cb016c4bf40e380b625fc02687f90fca263c070c1cd132d01de010801f003643ec026841307320e5c20689fb0e16265c81780cf08cd016e203806b01ca05e40bf804d0652047c02d898301c625ac4b7898f275e1cac06b80c512f6026c15e80e110c225540ba87d10fc201dc3b0899682eb013441692cd101a264a072c17903060134194811f00b6104c20688111306038c4b78077275e15243b3876112f644944be89970af225d42b082f908cd035e1c983970a9212da053c399072a029c2f7405b80b601341cc8021072e006c00f80d7105a039439f876106aa0a1c12590fb04ca263c0ba87f30e160a66390899284cb01343b0873f038a0e641cb82530d0e1c2c4c587211811092e02680e501ae0a1c02d81c5091e092c4c7825b0d0e22ca125c04d01ca0d5406b87610e7e016c0e28399072e1a840ba870b0e521c843014175809a0a7c103823f04960e1c193897481cb035c416804d132e05d44c787db01c905d60268399072605d4394866a82eb123c06b8175130e096c4c9805b0c2a262212dc139050a13c40504175905a01343ee80e58532264a06bc05b009a20444068bf7131d033e06b825a80b7123c026897100b60a1c0ba8997131603944c78265101a033a132c04d105a1f6c48d40e5809a0a1c4cb8265102241fc15f882d0272264c05087dd130e11ac371405b92e201341cc839501ca094c897881120fe20b44c982c100b627ea160c997190e1f748a185d5130d03964b880a710b2013420a8399003610341ca880127464dcc8a180e4857f198436e405b809a1cb4394802121920c9c0d6404d80b6006c888804c85073eac2f18fbc80c30f3c141404d80c20e641ca8995009a2ff436a86cf0bde262c02d89710bfe30242a2898881af155c2ae80d713090a6e0418e8285070f2c6fd40638e26018a030c98f050601844c9428380b6186c4b8425b8ac225ba053c4150036103400f8395093e0f7c34a4061932a016c026833b00c22ff202dc05b07320e54053833f131e264c3008c0a814f029c0db805b1312096c4c785f91315096e1cc860e8377020c16e8fa4814f016c2068415014e1a6c0ba898f131617e44c4833f019f18044c940a780b6265402680a7100a033a0d1c21d044639ea067c98f1326033c20a8399081a0e5407240cf819e05d61cc8395037503968978698819f18044c540a792f225fc02d898f0492081c4ca804d0e7e0e641cb80cf0f7a1eec385859912fe016c4c78249009a0cf420984070042006c00f882321f6029c392898b0a96260c33a85311f89033e4bc897f00b6263c124804d081a006c19e84150826101c010801f0676033c87d80a70d32262c7f1867512fa3ef47e582f70b0204dc1908fc4819f16c4026405b932a013406785ad00b50326152946080c70afc4a692cc80b7101c067840d08de013436786d508ae0cf403182d909ee096c02d81a32262138427680f30582207406482f112fe264c07293ad173a05dc4e340c9880e03240bb806a81cb01343e882c50e8e254c48a80e5173a0c244b640e5809a1f445058a09137214dc2c640c9882610342ba8fe30f9e1bbc14a80e5019228f453c8175143d03964e689c713b20bec5ce40c9809a1f4406482830abe162c072891314d628ec4a782c50e8d0a0e51f8a87144205d618293ac81cb01343e8890d11e623d444589130b1628fc1418a2080c70cf40678407081a11bc03182d30826013440382db0af2) (q (ReplayFast.packedGroup 6 0x109c2a28035085e115c1c6857b03f2158402c8fc31a5253ec5b393a71f8e18ac97e80b711c608547e288d50bbe457c2b186551f821704b4a84e30c7a12922b0c4e9286e15141a24555a04a2b647d045458d721b1c7e144f595b204da274cb27286e02e409d8561084e382c2bd85c103f24d4c09d80b9286e158401a8b6b085e491c7e784e908c24ad456386a10a8913a62178457071a238c4709091119242642aa82150bbe13a47e492932d2a13d47a344e9806a47848c884e88ac310bc1c6854729f62d9c471814d0ac218ac8d9934f0a0a4a2c79e456195b2151e9238fa48173115c2a380b9286e36942b08ebd0d7253ec471915f25c218ac73e90bb2b5216360ff8e8c8ac32c9c2b0456fa48e3f0a2b0c547017250dc09d80ef00d23a3c0fc8553091e13940c48191029a0d8c5b385611f8502e659380b88adb0544a5e8e6e817302e42a3943708ae3694217813b01de01a40fc961f0aa63a3c24784e503220d8c2b08e810acf0e5409b4561885e52e436388e311d223849e4915122fa2324000839f24ce095205ccb27286e151c01a8b6b085e04ec87280ef00d2102c7478553091e13940c4814d16ce3efc05c80a50b0e1a8436386771f9209647e7455381de36bc863454b906e4a32296c6b90b920e7c8af852c8a8f50dc2a38b270a963034b4186b91f85152e22b80831bfa370456c8e3c8a8f2c9ca1b842f08ae020c2a58547181a5a0c35c8e808a8f115c041839b0a8e3714ac694b88a9b47a45d2454ba86e10bc01a8b6b0a963034aa496830d421ae436192b51f9e15167e485450ced152e217838d248e380435c94fb0b92238c8af9151073e14b6315852d2365152632189632b263d9a2a3cdb7010637da2a2d23f04b114dea9292b48a6b1e04aba958489c71144271453183f23be2294d2bd2045145e7ef95931ec9140e43a9028826739940998e8685f70e3417d8c751f050bee09282fa89eb189c9a744d589aa3e8a0c9c131012a4b7c07a8ffb05be472c9e68193004513ce28f95e689e3421477744e9a10a3d1a273c3cb07a6387a271c51d0c7e0ff226ec08320491366318934e89ab020c772863b1e79133e21584272049133626784fa898f0b8458044bb841204d4034427384e607d225ac451283240ba252cb41096a12921bec63511a9080e101837c87bf00d41ef44a3a172150224cc14d042a3e5a00dc01b0a2d125e00d8bd2836b006c0da447b8036245a238c01b252905c600d817088d7006caaf441980361a3a20ac01b2309104e00d87628823006c9d0440d80364cda203c01b0d050ff600d841887e7006c83b40238036008a1f8c8e129190f96aa58f150f050f8601a93a487bf088c3188b64877b07ec10e863121510ee684888c91e710ed636887a883ef4f741cf400f801e21f40fb43a78a0e2ba21ced5a10b6d0cd635a833487334cd48f0410b8436042a1cbc21b0d2d0e5635c83d104bd0e4e10a86a1274d0e26b279520867f1b0419f432f886a0cba1c3d37712490916ab582450f1244ec2a643738c5607fca9d88e322be42ea1b7d30311d6548219ac21f274d042e170850d02a64afc421886510ee0cd408543698b82441a1b3c3cb123d0d6e1068b5886b3125401483d727910d561eb8ad886a71b0412f434f91d64ad21a6c781068d0d2e8f988e0868b10bc8d7908486871df42c394a3287d053e2178125006a0b84198814f067a0f2c285838d2a764bf405b88e30bc2219446a94bd0c6a000caf893c886831b043c0833f8b92580ca5c433d82a602e219dc78107e20d1a19ac00f03dd0cc685f927e865f48044758b2082070b840488102865318ac564850725590c860fe830686371dc4176430b8a0e160429e430787fa564a17dc6310a160b8490e82fe85df1af43bd929b12890bae3a0841085b7047c58642d982422c32164c8e111ca232441d90ab1f350b160128014858324e42728b40857f22f446390db119220fc4728b72857718ac21783d3071a25145bc88e3057623e215ec1ff1c2100fe102822d08aa00fa15dd151271646ca14cc62b03fe195214bc51327050a1e017842f07a60e344a294ab2a22238c0e285c126e90a163508b6c84f71af4a8642798f02195c588862282eb140c0ba850084ef0b0c496427191e21182132c6b904bf118412dc8e322be2b22125c27504ee2092124c73322390736291931482eb1cbc91241399eb252dc7f082891202135c1f240e7804e0e9a072c3d7158d038e7d180831cfd01860308fab07b237e2070c01b246a25443e540b7885e02dc4a340b98b023efa05bd35d0771029e470953a814b11845bd93c881434ad47e988e080ef410c2f1906c80b700d45e1404d9d9e04dc0928eea80433b740a881251e51007e1bf88228037016c010801f00ee006c4c1805b04a6013439589fb01ca008462c882c80ef139c12d401b81ca016c010882d003601dc14280a680ef007c02d846b091e0084052401b891e008409c801b003e01dc27a80b7014101de00d801f00ee136c05c80b7091e03940108139105a262419a839d0fbe296a05cc021003e01341cb83950ec215b205bc0e5004220b4053cc3900b6013439480e080ef006c247805b0042007c12d84fe8037007c27884f3009a006c03b8729131101de072805b004220b40268399072601dc3ef866b152501de02d8253009a27ec03b8a968037) (ReplayFast.packedGroup 6 0x2b6428685291d350a1e001803f000a3c1c70d8025050e587c15e8fd8850f00fc00181e3a1c64092001c1e3253e000a0f3c2cf1b71078e871803f03c63d8c2178395067907961148f6083c7000c871803f000a10bc1c6850b040a4a9c0f181d72222006469f81a70e622574a4b86a12c12014a0f1c03f0006438c1d9961f040a10bc22b838d07ea2b7c0f183890a2e1ae4a7d8b1b11c61b449a787a90c962c720f1c38d085e0014b0f81e5040a387c01781e31c3d07960f38f0a83c7009409180910a1607940a081e31569079622b832f1072238c028846108be0714350858726da152481941e383c649a4433886903c9079eac98ef4800700fc00181e721c60a1c79e8f47085e49042b3428785f6490409b9097012210bc1c682872b26380217dc50b05f90a1e01282872979079e00190e303ce00fc1a192412816238484896770d8e10bc1b990cf03f2421417d893504be3d5c67f8d012c46398a17dc1151a1e054473792bd2c460bec7c443739bc6097c6f74343885e0d0a0f3d0e3000600fc0f3838d085e502c471809124820cbe285886523660cba0f3d40b11c62194934838d085e4d3c048850b0d8e46cca5e81e702a2014c1068ae28697189cac243439ec61b0412f833dac3e3d32162c091071a00d46a0884310ca4d3c93494bd03da0b1470342fd885e0e349788fa481d71ae40754287805e10bc433886910762334473885484ef1b04b044003807e0014217838d00063b94767842721c653447779593026d000e001803f000a10bc92382771da6109c87194d11dba0e547684277a816238c002842f071a09dc442850b269e189c17e86312366045472d8cf52c463cd213bc50b21c609da001c005085e0e340018ecf0a16438c9788eee800700fc002842f071a1b1ca0588e311c2457c46480031da6372c9cc93cb1dbe12e48718edd236647549be87790a0a141c2e08ee11db60b0423f4003807e0a1ca0588e3110a142c1c6842f269e189c17e80050a162194217838d2366376c589924100060cbea5e815085fb4b0c7f785d9023e123c6a482fc850f0e34217940b11c6142c43280051ba22c4c00191b3297a3c2c1098ef4850b041c4704277a3663c2a057c34b2569028e0518ff925ea396a051d2f51bb500fe002842f007e028c13b8285015e1c7c002842f071a0a1c314952111c2551cad88e5704523c9a143c71f040a001421795b119da395c9ad8f2a850b09dc865840b080a527c10280a3007e00142178907015e10bcad88efb1e560dcc0ff82e10d422b744938fe684ef028c01f864308ae020c0a7c005085e053cad88e56829f10bcad8800515b23baa057d5b11db1028e01f842f2b6200fc05180af000a527c2748ed0815f190c002845701063b3c56c8e4a814700fc21795db007e0e34002842f08ae028c102949f254e02bc0a78ff92b26393a0a7c1d7006a444400c8d3f034e1cc44ae826f0726099a057d5931b9d028e01f8643000a10bc22b808301463934b0f8e4f014f1e04100833e814700fc1c6850b000a10bc051961f009a51f409b40a3806a142c21792b2807f00141c68115014e02bc10290e3293e4a9c8658f7f1b463ca40a8811f080a10240488029029e38f414386a101463af4114803f20ce095c83640a3805e00a40518b8720ce0e8c2cd90c50a95053e00290e31e5200a404890cb08121014953811f040a115c7fc81d71d7a0e648338aff0746170469f9110815f029c22b90e301063f0cb3c8ebc814f0454057820521c6527c9538151023e029c013814f1fe612544528b8716de3e0c1148e6e829f029c60686a10096432c2048405254e047c871949f02a208141cd800508ae0ecc76e814f1cb6557487682e107ea2c020a7c50b004e00bc19e834311f23cbc79b857f218a4db441b9274814f432c2048405254e047c871949f02a2115c0538ff3092a229445e8b6f1bde3e0c7fc859b218a39ba053d0cb08121014953811f21c6527c0a88205000a115c6ed8edd1ff2075c2858e5b06860cf479b8f2f0b424db486286a1014d02be002842f08ae438c04180af1e8e3b7413b8e6f0052125419791b727923e241428f82815f142c0a780291fe612540488123114a22f44618151211e214c85c8141041a49a4057947b0a7d053e22b8083000a3bbc72d961f02a200146778cf30d8e053a051c091004e0e648db815321ce028c64844d59ce608a47c3447dad063bba1ccc03507310f8697a8f28865b2294123838506f6128213bcedd1fe63dfa0fac62b267104ce0fc95dc81ef52941968fe8800b435400240b9885e0f8202cc8bd1fe500161e88b2729ae04cc02c80b908ae3e8474d86c7286e1374a7d88e922fa001407b8e1a800b53ec472883b11c22324474917d11c621dc8af86c71ace35ac217838d03922c4c9cb93cb00aa00142f285e1018e18ac0fe91b323aa55f498881f504aa11f43af8715043209da099c0b900b2535c04d842f071a04cc73b94371f4a1ae4a7d88e31f4a115c3158b79269e1352099c6c7281623a48be9437026603dc74f842f2b660e547434133a86e115c1d983f52816238c363842f071a04cc59495b31636014c27495e91e9904cea0588e51076238c217838d1d3e36ec0e4805501b213a4af4813289d310bc1ca40f7827603dc94c853100d101665938058894b170484f4059827602e427494370aaa))) (q (ReplayFast.packedGroup 6 0x304461282f318790c1657c918305ee0c1457b435d86c20d7434d457d82f209ba17cc3dd07ae381a17ac4c50af90b2e17a8bb70596307417c8c2c8bc30f741eb8e22830b314c3208c4d030a1f9c62a42f586c60bd45db45d987922e5430c45d78436173a2eac3db1fe5173e016843f2826210403e410b83f6042a2aace9d0aaa3a8a2e6c77105d1172e0938b6f0acf123c2b345c7804a152a0adc15b2569170e8a9830a8b6b37f409b81271b9916961eb8df68b2705ac3e285768adf04ac2bd456787c6518a2b0c5e90d29098601382608aab0d942c291948a971b1c58c4549824e58c2284c50b024a14222a3c12523e515160a98581212514de24a8bca8a631b1c5ec452b8b02141c8d3948c8a5310c421a8ea88a1f0b84287451184560dd4135439d8b06141c9e842c981f64f6a094c0ef025216c407a415b91c6221416440f5812a03d40c4920702b60e72287c1fb024a52849aa88a68a131df4a5184f78b0e1b0c22e44f5824a455a278c8a51b6513a6452813689cf3c7416c8f7489bb58c445794a0896705ac4914499828201d223ec153066111ae0a092c0800b00146a0445f88d6588a211d1812825106eb63869880c7109c705809b00e206840d28b5316a20ea4061806309ee2d5a0dfc1071ef106ae0d581bf0b9d0fc682981271e3d0f4e245809886fb12541e693dd1fe50dce3de859d0af10dbe0fd8f9e827f04fc07984230966025c2d381832456006c96b413d851a04f405d43538ef6477a1a2c49d07590a662e4829884eb1dfc2e3865284e709d413943438b96124c1cf410985c2042219ed0c5106e488a164c5812b010b162cd87c315e50afe2859614857b4fec46542bb8c72574a12fc6310cfd088649e83248213048408441eb8d8e2caa0efc50906f9072e2d8936e836708fc103822882b30534935414fa7f254ba05cd50307e102de74f92bd205501de8af88850f025614093966c807f1b247fb4015806a4244464807d09324c82002d1e71091000e8d283d1007e4a941e88005007e000c03b8014813b137475e407787a200fcb4e83d1000a000c2b7401582562ca49618ebc800b00fc952864308ae00140418003029d001601f800316520014b3f8e9a800b00fc32180032cfe1552001c005254e0f440958002800b0f4400a8457013a3fe40018077016e0014b4e80b905fa396c9fe940a8173000cb318409080a5a7404e8077016e00141a1940b11c623848a890911fe613c204ec00300ee02dc594969d0a8e3a7a03bc3d12c3e02dc002842f00062ca40959663081601dc04e95b106e50276095806903f2587ca7d86b90b92238c56584f480ef10bc03b8e8706a639da03bc42f006a01dc05c821506462b64321842f026e1e04093862b04be2b0429b86a10f5247bc7d1407795b23b9200ac0b7002a027487192a70256139c03b409d802a02dc2178457071a0ecca4f92a702560cf41e983cb08362efa00ac015016e02741e983cb013f438c70f409d813a00540028003165204ac961836e813b005405b8005085e02741e983cb1bee374470f92c3042604ac1628de4813b005405b8005000604ac9618547013a3fcc92382bf1c01027623e8dda802b02dc21781b3000603fc594801502b256c473b96771b750056a7d88e51076238c35c8005085e0e3401a93a725fa1cec0e595b115b237dc68a8025057a013c04f81df013a00520e5c6b915b237346068ee4836702dc22b938882b300146d98e511c9a009c36082ba8173115c03e93a71086424435e86c122a2238433b8ff3256a0d1416e40b7a12e4a7c22f83d1000603fc1e8800524822ca4095857b258607e40a8836f006a2dac05c8127248e38046998d2f1f9e0094164809f804a00d41e8842f071a11849ce80b7295639d447088e5044206cc0e580db212220ec44b807b10de05645b78b7903d6027a05ccddb01723bba22fd097084e432c9208005085e0f4435c8003165204ac2bd81f909d20af422f825f1b71117e35c83d1085e117a274c6b907a210bc1b9845f84be13d220dd5931bc90e662838581294652321cac1270f020e4e283834686e739341a98e4e86df3a046e296771cb50d1693c8fa285931b0c1648677256a49e47e443439dde3f0c7d28ff3236e2bfc7e4433da34a00fa197c63d22750c7e31e86f685fb37d474042fb90fa0bfa05cc6c7039202e2177c5a70489078e2f183de807f00fc84b81e280ef078c01f8003253e01dc8718fc280ef04549508141085e0ecc8718da302a21b1c1a28ebd2c4641b403b83bc83c700fc94f81e2857b0094708427789c6106a0f1c003000a078c76c8f432cee37aa0f1c1e3007e000c217838d05de0bec012827724820af409b4277804a00bc315842f071a4ea4360827703fa238c47088e5272e14ac28685110a1e457c464824b10761ce42da91d52796013c38a8c1285f737f4360827715b207f492084610a1a370470688e11c76048417094e32a590bbe002842f071a3bac6eb93a911c6238492088771df60804315827715b20c94aa282ef0a0a395c7958f2712623cb20f1c03f253e000c0f190e31c7a59dc7e14287a10a2fbc42241e3800a438c794403f800600fc7af80051e0e024414381e30c860bec5d6949f1d363f64090839920460dbc17081ff204e081456e90ef15ca0c7c28142fb807e000c7af828703c610bc1c68fa104ee) (q (ReplayFast.packedGroup 6 0x15401280d91e4204ec7058063034a0494b138f7882cf42448428eb5165211540df41639c6a433c0fc84271b2e36641f185b11272518c2e985db093a05d45088eb506660ec4830407f8d76425c213924102c601d403f81430af6484c2e085d3034a068418681c91c7232c465782ee80ff490484b812902ce01fc7128e31060618ac1c3407fa9ae49040b3885100ea425c094807f207e41641c6832882e318ac9568ac880ff05c41ca924100ea058c0e4802500fe141c3c08127068e0f240bf883922be01dc3ad962e82ff072491194131d4905c6920885100ea058c59483410193433c950924103920f5434a85b105e60e0c0bf8179019206940d083a917262d145b186ab16fd03265a0849d09d609240d580c903ba02640b842f3a19e109c2168b4106320694b3982f306ae23f2216c4eb04fa20843b0867e833f2b5489880c9033e0c64876849d171602641c1847b03b9059e920807502c6425c09481671c6210b4a6b8dd4885b1e04283812707c60d1a181c075159238c20b3d24100ea058c84b812902ce41643d4878103922e9c5e69131033e43646128c4f060617945b0812b21d901fe03f8eb0861b2dfc5aa8303061a55c21cacf1d1e963952179cb7f17060bcc5c24167a48201d40b1842707c616c4973893928c6176c24e817502ce36441ca8ce482cf072449c85db0ba6109c0b383f185660ec438541679272490403a83f10af615bc0b384e71d610fc60d08ad48763113490287b908260d4440f4175aaae318c0ba43379fc60cda03fc21b087e01fa1a0d037060e3da200fc5ab0f32007a0bac44f00865154ad5810d09a2135c2dc842d02e90cee0fe8694863306841d841678a0e518c247811f028204ac03a82010f0214fc1a388fb0d5242447bd8b1f1d6d058e0fc8201093215ea094c3f102c63f2433b82070d72059c7d180e30b9210d409486651bfd04a67d1843507ae17241c586b91a5a46947e0961f08ce0c0477681292b263d12180c495176a3fca0b3c3f102c63f240b38dff07ba1ae40018faf07c62c6a0b3cfc90d724a84b3f8d8f2482047c7a290cf1f82119c28581f90675058e1f883410632058c815868f1c85058e18c834107e2058c343933107ae18720b1c6c10006020c59491a51ae2404470e93bb2332587c7b090230392058c0b38467024a2b5455f81b702f20c741808b8a86330d041f880030632412472186c703920f74920846703f61a5a18cc34107e2000c360924108ce080418c86090cda07241ee869787c61a5657589388cdb1b046e1861d086a0f24315821b12721704abe8ac5124a002c86081f08c1338a4a028ea88633490423384271652363c95090cf131a19b42279199063205e434186088cdb119c4288f6d2b2641021a0c3f10006425c33691a500061b04b0f8467040248dc808904110a20d02347c083004e152c76146878d823a7470e843507ba2b32336d2372091193eac284668c3b2b646e14483843e193a216c41309a220643b4848307f90fc68d28fb920b61aec829861d0c520fc480d838b0b92020c7598441085a119c100968b2bda0fdc49285052a823c7c848928b029a4c4a216d05b2036020c7dc8eb3043e1aec10681fd0ce208dc5d943f18cda490482d8fb920a6119c213968b124a23b433886bb0cfe1d943b38413085a18e410e824120723ddc22792df046e0fc40958b5a8cdb414c82d924108ce3ee4b4589250f0219c435d821d048230147bb8b29046d19ae425846c8c3b416c8298fb90d76417c335866d203617240418eb30c3a119cb17892921b641f471984672c5e24a486d92771e3e03bc09d80691d1e154c1e4958a8c3b1e5482d901b0b921aec10681fd043618dc5e4958f221e1872336d05d1f72490482d84670402414c35d8ac9124a24bc86088870cda38cc0e4868729923aca343c4551652041c7bb4683882619fe3d58c930bb60ec233ac68b23a919ae3358fb920b61aec920905320b6119c337c781167519b66ca845f2cfe3acc7bb82e1245d19ae82d90531f721aec80d85c901063acc7428e330c6e086c31581fd038a563c1fb83cd1e3e401481c46698a523a2a332c02707b25442331c3d718bd198687887c70ed60ff2328c0031bf119360018f9c817318c405c464b8122095a320ce4520d23cc47c283d9114918ee58f927327690c5e0308f9e8233045c08c83172b0d17362c385852045136e26d887a8b3317341fe44c18b325652206c4c1081917feaec85fe86a708041a946398d5e568a312c4390f1d188e0fe86248bfb1ae4311440d88a61032162c51d058914a615585288ba318fc2fe44cf8852133a15dc5d10575156e21f855a8c6f07f49e946358e7657c212ec59b04b911de2cc84768c4b1aa449a426987b609a2311c3d72d6d186e87196948c330e2c95d46178fa221d2294c2b519190ace15b82b285d714a481c843f1d490ace159823305d518562cd80ed02ca063a27fc46716de01d2206c169251107660ec91cb0819121e2cd8af289071cfc3b5870b090e120c27f46138792497c771435186a217ba307cdfb07b63e7a304cb0f16120bdc59d460585f201d2301c487090613f2300c0d3004517fe90688b521d917862f095b520410d861b080e08bfb1474ae645f98962030a2fbcbd1188631fc3ec8c408be72cb458a449faa5253d42b8849e8bdf127c119869a8bcb) (ReplayFast.packedGroup 6 0x114096d1a51f410116164801f040e020c21895db1b6e37f40228e03044617f2003c12900c619dc07a82c9003e09a41778df7066e16c41bf84c9028216042838431040e4ad447188e111ca424441d8007062e2cac37e82dc800f39dca85814d2d6204b406c800725910cde1ee8df6862f46643cd917485df007c177838b2c150bbe1ec85a484d304dc1348df707ba0ad63c085810a0e4ad40ad88e3091e221415f853d1e7a047c093918f1dc909a609b83d7070e1e042c08431256a056c471848f110a0afc13482b48593007c218864d0006576c6fc42b59b9a543c6f040f58252018c33b85b1003e48dc8d280f484870f441eb8f9c81eb000c1218fac803f007c92081371b1e4a84a6b8fb7023e04ac77485071e8203d41f18fab071a10dca3e40f59e821e042839463091e14fc47d908f01ae485a00fc2b506fe05042d880f5040e0bbc1648fb7003e50e2164c0f5056a37ec7cf80831cf6183c16442ef9f3e020c73d8dfb062e0b240a58fb68593009c1c5850716ea20dc45e83a11fe6123caf78ee8856b04dc7cf80831cf603d46fd8027040e0ad4164860f008a45547de42c981ea3e7c0418e7b026e37ec016843f004e0e2c7db850705de3ba409d82c924ae20dc45e88fb23f20e8404780951e820afc2998b3085df141c21f838b262e5a5a164c0f50c1d0ad66fd843f1f3e0e2c7d595e105674244464932127d2158c92b40f5a34a3edc07a8f9f248259fc0ca81371e823eac1c684372b2503d604180f4855b495c45e40f581ea09f60a082c881eb48dc7d583cd1cf646947db8507006a35447de8d25026e0e1c07a8ee8848b1ae434041eb8d4e07aa121c5810d722caa0f5ca83215905feaab8d60814b053405240458b56050c1718429089a0acc12287050de2066431e85e90b7e4c5420d81a5056a1a4ca528d44803f007c3cc842904fa12ac022916d04860cda024c2ad0556012420a410f887e1aec2e492e1043601fe5628925001656e2031d1a500c604a403f810f204a40cc80e85b10b0207aa087c07f00c6043c04e905502fe3e5471e417f800648dc821410f825205fc2c08431010601fc177810f1b8a3b2c1ec945111c623948a8883b0b623fcc8738e5b091e04ec079927d2bde39bc0a886c7024a2d7a087c10f06850d560008d4086871604724802707b215145b4945d07423e2c7f980d9091e49f479b410f8b6216042188f9500061b1c1eb94b906aa238c8a88ff30686376c0798b4d01be215c43090f312aa043c63d84eb09be31b46378491018e12f2177c12902fe160403f92370d8e0bba1aac6c70cc505fe094808300fe3ad4831817f1c6a009c10d81c907b6173a0bfd2371b32365c0bf82af80d2034607d85b10f3606240c88377239616dc1f980d12b4105feb0f8075027604ac0b1cf211ef2534c452407f80c601fc0b1817f055d0bee81382fb06490abe3608003201e0abc91b8e1b247a3a6c59491991ebe587c8b196891fb10abe10a93bb055d064e1e4939a82ff04a40bf807e82c701fc09480830752064c218816283270d540fe819282c717240b141938c56335c66a838b0d8210c42e492e10d3a4c9449280290a0a14348608e57032639aa1aec3551d4d03d607d90e502764824202840b00d2154c74784e501ea489c8b4835d03b216da1d4c07f02521b04179d48d11c610c4283960683575ad40d542518f522cea03fc06300fe40641288b291eba587c03a8201024a0c1c02b93bb233208540a6887884a30bcc031807f1c3240640948f4b1d3101fe17980630106094403f4395a546002c5e14387ad2e218c7f94329871619ac6a342f380c604a417990190a0e3594b0f807506523a641f5845f201a015c80f838d2bd90ca6283843f0d76587c03a820102e2004c1ff9585124a43049874171ac3e05c403a4319a06e0c361e68af08607049c29b42f3a46e020c09482511d6240dc01a843f0d761724562425180c609420d5c6bb03550946b0f86bb00ea1e040d5cb3b23e22fac599417f8d8252344718507086205fa064c1ab0f3d01fe80c8e311d0a3ac2031d0971b1e094403f812900c61b1ca6b80c9000638ac78b85c71d550326064858105df000c59585b120a1032686781f9165249040a8906f1c7a03248214251832a4ba403f8d9700c604a4363825085830f8ca3189390e5e127421385d307e109461f182510d023922128c3e328c624e4397842702ea16c41f19463093a123c49c872f2cce109c92085d302a209442c0852b18be049c1ee8dda84a338f47948ebd03920f74012825107e241b2124c3e30b62317a03fd09700c604a403f92130b8210c4a3b86c1086215fc5ca819f828615ec0fc83c90752118478a824880ff018c094807f0d8210c40cf940311c6457c595959b0581067e0019241084e1b042c08e271fca411c1ee81c915b23a9c59494d7033e433a124cb41233e153a0d5d0eb0aca4c4a03fd2e900fe018c0d58128837f58bc3ad8534835710c41f189390b8251dc1f189390b8210c42c081638d8207f4abe89250d164304474846102c62b1410d85c480ff018c36081292542524c6c784271656160403f83e30d023902003c007236505fe4c691b282cf170c9cd416387ba370203fc3e3075e0eb42ed817480c7425c03f906302c6363c8679055207638d416b906107aa0724920807503f2109c0b388372446)))) (q (q (ReplayFast.packedGroup 6 0x7642a98377091e02940c340a782c6029c06883598006403a068d0e3014e587c05b80530dbe07f4350885117f2058c129800301a23f5409583071eb5029e8718163014e000c1ae9042814f438c0ad80b702c62fe4350827d10a20d640018ef7014e3c5a0add0e50816101405b86df17e2056a1e5c00320210ec686e962e8683462440e416382c60d048718d65016e117c36f4341a8e6058e871816285930f341ef4171901e532a0b1c16320323a6491b900d08760e3480e80b704a62fe436f827d00ea0344ac9812b1eb9056e05b8bf904a6056a0b1c0b70dbe2fe412986a1246e0b24068812b02c6415478e8337206d058eb0f923710a201d40b18201246e587c03a8171066e0d02068c0d100d50b26872813b01a31014205806917e2034213cc6ed0df612dc0c140b7a1c6425c05b40cf84f22c4420094a308b902de06791a507963f0c05b82c91f4a0bf4b0f81510efa1f443d48587086a48dc12185310a1213dc63e8c6b1e8e238c272915123820ec21e5c2c9016e033c8d287d12c3e1ea405b86bd2c3e55b409b4251ac3e0942067c0b7019e587c8d282c90d9248dc3e887a902a2000c8fd8b3a819f469405b961f059248dc06742518fa2185c12840cf80061b243e887a9019e2cec3bd8fe4877f17248b242c9ac3e0b247dd80b70d6e0b247dd80b7234a3edc3bc83be8787316c93b42c9ac3e46941649055016e1f4403a877d0d8a469412843bf8fa20942164d61f05910cde1e6957a859302dc35f91a50fa201d43d4956c835724948ea40b7a12e02da067c6c12d6a2cea05bc0b70cee469406782c9257a48dc07d859b26f606ac7518eaf1d8239cc1e583371cbe4854452814d27b10cde95e91a51d82166c07d937b1ce6142c91b8eaf085e3a8c1c5867721ca10ac76586c12c3906ae91b84350006405c0d5833721c6414219bd237000656c478d41aba46e46940019047202e439421590512b6606aa05bd0e3016d046e08d8e70855f22940a8411b9cba229474940b785924af40679237234a0abc08d833704fa168407d937b0aae0f0c05b8e971cca3a1c1c6842f077d0f0e0018e671d4e394c4528e88877f564c74d433787a20cda08dc2c9234a0abc06785a101f64dec91b811b04860eb600183ac87633fcc77743ad9f3a3eb479f8ee703732294123837f026d046e067843505920abc07d92370b424af436381b902360eb410f833515de00acb54867322210eb6001904f202a56c478c411b819e000c07d923705924af41e4811b00ca087c57796a90ce506e691b80030d8e168407d937b0aae012c22887bd0372000c21a8b2b15662cf423088e322a20eb456c9012875b587c2ff8b09298a25944b3885b122a037c7f98588837303ec91b83c900be01940dc8039075a55e46af43ad8b4212d461b918902d650c4583433787ae3a5a08dc1012029033e16480cf0cee438cb0f82af234a3edc7dd92bd1cf601d419b967f032a433c7a08fab03f2046a19bcfbb234a3edc3c08ee91f3e0cdc7a0850b0b920c0a19bc5a101f64dea067d0e3019d0c661e186210c01033e8d282c9257a033c8318eb920b20c64b3f819524823df481f8075071a10ecac94319ac3e408418c8f25234a416483180750f525ad409383371efa142c1d4c5c90a6d0cde79291a520b2049c09586bb16c10c668d2905920c64a4c09d8f7d2c3e01d43d496b5024a2b02067d097019d0b2e20b85ee82e33c4476b8e55023710ec18340cf84fa469416492bd246e0abc06790551d620c6480c40cf8b4203ec9bd923700ea469495e8557009605c406791f117d60cdc24a811b20761aec2e482ca866f3c8435d85c918e20cdc5a74171a03a3a647ae900d0d7610ec285838d02e1033e91b8075019e40ec78886bb0b921254165cbb524ed033e2d088ff01f64dec91b80750762207c41183a90f82249c3a682d105960eb40fc9291079a033a1d8c37707060eb408dc3cd114a3de435d811a875b3c8467282010f0216dc35d85c9179a068464543a98b42063cb2e814d1e46040490a8f7a855f03ec2d091b521ca04ec83a82ae802b10ec00a4367898248121a1d2050bdd0cde3da858a85230a442fc43178716192a177c50b0a0e3db2164d0e301e90b06048889e84d310d4b1542499cf6054c7a041299096508a07ac12900c619dc00380f482eb4ba47d840f5a34a3eec7e180f51c0207ac00181751f6106662918417012a34d48ff937f0ba6470c0cc8939077e16fa0bac4270b02141c2d883e325ce24e4a318eef0e5e123c0ba8e81248204dc093853b049223ec09585471e8d09261f1858107ba2d720f5ce011f76160421882fd1f4a15141ec9451004e3d1c471945d22a203647f990e72a663bba07ad0971f763f0c1038fa501ea067e91b8fb081eb160469a80f51e8e0d9c777815b82760aba07acd3502560aba00fc1ff060d001e03186770252007c0034045a56a238c8af88850b02141c29e815b023e123c2bd8b4103f2437a00fc427003e10c42d89097008a03d497483e31bfa24e4a3184ad02ea39f401686b907ba07ac2308a570c56156a07ac43100063eb42538b9516821ae40cf4045803e081c2c0804501ea07ae35c83dd049103d61f19463084e24e42568175212e160428385b103d60b047014045803e425c32883dd256a238c8af9241026e1ae4564400781ea04a40318677000e) (q (ReplayFast.packedGroup 6 0xb4470909100f6053405d8ee5004a04ac0aa815722be19c468c8d1507ba5174a5682b501ba07140e381371132116c2de820d123a102408c862b24ae045c13a8391071e561c92786eb0bce0a3c8878777153902ee09580f325024a2c04a927d0176102424780710a720c543c08136802301340348fa71cee00b421a8011029a076403d401180d201347d382fb0b36131473b802d08ae15dc3d780111f4a0b74314832315a10046034804d1f4e0bec9b082131e7a3e9c73b8011026d0bee0348e771f460bec0a681d92a150bee0348fa31cee0e6477283d105f63cf21e8c581086a5a747d283d1290d0e660348fa30b0239dc21a80f307323cf4a1b842c873304ec03492812516589c204807103f20c5409b94371f4a521c3c087be809b01340aec90907c65154021919902ba034c49c81998046067486741938862064a057d4d716520f8c18c404d80d202bc871804d1d020664730820707ba1ae49208137024a1e040b383fe833304ac22b90e31d02109c29386b90b7a04dc23d87811cfe4a4c93c8e4d17f21ea40938b60809b0664103804707ca149ca6b9241026e0e64093804c87cb438c1038f4707ba0f941a7c34f163d0e663c0843521c6117c1cc801f1e8906668718199086a106e920841a88f704dc3c083dd0089117e22b86a10d7a03d20ccc20703320f960238fc883330f740168435256a23849209091026e01ec0a681990b963bba0ccc20703324a2a057c06901de081c0578e8307ca011c73f8e831d021a9c31484570dbe03d41ee87d10ef21ec4b298aa9225a2a921f2c20708be39841ff8213026e1ab41ee964a815f01a405783e4885b115c58f863b212203d4470945a87cb081c02383e5219d105635080f487cb07e422b86df082a115c7e48fcb07ca03d220ac4570dbe03ac2ab80f507ba090c7e78779008902be1038213026e117c20a80af008e10b2057c12507ba02ba22fc2110add10b61218fca8837099409b441584863d22200c207008d0ffe0238e7e81df10d407743f1a48238221aec9030d162b220e6d27b0bb60732023c35d008d0fae33882e687a323841d6d091044646349714069a53e01a2174c2e90ede16621a2c3e30689011e1f1844b28da13142cd92b10782011c7eb85f1075e1bfc204913f0ae605ac3e494df01da464a1d3c51f17564834243437788124e421aec45102fe0f8c1e04331838a5262185c3071fd50b9e1f1946d12724ac40238fd6830f10c40c3417f87c6518c49c84272562138cb4940a9a1c639ba04fd0e31d5501a6034817f08664a946f280a9013d0796b0f8e0682ff01a4103817e832716048cc814d253a4c6c43484b911ce064ca2a417f82fe079487182052196014c6ba84052aba19a41c0946684d33d6c9bb8f6083cb1a9c318817f2c3e2ca42198457254e047c0f2850b003e08a4233858104d2010c7ea8bbf071a4672134d2a7023e432c202843308ae021c0a6926b11c218149cd41e59e9a1e04564892b21720c2c0f2417fac3e05fc95290e31d3e3d8c008815082ff587c95286a70866115c0bf802d1fb6088c42193a722be2b24302417f86ee3992008c50b086618c47ed884310ca235400894bc80d3081c0bf80691b76438c21a8e1f254a3794054d61f003e381a034c20706ba05fc05490e31d3e10d401682052c3e4a948658069000605447b18409023e404c1708331029a09a2054c35d02fe0b9cb0f92a5015210d40018fd5003e3d6a173d3610152587c10290cb00d2047c21a82e704ca3d32173c62b081210d422b801f0c0a1ae4a45859b11c2056489f40a98a4e3994b0f8b272196142c3158e8706ee413417081ff05ce2e8c054435d82fe0d7487192a5164e3c2c74f902b2c3e3d8c0a8812516190d760bf92a52c3e0d747a68e651ec21e040ff8205254e141c3158973023e56f447d830a86ef007c743435d86ba10c400f84571d0e1814953811f015d0d762338e9d03fe10d418342fb82462c320bfc17f071a10bc59490e32c3e08148658405081609f428b903084fb4d6c116942882ff05fc59490e32c3e08149b3935b202a3f7c7b2946503fe522418342698b3644fa132c3dd04c9090e7c881d991d6204a0cfc0031f59061e2c083a682c71e040f040b38166008a0add0cf01f307e41a340a59096584201ed09721c6029401e8da501f10346217941a816f10d404088eb08b9017e3bd877d1f8500f605b8bf904fa438c052803d1f3e058c8d28fa11cee02dc5fc86a10dbe017c492868b211e2324474939b1f4648dc0ad92791f3a3b9479e9445253a12e40a691b880bf04dc7d286a1159100f68d2803d01a202dc5fc80a502c610acb4e90e5246e0eb201ec03d016e09f45fc403da34a034400180a5026e067c05b86a1014a03440018bf904a6061c73e8d291f5a10d401e95b100be3baa0c3c5c901a202dc35080a502c6000c180923702b63b9a0b1c0a5246e090a068d0e3014a0344b0f8137234a3edc05b86a11f761724180815b1dd103e67cf8003246e3e72077c4331d0503461e692371f5502968d280a4814f10c413440a5814a4af459480a701a235b47af90230a1a0facb0f845f201e0bec7ec40d1814e02945948037016e094c35090e307d6587c07c805310a207f406892b70dbd032e065944681a334141838d3c814f3fe4052d237014d017e21a80ef0276017c92c80690792) (ReplayFast.packedGroup 6 0x6de17081ff07f106c6214814322ce2c5c39585950a261144208902f06ce06d208dc50d27a903960a6826124a9028638592050ac101a61708f7e80230044003802707b20e2c00180e500d2438c92991bf22fe36146c4814d208600ac9a590490862160428392b511c62384472915103be235446e883b074218cc2b4943d0926124446d80c711ee12f2034c207000e0044072811b04520f6459480690362438c05041b180060bbc22b88d9209e412c215820b286e4b0408f8003004e0f642c0951b27a2170412b8ed48143000c050904880d300445948207000e039408d8229004e0f649379199254e08148718b272c3e075403481510afa1a849e48461092a238476e926d1e69046e114838b16524a9c8718b272c3e047c833906d1efe05443258f2881cb004410380e508aa432c102840b04f90396b0f8207000e004411480e516520f641c58b272c16119c32086a704b65482072c0272aa63ffa053cff3118642e424a90e3024e22942a080a924f23b2a026c6d1070a2c1c0be936d0a2209ac3a681b70c2a089a008c01121c6001c1ec804d014e046c5938e5b1fe6436c47292b501ca3b0c765832d24f202a208dc0a7009a001c08d81b121c6009c1ec92a52c3e4a9c13a811f0862160428393d1048506c6103800700220134053811b0aae438c1ec92a52c3e432c204859b03621b441c28477048906c609996b5165d04ce26a832d1cbd046e00381331fd9029e0268007014e2c9c8718225005a10d4001802707b208148658b8708123fcc78b859b04c24be489f40a7ab8e001a026c007009a438c75e961f2bbe3a32026cb2721c60134ae390671e524a940d892a6809b00b421a800321c6571c0e790428023004400383d903b20134053826d2bb6046a136c0a704da50dc105842b004e0f64960846b023e04ac13a85810a0e546c9e885c104ae392a13ac4671cb22294736426d814e009c1ec8fff01423b0a026c3d9009a09b408dc11b1d91095e1c5945104ae238a08dd2c108d650dc095811a84db0f645938e5d1fe6436c472827b1d9a0cb41c285a11ce20976095937084af221428588b1269d013659390e30866009c1ec8243092a4f24353804c84873ffc72d41d98022001c0ec95c7044b009c1ec820521c62c9c9528b871fe63cbc1a78edc83b3571c12190e3005a10d4001904f039f09842cd925506ee432a08cc435023106c616d8f7e802300440034197839e065a008c1b121c600420d8d5db086a10cc75f419f804e0f6435c83be825b5aa411e4119804e0f643538b88800f046409680031bf237dc00392e91bf905d621484110c7a11340a18b170b2a459c0d881b509960a5a096c119000e04b48d28119000e067c08c800702ea0f749208b29233204dc8b183e3098e3d0a0ddc5132a5a10641b5417582320764001822521c6000c0ba8435029604dc31581ff24260f7435c81ba844b4ba473c41d98232001c1038e7d086a000c7d681d921c63f0c1128fc108be0f7423088e121222c7c0ab8f42844b000c7d68d29040e05fa0ecc007023239f41218fc482334a7c08c80071892386a0e6c0031c2d071e0018e2a83770da423041558c6256fa082c09102a6041448793b4801b00348f04119800e055400381bb000e046494f8c49237e3a6c21a90e3164e3c1c01283dd0d7248f423094ad042a238c0e28205254e4a94b0f88a904ce09b408f8f5f1fb20d8c28181ff1a0d055e213844d07c60d1449c83c10399046600382070232055c94f81bb1892403caa1838d16523d7c953961f023e3f64a3e850d0452408a0abc119040e001c94f8157089e4eec11280432ab2555c9378143070203b4140415782ae06ee26790ca82af409c953811f040a46645949465164e587c7af90231e0e3f6418e809103fe0b844f8825682ab4a7c62483588233001c94f8c491d36090c8134069886622aa026c6ad1d91004683682431d79001e03480071bee00443288207194205fc026411786ae0ba2026c1191bfe438c700845f022e01346f041199652045e08b8ca1040e000c0bf8df8822f37fc2c090e31c02117c6db8435084e000c2318df911c6219408b8de102a64a749738dcc822f438c700845f1b6e10d46ff858108c6238c8af856f03f2000c6fc8e0108be0f8c2528938802301a400380111bed0136001804d1bf1004600880031bf2548c70180031bf21ab40088b291bc237fc026d4d703263732008c0031bf200442008dfe802336dc7018237044618c44bb86ad029d001e034800700220134326800321c63ec422a8b292482433c79f813703f21e043158107124a1ae432b40dd9e060e9a05dd2d724f6134c1d7404d800e01a43268069000e00440018fb300062ca479f843310262384920926d026d004600380690c9a438c068800308363ec2003c069009a004400380bb28ca3e8a05dc3dd21c63e9435c939b11c6238444288dd0a0e160421890e31f4a1ae468d82071652383ca678f3d03260afc77280bf026d001e008804d00d251947d185070b023e9c227804308ae438c0dd8fa50c5224dc3d886df000d01ee474893b04b900460268069002239dc8718fa5005a10d405d93610b363cf41ee86b908c22384848807b003e053409b913f0282102455e40bb9cee438c7d2802d086a0ecc7d1845f291a2384848807b2d62438c7d285810a0e52344718885086a))) (q (ReplayFast.packedGroup 6 0x2e3c2c98db501ca03a42e481250a1604ec0fb848f0a99004601380110a960044042802707b25832042d0e308ae004411f80830006009c1ec80310736365c66d809f1d92029c04e80851d8610c405084612a224f2447185c1091e21940a185a7277e545c7e885050a2a02a405c8e5b0122052c08481508173169c0a18429089a52941498bcf092d028611f84570d421b240314085a1c6004422b823f010600c4001809f1d920e6c053809d01421654042855719b6365c91684c502ca0a5c5c78bf901da0ae40e48b2b16462acc56a80c7097e0b348b882d311ee2bec59c8b0f12a653b2050c595089a336c22b8d97047e1a843648ecb01a222ec14b87bd09960282053c457047e020c001809f07b2029c9b08ec3256a238c8a890e71fe6123ca878e5a814f115c11f80831d92000c04f83d90152029c76192b50b02238c472891f10ca454441d8e5b21ce03cc247813b017a023caf7856c814f115c11f808319b6365c1ec85570d8e166c2628b8f0b2603b40e480a70172054455e840908fe44fc7658bf9029a05942c38b970eae0ae46378b4d059a1b9c61040b988ae08fc0418cdb07b20bc44528e5b0a9a123c8738d43117a0024847856c814f04ec0a08e5b014e0542018c0df21c6115c061823f010602e40d78dc300621ad4219838b02e63704214819f1b6a169ca7c877503c24754492868b11da23a412f8559290d067e314823f01060e2c28688df10fa052c1928db882e718a435a814e8173030c01880b9028610a48b3877508660b8c0fc833e8173037c05c40eba8d24ac401585df21624bac24140df8186067c01840b9a1c6115c061823f010606bc05c8db526c2000c6de40b9a1c6115c061823f010606bc6e08031071605ca018d0e3035e030c22b823f01063714018848f07ae02e2018c1af21c6037c6f794490061037e0d790e30186115c11f80831b8a087c219838b01be390c28692c7257d037e0188429035e438c0618457047e020c0018e2b0896144c1fe8dc50ce22c5c24780eb01731ad4219833500024f22018c0c321c606bc35a838b1c7a00c405c8e42806306bc87180031c564d841eb80c30d6a06bc8718457047e020c6f78557000638ac6e28cb5197210cc338838b289a0cd44718001006245449a7951127923fcc316862f0e3612446ed86350dd603cc26288610dbe037c5a541afa1c600441ec802708661ad49e4944d11c6115c4708d73035e0f6498e944c835f123c11f8083073606bc04e8b171d86073ca248e6e839f0e2c11841af891e0e2c24a8e5b01e649f426c8e6e833f087c2fe417387ae0e22019c2010f0200cc9ef411b83f618c408d40c3ac3e030a08cc4350862370a077d2eb237903ae1e485bb2a61038e11192be8187038c62480c281c7004407180c301d64a946f140eb8186004407181e7086a38348718151000e0e6c31580eb1b9e0be430c40eb964e030a071d0e30186004400380e3254a0e2c0758e3b1bd638f4218850d255251f2075c0eb07ae2c9c07788a5003e10c46ec40ef9b960e1c6f640eb9bde0f5c4528b271bb5038e071812b02c22f9c035920d0b361842071c01121c6081c00380c301c638f40ff862b164e03ac6eb40e38452038c1eb8b2701ca10d400f8dcb03fe18ac075c0290d3903962788db481c70f5c6f78125114a376c09d82e10b36489c8b18ab8818b161c28440c3a34a00446fe800708ae438c0418e01018637fc22f82f3000d030e0088007073616940088db7000637e406193611bc1030e21a80070a16172435c862b11390046003839b0022438c07280e3018a19dc06180271ffe050c214802707b20e6c22b82fd1f921614a1f909311c6054c8a88f4722260e82072c0c30a26081c2ca80e508a240bc2148b1709c60cbc1fe40e581860044062867708ae001c8718083004e0f64077832b12ae4f22050c0e50f261e2405040e5a3ca153a062c7d10022115c00390e30106030c01383d90736081c2d5814301ca038c07a86a127921184332848f11c21704a8b93bf1fa2153c848879301d605cc0628bcf00063ffc7d840eb998e34b458f8cfc81cb10a422b8083004e0f641038b170626123c0d880ef01d64f22068c2970902144c2d58451205e1ef445d808501a21e4c1a140d1890249e43de84512cba20641c18725240a127a062c4570dbd030e061801101a23f042188007004e0312068c0110186001c01380031f5a519473e8435018b438c7ff8fc28187030c0088007004e0e6c87180e31ffe001c1cd845703d63f22061c011000e115c00190e30106030c0628fb101a2576a062c59b0006155c01383d90716115c10384c5171e164c08c8435005a039433b8bf90b0e12d4a28945d2126238c47088e5018a4544848824b10760e84a1d9413091e06bc1a482c710ba0a7407684fd2212307a072c02d086a03948dc41198b3613142c98b8f08ae020c013839b040e0bf4663819f1ffe41f42e486b90b0e0fec46286770d161ef48dc865302ca1dd415c91892441030e22b80830006030c7d88e7902323eca061c457010603bc01383d926c2076406180eb279212540e78eee8187131422b808301de166c01383d9027603cc0758461279223842479091018613f492a9109029a15dc402818a83b3115c041839b07160bf414d83891cc1038e22b84350862038a0e7ce4d02323bc2008cc490021) (q (ReplayFast.packedGroup 6 0x154474917d03fa0954161917b0432085c47188770c5609cc8af91d50006099445b8ef7164a264406d814f0539002e0088007007e1b0400584290286011421a81c907ba118447488e111ca01c48be9091107607e412a93f500aa0d8c0a680d90b4e062a022c00b028610a4022808f00f60044003803f0d82190c66681c907ba052c0fe81b11d0e3a742aa84310b56118447188e911c2457c43b917d23aa09543ba82f70aa24f34282801324ad002e005805180220284003400b808a023c0088e9b00163a1c01f8011000e08043608265159210c44928e9d211e43049b08e65024a58ca005c08f008a00441ee8007039201ec01f86c10c8605041068abd2916238c47488e522be21dc8be883b00aa03640578e51004a014400581fd23aa4f3412a877505be0ce2057c44d225604f41488017003a12142ee910f285a134c8684045a5d20044003803f07ba2b64008800700f611340479241084e00fc36083e325ce0d1449c946307821704397804519aa3a340ab9315040218acabe8e6b209a141405c892e808b0f8c49c85c1084e4b9c22b8011000e01ec047924107ba072401f86c1015e08043c0962f0d2a0114492868b04a6423c86088e902ae011c2308e6d209a58ca057c3e328c6123c21392e71992393c0ab80471cc6048c27f40a7807e004400386c1086a2b12047d1a5011e0f740088007039200fc360961f03fa51949dd8215049e45ec44083fb0862457c3279022811f010cb2684272aae01ec59494d71c1e433c15283e3068a24e404c819d004501ee0088007000600fc03d80af011e3a5c0639014811f01ec0578011000e000c01f8457014e484c0a585c10186176404782012ca1029e03d80af0022001c001803f0186490440988e311c2457c84880a6818701ec0578011000e000c756854b004a535c78c40af80f6115c01f86430022001c11f86df015e0fd412240af9b1e00fc00880070d8202bc21990cf03f207241ee821d22f502be03d8011000e000c01f86c10c86115c8228b292482433c7b8885103f20c2a03dc03f0022001c11f86c100f602bc0618433064607f40e494da818702bc03d80c2818f087c91e40c3807e004400394051d4102be22b803f0c860044003823f0dbe1b041f181c907ba0cea03dc457007e190c0088007047e1b7c36080af28ca01ec07a40af889e010c05740b985c24872053cd471d4e5a2c744409f807e004400386c12806238c442915f037d023e0088007007e2b64744403f807e023c87181c6811f0044001803f21c6404c6c78011000e000c01f90e32026410c047904f0d8e0f740538d0d013d029e22a800308ae4904594815100ae3dbc0fd828508c1023e0088007000600fc8719013102623848488d471d56023c9208150811f10cc001904324da2ca47b740858a3e0ff201fc0850022438c01f92e91c3d02160088007010a438c01f8dc51c3e045471e86c7011e390ca4688e1014e391c1f1966702ae376c6f7812323e5029e0088007010a438c01f86c71c7a023c721948d11c2371421a83ac811f0044871803f1c3e32ec08a808f02fe391a047c011007e438c1f58e1e810b00fc00890e31c3e4ba4871803f010a390c00880071c3e1b1c71e94d71652376c0c98dee810b438c01f80112a46387a01fc03f25d20044003803f010a023c05380a18d8e0f7405040a787c6518c2479667022a115c66d8ebd0d8e396c1ee80a702ae05fc7378ec30246061a053c23f046e1b7c5f48ec8814310d40088cf1000d023ea93803e810b00fc8718043022a00440038085011e0f8c0ab9667127251540698198811f109c021844f2aae045411f84570dbe018c3e8866107c6599c1a289392b56518c18c927b1fae04342de84130c1a0612042d523007f0044003823f08ae021487180531d3e086c21a9079109242448be88e1007e02848158063291a40940a5815103f6223201fc0850022438c003808f206235d408a803f204a052c0ba403f88963a7c21a907921222384029823f007e166c26290330b2611fc3de82ca811f021400890e31d3e001c21a907921222384424893b0d6a559c2ef944d07924ac2042c011000e08fc22b90e300a65194050806300f746941284031886600c4021953100f61182018c0110d8e001a008c45721c6004404280c3000600c4715928515b100c605380850186023c21a80110062438c72394b911c623840a588772122054410d81fb1a82002c0f881ef0c4e0b8491d8dee814f0f5c05380c2815345441c5852c811f0f5c061808515b2438c0088e3d07ae021406190e3015202840088e43291a2384848843506aa438c00880c3010a02a40508e43291a238c8a88ff31bb603cc09d8865086a54449e485c1091e02f4ae5927d011e054427a8dee81530f5c00890e3010a030c0018e2b0062391c65d8cb7086a166c2628b8f0b2603b4a5c88e311c245448488ff31bb604ec2a6848f06aa0e82053cad9010b0f5c8718457018608fc0418011010a04649698dc4810b438c22b80c3047e020c00880851b8232640188dc7013b052c0d84085a1c6115c061823f010600446e280311b8e000c6de83d70d8202146dc820d028201c420485c9013a11948b288e322a20e7c247912b005236ca04ec58727e23722042d0e308ae030c11f8083002237140188dc7000636f41eb8c9b19321e042cd84c526c2) (ReplayFast.packedGroup 6 0x367a13ec0031b2909ee0018e3484f3000c81d42758006416a139c00320c509c60018f2084db000c7dd426580063e7a130c0031f79097e0018fb684b7000c69142578006347a12ac0031a49094600190548497000c6c8424580064162121c00320a508f60018e328473000c70c423180064072112c003201908660019018842f000c80d420b80064082101c0031d3107de0018f0483e3000c6b141ef800635920f5c0031e3d079e0018f2283bf000c78e41d9800637520e7c0031e4907360018ce6838f000c77441bf8006407a0d7c00320b9067e0018e368333000c82b419380063ee20c5c0031eb9061e0018ed682ff000c734417580063de20b9c0031ef5059e0018d0882bb000c7bb414f80063dd2099c0031ef904660018de8822b000c7b4410d80063d02084c003207903ae0018f1081d3000c71240e5800640da06fc0031f55036e0018d7e81a7000c71840d1800638e2067c0031bf503260018e54818f000c75b40c580063aca061c0031d6102fe0018cd2816f000c75240b5800636fa057c0031d6902a60018eb88147000c73d409f8c52110411181ff05c2422c03e408f8792071430f860b00ca13bc59b4051800637ec6ae8e2480771b6c8e74031847215ca003c5c92b91000e22b8003000e4bd401e4003ac3e00c400392a7023e029c1e490cb040a023c0a881d708ae000c6d2804b254a2c9cacf9111003200ec69f81a70b821cc414a911d0542099c10a823d00a2027c05480a31dba3cdc21a80c48153000c0478495114a3fcc7c584a31185027e2148ebd1efe0f848218091005231dc1d19067117a166c1dc40118b364f5a001c00708ae02a40478011000e000c809959f1f49017e09b805f0ced023e047809f006202dc003949f234a115c6d286b907ae075c9538205254a2c9c08f80af01f648e400c8d3f034e1cc414a916918d212845ed88e3110a45449a6943300523bea057c3d70d7210c41c580af016a570476c40b5805202d4a1940b98792229205bc007293e119c8d2823f040e115c6d2801103ae08149528b27222203ec00c803b007234fc0d382d10e620a542ee911d0c5607fc15382a122d21bfc8f8869d186e1f2c5e080291e6502d6462868b053102a611f803c813f023c0038457234a00f435c80072b3e02e4953811f175a02a410281d70022527c83292a5164e44441e480191a7e069c398829522d231a405b845d11c6238444280bf013e02d205fcfd9269a128205cc011079502de00885cd0b0240a205ace9b204647cc7af40af8f02059a054c011086210d474e40a7a54e081405a408f88ae001c01e91a5011e2c9c0538007040a432c0eb823f040e2eb42ab8011293e4a940e980fb0b3644441e49075003200ac01d8d3f23ba069c1b6922904ce1cc4168814d2a9e085409685dd009a47c405481330b0e17da054c435010202a442140a7964e001c98583d7040a432c0eb823f040e2eb4008949f01f6166c8889075003200ac01d8d3f23ba069c2e0836d2452099c39882d1029a085409685dd2a9e13f402691f10972029c760858d1781029e21a8081108621148a888cd07460edc0148f12811f4694047409f8f0207fc067408f800e2eb4985808f013e08140eb823f040e0044a4f92a5164e074c07d859b22221ae413c83c9005600ec8ee922904ce053410a812d00a2029c74384a10b0e02da053c011274e007c73240a186be184204fc0030022001c985900e811f004421784351d2d01569aa88bc808b184402240518da24db201fc6d1040500ce5d6803c8063115c01e80068023001c22b800ba65200f2003c011001600cc0e691a50022002c0198ca5194e00fc3218e1b00a215fc2c085871c3a388c22584c5000e38843de91b908fe2e3c2c9847902ca146c076918905721d3428084fd103a1b2c05f8c92800f00440058033006236ec21a80071c3601442c08e1d26c23794285803f0f3e03ac470951480a300cc008800b007e001c0288031806600440058e1b00620044019800b1c3a10c401f8007165237940fe830703c900c60198011001600c43488e2080a347b46dd40458af215dc28d804480670144001800b011e00cc0058003007e004400386c108ae027c2c085871c5238bc93c8de700aa36f421a92410642382202ac6432482214402a409fa482000c005803f0022001c360864308ae3824428809e8067002c0018033011f363c71340338006002c716955119520044003803f00aa36f401983f080ab49045948e090642379a028c15d00a2015203fc6df01e90156974805480f7424406440558016046401f8011000e1b0403d83e31272170402a407b801604646e18dc10b02027c9208db880ab086c03f957c80a3057402883e328d224e401585c1014d0146173800b1932326c0bf40458a3a02ea005c0110006002c0228051234a403a028c0450022001c001800b007e115c0288e970d82190c594961f1eb63f54428801e808b002c0088007007e1b043218457008a484c2e083dd0296214413840458022001c01f940507ba0044003803f0d82115c321800b2482214423088e922fa238c432915f0392109c03d800303fa4754abe82550b8224e45a08e0b093a12b427584d3008a3a9c6c18d811fca3c4c22a8b29240a0bdc18483fd1ed6141490b404587ba004400381c9007e1b0422b86430016214423088e51076))))) (q (q (q (ReplayFast.packedGroup 6 0x9c186824b1d0a17241ed825f040a587c03a804d04890c362cd84510a2640bc742820703610ace31581fd0796483a156c3cf1fe622f446493e9097210ec016838b0c564bfa12ac8a5048e0dec03a41eba64242649648893282507862d780d1884211ca02dc05b014b00e41f88421088e009c4a185af08de0f2474286770b9218ac1a487a5026d016e02d838b007202940f581df087e141c156907c814b016c01c80a504860ee41ed92a502ba0b44091832d0ef20ea203cc62b03fa086c8ea89252122430403c920f029a530a052c0391d0a016c01c80a50622097a052c43f071641f445e80a50a0e495a052d2a5002502160a992148027053c009832a80b700e474291fd00b6081c1c580391892064c12a80df085211342d380a5005a07d202dd1fd007231240c985a7071600b40fa8429079e10ec013838b270e123c1d082b3117900e60688039010a387c70b805b1c3a0c3470d82390b2e10ec1c6842106de37dc4a18e230ef21aec11c81e10a164f946f2430d994a329c0d8405b81a200e40428e171c3e0c346fb836900b6386a1b4c039010a0cbe8fe8238861b513c11c4085807203440428e2b061a09ec2cb80350876376c014844707160f341978e3d1fe622f484788c9288a12e49f38def012249a430c81ed83da2092197ccbb196e06c2186c0850072390c0688e2b04f6376c21091a51c7a250c72483cd021f2e041ce40a586d2545c31f832e810b00e406883f9021e02146e98df90d7617240528e2724ee500446240a5995632b40d8408587f200e4186810f076a10841fc803900520efc19b8dfd079a17240528ff30cee23143bc86b70d160f0c32d86270c9202140918de0877f0ed408783cd07c1043e1fc803901a20efc6fc810f1c510efe1df83f900720c361868dcc877f0ed41fc803907f60cdc01484211bfe37f424a85af22de0f341df43fba3fa0ed21fcc3b507e31084abf43e1aa9a450218fc12b17cd06c62cd8429028606c418f83e0876b00e41da80cf01a203a419b81d8876b00e406880e90876076415a83b5047a0fc406992a50232007c19543f1a7d606c21dac38b234a034c95281190246054c5618647253900e6068803901aa00f4112843b0462312410c949f00ea007c952818a84b308c410c80750f0207fc865820508162b941da8451046252a412c8925041620cc564403981aa00e214cc5c90d6e18ac92b89250ca500e601c803c83af17041e140399892034401c827104a2534cb0f8075114a00fe952817480730e2c068803901d6077c21d85c9007e01d400f92a5030d00fe31581d7097600fc0c381cf0a164ab41bb4245848a08ae3158348807308fc103820500524a9c0eb90652c3e44441e48075003200e469f81a70b821cc41d185dd12ba231437c822b0d161a8414c43eb8c5607fcafc40d181a20a86210928681a3034401e823903b20e2c15080d3019e08e413d83e58c5607f42e486bb07ed0a8606782b5054209ec214814b00ea07fc315809d0722050c2d383d9087e004c9c78119093612a4902923a862318ac1c585c924ee231445e868b16fa4b840c940d1a89e0f94acf827b0472076431583eb047a13142e49277118a1a2c1bb80d1237213cc0a6831102310fae1c58b7d117a209a1f2d44f1892567c06943dd83920e0a1b3c2e11e850c6eaec831b07f909de03a818b024a1e0410082cb04360d9c28783dd029a082c49288a70b421ef48ea830f0c221a841b1827687c310a420843dd84364d521ecc6a10d7e03d21ebc6bb005a0e221e8c10d05b2071a18ec13b004e083463288c7107e4b2418e941287973dcc8ea41f583ea04321dfc6770ef22f7a1decbc304310ee610b8e8503250edeb3f8119293e0bea1d6c217031610fc00f438383fa0e0a1c4c1c907110e9e369844286cf0b841b3439f86da09b21ccc03d019d0e4601e823c871f19d4481438983fa4e92009c2e10a1a07fc21f80910242455ca3e886b002653921c1c21b0705029636784470f7a16740524383849e220443f888310ee424441d8d4b28250dde3bc86b70ca50dbe369848886db07242eb43698a320ff2115c26b04de08acb20436784364cf491743599d0a034a1aacf130d7607240fe8aec800b07f4002434f829601d21a4c1ff0ef657e2052c25912b2105c46880a50af108261048074868b1b547d44343908642c219fc8ed00f502162228084867753f47b7408fa9fa410a032c08f00ca2b4c277860715ad0ce601e8238866b08041994331828208249f740638d421acc031432bac3e01d2191d68b0f023212190c62928fd0c7606c83308633142c01a8d50836b11140da40bb8e8602ea03dc44100f50c5622083ac800f0f340034063847e018a189c4390c710c2e28d840c86130a8c294430788720ef217ec4410f3d0bee00f807485f3389c7e38e3c85e7210c4658f3885c7087c90092eb0cf9000631490a521860004b4889248563164441e41b58b220ac40da883c85bb042c0ba42db834601f2018c0310ae906ae9a181aa849345246a340038006092206bc00301ad0b4e001836e85a3000caa042cd8006478a141c0030505068e00181a28597000c33342c780062e6a161c00318cd0ad60018cae854f000c83042a1800632c214ec0031a150a6e0018d98852f000c6c94075800601d214ac0031af90a3e0018ce4850b000c6cd42818006) (q (ReplayFast.packedGroup 6 0x14931800521c6005400d94d704e1006e8718015000a002c13d8025000a438c00a8d970036011c13c800b04f64a7c143826c80370014a6b90e3002a09c407890e3002a05d40488275000a425c13d8d8f01ce094200ac00529ae04f400d80052346005421384e308a200f407890e3248201d434182ed012624640b3829d021a2bd435d81c9009d00562cd8451007a00140ef824b04be034c012804701ca0f540e79223082e20dca5480150f7a2fe200dc13d000a535c0398005003600f407890e3248201d402482c702c600fc3e880f50d421e0416881ff068e0f8c00e801e807f490403a8bf90f5200fc337416382ba043408c843f07ad01260b1814e8037109c01e85a7094e050c974944b24564efc7e8801b009214545f8927a82c7077c12182d901a504f694f8004821718ac99140f38c564e32078d67f0009039e0918b30817b212c02d4097a1c6014a04ad0e3046100fe35b80f48073035401e401d80e610ec1754005800a535401c4005800a00fc00e80390b1e4a4c871809504620ce41328219005a09da04ac01d00ea00e4079858f027600f494990e3012a09b4128827b02ea00b401381c907b6350ca09848f107202f44328c8e812b007403a80390b1e00f494980790f02042c049c0cf059a09aa03cc35904bd007601c80f302760a442cd90e300e62af41069573027a1024205801d0966121488791390c3500fe01c8005091a166c949845121c603cc11f82070276163c7f690e5293e072c91380f10322102c83a91630f5205940b5822704fe098c2e882b90d361a642b885eb0bda1c2c1fa84b109f500168718039058600f40028231042e0ce4132802d01260ef2002c039007a001403c809300ea438c01f827505ba09b201fc075071600f401f878121c6058c04a815d03260f6417082b2812b10fc01682d1256607d201fc25f007e090a049c0f3236a04eca5285a709564e04214924b012e0a4c91581831fa2069424b80932ba617a41fa84cc80f300e401e807921c609ec1ed831c80f300e40a5838b007a438c079820d051a55ccb0b813d038a123c00e81ad0b82025403c80e7117a18ac5be83b880f301e4067409584be01e61ec8636800b00e4079803d21c649f4247800504da4d0413d400586220e2c03a803901e649f4247813b012a492c01e8039012a438c0b180050f020bdc0c983d900f10bde3158781087e141c5be9379124a160c20a8ac8800b00b412f824307b210fc00290af05ee01e20b1c23d019e034c21f850707b2058a188cbf300710b0e5938038846737f46f081370c5607fc17085c90a161e04119426b8d761e0415941b7836e007a085c0270215091608c82cd0c5607fc119d21d125e19620d8c5c907b64f0a085c5c907b60faa02dc38b250500fe085814e8073438c01f80390462111c02981e08073016c01f81b103ee165c01c836f1dca1aec0e4804f299906c601c805b007e166c0d8836f1dfa0a84129809d041353341e48efd0d42082421d83dd1f39082677e86a1041106c602d859b007e00e401681ef03e206c410c824504d608942629361171e164c0c5812304ca086403981fd043609dc119814106b509ae016821904ca10ec959933b0a160b7c18f818a848b00fc0f8805b03de06c410c859b0692062c0918245044a09ac147c409219509ae0f881ef0b3613142c98b8f01da0d240c581b1043244fcaf3814d02ca082c94e82b9106621ac1c0868b03222b2412cc14100e9091601f803900960ecc1ea83f51576050412c41cf87aa0cf2042c1c90d760f541c1405b807e016c784843f03ee111c01c802d084216bc23986a10da60e24772405b807200fc02d82170b5e111c0168421054211cc80886a10da610ec1c48fa280b7016c01c803f010a073c2108943298210fc104c02d23ae050409583891e7a04dc00f8fa0839f47f402d408587e2016e01f843f007200b402d826507b20e2202dc43f007e00e40168073234a0864952818b0586048c94e8869211e211c47d8081269a085410586d1070a09ac1d68208809f0f241c1403f8072016c01f8085009e0f6c0e78597004e0a841b78f1708463bba027c085007e016c01c83db048a0a842cf836f004e00b41478ff3118e20fc027941301b24dec0e48f47114a1e940a8428f8b3e0dbc0138fc3050e410a122c59f088e144c8178efd04a606c2042c03f00b600e40428f2f004e0f6c0e785af088e108423986d30bae3bba0e7c1c9014b513c7774085807e016c01c8447004e108404285af054211cc82486d308763f249119083106d02162108447004e16bc23983db0da647f40528495010a4d049f28f46814b108422384730da60db47e1403f80b600e4138803f07b6365c14d859b0362094424a934104da0d2412a8174807f016c138803904ea0f6c013839f07b631241288085007d016e052824500b600e40138e850b920f6c0e3828f039a06c4102961f009a01d411581ce848b0294122430d8ef21adc1bb8e910cb5091602d8039048a0c442628b8f26c20f6c742830d021a142c0919215075205343bc91b90ced0c361038527061a0cb42cd859308a20a7409980ed0da21ef41c281cb08f205046aa43118072016c122804b1dc6166c1888e8501be0d2408a830d06590d26228851f02c204ac12e84b30af22f9c1bd925086231144156430d8b921adc180832a848b) (ReplayFast.packedGroup 6 0x8c2007c00d007a011c1069241000a002c007801d00923d2c11c400f81fe002c354821f002a01cc283800f0a5e06aa024c38b001618a410f8441003a07f41ca40478016011c08c800524820b44194818a808f002c314821f0882142c9208005003a4afc850884b00b607da00ec23d0652085a007c15d026a08dc0fe8b58801b0504005844100e64b0c5a4826d04ca18a40028399032600b402d884b05b5002e00a800b00a206ba005c00d001e005400592a502e5003e00a82611e96024a006c015001605ccb4e82a68017005400581e700a206bc00682a708564284865821b04c1003600a800b03ce02440918051035e455c4348847087e142c315800d0805002e2858015000a04ec59381af25860984049843f1de60a9a002c00b000a0e2c02480510882003c00e9437038e5a74086850b0122048c999821300e90076024800f0072002c0678051000a166c039826d0c520074086929326c204ac5f381c701be018416f82ad1fe610144628071216e068c042401d8092002c007826d000a00e406780510c520e2c2208046801f2c9c00780150b3604a4005801d21c605d200ec00b000a01241038051001e00542cd8129030e587c03a829d0c521e0410290cb080a10240d4801d07020dd41c282b90266065c35281d6803b166c00580150252003c0028049040e01440c384952c3e01d48658405081206a495382050c520b1c014829d00e6088c0ff80eb2452063c89f811901b2045400e83cf05e503ae0b581772c82099c137812d0d42065c2e083f6801f002c19580fb0b360144220800b001e15ac871801f04e1003e593812501f6142c02880050016166c00780eb21964a9c2048179227d003e1c58441044618c417f933305c2003a07dc0050092081c005859b092a00a40778075114a0f240e980fb07020dd4942844b0782537a07dc0050092081c005859b092a00a40778075114a0f240e980fb250a0a3c89f40fb800a0124103800b0b36125401480ef00ea22941e481d302460244285805107360e2c0a6816b253a219c847886d243223ec23680ad0a7e03643ba877d17ba0f6c77185e104f6537c36b8d6e81df048c048814106f606340c8814d01b22132028c0050092081c005859b002a09840288109087603bc0f380fb025209540b9412982c204ac1048be72cc64bec30840fb87920f3c0e9819e81df4a4ca1b95a902e60bec1534051801600540248261000a014459381e680a34d840b9930b033e0f6c12a4049800a01445f0800b002a014400283db009101460289361047e00e40058005071600542ab819f034a110426c8015001608fc01c819f043e110402884c50896166c42189330d5e42c4989802b029a0f1ca47857680a308fc01c800b000a0054028819f01d200d41a1819f10ee03bc08c812b17ce0b7cb4e922f04f503be28591ea810b07e40f9405187363b8c5f08049804e00b45fa81e70276381496182a68017001400a80d5299a0a8421083c92cc6002c024802700a22fd4040c02d29aa38148718f3480a3002ca6683c90842598c5f08049871601240148ff3117a423c0288df11c5a142c0489269087600d40f6889a80a33fcc45e88c9088201447c78de680a318c430c4049a9aa37746e9821f24c2438c6ed400ba9aa002c024944f1b990126024944f282a039c6fc40498842598ca6683c91dfa380ca80805080171084b3194cd07923bf4005804921c60146a2786dd03723d22024d4d5289e3bc2005c4212cc653341e48efd0016438ca6a80a51fe622f4464833b114a091c0a8837f06621b72005c441071618a400580478a164b7446b400b8842598ca6a800b03d23b52005c4212cc653341e48efd0d4207a479f85c906620c047a74005800a3bfc002800b084e432c2ab804900a21a8c00a924100ea0cd4103804701be0a0c1ea83de80a300540b2808504c1012600a804921c60a9a024c5570092081c02380511fe2084ca1b80df038e095c12d807529fa0f5401288cb11a2219441f884b010203fc0f54081821a035c9344051884e432c1364049866607e42bd814103f601d2005c005001600540cf82b5008e012413d92f50c260142024c00b056a011c0748015033e11041db82e3019d00162cd8049030607c4002842b088208c43148081067208e491b80fb03a608949bd83c9071a00d47a89351031502060c18005009210ac1188629081210142cd802d0d4609ac0a68161031604a411284c50ae61ebc111844101de020212ec02d04b909ae2bc913f0f5e1894112425d843e2b42104c38504b904a628581290009060e21080498092035400a8efd299a0a841e496630412438c029818304d6142c13b944f1f4d09de7fa944f1f3909aea278f3c841353341e48efd21c6014c0c18efd00a608fc2938208830738846f283191c2d012600a80052196099419c81831086457c43b804904ca084c961807502560b4c16593c480930124a68807484c7112c17a4129844604a417f4155a5d60552113c821246220620e7c5072609072e1c59256835b1a948fb41a582324c2c0ae4183800a351c1324165821206bc1428046800b00140df41639dfe409a09ec5e30f62160c63c41058b060412078c3cd1bf1039ea8983cd0579024e01e819e809f1834afd404984625a2c0df403f84f65a2c0cf401d909e21dc98480ac803710fc092847c802b))) (q (ReplayFast.packedGroup 6 0x4c0a980610432109c97380e50bc60072030c051002a000c039819880b7435400940598026018402c801300a2005400191a50332034c10c924300b60392039c50d071611b442580e280c312bcb4d80032352034c15a813e80b35354009c05923fa004a02cc0590026018400a800300e63f143d293e51ffa3e0410d940e80e70164009805100fa02041508fc700e5020615080510c86000c06a82f880fb004c02c8061000601f415080d523ae4f946fe8e27023e0e5c6f5407d87aa0a84039c05100063eb419a87a51fc90166a278013a34a018402c80030026014202cc55700a200543218073254a00e4370807d01ea016421485a729f21dd401c805900a2190c2ab801500c601c41a7405980a2190c2ab801500c6000c02c407d80a210fc32180030732097c33b802d0852169c9c394f9095201f4a6c9173259e04ba03ec051002a0984352815480b30664069862900b101ee00a864300fd01ce2ab87d100a2005432192a500fd01c6028843f002a0804038809323aa458483c407180a2573c19f8924800f18a42f180070cf501868d28051002a000c79581df00c23bac0388dd725720b8c7894071800601440308eeb03be00b4150835480c3000ca2781de80b7178c35182c880a301448718003234a0942028d0e300a2000c8fe82a12085014606a83b3289e000c00a91fd20da38f47e18249011d012600a80318a26165c2108445276e3bf40a18b170562134c27681710061011e1e685e3060d00d631486a30c490016702902c8007000c028800529aa0a8401a90e30092016c030807120923c5c80983db008d01c6016800329aa53f4468884b1a8e0294073807b1f49018600182a1000a0fb40ed90cf25424f9435081f9023e0ccc03083d503c5018600194d520923c5c7b782ef020a3ec4261905080b7012401a80030542001421086290d46018492083ed075e076c86792a127ca17040fc811f00b6195449288c929fa0bbc1a387790f02128436d813680c318a403080710716002483e8781117a540c23340718006513c03881fd066501c67d187071f3901863d280028093000c3d2800305425354002801500e2012423393e500c101c600182a1000a00540384049806a438c02481c900e600b40018005002a1e0435d8201010201f48674081978640b203ec2a108420fb41d792a127ca068408f8acf068e0f54177404980e6000ca6a8005002a01ec7e58fcf026e3bc47d385070f02049c024407ba89e000a039c00329aa001400a83db00e6513c7e58fcf026e0e1c778407380064d0424a8080806b438c039850700060a84a6a8015006a37747168e470f4a384c093878106fa3884024c3ed03b6433c35080f8806b01cc00182a129aa01ec03e80350092376c0a880e72482387a024c5e3006a0e34283843f000618a43518d51018230c402483c91266087c33d87b1010a0cc426184a0810b37dc920813680fb000c3d28e0880f701cc283843f00060a84a6a807b1c56374c3518781024e003470b83ed02b501ee283843f0006535401a807d1bb618a403d8049023e4a846e8407d806a10fc001812700f64f94a208dee80f7178c28386290d461e046a680c111f6232c499853d2c920eea039c003054253542d78005002a38a46ec8e45006a039c70e924107da076c86792a127ca119c0c086a103f2047caaa834d1c8501c600194d521c64f9479a904f20e242347c440619fd63c048468f568013002486e907c8017226c46a89691266002a02dd2ed1a8d01663d8825c80a303540014049871a110498f8f8e808f3f4c02c401d87aa452a007c6290359002e33d85fb0ff5000e0078003164e002c00dd29f0129002e1c58003001e587c03a800b21c64a941388005058e05d43258274801f000c94f961f254a01d400780050759003e00584412c3e01d400f80032c3e01d49528b27001611040c3800d000a0572006c507071618a400740098b92560a001c009003601d40068bf3000500260068003001200f40028047003a04c4961401d8016110413d906b0c62351c05e8230801b003400e8003000a011ea1b8274803b0034004800b088200141688ef30721006e00e8008801b002400584410a0e006c421800d008e47340ba4047802a00342ab800b0012006c423890b0882054c0e7807e8037087c6a392bf007a0462006d43700050026001800b00e6068c006826d000a051c0c98075008e043406b812500360024a064047801618c403981a3008e000a006c00b0c6201cc0d18003001a011e005844125260e648358193005a099405e807c801b002c220810d003e01d41cc8005005a064c0fa838b24820992001c00d00ea00f40018047009209ec0fd8333001501260058047043e00f40068075009200b40ec80050722503cb4e81188093002c0068075008e42c44218877064a5a74023800b007a003403a811903f60cca023c003001a01d41cc826d000a064cb4e83d08007003403a800b088201cc3148781003a071c00281270326000c0238193024e1e04321892511f65a5cb18826501ea15bc3509612808f0c54005401d807a002cb458925212223b417e807b1a8e480498990eb0a0a0e44074814d0f5e098a007d2f32d2d000e283810d00062b0c935838b071a23ec13280df0ace14fa006c00f001a00f4109800b088209ec00286311a8e09d4425805b2482) (q (ReplayFast.packedGroup 6 0x108431480b101be142c07494d5028e1e04092944f01ee027c1c588a5092a56741e49474828f1e940a340e98162037c0749241028f513c09b40e982a61e0431490cf03f203a45b8865681d3054c120892481bf513c07240b182a604fc05880e3028e039c92080e92d16249446494fd0542037a0a3c13f2662038a058c1550122054c210813f0162534444f80c88163054c091850b08423fd40ad94d101620c8c24796c1028d02c615080b082b74744a1a4155a9aa054c285813f00ca3fd415080d682a7513c8fe800302220a8416b80d0828f0a84039413f81aa004a09dc5c920fa1aec1d84135843a05ca06dd55701b504ce3158ac90a1634ea098c6bf012904be32183d880030004905412d80023712094c0011d7904660008eaa822b000474f411380023a02088c0011cf904260008db6820b000410141018002397a07fc0011cb503ee0008e5681f3000472c40f780023932077c0011d5903ae0008e9281d3000473140e780023992072c0011cc1038e0008db481bf000473340d9800205fa06bc0011ca5034e0008dbc81a3000475340cb80023702064c0011b71031e0008e6e818b000472840c38002397205fc001019102f60008ec48173000474140b780023afa05ac001018d02c60008e88815f000474340a980023a8a053c0011d41028e0008dba813f000473b409980023aa2049c0010189023e0008dc2810b000474e408180023aea03ec0011d8501ee0008ec680f3000473c407380023a5a038c0011d5d019e0008ec880cb00046d9406380023b2a030c0011d35016e00080c280b3000464c4051800202fa024c001016d00fe00080b4807b00040574033800202a2018c00119b900b600080a2804700cc009401d8ee2539a009c03d0002469494f949f254a2c9c061820300ea029c0bf80b90191004600090e304f602d400882390106034c00981d9003a49dc46288bd118642dc84790b9000200a424a80b51652046409181b71b1601d42bf80ee803b004411c90e30b9209ea009d0e30022000405a8239164e020a008c01121c609ea008c0d300224a8412c80012542047c11e8507016a1e04009853f091e2ca45a085c10489004e950811f047a240c47d868b216e423c31581b726ee046407480012542109c32180b5089e466494f8111019e0f641a583fc8023000415a80b50452000405a80112a4603a406980cf21c6109c0cf8313126653448af803f00e9004600080b500224d2c0674011800202d4a9190e304f6034c9208b2900ea015c00f81188007000c01c800100062eb406a80c28007000c6fe944f01a5001622481690886167c9db952d19120dc411a95fb09c20042001c0050026000c11f803d003a19c401b824d1805007600080c30d5208fc3388237043a2b6c00e915f260e3a6c14483ef1fc2065457381a1296a019200ec001043a030c4408933049e0c4c0e294c71d4d004e00280030026007412894a71b463684357867100ce0f241f49043229e178c57085e3060e08340a8401d847e00f400980370d5e08fc3388449294e0934aac9301046a529c0e181bd05560adc01b84492ab2107c92296210576008c00e820f005a0ff432f93cf019500b6089848b24b2026200ec2ab056e2b8c0d381d10cba1cc405883fd0a420f4a009c0011d7a08fc33882370422087456d4005800a1abc00940058002034c6e08e1b0006438c71e92910842389c021800519f1005622480d08027000406984211b82112433880130a8611cc71380050bc6010459a4013a1c6034c11f86710dba16b400080d3074a3702002c0011b82034c2248087084205ec0354003800207e400190890185000e00181f9211207e411f8083219e0862001c1f921c1000600e805100263a140098003002a000401680051c7e429c1508e2680270014000801d0026014400a8003006238fc70d8e3b05ce0b8c7134031805a00040098015000600c40b1906880630074199801d03fa0142016c0050002007411f8051002a000c0cc80d300f2086419a924100e90016000801d0026014400a8003000a090c0cc930b05c60392002c01d0002004c02880150006325495c906905c64102000c001002a00c4002800108520074028814322ce1dd40168201069d00b6028801d0d5218a432b93431249001600291fd069d00160008015000a00c4000801500b5001600e8051040200042c78015000a079c014802d033e4c2c080933e805b016400e40058092000600e823f00260054002800100723912000c0130002052c2334001805a5ae4002801d047e004c00080391c39000600e805104020074028821f088218a4861892511da0c8449788870d520004305824e805b0074002823f00260e42002c01d002601440a58467066a00740288013005a00540d796b9000900768d2801c80b7468c0df401d802a000c00e8199289e3f1200ed61f00260054001801d04be090c2cd812900b6034c0168003029e01d404f805080b7000c00e825f0026090c103805103a64c2c1e48fc701c90076a27801300a2000c7e080d5054211146fe96bd1f5a07a47d040138026535400e40599d0a014200ec01d047e004c2ab8051002a190c001806300b206649c080f71fd201d43ba807080b3016400e80510c521aa412e87b1047e155c03d401d80265354001805b04be0074952814e803b0054001819900b2) (ReplayFast.packedGroup 6 0x438c01e8023007e005c2138019a662041200bc005023602d427194d1000a046c05a927901b21ef4871803d005a07f4228800b0a4e01d4092801f0f020b8409986a11aaa0d8c1a8893f1241002e00b800b23fa005e00b800500b6111402d90e3239e04a436780b1016d005e002801700b6438c21094cd29aa04a41e480fb016218ac05b83a7022207f4ae883ed00c1005e289859521c64efc21481430aa2116400594cd036a0c9c3ae400b800a438c02880e9013a02d2002c1b3003a54b42cf8017001605a400c80a1000900ee01383cf0f4d0076005816908a600740d98c89246654b2018c77901e5007600b81b317f2002c1b581690b3615dc579851d0c2206cc185801d002e114c05d90e32c3e3224a9680830f5257ec10584db03090076103823f05520066005816908a6030200bc1690b4258dc2298017003200c427c8045284200ec00e404589c2103a00ed52d02d210940058234803300748718019040e07c411f80828033006400b84d702d21684b1b845309f1007600c84a70032005c00584d324be12b426292bd002212040b485a12c6e114c00e80450f761f0405d927b0e16102cae9914f0bea0a8c0464019802e05a42d0963700164af422980191fde0c2c26291a50022007402287bb084e4b5a00ec11d050a059c1258295261a365a00cd3730086002c0d991a51652438cb0f808300ea089411881bf04ca08640c582d30f020e3421c963a802f06cc9b985a102d215dc3e0800b24ba54b2005c059002e1024a68800b21c64d2c0418095234a086413280170a3e062c9b9804300ea015c00f400b802e147c2828409234a4dcc00c934b257a05a422989410b3e5a049f6952d21c658dc35082530d1a0dc427084df0792085400e8e0f0312063c866811f06c60de4a6a90890f5207e43ce85c100aa002c02980970a063e845cc9028812f025c79e8133026d025eabe892f110e2c1202ac055012e009c1d188c522fa2c12051cf7f03924d540af4097ab1e017e6f78e3d055e376a02ac0550466380202ac05f026e009c0a5830307460154767401782d2005c2cf895b0029005e49890e3234a4dcc00b934b08a6020c105809504ca0864098877901ba07f48ea818b124a041c195405980b20b140b4859b2c6e0c2c707937301fa006493d912680b3548c01890e3052a0e346cb811d02ce081c8d2924129ae092c03a82c700ae5802015c3ed2a69003e22481e0800708e421080a30472000c22494f280071a8404b832f1c36003c0018e06801f08e4007846929a1003e11c80a30b46003c70380970d42386c001c35d0016387411c80031c421b3c7118583012e0afc2a48de51ba21084055400f8472000c71086cf1c46025c0058e1d0146329c652800f1c361de4707802b1ba2016449590b92392048c5948de480b3000c710809704721b3c71187790da637dc35091d480570de48b5400f8472168c051400b83ca438c70f80031c4208e405182f100161a8436786d31bee08040078e1b02d2167c9e3895b05aa147c08f81331bc9003e11c80031c42028c20e81ba8017002c6f282e121c6387c0ff80031c4208e405184491c2a386c3c08107024a04cc45388fb061e0afc2bf87f908e611d471184090f7a11fc26f82268017438c70f862b0006388411c80a3089205bc02c8e23011623045d5822d023e0b7c8d08df6800708e4051800b1bee003c00181e50056045c6f281451c3e087428783451c450516007800303ca08e4051802b022e3794285800b1bee5a2c0a28924805708e421080a303ca003c001800b1bee387421e90e31c3e18a4b45892502c62ca49f68de5005604940ac41459a9a519470b402b8792002c6fb86a90c5208e405184490116466404382151c2e00ac61d40c181163cec11a400f8182387c11c841d014611242d4919b19f2003a060c0c11c0e1e8411c8ca7194a05145ea40c1801637dc10e86310472107405181490b525a042d987ad1c3a1a847118de5044247da007c3c9001637dc3118e168017028c0058ca50451002e11c80a30892002c36c8e1e8017058470e8239014619c422481632d020b949f686611c460f2400580030f5a37942868239014611240b28089042a003c4998e950182385a0b2c0a30056010c117400b8f621a84314843d0a4e141c2c187791516320c005911918e5058e2d7823882c3108411c4117884211240b78bab2d1a045c04540598892147c0b783728063094c77e8031088e094c0f04031840e094c2d78015047e0aa4155823b00621c0c3e78253053e035402c83c503ba1abc0e48ba9174219e45bb415b81aa034a006c01f030e05cc006818a82ab438c004807c82971ea402f813706ce2c2a099c2e102650526224914c81c30d7c070411b8012438c01e40e980b60024322803c801319c405880e90012016c214814902964e5403a8237034600b42c78d5b1fd2024c06c90ef087a0b84501811a801302c40aa80750f0203a409f803f00120414213906b25a24b9c06c83c90092142c0178d5082ab56cc074c0b1027e05540748105005a4cc401f40e981620554016815b0162016c09f803f01d24ba4024415b81620554016813f248201d410086a9017e00fc3388781024e03a402482e707c60e4c0494155a93e02c48d2805b040a04fc01f80750f02433c004810481d30f5431140dfa89e0422058d3e502a6)))) (q (q (ReplayFast.packedGroup 6 0x196006825e80c700347d14061801a3e8202fc00d1dc9016e00681c680b300347784055801a3e9a028c00d0dbd01360068f3c809700347a34049801a3d0a022c00d1e91010e006810c808300347d6403f801a3eba01ec00d1dcd00de0068f9c806b00dc002403381160012016c087000900ae22480048053010c00240178a16005a012d0cf254206740594023800a453c2fa8041210d0086002836101c2022a00dc2d1048614340a7401982a2008409381211efd0036a27800c801f003c0024011824a0062006c01121c61a8400290cb080a0c24953811f040a4a7c624823f040e0024000961f164e01d400e93490036003412181df0432053c18b819880370004004817504ea006c1388317054d003600c815d02e610f4006401d853a0a5c14d801983fe04ca008c00521c608fc1038bad0006000462490cb254e4a7c102961f164e101408f80190022036c14081cd04fa07bc1e7839d052d004600290cb080a0c24102955d1d160a941c0801080330014184955d070a05f49b681d51d15005e3c0862b05c2487449789050cb21d6c29f4011800a432c10284052aba0042009d6bf0009002659480058012535400240098002006400b80850026141c004800521c6108408a89430152160c3bc801d23b214f200ec0190026005c042801d00e60e3421b90e32632045200bc01d0026002400b80f901320f347f988c50d16438c03e85c9000a10844a1830d00f5005e283801701ae10dc87180ff000a10844a181010ef2438c07f838b0531005e002842121c612540118119002e0f247f988c32172250c5d88070802f438c08c8495000a1084803940700f2005c0384023800a035421b84950052000c1e792af117a001421090e31286008c08780628047141c0e5401380260076150800480270064009806101f60014068813f0006438c094942f289e0442004c013004604fc00440198026001400c8081003a009200cc019000a00ac93180050012012c09c815a8057006400980d10382001200cc01d0031009606a8008804700140a980b68033001400985af01aa000c0048019000a0fb41d992e5276204a4a5a85e307aa3fd401a855918b900769318004802747f4002c005234a016a002c01302824a9c871802d002600f4002933124820412009c013003a4a7c0824013a1c600f401686bb00ea0804009811f00ea438c01e812b0266036200ec005004e01d4871803d0f0200740d84013800201d401180bf00264a9c016401380260024871803d03fe18ac093800501261e04028823f025e4754099892501b24ddc998804902ae0412011c07500462c9c0164023a1c600f40ff862b0002024c3c08005047e04bc8ea892526ee451402489090209007687181ff0079002600e92a10032046ca6a90e30032002408a800301fe175445e80011fa6055200ed0e300320024095811b29aa0504011801d0225008ea27811a803300640018023023e02dc012814101d5009605a8025289e02e2012d0e300ce1e0405a86bb040204ec053969b07da518c1a380c3091e141c0128077017a20e4173922301dd008e8eb80b48033000c00c80b9016a438c03396b92662029a00cd44f0169005e5d886bf0ef20e3a008d64104dd002e174816d06ae022a001c00b000600ac8718e008007006400b80032d7e004200ccd8f0007002c01580cf0032008c1e480028047168c00b40038006002c015801921aa373401480231c06033c94790888033002c01580cf006600fc005802b1bfa033c00b80031fe6230c85c804500325a5c4528dff022e3782022c00b00561e94067403f801600ac00b80030792008c6d380f080573124a2780108047008c8d280108047005c22a800b0f4a008c8bf8089010e08540158033a9aa3732015c00b0c56005c00c81ff029a026c8fe85b502062ca46f040238016005c00187a50032108422a804300da01ac0fc811f0c56513c6fc85c9079a008c6e680292bf242043c086a1277a37f2011c00b015643541194019859e04da00bc00b01be0012005d1a50022108400082a121c6002c09680cb011e034c03594d1086e04ac064801f01c5002e87180110b5e0a8421090e5005654d4594968100060f24350806b29a2422408f805f03f2002c6eb83371c4d002e1c580012aaa172400589430c56563c08595d1043a0eaa005d6b50a6e372c6ed8dcf1bbe18ac17091a0800b004c01f4001a1c6008c00280170002002c15080788017008c00b800500020354084803301ca006404f800b079e53543d284e901ed008e0118033a7ca0002011c001000a008c063803301aa038a019c00500324cc407340238002535400c80010b3e002c0028023022a03fc24a802902460244a6683c91fe6229490a88c302a205344298141238a02b2011c0230066002c00c8001000a1084a6893310d76048c0578201026500ce0118019000a4cc406240238002001401180d500c9008e0058019000203541f28002803b438c05880ff018e0b040a840199dfe000200bd44f0003001400b929f164e000495280d88003002c2858005020a046c05a90e3007a014429380bf02460814b0f804d00ea00041d440178b360014016800b21c600f408d80b5004600fc293801700661de435f8019084e138c5fc81c9248219fc03a8ba706ca43646274019800a438c01e8023003200fa00bc005005a) (q (ReplayFast.packedGroup 5 0x5440098047002a3c2c7978edd05c2137479b89431f9a3cd401f8f16802b1e9421090e5001200640008003000e054400982a1001e014c1ed88a51f063dbc1ce803f1f16250c7c44003884243940158035005a1084036804323ae025c013800902ee05ec001801501520fcc34283d307f9011e0fc91d1008e433c058404783fa008a022c09b1ece00448144043819a11c40cd8002806708540bc8032804f00ac01a80888007009c00140398072000a01ac03500050106051807a807f1abc0234005800a0c6a01ec135004500ee35d8022806f4cc4003402f80ae008a013c03500b900360068022802f02d41384007800e008c0498017015e0f9c3449504802f001c01183e70129001e01194d5005e02740118007002e00f41e7802721c601f42e4822b028d00be0118007084200f400b85ad1286005402c86d503d20292003c007006e00bc0008072806f001c01b802f008100de21b800721c6002400b838b005e01ec024828b20f900be8fe8022800f005c0008007007e0f3c0048087114a587c04f4007804610840048007010202b40918017114a091c1ce809f06fe0272003c009004610842838001002e1254013802b079e00bc21b92af007622f401b839d27a202742af855d014e473c4a1921500961a840038044806f005c1c581230102021c87184370a0e495c02540238166005e0118013002e363c03240178046004c05a805b0012010c09190e300ee109c920806d00ea07e400b402380ce008c8fe80608047008c847806729aa002402f804d24d2475c0a082e1013d008e000806300ce16bc015806f00aa02dc01b80b900f2107c0538023013a008409e40b98002018c283806701aa3fd400140b78542019a037c0670842250c04e806f21c601e2037c067084223ec492802b0c564d343bc811f00de07e432b86a103c102d686a90e32c3e01d404180b50432019c0588009285600440c540b59212020c05a94d70449007e1258167003e365a05ad0d5000202cca6b8219042e10dc87180092c3e02c417d818a8167438c04140b1810608c2005c5f322120c12002c00b00090036006812e815f1b3400240adaa6e001200ac015000901fe006807e8073003401c404f801a013a055c00d01e902a60069210814f16cc00240a1aa6a001204fc00d026d0276006867681370034a6040999c1e001204bd559000902560068da70009020e002800d0105024e9dd8004811f4f1c002408da3320012045c6fd0009015e02b8004811302240024087801a3d12042c455000902060068f3e80fb0034777407b801a3f0a03cc00d1f4901de006826c80e700347e04071801a2fe2033c00d04c9) (ReplayFast.packedGroup 3 0x5284341827301560016152800101da1d342d88341080e1ee430185248007108405083c9001e1a8401c80070542439400480010006004c023806b0f4a47f408f8005001600dc8118f5f1e0e403c28682e10c465754813886b128622b41a98044801700dc7ec40058002004c00284670a0e00dc7ea8623071a10dc7ef803112861282002c62b15920044492803704d1000e8eb91fd0f4a108487280090002000c0038151005600547948f7f20ce01a428695d510d642dc192906d128600840a8800720de0d943d4842121ca002400c802b000a011c00785af0d42002c0198040802b1e9421090e5001200640008003000e))) (q (ReplayFast.packedGroup 2 0x160028070801f109c01483e3011a0ebc012946280170004003800300760144011807f0fa200249208d8f00ea1ea43bd8365189e013c8868c05187a0b8401e40078006008c05a80470162365c14d8017084e000492080091b1e006c03a801902ea094417080912baa227c43582a7115a021404780990116) (q (ReplayFast.packedGroup 1 0x340c5961f234a01d40088218800b109c003800300160214000800d248200246c7806b011e022c03a8683023e0074007802f003e0264002956d0155) (ReplayFast.packedGroup 0 0x87180030106001c00280010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39631 : (runProg 6 (evenMask 217) (s39631,get4 s39631 0) p39631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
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
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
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
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h38 h52 h70 h72 h80 h82 h85 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u70 (R u65 Z67 65) 70) 82)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s39631 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3294,Z7724,(R u1 Z3 1)⟩,⟨Z1110,Z4364,Z1110,Z1110⟩,⟨(R u37 Z1885 37),Z5579,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u52 Z2652 52),Z6826,(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨(R Z326 u5 5),Z3546,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1307,Z4656,Z1307,Z1307⟩,⟨(R u121 Z2093 121),Z5851,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2831,Z7115,Z2831,Z2831⟩⟩,⟨⟨Z621,Z3746,Z621,Z621⟩,⟨Z1511,(R (R Z4839 u8 8) u72 72),Z1511,Z1511⟩,⟨(R u108 Z2274 108),Z6252,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2940 121),Z7246,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 Z816 80),(R (R Z4012 u8 8) u72 72),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u80 Z1649 80),Z5354,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2437,Z6578,Z2437,Z2437⟩,⟨Z3178,Z7386,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3315,Z7747,(R u65 Z33 65)⟩,⟨(R u21 Z1162 21),Z4444,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 (R u70 Z1935 70) 101),Z5634,(R u101 (R u70 Z1935 70) 101),(R u101 (R u70 Z1935 70) 101)⟩,⟨(R u52 Z2668 52),Z6846,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z471,Z3589,Z471,Z471⟩,⟨(R u91 Z1379 91),Z4708,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2148,Z5984,Z2148,Z2148⟩,⟨Z2859,Z7135,Z2859,Z2859⟩⟩,⟨⟨Z677,Z3794,Z677,Z677⟩,⟨Z1538,(R (R Z4874 u8 8) u72 72),Z1538,Z1538⟩,⟨(R u101 Z2320 101),Z6462,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2973 121),Z7269,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u82 Z922 82),Z4080,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R Z1734 u38 38),Z5408,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u80 Z2471 80),Z6662,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3204,Z7646,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3382,Z7782,(R u65 Z126 65)⟩,⟨Z1202,Z4532,Z1202,Z1202⟩,⟨(R u37 Z1974 37),Z5735,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2748 u85 85),Z6873,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z510 u66 66),Z3635,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u27 Z1399 27),(R (R Z4766 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2197 108),Z6102,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2875,Z7162,Z2875,Z2875⟩⟩,⟨⟨(R u80 (R u70 Z711 70) 80),Z3835,(R u80 (R u70 Z711 70) 80),(R u80 (R u70 Z711 70) 80)⟩,⟨(R u27 Z1559 27),(R (R Z4903 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2355 u38 38),Z6500,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7335,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z979 91),Z4168,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1812,Z5461,Z1812,Z1812⟩,⟨Z2541,Z6742,Z2541,Z2541⟩,⟨Z3247,Z7673,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z3439,Z7815,(R (R Z190 u66 66) u72 72)⟩,⟨Z1240,Z4592,Z1240,Z1240⟩,⟨(R (R Z2034 u8 8) u38 38),Z5775,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2790,Z7056,Z2790,Z2790⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3689,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u21 Z1455 21),(R (R Z4808 u8 8) u72 72),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2258 108),Z6190,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z2909,Z7187,Z2909,Z2909⟩⟩,⟨⟨(R u80 Z754 80),Z3881,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1598 91),Z5188,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2392,Z6536,Z2392,Z2392⟩,⟨(R u121 Z3132 121),Z7357,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u21 Z1044 21),Z4280,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1845,Z5537,Z1845,Z1845⟩,⟨(R u52 Z2597 52),Z6767,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3272,Z7696,Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3301,Z7731,(R u1 Z9 1)⟩,⟨(R u70 Z1135 70),Z4388,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u101 Z1891 101),Z5588,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u52 Z2656 52),Z6830,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3563,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1345,Z4668,Z1345,Z1345⟩,⟨(R u121 Z2106 121),Z5857,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2839,Z7119,Z2839,Z2839⟩⟩,⟨⟨(R Z643 u5 5),Z3752,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1516,(R (R Z4845 u8 8) u72 72),Z1516,Z1516⟩,⟨(R u37 Z2284 37),Z6262,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2944 121),Z7252,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),(R (R Z4028 u8 8) u72 72),(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨Z1659,Z5376,Z1659,Z1659⟩,⟨(R (R Z2458 u16 16) u44 44),Z6591,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3187,Z7395,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3321,Z7758,(R u1 Z44 1)⟩,⟨Z1182,Z4464,Z1182,Z1182⟩,⟨(R u101 (R u70 Z1940 70) 101),Z5656,(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,⟨(R u37 Z2703 37),Z6851,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z479,Z3599,Z479,Z479⟩,⟨(R u91 Z1383 91),Z4719,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2155 108),Z5993,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2863,Z7140,Z2863,Z2863⟩⟩,⟨⟨(R u80 Z698 80),Z3813,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1542,(R (R Z4884 u8 8) u72 72),Z1542,Z1542⟩,⟨Z2330,Z6472,Z2330,Z2330⟩,⟨(R u121 Z2977 121),Z7280,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z4096,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨Z1752,Z5414,Z1752,Z1752⟩,⟨(R u80 Z2476 80),Z6702,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3208,Z7651,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z139,Z3388,Z7788,Z139⟩,⟨Z1210,Z4548,Z1210,Z1210⟩,⟨(R u101 Z1988 101),Z5744,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2760,Z6882,Z2760,Z2760⟩⟩,⟨⟨(R u27 Z531 27),Z3642,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1404 27),(R (R Z4786 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2205 108),Z6126,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z2879,Z7170,Z2879,Z2879⟩⟩,⟨⟨(R u70 Z715 70),Z3854,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u27 Z1570 27),Z5000,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2374,Z6504,Z2374,Z2374⟩,⟨(R u108 Z3090 108),Z7341,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u52 Z1008 52),Z4204,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1818,Z5495,Z1818,Z1818⟩,⟨(R u52 Z2553 52),Z6747,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3259,Z7679,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72),Z3446,Z7835,(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1250 u72 72),Z4608,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2049,Z5783,Z2049,Z2049⟩,⟨Z2800,Z7060,Z2800,Z2800⟩⟩,⟨⟨(R u80 Z592 80),Z3694,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R Z1495 u85 85),(R (R Z4819 u8 8) u72 72),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2262 108),Z6209,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2924 57),Z7230,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u80 Z759 80),Z3887,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1628,Z5328,Z1628,Z1628⟩,⟨Z2404,Z6546,Z2404,Z2404⟩,⟨(R u121 Z3142 121),Z7362,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u21 Z1053 21),Z4300,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z1851,Z5547,Z1851,Z1851⟩,⟨Z2632,Z6771,Z2632,Z2632⟩,⟨Z3276,Z7702,Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3305,Z7736,(R u1 Z16 1)⟩,⟨(R u82 (R u70 Z1140 70) 82),Z4407,(R u82 (R u70 Z1140 70) 82),(R u82 (R u70 Z1140 70) 82)⟩,⟨(R u101 Z1896 101),Z5594,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u52 Z2660 52),Z6836,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R u1 Z411 1),Z3569,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1352,Z4680,Z1352,Z1352⟩,⟨Z2122,Z5869,Z2122,Z2122⟩,⟨Z2850,Z7125,Z2850,Z2850⟩⟩,⟨⟨Z648,Z3758,Z648,Z648⟩,⟨Z1526,(R (R Z4856 u8 8) u72 72),Z1526,Z1526⟩,⟨(R u37 Z2296 37),Z6450,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2949 57),Z7257,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),(R (R Z4039 u8 8) u72 72),(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5383,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2463,Z6606,Z2463,Z2463⟩,⟨Z3195,Z7635,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3337,Z7766,(R u1 Z99 1)⟩,⟨Z1194,Z4492,Z1194,Z1194⟩,⟨(R u37 Z1960 37),Z5668,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6857,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z488,Z3613,Z488,Z488⟩,⟨(R u91 Z1388 91),Z4732,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2159 108),Z6000,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z2867,Z7146,Z2867,Z2867⟩⟩,⟨⟨(R u70 Z702 70),Z3818,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1546,(R (R Z4888 u8 8) u72 72),Z1546,Z1546⟩,⟨Z2341,Z6482,Z2341,Z2341⟩,⟨(R u121 Z2981 121),Z7285,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u27 Z945 27),Z4112,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1763 u66 66),Z5426,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z6710,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3219,Z7657,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3415,Z7795,(R Z164 u8 8)⟩,⟨(R Z1225 u8 8),Z4564,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1998 101),Z5749,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2771,Z7043,Z2771,Z2771⟩⟩,⟨⟨(R u91 Z550 91),Z3651,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1424 91),(R (R Z4792 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2250 108),Z6136,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z2894,Z7177,Z2894,Z2894⟩⟩,⟨⟨Z738,Z3861,Z738,Z738⟩,⟨(R u91 Z1584 91),Z5075,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2379,Z6524,Z2379,Z2379⟩,⟨Z3105,Z7345,Z3105,Z3105⟩⟩,⟨⟨(R u82 Z1018 82),Z4220,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u52 Z1824 52),Z5507,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u82 Z2574 82),Z6754,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3264,Z7686,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),Z3465,Z7846,(R u70 (R (R Z298 u66 66) u69 69) 70)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4624,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2060 u72 72),Z5839,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨Z2806,Z7066,Z2806,Z2806⟩⟩,⟨⟨(R u80 Z603 80),Z3716,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1500,(R (R Z4823 u8 8) u72 72),Z1500,Z1500⟩,⟨(R u108 Z2266 108),Z6222,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2932 121),Z7236,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z768,(R (R Z3988 u8 8) u72 72),Z768,Z768⟩,⟨(R Z1632 u16 16),Z5333,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2427,Z6552,Z2427,Z2427⟩,⟨(R u121 Z3150 121),Z7368,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z4323,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u108 Z1859 108),Z5566,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2642 u116 116),Z6777,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3280,Z7707,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3311,Z7742,(R u65 Z26 65)⟩,⟨(R u21 Z1150 21),Z4428,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5602,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u52 Z2664 52),Z6840,(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z455,Z3575,Z455,Z455⟩,⟨(R u27 Z1365 27),Z4696,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2140 u44 44),Z5958,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2855,Z7129,Z2855,Z2855⟩⟩,⟨⟨(R Z668 u69 69),Z3764,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1534,(R (R Z4862 u8 8) u72 72),Z1534,Z1534⟩,⟨(R u101 Z2311 101),Z6455,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2953 57),Z7263,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4056,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5401,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u108 Z2467 108),Z6620,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3200,Z7641,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3352,Z7771,(R u65 Z116 65)⟩,⟨(R Z1198 u85 85),Z4516,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1970 37),Z5696,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2732 101),Z6862,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z504,Z3619,Z504,Z504⟩,⟨(R u91 Z1393 91),(R (R Z4756 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2170,Z6019,Z2170,Z2170⟩,⟨(R u52 Z2871 52),Z7151,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z707,Z3823,Z707,Z707⟩,⟨Z1550,(R (R Z4898 u8 8) u72 72),Z1550,Z1550⟩,⟨(R Z2350 u38 38),Z6490,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7292,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z970 91),Z4136,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1788,Z5432,Z1788,Z1788⟩,⟨(R u121 Z2516 121),Z6737,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3239,Z7662,Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z177,Z3433,Z7807,Z177⟩,⟨Z1232,Z4576,Z1232,Z1232⟩,⟨Z2016,Z5755,Z2016,Z2016⟩,⟨(R Z2778 u38 38),Z7048,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z565,Z3665,Z565,Z565⟩,⟨(R u91 Z1428 91),(R (R Z4797 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2254 108),Z6158,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z2901,Z7182,Z2901,Z2901⟩⟩,⟨⟨(R Z747 u16 16),Z3868,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1591 91),Z5088,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2385,Z6530,Z2385,Z2385⟩,⟨(R u57 Z3112 57),Z7352,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u82 Z1029 82),Z4244,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1831,Z5516,Z1831,Z1831⟩,⟨(R u82 Z2586 82),Z6759,(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3268,Z7691,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z3522,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4640,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2064,Z5846,Z2064,Z2064⟩,⟨Z2824,Z7109,Z2824,Z2824⟩⟩,⟨⟨(R u80 Z608 80),Z3724,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1505,(R (R Z4827 u8 8) u72 72),Z1505,Z1505⟩,⟨(R u108 Z2270 108),Z6228,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2936 121),Z7240,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z3996 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1644 80),Z5337,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2432,Z6564,Z2432,Z2432⟩,⟨Z3172,Z7374,Z3172,Z3172⟩⟩,⟨⟨Z1095,Z4348,Z1095,Z1095⟩,⟨(R u37 Z1879 37),Z5575,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u52 Z2648 52),Z6820,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3284,Z7718,Z3284,Z3284⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3295,Z7725,(R u1 Z5 1)⟩,⟨(R u82 Z1132 82),Z4375,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5580,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u52 Z2653 52),Z6827,(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨Z343,Z3547,Z343,Z343⟩,⟨(R Z1329 u18 18),Z4659,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u121 Z2096 121),Z5852,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2834,Z7116,Z2834,Z2834⟩⟩,⟨⟨(R Z639 u5 5),Z3747,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1512,(R (R Z4842 u8 8) u72 72),Z1512,Z1512⟩,⟨(R u108 Z2275 108),Z6254,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2941 121),Z7247,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4016 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u80 Z1651 80),Z5359,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2438,Z6580,Z2438,Z2438⟩,⟨Z3180,Z7389,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3316,Z7754,(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u21 Z1164 21),Z4448,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1936 101),Z5641,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u52 Z2670 52),Z6847,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z472,Z3593,Z472,Z472⟩,⟨(R u91 Z1380 91),Z4712,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2150,Z5986,Z2150,Z2150⟩,⟨(R u52 Z2860 52),Z7136,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z678,Z3799,Z678,Z678⟩,⟨Z1539,(R (R Z4879 u8 8) u72 72),Z1539,Z1539⟩,⟨(R u101 Z2322 101),Z6463,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2974 121),Z7270,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u82 Z924 82),Z4084,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R Z1735 u38 38),Z5409,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u108 Z2472 108),Z6664,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3205,Z7647,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3384,Z7784,(R u65 Z127 65)⟩,⟨Z1203,Z4536,Z1203,Z1203⟩,⟨(R u101 Z1985 101),Z5736,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2753,Z6875,Z2753,Z2753⟩⟩,⟨⟨(R Z511 u66 66),Z3637,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u27 Z1400 27),(R (R Z4782 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2198 108),Z6106,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u52 Z2876 52),Z7164,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R u80 (R u70 Z712 70) 80),Z3837,(R u80 (R u70 Z712 70) 80),(R u80 (R u70 Z712 70) 80)⟩,⟨(R u27 Z1560 27),Z4938,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2356,Z6501,Z2356,Z2356⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7337,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z980 91),Z4176,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1813,Z5462,Z1813,Z1813⟩,⟨(R u52 Z2544 52),Z6743,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3251,Z7675,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3441,Z7816,(R Z191 u66 66)⟩,⟨Z1242,Z4596,Z1242,Z1242⟩,⟨(R (R Z2035 u8 8) u38 38),Z5776,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2792,Z7057,Z2792,Z2792⟩⟩,⟨⟨(R Z589 u44 44),Z3690,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u21 Z1467 21),(R (R Z4809 u8 8) u72 72),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u108 Z2259 108),Z6194,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R Z2910 u116 116),Z7227,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u80 Z755 80),Z3882,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1606,Z5204,Z1606,Z1606⟩,⟨Z2395,Z6538,Z2395,Z2395⟩,⟨(R u121 Z3136 121),Z7359,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u21 Z1047 21),Z4288,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u108 Z1846 108),Z5544,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u52 Z2600 52),Z6768,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3273,Z7697,Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3302,Z7732,(R u1 Z10 1)⟩,⟨(R u70 Z1137 70),Z4396,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u101 Z1892 101),Z5590,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u52 Z2657 52),Z6831,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3564,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u82 Z1347 82),Z4671,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u121 Z2109 121),Z5858,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2840,Z7120,Z2840,Z2840⟩⟩,⟨⟨(R Z644 u5 5),Z3754,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1518,(R (R Z4847 u8 8) u72 72),Z1518,Z1518⟩,⟨(R u37 Z2285 37),Z6264,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2945 121),Z7254,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 Z826 80),(R (R Z4032 u8 8) u72 72),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5377,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2460 u16 16) u44 44),Z6592,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3192,Z7396,Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z88,Z3326,Z7760,Z88⟩,⟨Z1183,Z4468,Z1183,Z1183⟩,⟨(R u101 (R u70 Z1941 70) 101),Z5658,(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6853,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z480,Z3602,Z480,Z480⟩,⟨(R u91 Z1384 91),Z4720,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2156 108),Z5994,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u52 Z2864 52),Z7142,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R u80 (R u70 Z699 70) 80),Z3814,(R u80 (R u70 Z699 70) 80),(R u80 (R u70 Z699 70) 80)⟩,⟨Z1543,(R (R Z4885 u8 8) u72 72),Z1543,Z1543⟩,⟨Z2332,Z6474,Z2332,Z2332⟩,⟨(R u121 Z2978 121),Z7281,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z4100,(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨Z1759,Z5415,Z1759,Z1759⟩,⟨(R u80 Z2477 80),Z6704,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3209,Z7652,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z141,Z3390,Z7789,Z141⟩,⟨Z1214,Z4552,Z1214,Z1214⟩,⟨(R u101 Z1995 101),Z5745,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2762,Z7037,Z2762,Z2762⟩⟩,⟨⟨(R u91 Z541 91),Z3644,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1421 91),(R (R Z4787 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2207,Z6128,Z2207,Z2207⟩,⟨Z2888,Z7171,Z2888,Z2888⟩⟩,⟨⟨(R u70 Z717 70),Z3858,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u27 Z1571 27),Z5032,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2376,Z6514,Z2376,Z2376⟩,⟨(R u108 Z3094 108),Z7342,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u52 Z1009 52),Z4208,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1819,Z5499,Z1819,Z1819⟩,⟨(R u52 Z2555 52),Z6748,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3260,Z7680,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72),Z3447,Z7836,(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1251 u72 72),Z4612,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2054,Z5784,Z2054,Z2054⟩,⟨Z2802,Z7062,Z2802,Z2802⟩⟩,⟨⟨(R u80 Z596 80),Z3696,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1496,(R (R Z4820 u8 8) u72 72),Z1496,Z1496⟩,⟨(R u108 Z2263 108),Z6211,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2929 57),Z7232,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u80 Z760 80),(R (R Z3976 u8 8) u72 72),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1629 u16 16),Z5329,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2406,Z6547,Z2406,Z2406⟩,⟨(R u121 Z3143 121),Z7364,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u21 Z1055 21),Z4304,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u108 Z1853 108),Z5548,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2633,Z6773,Z2633,Z2633⟩,⟨Z3277,Z7703,Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3307,Z7738,(R u1 Z17 1)⟩,⟨(R u70 Z1141 70),Z4408,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u101 Z1898 101),Z5596,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u52 Z2661 52),Z6837,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3570,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u82 Z1353 82),Z4684,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2134,Z5870,Z2134,Z2134⟩,⟨Z2852,Z7126,Z2852,Z2852⟩⟩,⟨⟨Z657,Z3760,Z657,Z657⟩,⟨Z1527,(R (R Z4857 u8 8) u72 72),Z1527,Z1527⟩,⟨(R u101 Z2304 101),Z6452,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2950 57),Z7259,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z830,(R (R Z4040 u8 8) u72 72),Z830,Z830⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5386,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2464,Z6608,Z2464,Z2464⟩,⟨Z3196,Z7637,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3339,Z7767,(R u1 Z100 1)⟩,⟨(R Z1195 u85 85),Z4500,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1961 37),Z5670,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6858,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z492,Z3614,Z492,Z492⟩,⟨(R u91 Z1389 91),(R (R Z4747 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2161,Z6006,Z2161,Z2161⟩,⟨Z2868,Z7147,Z2868,Z2868⟩⟩,⟨⟨Z703,Z3820,Z703,Z703⟩,⟨Z1547,(R (R Z4890 u8 8) u72 72),Z1547,Z1547⟩,⟨Z2342,Z6483,Z2342,Z2342⟩,⟨(R u121 Z2982 121),Z7286,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u27 Z954 27),Z4116,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1765,Z5427,Z1765,Z1765⟩,⟨(R u80 Z2481 80),Z6731,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3232,Z7658,Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z165,Z3417,Z7803,Z165⟩,⟨(R Z1226 u8 8),Z4568,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z1999 101),Z5750,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2774 u38 38),Z7044,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u91 Z554 91),Z3656,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1425 91),(R (R Z4794 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2251 108),Z6138,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z2895,Z7178,Z2895,Z2895⟩⟩,⟨⟨Z739,Z3863,Z739,Z739⟩,⟨(R u91 Z1585 91),Z5078,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2380,Z6526,Z2380,Z2380⟩,⟨(R u57 Z3106 57),Z7348,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z1021,Z4228,Z1021,Z1021⟩,⟨Z1825,Z5508,Z1825,Z1825⟩,⟨(R u82 Z2577 82),Z6755,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3265,Z7687,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z300,Z3512,Z7847,Z300⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4628,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2061 u72 72),Z5842,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨Z2810,Z7067,Z2810,Z2810⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z3718,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1501,(R (R Z4824 u8 8) u72 72),Z1501,Z1501⟩,⟨(R u108 Z2267 108),Z6223,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2933 121),Z7237,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z770,(R (R Z3991 u8 8) u72 72),Z770,Z770⟩,⟨(R u80 Z1635 80),Z5334,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2429,Z6558,Z2429,Z2429⟩,⟨Z3155,Z7369,Z3155,Z3155⟩⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z4332,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u108 Z1862 108),Z5567,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2644 u116 116),Z6778,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3281,Z7709,Z3281,Z3281⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3312,Z7743,(R u65 Z27 65)⟩,⟨(R u21 Z1151 21),Z4432,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1932 101),Z5603,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u52 Z2665 52),Z6842,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z459,Z3577,Z459,Z459⟩,⟨(R u27 Z1372 27),Z4700,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2144 108),Z5960,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2856,Z7131,Z2856,Z2856⟩⟩,⟨⟨(R Z669 u69 69),Z3783,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1535,(R (R Z4864 u8 8) u72 72),Z1535,Z1535⟩,⟨(R u101 Z2313 101),Z6456,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2954 57),Z7264,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u82 Z910 82),Z4068,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1712,Z5403,Z1712,Z1712⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6622,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3201,Z7642,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3353,Z7773,(R u65 Z117 65)⟩,⟨Z1199,Z4520,Z1199,Z1199⟩,⟨(R u37 Z1971 37),Z5700,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 Z2734 101),Z6869,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z506 u66 66),Z3620,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u27 Z1395 27),(R (R Z4758 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2193 u44 44),Z6020,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u52 Z2872 52),Z7158,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R u80 (R u70 Z708 70) 80),Z3824,(R u80 (R u70 Z708 70) 80),(R u80 (R u70 Z708 70) 80)⟩,⟨Z1551,(R (R Z4899 u8 8) u72 72),Z1551,Z1551⟩,⟨(R Z2351 u38 38),Z6492,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7332,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z971 91),Z4152,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1791,Z5441,Z1791,Z1791⟩,⟨(R u121 Z2525 121),Z6738,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3240,Z7664,Z3240,Z3240⟩⟩⟩,⟨⟨⟨Z187,Z3434,Z7809,Z187⟩,⟨Z1234,Z4580,Z1234,Z1234⟩,⟨Z2019,Z5768,Z2019,Z2019⟩,⟨(R Z2779 u38 38),Z7050,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z567,Z3666,Z567,Z567⟩,⟨(R u91 Z1429 91),(R (R Z4799 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2255 108),Z6160,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z2905,Z7183,Z2905,Z2905⟩⟩,⟨⟨(R u80 Z751 80),Z3875,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1592 91),Z5111,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2386,Z6531,Z2386,Z2386⟩,⟨(R u57 Z3117 57),Z7353,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z1032,Z4252,Z1032,Z1032⟩,⟨(R u52 Z1834 52),Z5521,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u82 Z2587 82),Z6761,(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3269,Z7692,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z3524,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4644,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u57 Z2067 57),Z5847,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2827,Z7110,Z2827,Z2827⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z3742,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1507,(R (R Z4834 u8 8) u72 72),Z1507,Z1507⟩,⟨(R u108 Z2271 108),Z6246,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2937 121),Z7242,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4000 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u80 Z1646 80),Z5338,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2433,Z6566,Z2433,Z2433⟩,⟨Z3173,Z7375,Z3173,Z3173⟩⟩,⟨⟨(R u21 Z1097 21),Z4352,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1880 37),Z5576,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u52 Z2649 52),Z6821,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3285,Z7720,Z3285,Z3285⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3297,Z7726,(R u1 Z6 1)⟩,⟨(R u82 (R u70 Z1133 70) 82),Z4380,(R u82 (R u70 Z1133 70) 82),(R u82 (R u70 Z1133 70) 82)⟩,⟨(R u101 Z1889 101),Z5582,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u52 Z2654 52),Z6828,(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3550,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1330,Z4660,Z1330,Z1330⟩,⟨(R u121 Z2100 121),Z5853,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2836,Z7117,Z2836,Z2836⟩⟩,⟨⟨(R Z640 u5 5),Z3749,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1513,(R (R Z4843 u8 8) u72 72),Z1513,Z1513⟩,⟨Z2276,Z6256,Z2276,Z2276⟩,⟨(R u121 Z2942 121),Z7249,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 Z822 80),(R (R Z4020 u8 8) u72 72),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u80 Z1652 80),Z5369,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2443,Z6589,Z2443,Z2443⟩,⟨Z3181,Z7390,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3317,Z7756,(R u1 Z37 1)⟩,⟨Z1180,Z4456,Z1180,Z1180⟩,⟨(R u101 Z1937 101),Z5648,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u52 Z2672 52),Z6848,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z475,Z3595,Z475,Z475⟩,⟨(R u91 Z1381 91),Z4715,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2152,Z5990,Z2152,Z2152⟩,⟨Z2861,Z7137,Z2861,Z2861⟩⟩,⟨⟨Z681,Z3810,Z681,Z681⟩,⟨Z1540,(R (R Z4880 u8 8) u72 72),Z1540,Z1540⟩,⟨Z2325,Z6464,Z2325,Z2325⟩,⟨(R u121 Z2975 121),Z7271,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u82 Z927 82),Z4088,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1736,Z5412,Z1736,Z1736⟩,⟨(R u108 Z2473 108),Z6678,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3206,Z7649,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3385,Z7785,(R u65 Z129 65)⟩,⟨Z1206,Z4540,Z1206,Z1206⟩,⟨(R u101 Z1986 101),Z5737,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2755,Z6876,Z2755,Z2755⟩⟩,⟨⟨(R u27 Z518 27),Z3639,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1401 27),(R (R Z4784 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2201 108),Z6122,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u52 Z2877 52),Z7165,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R u80 Z713 80),Z3840,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u27 Z1565 27),Z4948,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2368,Z6502,Z2368,Z2368⟩,⟨Z3052,Z7338,Z3052,Z3052⟩⟩,⟨⟨Z989,Z4188,Z989,Z989⟩,⟨Z1814,Z5463,Z1814,Z1814⟩,⟨Z2547,Z6745,Z2547,Z2547⟩,⟨Z3257,Z7676,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z3443,Z7817,(R (R Z193 u66 66) u72 72)⟩,⟨Z1245,Z4600,Z1245,Z1245⟩,⟨(R (R Z2037 u8 8) u38 38),Z5779,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2794,Z7058,Z2794,Z2794⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3691,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1470,(R (R Z4811 u8 8) u72 72),Z1470,Z1470⟩,⟨(R u108 Z2260 108),Z6202,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R Z2911 u116 116),Z7228,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u80 Z757 80),Z3883,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1621,Z5313,Z1621,Z1621⟩,⟨Z2398,Z6540,Z2398,Z2398⟩,⟨(R u121 Z3137 121),Z7360,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u21 Z1049 21),Z4292,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨Z1848,Z5545,Z1848,Z1848⟩,⟨(R u52 Z2604 52),Z6769,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3274,Z7699,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3303,Z7733,(R u1 Z11 1)⟩,⟨(R u82 (R u70 Z1138 70) 82),Z4400,(R u82 (R u70 Z1138 70) 82),(R u82 (R u70 Z1138 70) 82)⟩,⟨(R u101 Z1894 101),Z5591,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u52 Z2658 52),Z6833,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R Z352 u69 69),Z3566,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u82 Z1350 82),Z4672,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2112,Z5863,Z2112,Z2112⟩,⟨Z2841,Z7122,Z2841,Z2841⟩⟩,⟨⟨Z645,Z3756,Z645,Z645⟩,⟨Z1519,(R (R Z4852 u8 8) u72 72),Z1519,Z1519⟩,⟨(R u37 Z2291 37),Z6282,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2946,Z7255,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4035 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5378,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2461 u16 16) u44 44),Z6594,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3193,Z7633,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3327,Z7761,(R u1 Z89 1)⟩,⟨Z1184,Z4476,Z1184,Z1184⟩,⟨Z1958,Z5661,Z1958,Z1958⟩,⟨(R u37 Z2712 37),Z6854,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z481,Z3603,Z481,Z481⟩,⟨(R u91 Z1385 91),Z4724,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2157 108),Z5996,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u52 Z2865 52),Z7143,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R u80 Z700 80),Z3816,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1544,(R (R Z4886 u8 8) u72 72),Z1544,Z1544⟩,⟨Z2335,Z6476,Z2335,Z2335⟩,⟨(R u121 Z2979 121),Z7282,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u82 (R Z934 u66 66) 82),Z4104,(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨(R Z1760 u66 66),Z5417,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u108 Z2478 108),Z6706,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3210,Z7654,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z161,Z3412,Z7790,Z161⟩,⟨Z1223,Z4556,Z1223,Z1223⟩,⟨(R u101 Z1996 101),Z5747,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2764,Z7041,Z2764,Z2764⟩⟩,⟨⟨(R u91 Z544 91),Z3645,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1422 91),(R (R Z4788 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2214,Z6130,Z2214,Z2214⟩,⟨Z2889,Z7172,Z2889,Z2889⟩⟩,⟨⟨Z724,Z3859,Z724,Z724⟩,⟨(R u27 Z1572 27),Z5038,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2377,Z6516,Z2377,Z2377⟩,⟨(R u108 Z3097 108),Z7343,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z1010 u18 18),Z4212,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u52 Z1821 52),Z5504,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2566 u18 18),Z6752,(R Z2566 u18 18),(R Z2566 u18 18)⟩,⟨Z3262,Z7681,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72),Z3449,Z7840,(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1252 u72 72),Z4616,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2058,Z5798,Z2058,Z2058⟩,⟨Z2803,Z7063,Z2803,Z2803⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z3701,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R Z1498 u85 85),(R (R Z4821 u8 8) u72 72),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 Z2264 108),Z6212,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2930 121),Z7233,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z764,(R (R Z3980 u8 8) u72 72),Z764,Z764⟩,⟨(R Z1630 u16 16),Z5330,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2414,Z6548,Z2414,Z2414⟩,⟨(R u121 Z3144 121),Z7365,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u21 Z1060 21),Z4308,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u108 Z1855 108),Z5549,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2639,Z6774,Z2639,Z2639⟩,⟨Z3278,Z7704,Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3308,Z7739,(R (R u1 Z18 1) u5 5)⟩,⟨Z1148,Z4412,Z1148,Z1148⟩,⟨(R u101 Z1899 101),Z5597,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u52 Z2662 52),Z6838,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u65 Z437 65),Z3572,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1356,Z4688,Z1356,Z1356⟩,⟨Z2135,Z5871,Z2135,Z2135⟩,⟨Z2853,Z7127,Z2853,Z2853⟩⟩,⟨⟨(R Z665 u69 69),Z3762,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1531,(R (R Z4858 u8 8) u72 72),Z1531,Z1531⟩,⟨(R u101 Z2307 101),Z6453,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2951 57),Z7260,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4044 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5389,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u80 Z2465 80),Z6612,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3197,Z7638,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3341,Z7768,(R u1 Z101 1)⟩,⟨(R Z1196 u85 85),Z4504,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1962 37),Z5685,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6860,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z497,Z3615,Z497,Z497⟩,⟨(R u91 Z1390 91),(R (R Z4753 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2163,Z6017,Z2163,Z2163⟩,⟨Z2869,Z7149,Z2869,Z2869⟩⟩,⟨⟨(R u70 Z705 70),Z3821,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1548,(R (R Z4894 u8 8) u72 72),Z1548,Z1548⟩,⟨Z2345,Z6484,Z2345,Z2345⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7290,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z964 91),Z4120,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1773,Z5428,Z1773,Z1773⟩,⟨(R u57 Z2490 57),Z6732,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3233,Z7659,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3420,Z7805,(R Z166 u8 8)⟩,⟨(R Z1227 u8 8),Z4572,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2000 101),Z5751,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2776 u38 38),Z7045,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u91 Z555 91),Z3661,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1426 91),(R (R Z4795 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2252 108),Z6146,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z2899,Z7179,Z2899,Z2899⟩⟩,⟨⟨Z742,Z3864,Z742,Z742⟩,⟨(R u91 Z1586 91),Z5084,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2381,Z6528,Z2381,Z2381⟩,⟨(R u57 Z3110 57),Z7350,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u82 Z1026 82),Z4232,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u52 Z1828 52),Z5511,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2584,Z6756,Z2584,Z2584⟩,⟨Z3266,Z7688,Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z318,Z3517,Z7848,Z318⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4632,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2062 u72 72),Z5843,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨Z2813,Z7107,Z2813,Z2813⟩⟩,⟨⟨Z605,Z3719,Z605,Z605⟩,⟨Z1502,(R (R Z4825 u8 8) u72 72),Z1502,Z1502⟩,⟨(R u108 Z2268 108),Z6224,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2934 121),Z7238,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z776,(R (R Z3992 u8 8) u72 72),Z776,Z776⟩,⟨(R u80 Z1640 80),Z5335,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2430,Z6560,Z2430,Z2430⟩,⟨Z3158,Z7371,Z3158,Z3158⟩⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z4340,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z1867 u116 116),Z5572,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2645 u116 116),Z6818,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3282,Z7710,Z3282,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3313,Z7745,(R u65 Z31 65)⟩,⟨(R u21 Z1152 21),Z4436,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1933 101),Z5606,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u52 Z2666 52),Z6843,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨Z460,Z3578,Z460,Z460⟩,⟨(R u27 Z1377 27),Z4703,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2145 108),Z5966,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2857,Z7132,Z2857,Z2857⟩⟩,⟨⟨(R Z670 u69 69),Z3789,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1536,(R (R Z4866 u8 8) u72 72),Z1536,Z1536⟩,⟨(R u101 Z2316 101),Z6458,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2955 57),Z7266,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u82 Z916 82),Z4072,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1726,Z5404,Z1726,Z1726⟩,⟨Z2469,Z6626,Z2469,Z2469⟩,⟨Z3202,Z7643,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3357,Z7774,(R u65 Z118 65)⟩,⟨(R Z1200 u85 85),Z4524,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1972 37),Z5703,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2738 101),Z6871,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z507 u66 66),Z3632,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u27 Z1397 27),(R (R Z4761 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2194 u44 44),Z6022,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2873,Z7160,Z2873,Z2873⟩⟩,⟨⟨(R u80 Z709 80),Z3825,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u27 Z1554 27),(R (R Z4900 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2353 u38 38),Z6496,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7333,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z973 91),Z4156,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1799,Z5443,Z1799,Z1799⟩,⟨(R u121 Z2529 121),Z6739,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3245,Z7665,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z3436,Z7810,(R (R Z188 u66 66) u72 72)⟩,⟨Z1236,Z4584,Z1236,Z1236⟩,⟨(R Z2032 u38 38),Z5769,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2780,Z7051,Z2780,Z2780⟩⟩,⟨⟨Z579,Z3668,Z579,Z579⟩,⟨(R u91 Z1430 91),(R (R Z4801 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2256 108),Z6162,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R Z2907 u116 116),Z7185,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u80 Z752 80),Z3876,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1596 91),Z5150,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2388,Z6532,Z2388,Z2388⟩,⟨(R u57 Z3118 57),Z7354,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z1040 u116 116),Z4272,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u52 Z1837 52),Z5532,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2588 u116 116),Z6762,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3270,Z7694,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z3525,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4648,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u57 Z2076 57),Z5848,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2829,Z7112,Z2829,Z2829⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z3743,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1509,(R (R Z4836 u8 8) u72 72),Z1509,Z1509⟩,⟨(R u108 Z2272 108),Z6248,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2938 121),Z7243,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4004 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1647,Z5339,Z1647,Z1647⟩,⟨Z2434,Z6570,Z2434,Z2434⟩,⟨Z3174,Z7376,Z3174,Z3174⟩⟩,⟨⟨(R u21 Z1099 21),Z4356,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1882 37),Z5577,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u52 Z2650 52),Z6823,(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3292,Z7721,Z3292,Z3292⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3299,Z7730,(R u1 Z7 1)⟩,⟨(R u82 Z1134 82),Z4384,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1890 101),Z5587,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u52 Z2655 52),Z6829,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3551,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R Z1331 u18 18),Z4664,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u121 Z2102 121),Z5854,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2837,Z7118,Z2837,Z2837⟩⟩,⟨⟨(R Z642 u5 5),Z3750,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1515,(R (R Z4844 u8 8) u72 72),Z1515,Z1515⟩,⟨(R u37 Z2278 37),Z6258,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2943 121),Z7251,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R (R Z4024 u8 8) u72 72),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1654,Z5371,Z1654,Z1654⟩,⟨Z2449,Z6590,Z2449,Z2449⟩,⟨Z3186,Z7391,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3319,Z7757,(R u1 Z39 1)⟩,⟨Z1181,Z4460,Z1181,Z1181⟩,⟨(R u101 (R u70 Z1938 70) 101),Z5655,(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,⟨Z2700,Z6850,Z2700,Z2700⟩⟩,⟨⟨Z478,Z3598,Z478,Z478⟩,⟨(R u91 Z1382 91),Z4716,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2154 108),Z5992,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2862,Z7139,Z2862,Z2862⟩⟩,⟨⟨Z690,Z3811,Z690,Z690⟩,⟨Z1541,(R (R Z4883 u8 8) u72 72),Z1541,Z1541⟩,⟨Z2329,Z6470,Z2329,Z2329⟩,⟨(R u121 Z2976 121),Z7278,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u82 (R Z930 u66 66) 82),Z4092,(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨(R Z1737 u38 38),Z5413,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6680,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3207,Z7650,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3386,Z7786,(R u65 Z130 65)⟩,⟨Z1208,Z4544,Z1208,Z1208⟩,⟨(R u101 Z1987 101),Z5741,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2758,Z6881,Z2758,Z2758⟩⟩,⟨⟨(R u27 Z522 27),Z3641,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1402 27),(R (R Z4785 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2203 108),Z6124,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u52 Z2878 52),Z7166,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u70 Z714 70),Z3841,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u27 Z1566 27),Z4979,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2371,Z6503,Z2371,Z2371⟩,⟨(R Z3075 u44 44),Z7340,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u52 Z999 52),Z4200,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1817,Z5469,Z1817,Z1817⟩,⟨(R u52 Z2552 52),Z6746,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3258,Z7677,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3445,Z7834,(R u70 Z293 70)⟩,⟨(R Z1248 u72 72),Z4604,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2045,Z5780,Z2045,Z2045⟩,⟨Z2797,Z7059,Z2797,Z2797⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3692,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1494 u85 85),(R (R Z4816 u8 8) u72 72),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2261 108),Z6204,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2917 57),Z7229,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u80 Z758 80),Z3885,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1627 u16 16),Z5327,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2401,Z6545,Z2401,Z2401⟩,⟨(R u121 Z3138 121),Z7361,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u21 Z1051 21),Z4296,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u108 Z1849 108),Z5546,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2620,Z6770,Z2620,Z2620⟩,⟨Z3275,Z7700,Z3275,Z3275⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3304,Z7735,(R u1 Z15 1)⟩,⟨(R u82 Z1139 82),Z4404,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u101 Z1895 101),Z5593,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u52 Z2659 52),Z6834,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨Z406,Z3568,Z406,Z406⟩,⟨(R u82 Z1351 82),Z4676,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2117,Z5865,Z2117,Z2117⟩,⟨Z2847,Z7123,Z2847,Z2847⟩⟩,⟨⟨Z647,Z3757,Z647,Z647⟩,⟨Z1524,(R (R Z4855 u8 8) u72 72),Z1524,Z1524⟩,⟨(R u37 Z2294 37),Z6284,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2947 57),Z7256,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R (R Z4036 u8 8) u72 72),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5379,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u108 Z2462 108),Z6596,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3194,Z7634,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3331,Z7762,(R u1 Z92 1)⟩,⟨Z1193,Z4480,Z1193,Z1193⟩,⟨(R u37 Z1959 37),Z5662,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u37 Z2714 37),Z6855,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z484,Z3604,Z484,Z484⟩,⟨(R u91 Z1387 91),Z4728,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2158 108),Z5998,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u52 Z2866 52),Z7144,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R u80 Z701 80),Z3817,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1545,(R (R Z4887 u8 8) u72 72),Z1545,Z1545⟩,⟨Z2339,Z6481,Z2339,Z2339⟩,⟨(R u121 Z2980 121),Z7284,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u27 Z941 27),Z4108,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1761 u66 66),Z5421,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6708,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3211,Z7655,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3413,Z7794,(R Z163 u8 8)⟩,⟨(R Z1224 u8 8),Z4560,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1997 101),Z5748,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2766,Z7042,Z2766,Z2766⟩⟩,⟨⟨(R u91 Z548 91),Z3649,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1423 91),(R (R Z4789 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2222,Z6134,Z2222,Z2222⟩,⟨Z2893,Z7176,Z2893,Z2893⟩⟩,⟨⟨Z735,Z3860,Z735,Z735⟩,⟨(R u91 Z1580 91),Z5043,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2378,Z6522,Z2378,Z2378⟩,⟨(R Z3100 u116 116),Z7344,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u82 Z1016 82),Z4216,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1822,Z5506,Z1822,Z1822⟩,⟨Z2573,Z6753,Z2573,Z2573⟩,⟨Z3263,Z7685,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z297 u69 69) 70) u72 72),Z3463,Z7841,(R (R u70 (R Z297 u69 69) 70) u72 72)⟩,⟨(R Z1253 u72 72),Z4620,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2059 u72 72),Z5819,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z2804,Z7065,Z2804,Z2804⟩⟩,⟨⟨(R u80 Z602 80),Z3713,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R Z1499 u85 85),(R (R Z4822 u8 8) u72 72),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2265 108),Z6221,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2931 121),Z7235,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z765,(R (R Z3984 u8 8) u72 72),Z765,Z765⟩,⟨(R Z1631 u16 16),Z5331,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2418,Z6550,Z2418,Z2418⟩,⟨(R u121 Z3149 121),Z7367,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z4312,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1857,Z5550,Z1857,Z1857⟩,⟨(R Z2641 u116 116),Z6776,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3279,Z7706,Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3310,Z7740,(R u65 Z25 65)⟩,⟨(R u21 Z1149 21),Z4416,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1901 101),Z5598,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u52 Z2663 52),Z6839,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u65 Z441 65),Z3574,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1363 27),Z4692,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2138 u44 44),Z5872,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2854,Z7128,Z2854,Z2854⟩⟩,⟨⟨(R Z666 u69 69),Z3763,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1533,(R (R Z4861 u8 8) u72 72),Z1533,Z1533⟩,⟨(R u101 Z2310 101),Z6454,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2952 57),Z7262,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R (R Z4048 u8 8) u72 72),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5399,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u108 Z2466 108),Z6618,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3198,Z7640,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3351,Z7770,(R u65 Z115 65)⟩,⟨(R Z1197 u85 85),Z4512,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1969 37),Z5691,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 Z2729 101),Z6861,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z501,Z3616,Z501,Z501⟩,⟨(R u91 Z1391 91),(R (R Z4754 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2168,Z6018,Z2168,Z2168⟩,⟨(R u52 Z2870 52),Z7150,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u70 Z706 70),Z3822,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1549,(R (R Z4895 u8 8) u72 72),Z1549,Z1549⟩,⟨Z2348,Z6486,Z2348,Z2348⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7291,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z967 91),Z4132,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1787,Z5431,Z1787,Z1787⟩,⟨(R u57 Z2503 57),Z6736,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3234,Z7661,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3432,Z7806,(R Z167 u8 8)⟩,⟨Z1229,Z4575,Z1229,Z1229⟩,⟨Z2011,Z5752,Z2011,Z2011⟩,⟨(R Z2777 u38 38),Z7047,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u91 Z557 91),Z3663,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1427 91),(R (R Z4796 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2253 108),Z6148,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2900,Z7180,Z2900,Z2900⟩⟩,⟨⟨Z744,Z3866,Z744,Z744⟩,⟨(R u91 Z1590 91),Z5085,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2382,Z6529,Z2382,Z2382⟩,⟨(R u57 Z3111 57),Z7351,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u82 Z1027 82),Z4240,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u52 Z1830 52),Z5515,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u82 Z2585 82),Z6758,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3267,Z7689,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z320,Z3519,Z320,Z320⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4636,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2063 u72 72),Z5844,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨Z2819,Z7108,Z2819,Z2819⟩⟩,⟨⟨(R u108 Z606 108),Z3722,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1504,(R (R Z4826 u8 8) u72 72),Z1504,Z1504⟩,⟨(R u108 Z2269 108),Z6226,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2935 121),Z7239,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z3995 u8 8) u72 72),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u80 Z1642 80),Z5336,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2431,Z6562,Z2431,Z2431⟩,⟨Z3166,Z7372,Z3166,Z3166⟩⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z4344,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1878 37),Z5574,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2646,Z6819,Z2646,Z2646⟩,⟨Z3283,Z7711,Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3314,Z7746,(R u65 Z32 65)⟩,⟨Z1158,Z4440,Z1158,Z1158⟩,⟨(R u101 Z1934 101),Z5625,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u52 Z2667 52),Z6845,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z463,Z3579,Z463,Z463⟩,⟨(R u91 Z1378 91),Z4704,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2147 108),Z5982,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2858,Z7134,Z2858,Z2858⟩⟩,⟨⟨Z671,Z3793,Z671,Z671⟩,⟨Z1537,(R (R Z4869 u8 8) u72 72),Z1537,Z1537⟩,⟨(R u101 Z2317 101),Z6461,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2956 57),Z7267,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u82 Z920 82),Z4076,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1733 u38 38),Z5405,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u80 Z2470 80),Z6628,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3203,Z7644,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3359,Z7775,(R u65 Z125 65)⟩,⟨Z1201,Z4528,Z1201,Z1201⟩,⟨(R u37 Z1973 37),Z5715,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u101 Z2740 101),Z6872,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z509 u66 66),Z3633,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u27 Z1398 27),(R (R Z4764 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2195 u44 44),Z6026,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z2874,Z7161,Z2874,Z2874⟩⟩,⟨⟨(R u80 Z710 80),Z3830,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u27 Z1558 27),(R (R Z4902 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2354 u38 38),Z6498,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7334,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z977 91),Z4164,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1801,Z5452,Z1801,Z1801⟩,⟨Z2537,Z6740,Z2537,Z2537⟩,⟨Z3246,Z7666,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z3437,Z7811,(R (R Z189 u66 66) u72 72)⟩,⟨Z1238,Z4588,Z1238,Z1238⟩,⟨(R (R Z2033 u8 8) u38 38),Z5770,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2786,Z7052,Z2786,Z2786⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3670,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1447,(R (R Z4803 u8 8) u72 72),Z1447,Z1447⟩,⟨(R u108 Z2257 108),Z6166,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R Z2908 u116 116),Z7186,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u80 Z753 80),Z3880,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1597 91),Z5174,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2389,Z6534,Z2389,Z2389⟩,⟨(R u57 Z3124 57),Z7356,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u21 Z1043 21),Z4276,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R Z1840 u44 44),Z5536,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2594,Z6763,Z2594,Z2594⟩,⟨Z3271,Z7695,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z3545,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4652,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2086,Z5850,Z2086,Z2086⟩,⟨Z2830,Z7113,Z2830,Z2830⟩⟩,⟨⟨Z618,Z3745,Z618,Z618⟩,⟨Z1510,(R (R Z4838 u8 8) u72 72),Z1510,Z1510⟩,⟨(R u108 Z2273 108),Z6250,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2939 121),Z7245,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u80 Z815 80),(R (R Z4008 u8 8) u72 72),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u80 Z1648 80),Z5348,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2435,Z6572,Z2435,Z2435⟩,⟨Z3175,Z7385,Z3175,Z3175⟩⟩,⟨⟨(R u21 Z1104 21),Z4360,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1883 37),Z5578,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u52 Z2651 52),Z6824,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3293,Z7722,Z3293,Z3293⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39631 ok39631)
