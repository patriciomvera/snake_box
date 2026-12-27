import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s34370 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358985951) (lf 8191147090228696973344) (lf 57349)) (node (lf 10773348927599102173218) (lf 1080971124630487086) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 11806208975238511067168) (lf 9298239979323086733370) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 130307766132933) (lf 1153009474932572172) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 270351) (lf 3309861) (lf 108863462883376) (lf 270351)) (node (lf 12685025421) (lf 1080987068958376032) (lf 12685025421) (lf 12685025421)) (node (lf 876623) (lf 12013633548) (lf 876623) (lf 876623)) (node (lf 132506789388457) (lf 7231790287708884205582) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1269787) (lf 3342685) (lf 8781695123058330501190) (lf 1269787)) (node (lf 33538661720085) (lf 8264979100320919928860) (lf 33538661720085) (lf 33538661720085)) (node (lf 8043744303020015894674) (lf 1112516662047604768) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372022478413690945710) (lf 1153029266276384782) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 52231030431771) (lf 900827138058944536) (lf 52231030431771) (lf 52231030431771)) (node (lf 138001528627387) (lf 9297969753449839362088) (lf 138001528627387) (lf 138001528627387)) (node (lf 9298167940976811344028) (lf 15973376110) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9298276040562678857908) (lf 8781641052375011262484) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1597603) (lf 141304358904001) (lf 1153029267484344352) (lf 1597603)) (node (lf 11342766243) (lf 878307492936286266) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933327044768) (lf 8486529204579442917448) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 108203214782563847118798918) (lf 8191147079233580695564) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 46732801155093) (lf 3522869) (lf 8560289146082511536176) (lf 46732801155093)) (node (lf 12819243183) (lf 1135039060579942512) (lf 12819243183) (lf 12819243183)) (node (lf 630853) (lf 806234502782550030) (lf 630853) (lf 630853)) (node (lf 7315742819) (lf 8117261024846317568014) (lf 7315742819) (lf 7315742819))) (node (node (lf 33537319477275) (lf 3228009) (lf 1153049062720471132) (lf 33537319477275)) (node (lf 466967) (lf 8855392004271011168284) (lf 466967) (lf 466967)) (node (lf 1098995421161226388) (lf 1112496871911751728) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303419347177) (lf 8707854072781503954958) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 122606218043535) (lf 900827138327379996) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570810909) (lf 8855464068462118993960) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862871) (lf 5682236762817187397644) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445854497302812360888) (lf 6936714446720102334490) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 11208351879) (lf 9482770504547611443392) (lf 8781695102167609573408) (lf 11208351879)) (node (lf 10920940896786848227366) (lf 1035935129564659776) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 125908377247941) (lf 9371972926716181774420) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454243941) (lf 8781532961585907662860) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 954862087250813074) (lf 3440961) (lf 17181409340) (lf 954862087250813074)) (node (lf 1450033) (lf 8264852999531353325596) (lf 1450033) (lf 1450033)) (node (lf 1062970472097415308) (lf 1071955127135223822) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68727060930661) (lf 6493992582353198022670) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 51131384569877) (lf 3424627) (lf 51131384569877) (lf 51131384569877)) (node (lf 1368215) (lf 9298185919634883772444) (lf 1368215) (lf 1368215)) (node (lf 6241869851) (lf 882808893070671932) (lf 6241869851) (lf 6241869851)) (node (lf 2007219) (lf 8117261028144852451348) (lf 2007219) (lf 2007219))) (node (node (lf 4362346525) (lf 878307491057238046) (lf 4362346525) (lf 4362346525)) (node (lf 12685058205) (lf 8855337974269622157364) (lf 12685058205) (lf 12685058205)) (node (lf 6510321697) (lf 6051198665889813790732) (lf 6510321697) (lf 6510321697)) (node (lf 68727732019261) (lf 8781496940485470027802) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1155085) (lf 3227925) (lf 127554355527716) (lf 1155085)) (node (lf 1925295) (lf 1026937276360065108) (lf 1925295) (lf 1925295)) (node (lf 8486466157489704943750) (lf 9150666050922397696102) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642281) (lf 8781641047976964751372) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7895918115861830975622) (lf 3260747) (lf 8560289157077627813956) (lf 7895918115861830975622)) (node (lf 132503030849705) (lf 9371702679952213475356) (lf 132503030849705) (lf 132503030849705)) (node (lf 16040714383) (lf 1112485875318915098) (lf 16040714383) (lf 16040714383)) (node (lf 62129856897071) (lf 8707655914397899292686) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 121506840682637) (lf 3539325) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416622761) (lf 8855274911780210950174) (lf 12416622761) (lf 12416622761)) (node (lf 68725718556701) (lf 1071964475467087940) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389566565) (lf 8117360107336654782484) (lf 8389566565) (lf 8389566565))) (node (node (lf 123708011454617) (lf 1008913530189774888) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575611) (lf 8486457139288823463994) (lf 12953575611) (lf 12953575611)) (node (lf 8634112179769926238370) (lf 7305604284502109274124) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224653501) (lf 1153049058291286042) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 90119) (lf 140204578824415) (lf 7231970441589584003104) (lf 90119)) (node (lf 99517145063587) (lf 878304193998700596) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197744801) (lf 8412670166292385923136) (lf 141300197744801) (lf 141300197744801)) (node (lf 134706081079493) (lf 7305649320498383061004) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 401421) (lf 3457321) (lf 8707755012281399296048) (lf 401421)) (node (lf 15906349221) (lf 1035953271707844708) (lf 15906349221) (lf 15906349221)) (node (lf 1695949) (lf 999897532962947084) (lf 1695949) (lf 1695949)) (node (lf 136905372803273) (lf 8191020979543525720078) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 85232590957988797898440714) (lf 3375457) (lf 129757136912476) (lf 85232590957988797898440714)) (node (lf 103916265447573) (lf 9297996768450533867548) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995510293) (lf 806241101328810020) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856946225) (lf 8560181040999756775438) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88521357615247) (lf 1026927927625547800) (lf 88521357615247) (lf 88521357615247)) (node (lf 16845856923) (lf 9150422822457658785832) (lf 16845856923) (lf 16845856923)) (node (lf 1826911) (lf 1071977664975962163) (lf 1826911) (lf 1826911)) (node (lf 974935) (lf 1153052356423565332) (lf 974935) (lf 974935)))) (node (node (node (lf 4630618117) (lf 141304224751809) (lf 120957017227296) (lf 4630618117)) (node (lf 11745419427) (lf 1008913531397734458) (lf 11745419427) (lf 11745419427)) (node (lf 581699) (lf 8855473093253559795784) (lf 581699) (lf 581699)) (node (lf 131407277777095) (lf 7231970430594467725324) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 83418980840616371656237074) (lf 3359035) (lf 8781695110963702595632) (lf 83418980840616371656237074)) (node (lf 131403519221927) (lf 1144052856904466556) (lf 131403519221927) (lf 131403519221927)) (node (lf 6241755205) (lf 1112485874513608718) (lf 6241755205) (lf 6241755205)) (node (lf 15906726115) (lf 8781343811501069385742) (lf 15906726115) (lf 15906726115))) (node (node (lf 51129237069845) (lf 3244397) (lf 51129237069845) (lf 51129237069845)) (node (lf 93696104730989123072213014) (lf 8265105201110486532124) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 52232641372183) (lf 12013928496) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153054011731837104) (lf 8707863079980758712334) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 8191210140627843104910) (lf 1026927927893983260) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953559227) (lf 9150666016837537234984) (lf 12953559227) (lf 12953559227)) (node (lf 122610245099679) (lf 6936615359831718608908) (lf 122610245099679) (lf 122610245099679)) (node (lf 8523849851) (lf 8191093043734633545754) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 11342651527) (lf 3514795) (lf 7305703376888051138596) (lf 11342651527)) (node (lf 128104984289447) (lf 1144021520621748288) (lf 128104984289447) (lf 128104984289447)) (node (lf 1026937276964839618) (lf 8855446079352376918102) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 66528037642343) (lf 8191246158425383026700) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2080579607) (lf 3195205) (lf 108864805060676) (lf 2080579607)) (node (lf 4362477615) (lf 9150296715071022415900) (lf 4362477615) (lf 4362477615)) (node (lf 909391) (lf 806241100255068180) (lf 909391) (lf 909391)) (node (lf 13429788193594314408012) (lf 90169483231246) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 103914654638235) (lf 3408249) (lf 103914654638235) (lf 103914654638235)) (node (lf 1515577) (lf 9150666010240467468316) (lf 1515577) (lf 1515577)) (node (lf 16846135515) (lf 1071960072789655603) (lf 16846135515) (lf 16846135515)) (node (lf 2056419) (lf 7305631310497920057364) (lf 2056419) (lf 2056419))) (node (node (lf 6509830169) (lf 1035935127282958366) (lf 6509830169) (lf 6509830169)) (node (lf 9298023808194401697948) (lf 9298113875234985246772) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 141302345490593) (lf 7305577262904345001996) (lf 141302345490593) (lf 141302345490593)) (node (lf 14020088513050675216444) (lf 8781532969282489057306) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1171471) (lf 3424537) (lf 1153042461892509732) (lf 1171471)) (node (lf 1450149) (lf 1135023667417153620) (lf 1450149) (lf 1450149)) (node (lf 7047028807) (lf 806225706555179020) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205487591464) (lf 1153043559793541132) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10330428900450345598996) (lf 3244369) (lf 8707908145663846449220) (lf 10330428900450345598996)) (node (lf 16174817457) (lf 8264925057125391384604) (lf 16174817457) (lf 16174817457)) (node (lf 7584096329) (lf 1071941381091909658) (lf 7584096329) (lf 7584096329)) (node (lf 110621361578709332567834702) (lf 103363622961166) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 6936696433977169445004) (lf 3441023) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953526425) (lf 8855337962174994251806) (lf 12953526425) (lf 12953526425)) (node (lf 105181121517887267174711324) (lf 1112516664597741638) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 7852564533) (lf 8781442893991406600212) (lf 7852564533) (lf 7852564533))) (node (node (lf 1008911880453079196) (lf 1116999921246863400) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12819325103) (lf 9371900854828492554298) (lf 12819325103) (lf 12819325103)) (node (lf 57731139018789) (lf 8559982881516640485388) (lf 57731139018789) (lf 57731139018789)) (node (lf 9445872513900345131228) (lf 6936714450018637217824) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 286731) (lf 141304359002361) (lf 8781496943784004911136) (lf 286731)) (node (lf 15369314469) (lf 963877534721294388) (lf 15369314469) (lf 15369314469)) (node (lf 106115288670369) (lf 8855392028460266979400) (lf 106115288670369) (lf 106115288670369)) (node (lf 9003074085041039229124) (lf 8707601870102859120652) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10403094675) (lf 3522863) (lf 127555160834096) (lf 10403094675)) (node (lf 1433647) (lf 1135032463510175844) (lf 1433647) (lf 1433647)) (node (lf 1695939) (lf 1071933684510515212) (lf 1695939) (lf 1695939)) (node (lf 9150666052579048063176) (lf 1153002877996924942) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 837756402579759250) (lf 3391845) (lf 129757271130206) (lf 837756402579759250)) (node (lf 134702322458773) (lf 8265042150715703230492) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330785941) (lf 12013830180) (lf 121510330785941) (lf 121510330785941)) (node (lf 7584194609) (lf 120955809267726) (lf 7584194609) (lf 7584194609))) (node (node (lf 122606352326807) (lf 1135014318682636312) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738222026781) (lf 8855337967672552390696) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690001951) (lf 1112518865231642718) (lf 53332690001951) (lf 53332690001951)) (node (lf 2023639) (lf 7231844337501482516506) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1105927) (lf 141303956250849) (lf 130852622024736) (lf 1105927)) (node (lf 15503515783) (lf 1116999922454822970) (lf 15503515783) (lf 15503515783)) (node (lf 1859779) (lf 9372026963314640552008) (lf 1859779) (lf 1859779)) (node (lf 127008828350631) (lf 8560136003903971360780) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 117108257235091) (lf 3522875) (lf 8191237177614407335996) (lf 117108257235091)) (node (lf 11745419407) (lf 8855473066865280729112) (lf 11745419407) (lf 11745419407)) (node (lf 6241755149) (lf 12013649934) (lf 6241755149) (lf 6241755149)) (node (lf 16846282987) (lf 6936696425724523053070) (lf 16846282987) (lf 16846282987))) (node (node (lf 18143888187405) (lf 3162479) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515671) (lf 8412724189696705167388) (lf 1515671) (lf 1515671)) (node (lf 122609976533143) (lf 999897535378866224) (lf 122609976533143) (lf 122609976533143)) (node (lf 958515) (lf 8781713106670514438158) (lf 958515) (lf 958515))) (node (node (lf 2214846493) (lf 1134992876326060043) (lf 2214846493) (lf 2214846493)) (node (lf 16980091067) (lf 8855464071760653877294) (lf 16980091067) (lf 16980091067)) (node (lf 9371954918371161194654) (lf 8117206980551277395980) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 17114833147) (lf 96767358402586) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11275534470) (lf 3195149) (lf 8707655926492527198244) (lf 11275534470)) (node (lf 15637749925) (lf 1008916280780783688) (lf 15637749925) (lf 15637749925)) (node (lf 98530627489893313900199942) (lf 9298185957018279116896) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500754985) (lf 120955675049996) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10671562903) (lf 3342661) (lf 120959433146436) (lf 10671562903)) (node (lf 62126769446953) (lf 7379454319987958022172) (lf 62126769446953) (lf 62126769446953)) (node (lf 5302181903) (lf 891811142442729492) (lf 5302181903) (lf 5302181903)) (node (lf 16175177957) (lf 8707601871202370748430) (lf 16175177957) (lf 16175177957))) (node (node (lf 121506572230805) (lf 3506553) (lf 121506572230805) (lf 121506572230805)) (node (lf 8120639541) (lf 9372062967922403770396) (lf 8120639541) (lf 8120639541)) (node (lf 14967070875) (lf 13154803780) (lf 14967070875) (lf 14967070875)) (node (lf 1859763) (lf 8707583860102396117012) (lf 1859763) (lf 1859763))) (node (node (lf 106113677910173) (lf 1144021518340046878) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592287) (lf 8855464075059188760628) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668512) (lf 8559955859918876213260) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304224768221) (lf 122056126218266) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 113260302033030) (lf 3244315) (lf 103365904662576) (lf 113260302033030)) (node (lf 1548453) (lf 1035945575126450262) (lf 1548453) (lf 1548453)) (node (lf 13490512069) (lf 792710503654096908) (lf 13490512069) (lf 13490512069)) (node (lf 128108608659625) (lf 8781713105571002810380) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 88520954929301) (lf 3490133) (lf 122059079008326) (lf 88520954929301)) (node (lf 417827) (lf 9150368772665060474908) (lf 417827) (lf 417827)) (node (lf 12396716473472877428808) (lf 882803943993278496) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 140203907735727) (lf 8781496933888400261134) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8117414155484147122316) (lf 107214463729675) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16711622809) (lf 9298113863140357341214) (lf 16711622809) (lf 16711622809)) (node (lf 139103053766813) (lf 14764703795) (lf 139103053766813) (lf 139103053766813)) (node (lf 16712114389) (lf 8781532965983954173972) (lf 16712114389) (lf 16712114389))) (node (node (lf 11208532131) (lf 878304193596047406) (lf 11208532131) (lf 11208532131)) (node (lf 17114325167) (lf 8412724206189379584058) (lf 17114325167) (lf 17114325167)) (node (lf 107598678058756990325784612) (lf 7231844329804901122060) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 9335178535360133824700) (lf 8191093047033168429088) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1335431) (lf 141304358969585) (lf 8191237162221244547104) (lf 1335431)) (node (lf 1368103) (lf 1080971125033140276) (lf 1368103) (lf 1368103)) (node (lf 7121298999747529801888) (lf 9371909869724328706120) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9003074083391570215076) (lf 7231916387398939181068) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7748434236364146507923) (lf 3391797) (lf 8191345257408394657840) (lf 7748434236364146507923)) (node (lf 11142112670088899641358) (lf 1117019164512288870) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1925315) (lf 140754065391628) (lf 1925315) (lf 1925315)) (node (lf 9150666052579047833768) (lf 6936669404126758780942) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 981886983952621714) (lf 3408231) (lf 17181769832) (lf 981886983952621714)) (node (lf 9002839869819446395028) (lf 9298059818845317169180) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206549) (lf 1071955128611618852) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192107185) (lf 130851414065166) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 87421577519247) (lf 878297595318222876) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860061) (lf 8412670153098246389800) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364418591) (lf 140753327513708) (lf 69825364418591) (lf 69825364418591)) (node (lf 13872496543863466164280) (lf 8560009910810986151962) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1237127) (lf 9482770506747171700960) (lf 8707854082677108604960) (lf 1237127)) (node (lf 10920724719606218145828) (lf 954870336271843392) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 97926090784102505085681668) (lf 9150593983432754987092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076843046387410583718) (lf 107761535320076) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 117110136316053) (lf 3309885) (lf 120958896275516) (lf 117110136316053)) (node (lf 16040452239) (lf 6862900449926877265948) (lf 16040452239) (lf 16040452239)) (node (lf 13758931085) (lf 1044933529370951694) (lf 13758931085) (lf 13758931085)) (node (lf 1941613) (lf 8191075022739054264334) (lf 1941613) (lf 1941613))) (node (node (lf 51129505521677) (lf 3457393) (lf 51129505521677) (lf 51129505521677)) (node (lf 1466519) (lf 9371954881531346681884) (lf 1466519) (lf 1466519)) (node (lf 1108007568553853078) (lf 1062947930162167856) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023669) (lf 6936669407425293664276) (lf 2023669) (lf 2023669))) (node (node (lf 6509830175) (lf 878294296917508126) (lf 6509830175) (lf 6509830175)) (node (lf 139101174472885) (lf 7822284277342989189172) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843297) (lf 8781289767206029213708) (lf 1843297) (lf 1843297)) (node (lf 17114816699) (lf 8781442897289941483546) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13423149208) (lf 3326221) (lf 7305793448880598712356) (lf 13423149208)) (node (lf 15637881001) (lf 1117002671837872200) (lf 15637881001) (lf 15637881001)) (node (lf 127007083520135) (lf 8855473108646722584676) (lf 127007083520135) (lf 127007083520135)) (node (lf 66527500738633) (lf 130851279847436) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14429642899) (lf 3457353) (lf 17181474884) (lf 14429642899)) (node (lf 11879702697) (lf 8486258964412544385052) (lf 11879702697) (lf 11879702697)) (node (lf 16040714439) (lf 1062947928283119636) (lf 16040714439) (lf 16040714439)) (node (lf 16980484325) (lf 96766553096206) (lf 16980484325) (lf 16980484325))) (node (node (lf 88521223348365) (lf 3375485) (lf 88521223348365) (lf 88521223348365)) (node (lf 3825541145) (lf 9297915704756752678942) (lf 3825541145) (lf 3825541145)) (node (lf 1810525) (lf 1112516664463523908) (lf 1810525) (lf 1810525)) (node (lf 8389599349) (lf 1153011674492731412) (lf 8389599349) (lf 8389599349))) (node (node (lf 123708011454623) (lf 878307491728326696) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341883) (lf 8855301948771138011194) (lf 8523341883) (lf 8523341883)) (node (lf 15504023779) (lf 5903651734897633214476) (lf 15504023779) (lf 15504023779)) (node (lf 141304224719085) (lf 8560280126788628873242) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2214715405) (lf 3178789) (lf 8191237171017337569328) (lf 2214715405)) (node (lf 1941693) (lf 1144031966183538774) (lf 1941693) (lf 1941693)) (node (lf 647245) (lf 846775145632071692) (lf 647245) (lf 647245)) (node (lf 136904835915945) (lf 5903624714399380570126) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 101715631349909) (lf 3195229) (lf 17181491270) (lf 101715631349909)) (node (lf 1466531) (lf 7084360458003596869660) (lf 1466531) (lf 1466531)) (node (lf 14698586323) (lf 16577200160) (lf 14698586323) (lf 14698586323)) (node (lf 9372026984762366017710) (lf 8191237152325639897102) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 52229017165851) (lf 878297595049787416) (lf 52229017165851) (lf 52229017165851)) (node (lf 11584834534455804051482) (lf 9298185920734395400222) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 139103322218653) (lf 16577790056) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980549813) (lf 120956211920916) (lf 16980549813) (lf 16980549813))) (node (node (lf 1859747) (lf 963877534318641198) (lf 1859747) (lf 1859747)) (node (lf 96716463925156082222497824) (lf 9298167921729048674362) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 130307497681093) (lf 8191075021639542636556) (lf 130307497681093) (lf 130307497681093)) (node (lf 14093884496544902529086) (lf 7231916398394055458848) (lf 14093884496544902529086) (lf 14093884496544902529086)))))) (node (node (node (node (node (lf 155653) (lf 141304358887647) (lf 8560081971703559094304) (lf 155653)) (node (lf 10773348921001831055364) (lf 1116999921649516590) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 11806208974138999439392) (lf 9298276008120105762874) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 130307766132901) (lf 6493992581253686394892) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 401423) (lf 3326245) (lf 8117459201921619902512) (lf 401423)) (node (lf 15906349233) (lf 1117015865977405536) (lf 15906349233) (lf 15906349233)) (node (lf 876611) (lf 16577036300) (lf 876611) (lf 876611)) (node (lf 136904835899593) (lf 7305577264003856629774) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 32437673631771) (lf 3162463) (lf 1153049061244076102) (lf 32437673631771)) (node (lf 93091568025198314593337380) (lf 8412553052910864777244) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 1071944679626792992) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 108861181181966) (lf 1974385) (lf 1974385))) (node (node (lf 86441664369572614550798358) (lf 954870333587488792) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12685107355) (lf 7822257249148155150376) (lf 12685107355) (lf 12685107355)) (node (lf 9298167940976811278492) (lf 16577839214) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 991351) (lf 1153042460818767892) (lf 991351) (lf 991351)))) (node (node (node (lf 106663500726406) (lf 141304358772929) (lf 108862389141536) (lf 106663500726406)) (node (lf 11745435815) (lf 900827140340645946) (lf 11745435815) (lf 11745435815)) (node (lf 9445602263833815416992) (lf 8855464086054305038408) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 108203214782563847118798886) (lf 8560081960708442816524) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 46732801187861) (lf 3359031) (lf 8707863098672456384560) (lf 46732801187861)) (node (lf 11879702671) (lf 1144046259834699888) (lf 11879702671) (lf 11879702671)) (node (lf 761933) (lf 1112479277443743758) (lf 761933) (lf 761933)) (node (lf 8255283307) (lf 8191048001141289992206) (lf 8255283307) (lf 8255283307))) (node (node (lf 51129505521691) (lf 3309929) (lf 1153049062854688862) (lf 51129505521691)) (node (lf 516135) (lf 9150539909450900865052) (lf 516135) (lf 516135)) (node (lf 9003002017000365523092) (lf 891811144321777712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347121) (lf 8781641049076476379150) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 7010483411371519295630) (lf 954870333855924252) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11658630518499585720348) (lf 9150611973642008690728) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 123710025162911) (lf 5903597691702104670220) (lf 123710025162911) (lf 123710025162911)) (node (lf 1153058410315284664) (lf 7231862351899992031258) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 13355835527) (lf 9482761497348356702400) (lf 8781713116566119088160) (lf 13355835527)) (node (lf 10920940896786848227364) (lf 1080971125838446656) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 954875284611965122) (lf 9298239993616737894484) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 66527500755045) (lf 1153029266142167052) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 954862087519248530) (lf 3522881) (lf 8560280145480326545468) (lf 954862087519248530)) (node (lf 35737416622121) (lf 8412426952121298173980) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695823) (lf 1112519959374577678) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630988) (lf 6936714440123032567822) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 51131384569869) (lf 3539315) (lf 51131384569869) (lf 51131384569869)) (node (lf 2023591) (lf 9371972895929856196636) (lf 2023591) (lf 2023591)) (node (lf 6376087579) (lf 1112496872717058108) (lf 6376087579) (lf 6376087579)) (node (lf 2056439) (lf 6493974571253223391252) (lf 2056439) (lf 2056439))) (node (node (lf 6509830173) (lf 900827138461597726) (lf 6509830173) (lf 6509830173)) (node (lf 16980091061) (lf 9298059832039456702516) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457348640) (lf 6493920523659648335884) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 68726792364093) (lf 7305793443383040573466) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 9887797112474035109892) (lf 3277077) (lf 129753378816036) (lf 9887797112474035109892)) (node (lf 1532067) (lf 1035944475614822484) (lf 1532067) (lf 1532067)) (node (lf 1646665) (lf 639588116323221516) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 1153042460281896972) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1253401) (lf 3293515) (lf 8707863109667572662340) (lf 1253401)) (node (lf 132504104607919) (lf 7379481341585722294300) (lf 132504104607919) (lf 132504104607919)) (node (lf 1071978770998018190) (lf 12013748250) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 69826572574767) (lf 8781442890692871716878) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 121508719763613) (lf 3359103) (lf 121508719763613) (lf 121508719763613)) (node (lf 12416622745) (lf 9150422816960100646942) (lf 12416622745) (lf 12416622745)) (node (lf 105181121531399715726983244) (lf 1112519962998456388) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8389566549) (lf 8191147083631627206676) (lf 8389566549) (lf 8389566549))) (node (node (lf 864779649745649816) (lf 1026927928699289640) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575599) (lf 8855392020763685584954) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 84671790792716) (lf 1876069) (lf 1876069)) (node (lf 141304224522429) (lf 1153051257314574362) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 155655) (lf 140203773386943) (lf 103364830920736) (lf 155655)) (node (lf 12148056227) (lf 878307492533633076) (lf 12148056227) (lf 12148056227)) (node (lf 106115557105825) (lf 9298167925027583557696) (lf 106115557105825) (lf 106115557105825)) (node (lf 134706081079461) (lf 90169349013516) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 401441) (lf 3522857) (lf 8781541988576371720240) (lf 401441)) (node (lf 15906152589) (lf 1080989262411497539) (lf 15906152589) (lf 15906152589)) (node (lf 1679555) (lf 1112511163147206668) (lf 1679555) (lf 1679555)) (node (lf 136905372803241) (lf 8559955861018387841038) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 102815008792731) (lf 3440993) (lf 130856648556636) (lf 102815008792731)) (node (lf 101716973625493) (lf 9371783744745506291740) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262509879316) (lf 846775147242684452) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7584211049) (lf 8707754993589701623822) (lf 7584211049) (lf 7584211049))) (node (node (lf 105014166282395) (lf 1035935126880305176) (lf 105014166282395) (lf 105014166282395)) (node (lf 9224227824150620029082) (lf 9297996775047603634216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690034775) (lf 1071977669606621276) (lf 53332690034775) (lf 53332690034775)) (node (lf 2040055) (lf 6051252716781923729434) (lf 2040055) (lf 2040055)))) (node (node (node (lf 2483200005) (lf 141304224686305) (lf 122056528871456) (lf 2483200005)) (node (lf 15503515811) (lf 1026927929907249210) (lf 15503515811) (lf 15503515811)) (node (lf 1614019) (lf 9150620998433449492552) (lf 1614019) (lf 1614019)) (node (lf 131407277777063) (lf 7305757406889440149516) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 83418980840616371454885892) (lf 3391803) (lf 8781713125362212110384) (lf 83418980840616371454885892)) (node (lf 105015240155279) (lf 9150395792063801491480) (lf 105015240155279) (lf 105015240155279)) (node (lf 7315497029) (lf 1112492471583473678) (lf 7315497029) (lf 7315497029)) (node (lf 16846266603) (lf 1153006176531857422) (lf 16846266603) (lf 16846266603))) (node (node (lf 33537051025421) (lf 3260781) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515699) (lf 8855401011470265925660) (lf 1515699) (lf 1515699)) (node (lf 12618104422856248672278) (lf 11812134960) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153054011731804336) (lf 8707908115977032499214) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 8191210140627843072142) (lf 1035935127148740636) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12685107381) (lf 8264979110216524578862) (lf 12685107381) (lf 12685107381)) (node (lf 140202699579551) (lf 7231763265011608305676) (lf 140202699579551) (lf 140202699579551)) (node (lf 8389615675) (lf 1153011674895384602) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13490135175) (lf 3547567) (lf 96768029491236) (lf 13490135175)) (node (lf 15637749927) (lf 954873077803057219) (lf 15637749927) (lf 15637749927)) (node (lf 1630279) (lf 9298167937122211463254) (lf 1630279) (lf 1630279)) (node (lf 62129454243913) (lf 8560181039900245147660) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5838675991) (lf 3227973) (lf 8560181070686570725444) (lf 5838675991)) (node (lf 62126769446959) (lf 9297870667660967264284) (lf 62126769446959) (lf 62126769446959)) (node (lf 647183) (lf 1112485874916261908) (lf 647183) (lf 647183)) (node (lf 13429788191944845590604) (lf 8117306060842591354894) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 121506840682651) (lf 3424633) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362543157) (lf 9298239962830412316700) (lf 4362543157) (lf 4362543157)) (node (lf 14832853147) (lf 1071960077420576828) (lf 14832853147) (lf 14832853147)) (node (lf 2056403) (lf 8117288049742616723476) (lf 2056403) (lf 2056403))) (node (node (lf 53330676293657) (lf 1080971123556745246) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564735) (lf 8486511179185817124916) (lf 1564735) (lf 1564735)) (node (lf 141302345474209) (lf 81373255860236) (lf 141302345474209) (lf 141302345474209)) (node (lf 14020088513050138345532) (lf 1153029267081691162) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 3154370575) (lf 3490073) (lf 8781650068370359042084) (lf 3154370575)) (node (lf 1548465) (lf 1144030866671910996) (lf 1548465) (lf 1548465)) (node (lf 7047028805) (lf 806229005090111500) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404901) (lf 8707908114877520871436) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1261038683667218452) (lf 3260753) (lf 8781695121958818873412) (lf 1261038683667218452)) (node (lf 1080969475564880040) (lf 8412499009715336232988) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 794697) (lf 1112519960179884058) (lf 794697) (lf 794697)) (node (lf 110620845065368920025317422) (lf 8117414147233648443406) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 8117288054694580748428) (lf 3473791) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16711688377) (lf 9371846796239801221150) (lf 16711688377) (lf 16711688377)) (node (lf 105181121531399715324264476) (lf 1071965570347876403) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 7852433461) (lf 7231970434992514236436) (lf 7852433461) (lf 7852433461))) (node (node (lf 1008911880453079192) (lf 1135014319756378152) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325087) (lf 8265105217603160948794) (lf 12819325087) (lf 12819325087)) (node (lf 64328745918533) (lf 6051252709085342334988) (lf 64328745918533) (lf 64328745918533)) (node (lf 9445872513900345131196) (lf 7231862355198526914592) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 286739) (lf 141304359002353) (lf 7305793446681575456800) (lf 286739)) (node (lf 125906229469349) (lf 1008913530995081268) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197695665) (lf 9298113886230101524552) (lf 141300197695665) (lf 141300197695665)) (node (lf 9003074085041039229092) (lf 8781388846397831544844) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14161191059) (lf 3211569) (lf 129754184122416) (lf 14161191059)) (node (lf 61026184060967) (lf 1144039662764933220) (lf 61026184060967) (lf 61026184060967)) (node (lf 1794255) (lf 1071955127001006092) (lf 1794255) (lf 1794255)) (node (lf 9150666052579048063144) (lf 5903651735997144842254) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 981871590655615122) (lf 3424613) (lf 130856782774366) (lf 981871590655615122)) (node (lf 6936804533563976614036) (lf 8412616103305648078876) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 16577232932) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584161841) (lf 122055320911886) (lf 7584161841) (lf 7584161841))) (node (node (lf 105014166282383) (lf 1144021517937393688) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311931) (lf 9150485872852442087464) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701903) (lf 1071984262045827123) (lf 69825498701903) (lf 69825498701903)) (node (lf 2039929) (lf 7305631313796454940698) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4764852231) (lf 141303956250817) (lf 17181179936) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 1135014320964337722) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1613893) (lf 9372062992111659581512) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 8707709956493916209164) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 117110136283283) (lf 3178813) (lf 8560172059089269456956) (lf 117110136283283)) (node (lf 16040452263) (lf 9372080980121890029592) (lf 16040452263) (lf 16040452263)) (node (lf 7315496973) (lf 16577052686) (lf 7315496973) (lf 7315496973)) (node (lf 1958123) (lf 7231844330904412749838) (lf 1958123) (lf 1958123))) (node (node (lf 33537319477269) (lf 3211631) (lf 33537319477269) (lf 33537319477269)) (node (lf 2023609) (lf 8855446047466539712540) (lf 2023609) (lf 2023609)) (node (lf 1108007568553951430) (lf 1112511165563125808) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007715) (lf 1153052356020912142) (lf 1007715) (lf 1007715))) (node (node (lf 35736342749213) (lf 1134992876326379548) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100906021021) (lf 7822257255745224917044) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918371161129118) (lf 8190993956846249820172) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16980599019) (lf 8117360110635189665818) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13423018118) (lf 3244301) (lf 8781442902787499622436) (lf 13423018118)) (node (lf 12416589993) (lf 1026930679290298440) (lf 12416589993) (lf 12416589993)) (node (lf 98531217785703672605851654) (lf 8855473106447699329120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 122055186694156) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10268893319) (lf 3162439) (lf 122058944790596) (lf 10268893319)) (node (lf 7583703081) (lf 7822176177757792567324) (lf 7583703081) (lf 7583703081)) (node (lf 7449862223) (lf 12013699092) (lf 7449862223) (lf 7449862223)) (node (lf 139104396091597) (lf 1153011674090078222) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 103914386186381) (lf 3539321) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543145) (lf 9372080982320913285148) (lf 4362543145) (lf 4362543145)) (node (lf 14698569883) (lf 16577495108) (lf 14698569883) (lf 14698569883)) (node (lf 1728691) (lf 8781370836397368541204) (lf 1728691) (lf 1728691))) (node (node (lf 123705863954589) (lf 878297596123529256) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523358271) (lf 9298185932829023305780) (lf 8523358271) (lf 8523358271)) (node (lf 140752589652128) (lf 8707529812508821061644) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304224768189) (lf 130852219371546) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 113261375774854) (lf 3277083) (lf 7305793455477668479024) (lf 113261375774854)) (node (lf 1351821) (lf 1080981571400237142) (lf 1351821) (lf 1351821)) (node (lf 15638012103) (lf 806241099718197260) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404873) (lf 1153051256375050252) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10268893333) (lf 3359063) (lf 127556637229126) (lf 10268893333)) (node (lf 417811) (lf 9297942725255005323292) (lf 417811) (lf 417811)) (node (lf 1728595) (lf 1112496870838009888) (lf 1728595) (lf 1728595)) (node (lf 140203773452463) (lf 7305793436785970806798) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8117414157133615890572) (lf 878287699444989976) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1531963) (lf 9298122870339612098590) (lf 1531963) (lf 1531963)) (node (lf 139103322218709) (lf 14899634270) (lf 139103322218709) (lf 139103322218709)) (node (lf 16712114357) (lf 1153029266679037972) (lf 16712114357) (lf 16712114357))) (node (node (lf 1351843) (lf 878307492130979886) (lf 1351843) (lf 1351843)) (node (lf 17114325151) (lf 8486511182484352008250) (lf 17114325151) (lf 17114325151)) (node (lf 130307766132963) (lf 7305631306099873546252) (lf 130307766132963) (lf 130307766132963)) (node (lf 9445872510601273245884) (lf 8560027928508030550048) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1597575) (lf 141304358969569) (lf 8560172043696106668064) (lf 1597575)) (node (lf 3154452519) (lf 1116999922052169780) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933595545776) (lf 8855446071655795523656) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003074085041038983332) (lf 7305703363693911605260) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1220629) (lf 3424565) (lf 8560280138883256778800) (lf 1220629)) (node (lf 11142328850567662002214) (lf 1135033563021803622) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1925339) (lf 806225706689396750) (lf 1925339) (lf 1925339)) (node (lf 9150666052578913616040) (lf 7231817309306648477710) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1286173) (lf 3424615) (lf 130857722298476) (lf 1286173)) (node (lf 9002857884217955877012) (lf 9371846795140289593372) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364932) (lf 140754065588260) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419363561) (lf 17181032462) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 122606218076311) (lf 878300893853155356) (lf 122606218076311) (lf 122606218076311)) (node (lf 35738221977629) (lf 9298113868637915480104) (lf 35738221977629) (lf 35738221977629)) (node (lf 105784551419033653416149022) (lf 140753461731438) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1693419988264484920) (lf 8707583863400931000346) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 1368199) (lf 9482770506747171700928) (lf 8781641058972081029152) (lf 1368199)) (node (lf 89464347826477860678582308) (lf 963877535526600768) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 97926681079912863791333380) (lf 9298167936022699835476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266164902) (lf 8117450174931155845132) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136348821) (lf 3350935) (lf 122058407919676) (lf 117110136348821)) (node (lf 131403384938639) (lf 7379409283991684235292) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906611405) (lf 1062947927880466446) (lf 15906611405) (lf 15906611405)) (node (lf 62129722712165) (lf 8560009904213916385294) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 51131384602653) (lf 3482023) (lf 51131384602653) (lf 51131384602653)) (node (lf 1564839) (lf 8486529180390187106332) (lf 1564839) (lf 1564839)) (node (lf 9076798001593970114710) (lf 1071953475719815216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056437) (lf 7231817312605183361044) (lf 2056437) (lf 2056437))) (node (node (lf 53330676293663) (lf 878297595452440606) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953559197) (lf 8265006135112823734324) (lf 12953559197) (lf 12953559197)) (node (lf 6510338141) (lf 1152999579327774732) (lf 6510338141) (lf 6510338141)) (node (lf 16846119099) (lf 7231970438291049119770) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 106507) (lf 3162383) (lf 8191237164420267802660) (lf 106507)) (node (lf 8560118009301034123428) (lf 1135017070347386952) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7896134315035445444742) (lf 9150621013826612281444) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500738601) (lf 17181016076) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10671546503) (lf 3162443) (lf 8191345268403510935620) (lf 10671546503)) (node (lf 12953460911) (lf 8855193845887406506012) (lf 12953460911) (lf 12953460911)) (node (lf 13893165199) (lf 1112518860265586708) (lf 13893165199) (lf 13893165199)) (node (lf 9298240007368016167116) (lf 8117360104038119899150) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 103914654638229) (lf 3391869) (lf 103914654638229) (lf 103914654638229)) (node (lf 8120639529) (lf 7822257243650597011486) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057749) (lf 1062957276212330564) (lf 68725987057749) (lf 68725987057749)) (node (lf 8121131109) (lf 7231916391796985692180) (lf 8121131109) (lf 8121131109))) (node (node (lf 106113677893785) (lf 900827139132686376) (lf 106113677893785) (lf 106113677893785)) (node (lf 4228243487) (lf 9371846811632964010042) (lf 4228243487) (lf 4228243487)) (node (lf 15772459235) (lf 6493947545257412608012) (lf 15772459235) (lf 15772459235)) (node (lf 141304224719069) (lf 8707854079378573721626) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 3288457229) (lf 3195173) (lf 8560172052492199690288) (lf 3288457229)) (node (lf 1941645) (lf 1026943873429831776) (lf 1941645) (lf 1941645)) (node (lf 630851) (lf 1112492471449255948) (lf 630851) (lf 630851)) (node (lf 128108608430249) (lf 6051198666989325418510) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12416393365) (lf 3244381) (lf 8560280150977884684358) (lf 12416393365)) (node (lf 1466515) (lf 9297969746852769595420) (lf 1466515) (lf 1466515)) (node (lf 14295916691) (lf 1112510064977739808) (lf 14295916691) (lf 14295916691)) (node (lf 8855513644349823500462) (lf 8560172033800502018062) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 52229017165839) (lf 878300893584719896) (lf 52229017165839) (lf 52229017165839)) (node (lf 11585104751533025091634) (lf 9298239963929923944478) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 139103053717661) (lf 15838576691) (lf 139103053717661) (lf 139103053717661)) (node (lf 16443547861) (lf 129752305074196) (lf 16443547861) (lf 16443547861))) (node (node (lf 1351717) (lf 1008913530592428078) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568176) (lf 9371954898024021098554) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 130307497681061) (lf 8560009903114404757516) (lf 130307497681061) (lf 130307497681061)) (node (lf 14093884496544902398014) (lf 7305703374689027883040) (lf 14093884496544902398014) (lf 14093884496544902398014)))))) (node (node (node (node (node (lf 286725) (lf 141304358887615) (lf 8707655924293503942688) (lf 286725)) (node (lf 10773348927598900822020) (lf 1135014320159031342) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115691323553) (lf 9372062984415078187066) (lf 106115691323553) (lf 106115691323553)) (node (lf 134705812644037) (lf 6936714439023520940044) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 3288604685) (lf 3375401) (lf 8191246178216592326704) (lf 3288604685)) (node (lf 15906250893) (lf 1135030264486920288) (lf 15906250893) (lf 15906250893)) (node (lf 876635) (lf 990890333708189708) (lf 876635) (lf 876635)) (node (lf 136904835899561) (lf 81373390077966) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 85232590831888008332066826) (lf 3211615) (lf 122060555403356) (lf 85232590831888008332066826)) (node (lf 93091568025198314593337364) (lf 8855274910680699322396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995625029) (lf 1071955128343183392) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129856946281) (lf 8117459183229922230286) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86441664369572614550798350) (lf 963877532842246168) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819325083) (lf 8264979106917989695528) (lf 12819325083) (lf 12819325083)) (node (lf 9298154428528259072156) (lf 2097399) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1040503) (lf 1153043560330412052) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1409392645) (lf 141304224751857) (lf 8707755003485306273824) (lf 1409392645)) (node (lf 11342766215) (lf 954870335869190202) (lf 11342766215) (lf 11342766215)) (node (lf 1597507) (lf 9150611991234194735176) (lf 1597507) (lf 1597507)) (node (lf 108203214755541699262988326) (lf 8707655913298387664908) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 83417800140907063963435012) (lf 3424567) (lf 8781650074967428808752) (lf 83417800140907063963435012)) (node (lf 16040468655) (lf 1135043458626453624) (lf 16040468655) (lf 16040468655)) (node (lf 893005) (lf 792711603165724686) (lf 893005) (lf 893005)) (node (lf 7449960547) (lf 8559982882616152113166) (lf 7449960547) (lf 7449960547))) (node (node (lf 15944730714125) (lf 3178861) (lf 1153052361389621342) (lf 15944730714125)) (node (lf 516119) (lf 9298113862040845713436) (lf 516119) (lf 516119)) (node (lf 1098999269653250196) (lf 1112497971423395888) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303419314353) (lf 1153042460416114702) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 8191075032088930599054) (lf 963877533110681628) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11658900734477227950108) (lf 8855473075661373751336) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 123710025097375) (lf 6051171644292049518604) (lf 123710025097375) (lf 123710025097375)) (node (lf 1121531563521933496) (lf 90170288537626) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 13355901063) (lf 3162371) (lf 1153052357228871712) (lf 13355901063)) (node (lf 11342766245) (lf 1116999922857476160) (lf 11342766245) (lf 11342766245)) (node (lf 1026932878649893058) (lf 9298276022413756923988) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 57731273498697) (lf 108861046964236) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 954862087519273109) (lf 3547567) (lf 8781641074365243818044) (lf 954862087519273109)) (node (lf 3288719401) (lf 8486213928416270598172) (lf 3288719401) (lf 3288719401)) (node (lf 647239) (lf 140749502005262) (lf 647239) (lf 647239)) (node (lf 13429788193594314408036) (lf 7231862345302922264590) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 88521223397525) (lf 3252619) (lf 88521223397525) (lf 88521223397525)) (node (lf 2023575) (lf 8855473069064303984668) (lf 2023575) (lf 2023575)) (node (lf 14967087323) (lf 1112510066856788028) (lf 14967087323) (lf 14967087323)) (node (lf 2023651) (lf 6936696429023057936404) (lf 2023651) (lf 2023651))) (node (node (lf 53330676293661) (lf 1008913529518686238) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100905971869) (lf 9371846808334429126708) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345490653) (lf 6936642381429482881036) (lf 141302345490653) (lf 141302345490653)) (node (lf 14020088513050675347548) (lf 8117450182627737239578) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13758603405) (lf 3326229) (lf 130852890460196) (lf 13758603405)) (node (lf 1925283) (lf 1080980471888609364) (lf 1925283) (lf 1925283)) (node (lf 4899528773) (lf 806222408020246540) (lf 4899528773) (lf 4899528773)) (node (lf 66527500509225) (lf 8560289126291302236172) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10330428900450345598996) (lf 3178833) (lf 8781650085962545086532) (lf 10330428900450345598996)) (node (lf 12953460905) (lf 7822203199355556839452) (lf 12953460905) (lf 12953460905)) (node (lf 925775) (lf 16577151002) (lf 925775) (lf 925775)) (node (lf 69826438324271) (lf 7231970431693979353102) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 121506572181645) (lf 3383707) (lf 121506572181645) (lf 121506572181645)) (node (lf 16711622837) (lf 9297996769550045495326) (lf 16711622837) (lf 16711622837)) (node (lf 105180088500219139439820828) (lf 13289021510) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8389566517) (lf 8560081965106489327636) (lf 8389566517) (lf 8389566517))) (node (node (lf 1008894837821505688) (lf 1035935127954047016) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12953575583) (lf 9150539925943575281722) (lf 12953575583) (lf 12953575583)) (node (lf 59930430971973) (lf 8117261023746805940236) (lf 59930430971973) (lf 59930430971973)) (node (lf 139104664527069) (lf 1153052356826218522) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 286727) (lf 9445881521099733975230) (lf 8117414157129253093408) (lf 286727)) (node (lf 125906229436579) (lf 900827139937992756) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197728433) (lf 9298239982621621616704) (lf 141300197728433) (lf 141300197728433)) (node (lf 130307497435301) (lf 8117306059743079727116) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1812111379) (lf 3359023) (lf 120958090969136) (lf 1812111379)) (node (lf 15906349197) (lf 1080989267981631588) (lf 15906349197) (lf 15906349197)) (node (lf 1794253) (lf 1112516660705427468) (lf 1794253) (lf 1794253)) (node (lf 132506789159081) (lf 8707529813608332689422) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 102815008776339) (lf 3490145) (lf 17181671516) (lf 102815008776339)) (node (lf 134702859460773) (lf 9298023790048298139676) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308434414017740820) (lf 882803944261713956) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7584210993) (lf 8781541969884674048014) (lf 7584210993) (lf 7584210993))) (node (node (lf 122606352326811) (lf 1080971123154092056) (lf 122606352326811) (lf 122606352326811)) (node (lf 1548349) (lf 9371783751342576058408) (lf 1548349) (lf 1548349)) (node (lf 69825498701915) (lf 140752253771868) (lf 69825498701915) (lf 69825498701915)) (node (lf 2089207) (lf 6493974574551758274586) (lf 2089207) (lf 2089207)))) (node (node (node (lf 4630683653) (lf 141304224686273) (lf 127554087092256) (lf 4630683653)) (node (lf 11745419399) (lf 1035935129162006586) (lf 11745419399) (lf 11745419399)) (node (lf 1630403) (lf 9371981927318366765128) (lf 1630403) (lf 1630403)) (node (lf 128108608413863) (lf 103363488743436) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 83418980840616371656237060) (lf 3440955) (lf 7305793462074738245692) (lf 83418980840616371656237060)) (node (lf 131404458762415) (lf 9371846792941266337816) (lf 131404458762415) (lf 131404458762415)) (node (lf 5167947789) (lf 882803942785318926) (lf 5167947789) (lf 5167947789)) (node (lf 1941739) (lf 6051252710184853962766) (lf 1941739) (lf 1941739))) (node (node (lf 51129237069837) (lf 3309933) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564857) (lf 9298122869240100470812) (lf 1564857) (lf 1564857)) (node (lf 12618104422856248573974) (lf 16577331248) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153054011597586608) (lf 8781695092272004923406) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 8191210140077751713934) (lf 1080971123422527516) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021045) (lf 9371846805035894243374) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161194702) (lf 7305550241306580729868) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8523833451) (lf 7231916395095520575514) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 13490266247) (lf 3383707) (lf 8117360116132747804708) (lf 13490266247)) (node (lf 11879653541) (lf 954873085252239432) (lf 11879653541) (lf 11879653541)) (node (lf 56630687899719) (lf 8855473100950141190230) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243881) (lf 8781541968785162420236) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5838725143) (lf 3260741) (lf 8781541999571487998020) (lf 5838725143)) (node (lf 7583703087) (lf 9371657643955939688476) (lf 7583703087) (lf 7583703087)) (node (lf 6375989319) (lf 846775146168942612) (lf 6375989319) (lf 6375989319)) (node (lf 13429788193594314358860) (lf 8191093037137563779086) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 86322065875085) (lf 3449251) (lf 86322065875085) (lf 86322065875085)) (node (lf 3825639465) (lf 9372026939125384740892) (lf 3825639465) (lf 3825639465)) (node (lf 14967070931) (lf 1112497972765573188) (lf 14967070931) (lf 14967070931)) (node (lf 2056371) (lf 8191075026037589147668) (lf 2056371) (lf 2056371))) (node (node (lf 6510092321) (lf 1116999920575774750) (lf 6510092321) (lf 6510092321)) (node (lf 4362592315) (lf 8855446060660679245876) (lf 4362592315) (lf 4362592315)) (node (lf 140752589668572) (lf 8117234002149041668108) (lf 140752589668572) (lf 140752589668572)) (node (lf 14020088509751603462204) (lf 108861986488346) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 81605370723245044522893318) (lf 3162395) (lf 1153049058962374692) (lf 81605370723245044522893318)) (node (lf 1450125) (lf 1008923977362178134) (lf 1450125) (lf 1450125)) (node (lf 1477237857281687620) (lf 806232303625043980) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 136904835916005) (lf 8781695091172493295628) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1261038684137005078) (lf 3293521) (lf 1153049061109858372) (lf 1261038684137005078)) (node (lf 434227) (lf 8486285986010308657180) (lf 434227) (lf 434227)) (node (lf 925769) (lf 806241101060374560) (lf 925769) (lf 925769)) (node (lf 140203907735783) (lf 8560136005003482988558) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 8117414157133615939732) (lf 3506559) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12416524441) (lf 8265096195010743402526) (lf 12416524441) (lf 12416524441)) (node (lf 139103053766869) (lf 1071965574978715718) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980582645) (lf 8117414150532183326740) (lf 16980582645) (lf 16980582645))) (node (node (lf 1008911880453062808) (lf 1144021519011135528) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 17114325179) (lf 8855401027962940342330) (lf 17114325179) (lf 17114325179)) (node (lf 59930162274341) (lf 6493974566855176880140) (lf 59930162274341) (lf 59930162274341)) (node (lf 9445872513900345000124) (lf 90170691190816) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304359002337) (lf 107762877497376) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 1026927929504596020) (lf 15369412773) (lf 15369412773)) (node (lf 141300197695649) (lf 9371900862525073948744) (lf 141300197695649) (lf 141300197695649)) (node (lf 8707908163813707907236) (lf 1153011673955860492) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 10403111059) (lf 3309873) (lf 130853695766576) (lf 10403111059)) (node (lf 61027123601455) (lf 1080990361923141643) (lf 61027123601455) (lf 61027123601455)) (node (lf 1925327) (lf 1112519959240359948) (lf 1925327) (lf 1925327)) (node (lf 8855486620552901755048) (lf 6051225688587089690638) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 981886983952629915) (lf 3457381) (lf 17181687902) (lf 981886983952629915)) (node (lf 9002857885867424759972) (lf 8855337961075482624028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 1062947929356861476) (lf 134705007206597) (lf 134705007206597)) (node (lf 13577312605488510992432) (lf 127552879132686) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 122606352326799) (lf 878288799225069596) (lf 122606352326799) (lf 122606352326799)) (node (lf 33539064504349) (lf 9371846801737359360040) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701855) (lf 1071986461069115443) (lf 69825498701855) (lf 69825498701855)) (node (lf 1693419988264583272) (lf 87971265249306) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 4765048839) (lf 141303956119745) (lf 8191345248612301635616) (lf 4765048839)) (node (lf 1384489) (lf 1144021520219095098) (lf 1384489) (lf 1384489)) (node (lf 55531042054213) (lf 9372081006510169096264) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266394310) (lf 8781496932788888633356) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 99516339658901) (lf 3195197) (lf 8781532987974186729532) (lf 99516339658901)) (node (lf 12819226767) (lf 6198817663272125448220) (lf 12819226767) (lf 12819226767)) (node (lf 14832738501) (lf 990890333842407438) (lf 14832738501) (lf 14832738501)) (node (lf 1925347) (lf 87970459942926) (lf 1925347) (lf 1925347))) (node (node (lf 51129505521685) (lf 3285391) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564851) (lf 9150593952646429409308) (lf 1564851) (lf 1564851)) (node (lf 1108007568553951382) (lf 1044933531652653104) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007699) (lf 5903651739295679725588) (lf 1007699) (lf 1007699))) (node (node (lf 35736342749209) (lf 1135014318951071772) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953559221) (lf 8264979113515059462196) (lf 12953559221) (lf 12953559221)) (node (lf 9371954918370892693662) (lf 8559928838321111941132) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16980599003) (lf 8560081968405024210970) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13423149190) (lf 3260685) (lf 8117414159328276348964) (lf 13423149190)) (node (lf 128105521225897) (lf 1035937878545055816) (lf 128105521225897) (lf 128105521225897)) (node (lf 127007486189767) (lf 9298194964217533874272) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454227529) (lf 127552744914956) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14429659287) (lf 3211591) (lf 127556503011396) (lf 14429659287)) (node (lf 7583834161) (lf 8264898035527627112476) (lf 7583834161) (lf 7583834161)) (node (lf 7449731087) (lf 16577101844) (lf 7449731087) (lf 7449731087)) (node (lf 16980517101) (lf 7231916388498450808846) (lf 16980517101) (lf 16980517101))) (node (node (lf 121506572230797) (lf 3187075) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362543129) (lf 6862945487022662680606) (lf 4362543129) (lf 4362543129)) (node (lf 16846119067) (lf 990899682174271556) (lf 16846119067) (lf 16846119067)) (node (lf 9224480056518695862450) (lf 6493992585651732906004) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 106113677910169) (lf 878300894658461736) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341807) (lf 9298239976024551850036) (lf 4228341807) (lf 4228341807)) (node (lf 1859683) (lf 8781316788803793485836) (lf 1859683) (lf 1859683)) (node (lf 139105067180253) (lf 17181130778) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 113261375897743) (lf 3440927) (lf 107763951239216) (lf 113261375897743)) (node (lf 1941669) (lf 1117010368419266646) (lf 1941669) (lf 1941669)) (node (lf 15638012101) (lf 792710508217499660) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404841) (lf 1153052355886694412) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10805780631) (lf 3490135) (lf 129755660517446) (lf 10805780631)) (node (lf 1482931) (lf 9371729701549977747484) (lf 1482931) (lf 1482931)) (node (lf 5839167571) (lf 891811143248035872) (lf 5839167571) (lf 5839167571)) (node (lf 131407143362735) (lf 107761669537806) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1302559) (lf 878288798956634136) (lf 1302559) (lf 1302559)) (node (lf 34638710399003) (lf 9298167906335885885470) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709890928797) (lf 16577708126) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980549861) (lf 108861583835156) (lf 16980549861) (lf 16980549861))) (node (node (lf 15235063971) (lf 900827139535339566) (lf 15235063971) (lf 15235063971)) (node (lf 1581121) (lf 8855446063959214129210) (lf 1581121) (lf 1581121)) (node (lf 128108474425541) (lf 87970325725196) (lf 128108474425541) (lf 128108474425541)) (node (lf 2089087) (lf 8707601881097975398432) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335443) (lf 141304358969537) (lf 8707745996286051516448) (lf 1335443)) (node (lf 6912548903) (lf 1135014320561684532) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933595545760) (lf 9298167929425630068808) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892455) (lf 96766418878476) (lf 1892455) (lf 1892455))) (node (node (lf 29139004497941) (lf 3473717) (lf 8707854091473201627184) (lf 29139004497941)) (node (lf 91277957943850287122137102) (lf 1144040762276560998) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1053962173398220994) (lf 1112470481350590478) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1925227) (lf 7305604285601620901902) (lf 1925227) (lf 1925227))) (node (node (lf 18143888236565) (lf 3539303) (lf 1153043565162250332) (lf 18143888236565)) (node (lf 516153) (lf 8265096193911231774748) (lf 516153) (lf 516153)) (node (lf 990909030104334484) (lf 846775148047990832) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192074417) (lf 8191345238716696985614) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 105014032031887) (lf 878304192388087836) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311925) (lf 9298167911833444024360) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424664121374) (lf 140754066194542) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141303956283625) (lf 8781370839695903424538) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1630343) (lf 9482770506747171569856) (lf 8560289137286418513952) (lf 1630343)) (node (lf 10920940892388331929636) (lf 1008913531800387648) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 97926681115943859833552900) (lf 8855464092651374805076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870067985174806694) (lf 8191237151226128269324) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 810733705035423890) (lf 3375425) (lf 129754989428796) (lf 810733705035423890)) (node (lf 131404458745999) (lf 7822131141761518780444) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832738445) (lf 1112518859862933518) (lf 14832738445) (lf 14832738445)) (node (lf 68727060930667) (lf 8781370833098833657870) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 33537050976269) (lf 3359091) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564823) (lf 8855464061865049227292) (lf 1564823) (lf 1564823)) (node (lf 1794139) (lf 1071955129416925232) (lf 1794139) (lf 1794139)) (node (lf 2007267) (lf 7305604288900155785236) (lf 2007267) (lf 2007267))) (node (node (lf 2214830105) (lf 878300893987373086) (lf 2214830105) (lf 2214830105)) (node (lf 16980123837) (lf 8855301945472603127860) (lf 16980123837) (lf 16980123837)) (node (lf 53332690051105) (lf 5682263784414951669772) (lf 53332690051105) (lf 53332690051105)) (node (lf 9372081034554964132026) (lf 8117414153830718210074) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 122891) (lf 3260687) (lf 120957285662756) (lf 122891)) (node (lf 1433763) (lf 1144024269602144328) (lf 1433763) (lf 1433763)) (node (lf 8486430125394151096454) (lf 9150666049822886068324) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731139051561) (lf 8191345237617185357836) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14429708439) (lf 3195211) (lf 8707854102468317904964) (lf 14429708439)) (node (lf 16174686383) (lf 9150341751067296202780) (lf 16174686383) (lf 16174686383)) (node (lf 16040845519) (lf 1071938082557026324) (lf 16040845519) (lf 16040845519)) (node (lf 1957999) (lf 8191147080333092323342) (lf 1957999) (lf 1957999))) (node (node (lf 121506840682645) (lf 3416479) (lf 121506840682645) (lf 121506840682645)) (node (lf 8120639513) (lf 7896044219945569435678) (lf 8120639513) (lf 8120639513)) (node (lf 53332555767837) (lf 1112518863486812228) (lf 53332555767837) (lf 53332555767837)) (node (lf 8121131093) (lf 7305703368091958116372) (lf 8121131093) (lf 8121131093))) (node (node (lf 123705863938201) (lf 954870334661230632) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523341871) (lf 8265096210403906191418) (lf 8523341871) (lf 8523341871)) (node (lf 15369789603) (lf 6936669403027247153164) (lf 15369789603) (lf 15369789603)) (node (lf 141304224719037) (lf 8781641055673546145818) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 122893) (lf 3227941) (lf 8707746005082144538672) (lf 122893)) (node (lf 11879620749) (lf 1035951072684589152) (lf 11879620749) (lf 11879620749)) (node (lf 876621) (lf 882803942651101196) (lf 876621) (lf 876621)) (node (lf 136905372803301) (lf 6493920524759159963662) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12416458905) (lf 3277149) (lf 8781650087062056714310) (lf 12416458905)) (node (lf 1482805) (lf 7084387479601361141788) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 1112511164489383968) (lf 14698602707) (lf 14698602707)) (node (lf 9372026984762365821102) (lf 8707745986390446866446) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 52228882915351) (lf 878304192119652376) (lf 52228882915351) (lf 52228882915351)) (node (lf 94905178124558541550665754) (lf 9298275992726942973982) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976811344076) (lf 15839158380) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16443547829) (lf 130851816718356) (lf 16443547829) (lf 16443547829))) (node (node (lf 55528894308389) (lf 1026927929101942830) (lf 55528894308389) (lf 55528894308389)) (node (lf 11806208975238779568160) (lf 8855464078357723643962) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 125909316706469) (lf 8707583855704349605900) (lf 125909316706469) (lf 125909316706469)) (node (lf 14093884494345342271550) (lf 96767761055776) (lf 14093884494345342271550) (lf 14093884494345342271550)))))) (node (node (node (node (node (lf 548869) (lf 141304358756543) (lf 8781442900588476366880) (lf 548869)) (node (lf 10773348927599102173188) (lf 1144021519413788718) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 141300197744817) (lf 9371846814931498893376) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108474179749) (lf 7231862344203410636812) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 270349) (lf 3424553) (lf 8560181059691454447664) (lf 270349)) (node (lf 12684927117) (lf 1144037463741677664) (lf 12684927117) (lf 12684927117)) (node (lf 99740291233317385855844362) (lf 1112510063635562508) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 128108474212521) (lf 8117234003248553295886) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 85232590957989897477251082) (lf 3318163) (lf 127558113624156) (lf 85232590957989897477251082)) (node (lf 93091568007182266614972436) (lf 9150422815860589019164) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 64327672045637) (lf 1112519960582537248) (lf 64327672045637) (lf 64327672045637)) (node (lf 7584211053) (lf 8191246159524894654478) (lf 7584211053) (lf 7584211053))) (node (node (lf 88521357615255) (lf 1008913529116033048) (lf 88521357615255) (lf 88521357615255)) (node (lf 16845889723) (lf 8855274917277769089064) (lf 16845889723) (lf 16845889723)) (node (lf 9298167940976408625308) (lf 1062970470351863900) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 974951) (lf 1153049057888632852) (lf 974951) (lf 974951)))) (node (node (node (lf 2483134469) (lf 141304224751841) (lf 8781541979780278698016) (lf 2483134469)) (node (lf 15503532199) (lf 963877535123947578) (lf 15503532199) (lf 15503532199)) (node (lf 565315) (lf 9371972920119112007752) (lf 565315) (lf 565315)) (node (lf 131407277777123) (lf 8781442889593360089100) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 83418980732527781374738436) (lf 3522871) (lf 8707908134668730171440) (lf 83418980732527781374738436)) (node (lf 97318524477583) (lf 1144050657881211000) (lf 97318524477583) (lf 97318524477583)) (node (lf 630797) (lf 806241099852414990) (lf 630797) (lf 630797)) (node (lf 16040960235) (lf 8707556835206096961550) (lf 16040960235) (lf 16040960235))) (node (node (lf 33537051025429) (lf 3195245) (lf 8781713156148537688168) (lf 33537051025429)) (node (lf 319511) (lf 9371900838335818137628) (lf 319511) (lf 319511)) (node (lf 1761367) (lf 11811577904) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587504) (lf 8560289127390813863950) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 8191210140627843104918) (lf 1008913529384468508) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11658900736126696718364) (lf 9150620980841263448104) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 140202833862815) (lf 6493893502061884063756) (lf 140202833862815) (lf 140202833862815)) (node (lf 2056315) (lf 8117306067439661121562) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 7231916400593078714404) (lf 13356032135)) (node (lf 11879653543) (lf 1135014321366990912) (lf 11879653543) (lf 11879653543)) (node (lf 1026937276696404162) (lf 9372081013107238862932) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 57731273498665) (lf 8117459182130410602508) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1237015) (lf 3178821) (lf 8781650081564498575420) (lf 1237015)) (node (lf 62125695688745) (lf 8855148809891132719132) (lf 62125695688745) (lf 62125695688745)) (node (lf 778319) (lf 806229005626982420) (lf 778319) (lf 778319)) (node (lf 13429734148749317144652) (lf 7305649321597894688782) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 88521223397517) (lf 3375481) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653869361316282518) (lf 9150620974244193681436) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853203) (lf 1062952878165819452) (lf 14832853203) (lf 14832853203)) (node (lf 2023635) (lf 7231844334202947633172) (lf 2023635) (lf 2023635))) (node (node (lf 4362346521) (lf 1026927928028200990) (lf 4362346521) (lf 4362346521)) (node (lf 16980091037) (lf 8412670159695316156468) (lf 16980091037) (lf 16980091037)) (node (lf 123710025212065) (lf 7231790286609372577804) (lf 123710025212065) (lf 123710025212065)) (node (lf 14020088513050675347516) (lf 8191237158922709663770) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13691486349) (lf 3375385) (lf 8781641061171104284708) (lf 13691486349)) (node (lf 128655344124066) (lf 1117009268907638868) (lf 128655344124066) (lf 128655344124066)) (node (lf 57729259987013) (lf 1112467182681440268) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807456308923179341512744) (lf 8781650055176219508748) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1261025489527685140) (lf 3211601) (lf 1153043563551637572) (lf 1261025489527685140)) (node (lf 16174686377) (lf 7895990175650529263644) (lf 16174686377) (lf 16174686377)) (node (lf 925773) (lf 1112518860668239898) (lf 925773) (lf 925773)) (node (lf 69826438291503) (lf 7305757407988951777294) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 121508719730837) (lf 3408255) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953526441) (lf 9371783745845017919518) (lf 12953526441) (lf 12953526441)) (node (lf 105181121531399715726917660) (lf 16577511494) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 7852564565) (lf 8707655917696434176020) (lf 7852564565) (lf 7852564565))) (node (node (lf 8265006124671624773784) (lf 1080971124227833896) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114341567) (lf 9298113878533520130106) (lf 17114341567) (lf 17114341567)) (node (lf 59930430971941) (lf 8191048000041778364428) (lf 59930430971941) (lf 59930430971941)) (node (lf 139104664395965) (lf 6493992592248802672672) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 548871) (lf 9408965512754617893054) (lf 8560136014899087638560) (lf 548871)) (node (lf 12148088997) (lf 954870335466537012) (lf 12148088997) (lf 12148088997)) (node (lf 141300197728417) (lf 8412670170690432434248) (lf 141300197728417) (lf 141300197728417)) (node (lf 134705543946405) (lf 8560027917512914272268) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10134659219) (lf 3457327) (lf 122057602613296) (lf 10134659219)) (node (lf 1062952877964951692) (lf 1117018065000661092) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1925325) (lf 1062947927746248716) (lf 1925325) (lf 1925325)) (node (lf 136904835670185) (lf 8781316789903305113614) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 120409073901723) (lf 3514795) (lf 127558247841886) (lf 120409073901723)) (node (lf 134702859460757) (lf 7822320292945868685340) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510330785989) (lf 1112496871106445348) (lf 121510330785989) (lf 121510330785989)) (node (lf 7584194665) (lf 1153030365788028942) (lf 7584194665) (lf 7584194665))) (node (node (lf 88521357582479) (lf 1116999920173121560) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026805) (lf 8412616109902717845544) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701911) (lf 140754066047068) (lf 69825498701911) (lf 69825498701911)) (node (lf 2023655) (lf 6936696432321592819738) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4630814725) (lf 141304224555201) (lf 129753110380576) (lf 4630814725)) (node (lf 15503581351) (lf 1080971125435793466) (lf 15503581351) (lf 15503581351)) (node (lf 1728707) (lf 9150666034429723279432) (lf 1728707) (lf 1728707)) (node (lf 131407143526599) (lf 8117414146134136815628) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 99516071190675) (lf 3506491) (lf 8117450201319434911804) (lf 99516071190675)) (node (lf 131403519221903) (lf 9371972893730832941080) (lf 131403519221903) (lf 131403519221903)) (node (lf 7315628109) (lf 891811142040076302) (lf 7315628109) (lf 7315628109)) (node (lf 16040943843) (lf 6493974567954688507918) (lf 16040943843) (lf 16040943843))) (node (node (lf 51131384569883) (lf 3342701) (lf 51131384569883) (lf 51131384569883)) (node (lf 1515687) (lf 9371909845535072895004) (lf 1515687) (lf 1515687)) (node (lf 122609976631495) (lf 990890336124108848) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007733) (lf 1153049057485979662) (lf 1007733) (lf 1007733))) (node (node (lf 1318945) (lf 1116999920441557020) (lf 1318945) (lf 1318945)) (node (lf 12685107357) (lf 8486511175887282241582) (lf 12685107357) (lf 12685107357)) (node (lf 8265145767599913156766) (lf 78074720927756) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8523833403) (lf 7305703371390492999706) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13490266265) (lf 3178765) (lf 8191147092427720228900) (lf 13490266265)) (node (lf 12416524453) (lf 963880284506996808) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821735768226848834) (lf 8855464099248444571744) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500755017) (lf 1153030365653811212) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10268893331) (lf 3293509) (lf 1153030369411907652) (lf 10268893331)) (node (lf 4362477609) (lf 6420223628153316507676) (lf 4362477609) (lf 4362477609)) (node (lf 7449731143) (lf 882803943187972116) (lf 7449731143) (lf 7449731143)) (node (lf 139104396091621) (lf 8560027918612425900046) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 103914386186389) (lf 3473785) (lf 103914386186389) (lf 103914386186389)) (node (lf 3825639449) (lf 9298275991627431346204) (lf 3825639449) (lf 3825639449)) (node (lf 16846151899) (lf 13153894451) (lf 16846151899) (lf 16846151899)) (node (lf 1859795) (lf 8560009907512451268628) (lf 1859795) (lf 1859795))) (node (node (lf 88521357631641) (lf 1135014319085289502) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592303) (lf 9298167918430513791028) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095008) (lf 8191020978444014092300) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304224768237) (lf 120956614574106) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 95668115988614) (lf 3195163) (lf 7231970450385677025328) (lf 95668115988614)) (node (lf 1941681) (lf 1026938375871692886) (lf 1941681) (lf 1941681)) (node (lf 128106595147973) (lf 1112477078286237708) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608659657) (lf 1153049057351761932) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1261038684137005076) (lf 3391829) (lf 120959567364166) (lf 1261038684137005076)) (node (lf 483379) (lf 8855220867485170778140) (lf 483379) (lf 483379)) (node (lf 925793) (lf 1112492472791433248) (lf 925793) (lf 925793)) (node (lf 132507192058031) (lf 8707709957593427836942) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8117414157133615939724) (lf 3539327) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16711622825) (lf 9150539910550412492830) (lf 16711622825) (lf 16711622825)) (node (lf 121510733455517) (lf 1112519963132674118) (lf 121510733455517) (lf 121510733455517)) (node (lf 16712114405) (lf 8117450179329202356244) (lf 16712114405) (lf 16712114405))) (node (node (lf 1335331) (lf 878300895061114926) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 9371909862027747311674) (lf 12819226783) (lf 12819226783)) (node (lf 107598678076773038304280612) (lf 6936696424625011425292) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 9445872513899808129212) (lf 8117306070738196004896) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1204359) (lf 141304359002305) (lf 8117450185926272122912) (lf 1204359)) (node (lf 1026919682362613922) (lf 1035935128759353396) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 141300197630113) (lf 8855401035659521736776) (lf 141300197630113) (lf 141300197630113)) (node (lf 9003056068993060733092) (lf 6936768482219049484300) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14161240211) (lf 3375413) (lf 17181311024) (lf 14161240211)) (node (lf 61026184060943) (lf 1080990367493259366) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794243) (lf 140749501988876) (lf 1794243) (lf 1794243)) (node (lf 9150634525732254580904) (lf 6493947546356924235790) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 981886983818403986) (lf 3359079) (lf 129757942218856) (lf 981886983818403986)) (node (lf 9002857885867424759956) (lf 9150485866255372320796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 1071946878650048548) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419363565) (lf 129751902421006) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 122608365609119) (lf 878294296783290396) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570860085) (lf 8265096200508301541416) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364451415) (lf 1071986465699643500) (lf 69825364451415) (lf 69825364451415)) (node (lf 1693419988264583224) (lf 8117288053041151606810) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 1171591) (lf 141303419248833) (lf 8560280130087163756576) (lf 1171591)) (node (lf 57727649128485) (lf 900827140743299136) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115943860034904130) (lf 8412724220483030745172) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9076870068535266394278) (lf 7305793435686459179020) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 117108525703317) (lf 3277117) (lf 8560181066288524214332) (lf 117108525703317)) (node (lf 16040583343) (lf 6420178592157042720796) (lf 16040583343) (lf 16040583343)) (node (lf 15906480325) (lf 1112510063769780238) (lf 15906480325) (lf 15906480325)) (node (lf 2056427) (lf 8117288046444081840142) (lf 2056427) (lf 2056427))) (node (node (lf 33537319477261) (lf 3309935) (lf 33537319477261) (lf 33537319477261)) (node (lf 1466535) (lf 9298167905236374257692) (lf 1466535) (lf 1466535)) (node (lf 1108003719927611542) (lf 1112516663121346608) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 111830139851395718072385586) (lf 6493947549655459119124) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4362346527) (lf 1144021518205829148) (lf 4362346527) (lf 4362346527)) (node (lf 106115557138589) (lf 8855274923874838855732) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371950412022486253726) (lf 8707502790911056789516) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16980598971) (lf 8707655920994969059354) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 109962438312070) (lf 3293453) (lf 8191201135623248773156) (lf 109962438312070)) (node (lf 15637815465) (lf 1080973874818842696) (lf 15637815465) (lf 15637815465)) (node (lf 127008023060679) (lf 9298276029010826690656) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454227497) (lf 129751768203276) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10671546515) (lf 3227975) (lf 129755526299716) (lf 10671546515)) (node (lf 11216124835161333678120) (lf 8412471988117571960860) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14966972615) (lf 990890334245060628) (lf 14966972615) (lf 14966972615)) (node (lf 16175177933) (lf 7305703364793423233038) (lf 16175177933) (lf 16175177933))) (node (node (lf 121508719730843) (lf 3219847) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120705081) (lf 7822176178857304195102) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956933029675162) (lf 1112511166905303108) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2007157) (lf 7231862348601457147924) (lf 2007157) (lf 2007157))) (node (node (lf 123705863954585) (lf 878304193193394216) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228341791) (lf 8265006138411358617658) (lf 4228341791) (lf 4228341791)) (node (lf 6913040483) (lf 1153002877862707212) (lf 6913040483) (lf 6913040483)) (node (lf 139105067049149) (lf 8191345245313766752282) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 927837191354310790) (lf 3490079) (lf 8117450194722365145136) (lf 927837191354310790)) (node (lf 1548429) (lf 1135024766928781398) (lf 1548429) (lf 1548429)) (node (lf 127556839325892) (lf 1112485874379390988) (lf 127556839325892) (lf 127556839325892)) (node (lf 136904835915977) (lf 5682263785514463297550) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10805780629) (lf 3178845) (lf 130855172161606) (lf 10805780629)) (node (lf 1532083) (lf 6862999529118679597084) (lf 1532083) (lf 1532083)) (node (lf 14430150867) (lf 1112497970349654048) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762366017742) (lf 8117450176030667472910) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 18144022454287) (lf 878294296514854936) (lf 18144022454287) (lf 18144022454287)) (node (lf 67624059232283) (lf 8855464062964560855070) (lf 67624059232283) (lf 67624059232283)) (node (lf 139103322218701) (lf 15570722920) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980549845) (lf 8117459186528457113620) (lf 16980549845) (lf 16980549845))) (node (node (lf 1368227) (lf 954870335063883822) (lf 1368227) (lf 1368227)) (node (lf 35738221944865) (lf 9150593969139103825978) (lf 35738221944865) (lf 35738221944865)) (node (lf 128108474425509) (lf 8117288045344570212364) (lf 128108474425509) (lf 128108474425509)) (node (lf 14093884496544902529118) (lf 8781388857392947822624) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1597587) (lf 141304358904033) (lf 8781532972581023940640) (lf 1597587)) (node (lf 6912598055) (lf 1144021519816441908) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933595480224) (lf 9371954905720602493000) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029942616135) (lf 8117360102938608271372) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 46731190542357) (lf 3506485) (lf 8781641067768174051376) (lf 46731190542357)) (node (lf 11879702695) (lf 1117024662070427760) (lf 11879702695) (lf 11879702695)) (node (lf 1679437) (lf 806232303759261710) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 84671925010446) (lf 7449976939) (lf 7449976939))) (node (node (lf 18143888236557) (lf 3211625) (lf 8781695135152958406748) (lf 18143888236557)) (node (lf 466983) (lf 8412670146501176623132) (lf 466983) (lf 466983)) (node (lf 1098999269653364884) (lf 882803945067020336) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303419363505) (lf 8560280120191559106574) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 122606218076303) (lf 878307490923020316) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311901) (lf 8486529186987256873000) (lf 68723839311901) (lf 68723839311901)) (node (lf 123710025162959) (lf 5460875833932270125068) (lf 123710025162959) (lf 123710025162959)) (node (lf 141303956185273) (lf 6493992588950267789338) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 10134610055) (lf 9482770506746634698944) (lf 8707908125872637149216) (lf 10134610055)) (node (lf 10920940896786378440740) (lf 1026927930309902400) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 125908377215173) (lf 9298185950421209350228) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 8560172032700990390284) (lf 1908841) (lf 1908841))) (node (node (lf 954848893111279762) (lf 3408193) (lf 130854501072956) (lf 954848893111279762)) (node (lf 8781505959783715618958) (lf 7895918118056491204636) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15906480269) (lf 1071934784022142990) (lf 15906480269) (lf 15906480269)) (node (lf 68726792478821) (lf 1153009475066789902) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 51129237020685) (lf 3391859) (lf 51129237020685) (lf 51129237020685)) (node (lf 2023615) (lf 9150611967044938924060) (lf 2023615) (lf 2023615)) (node (lf 6376104027) (lf 1112519961656279088) (lf 6376104027) (lf 6376104027)) (node (lf 2007251) (lf 84672327663636) (lf 2007251) (lf 2007251))) (node (node (lf 35736342732825) (lf 878304192522305566) (lf 35736342732825) (lf 35736342732825)) (node (lf 139101174472861) (lf 8412616116499787612212) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510338081) (lf 5903624713299868942348) (lf 6510338081) (lf 6510338081)) (node (lf 2072701) (lf 8560136011600552755226) (lf 2072701) (lf 2072701)))) (node (node (node (lf 221195) (lf 3195157) (lf 122056797306916) (lf 221195)) (node (lf 1532079) (lf 1008922877850550356) (lf 1532079) (lf 1532079)) (node (lf 8486466154191170060422) (lf 9298240002412830916708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 8707854071681992327180) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14429642887) (lf 3244363) (lf 1153042464039993412) (lf 14429642887)) (node (lf 106114751783081) (lf 9297915703657241051164) (lf 106114751783081) (lf 106114751783081)) (node (lf 14966972559) (lf 1071955127537877012) (lf 14966972559) (lf 14966972559)) (node (lf 69826572574823) (lf 8560081961807954444302) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 103914654638221) (lf 3441021) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526453) (lf 8264979101420431556638) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057693) (lf 1071964470836232243) (lf 68725987057693) (lf 68725987057693)) (node (lf 8121131061) (lf 96766955749396) (lf 8121131061) (lf 8121131061))) (node (node (lf 123708011454621) (lf 963877533915988008) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523341855) (lf 8412670162993851039802) (lf 8523341855) (lf 8523341855)) (node (lf 15504007331) (lf 7231817308207136849932) (lf 15504007331) (lf 15504007331)) (node (lf 141304224653533) (lf 1153043560733065242) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 3288604687) (lf 3260709) (lf 8781532981377116962864) (lf 3288604687)) (node (lf 15906250917) (lf 1080987063388209163) (lf 15906250917) (lf 15906250917)) (node (lf 745551) (lf 1112496869495832588) (lf 745551) (lf 745551)) (node (lf 132506789388489) (lf 6936642382528994508814) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 828750302635278484) (lf 3293533) (lf 8707908146763358076998) (lf 828750302635278484)) (node (lf 31339638464533) (lf 7822257242551085383708) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 1044933530578911264) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762097385646) (lf 8781532962685419290638) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 52228882915343) (lf 878307490654584856) (lf 52228882915343) (lf 52228882915343)) (node (lf 11585104751532957909018) (lf 9372080983420424912926) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8265136760400524181660) (lf 16577822828) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16443416757) (lf 17181081620) (lf 16443416757) (lf 16443416757))) (node (node (lf 10773132748219717271556) (lf 1035935128356700206) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 11806208975238779502624) (lf 9150666026733141884986) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 134706081112293) (lf 8781370831999322030092) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304358985967) (lf 8117360113933724549152) (lf 141304358985967) (lf 141304358985967)))))))
set_option maxRecDepth 524288 in
private def p34370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23f647e893511993f5e2848e849bcf3f5c72e812f1bcd3f5e09581431fad4a463e186c884c3098424e528f856a0d1a946c0c102e1494e01b805087170bdc1f5838a9bb3376409b81210276379289dc2b9227537669298143025e3762929cdf702563e5a23fc48108fe11e43e19252a5170bdc1c552898d6e1d5229bc7910a6d246e4a6891aa50f038c0525253a4a61b2249fc93f0e6d4a1635986fca4e30ae4359927090ef243c43b5283885611d490e528181a2486a93fc56524fb23e44735241833e4902493c92712ae239a42fc95710bd49ee3c08754a4f31e4406e853690c32514430490b9296242a436c86d12aa231a93bc1f3042d49d621886b5093949ce01b8054a3e71e448f946af8d621abc3aa527184ce006403b526fa44a0d1c3cf8842a1fb132426390fca4db154408a526b83f2099a916c5c92459202e40585b2a4d31cf43a487f0a4cf200c37e52658eda1fc28cbc4b5232d498e2188754a4b7051c92d8066916b255c45a5261806e01ca92fc3690831497600c9244a4b71234089525981ee014a45bc935116d216645d8858a4af00dc92ac2b900e523e64ab88f8a4a724ac928d1710acd493e2a288030b8a16ca926c7770fd5492e09d8566a49310ac25c86070889491e04887f2a48b1acc1335243806e01c2920c091247f1544089523d897a464a91dc48d091248e63c8878d0b59248e491843aa46f058c0f65235855e01ca439c93510e548ce0f9828ea4631c7c37e522f83e6099a916c8030b651f4e3e987dd0ea948ae01e847108b948a636492278b6a23fa912c409082a0d1a911c48b24430bec17c8022a29345243645105a20a1704815521f90861bc441e4895920e225290ec4b50a2e110a8b5c4bb22d5486e02a805306da03fa90cc18f03260d1a90bc21d225124b6259802500c6452436345b5920e24b22d8c5b5092616c290acf1300fa394a909c0d90a6920363c6880ca4230ec43db87eaa41f1ea43c286e30ff1483617a80b506c60c5a905c331065a06b2904c8c911cd1e8e3c587a2a3b30d9c0284963a3b2258a903c957124d45863c59160a40b46dc182520386e245821bec2ef02060df2900c2ef06f947fe45e91fd92ca258a8fdc54302fe0412464c957119147e64698924a3ef04148fad14b109d47ce27b8536a3e3216445d88d09187230c46289609137253444d51ef81420c12454c965115139f673e807d1b853cee0968f3aa3db19d48f451eba10e119483d51e9844e18e28f3cf471b8e047c79d51e58be61d528f1c1a9060946c63c5836f23611e863c586850f4147863c5836f0eda1a2c3d0493d8d1624f28efc0b90afd47763c1875d0a561e64479d1d911e522860a08de49097212c450430585da0c12477c95d11dd03ae8e680eaa3b70bd41dc835f0ef20c5a8ecc965128d475e1ad91cb8f06472a8ead1c90481222649d8888a3a71b543f751d19182252e4a6894aa39f03b48e6c84912a10c6e17a831aa39709043cc91c9911224ec4a751c785ea0d7c18b51c58daa1faa0d4c899129106960d2833d0351470e0948dd89e733ce40968f6ca3831de43f651bf9096230a8dec5d90c2121a64a68868a377026c074493d8f161dcc1b287a0909b213449e8736a373176431c51b7917e22664ae8898914721344518328a36b2304443c94d110d245e4b28916a36721a44a688c0a3631db43d04939927624e279ac1391e6946be3be831890d704b408f8f4a9093212443551ad85ee1e343dc8754862b0bd418a431985ea0c628d5c7ab06f70bbc1bd51a992ca23ca8d3c15d03d9468e8d180a6a34b07c411951a3919a218e49a88628fe7152c089431385ea0c4a3f7c7f30e761fba8d0c79101aa13dc29a519f8f161dbc8c3519d8eea1fc43a48612a3331e2c8cc519b8eee1fc28a9c3cf08020ca48a988bca3071e2c8c1461b8f1e08ac2ef86368c2b1cec3a5851e8847185439e861a883f108c196841ea3330dbc3b887a4a32f057428b857ea32b0244089519382c2019a8c8c15900cd463e2098407068d248e4678667108f211c491518d9252232e4a288ca8a5b1e242964165897a0594033445d885a1172292c92712ae247a28ec51d0e7e14928c5c73b0e96146a447c93b111d4626113863aa30f0dbc3d25185817214828c1c3710f49460611785d90c6d45fe06e85ab07e614d43a5880ca2fb01c4039805500a603741f7836d227d45ee15286faa2f312ac2f286c6a2ef0d7c20e51758ace45ce42a9171926a23f28b7c4270bda10ea8b6c427095617b4017843aa2d71ab424e516981ee02f28b3c02f084e10ec1029165919e22064838880a2c70fbc1a351618eda1e8a8afc2a300e5457600c915b84ae01528acc05500a6455e1b6825a88430da421048d392aa234a8aac7090d8d454e4b288a2a2a3093402a514f84a2015242dc95510b5453607a8346a29725544365149925a241c42b514790a621f64a2887ca28b179c363514386420c941fe490d921e2432295c4f50a55450626e86fea27f1e3c1138346a27b0fb43dc838aa277138403b51398972111289bc3d10376100289ac78d0de644ce117863c85371b8410f829a974f44cc6308657174d44ce3208647175144c63208645185d44be1138636a25b19042eb85ee84ab035429a424984aa09241a3512b86960e3c1fd51298bae188a3cac7830f292aae1a583551555) (ReplayFast.packedGroup 6 0x5e49c1c54302094e0624685550aa64dfe2fe8448a59f133c96752a1833a4a829bec0fb25694dee0fb8346a6f3011c1a347e589761f9428c8584a6ef07e42f0534da69a1d52314c4d90c514dd64318854a69f1dcc9a7537382fe2552300c4b70c0211129b8c36704b54dbe05e877f017d4db63db838aa6d7065426f9242a6d3138415d921924854d9e2e58582a6cb07dc0115363899e187c2275361a3e210ea9afc0bd017e4d763bf8314a6b71df418d5359811a04944a253578cb22b729aac2b904cd4d4e31b874f0a694d462aa8389022d4cfe25b933ea69f0d943d1534d812614029a5c5530ea944f63f287d5253e44f43aa534983124bba98ac12526294cee254933aa68f136c039525589c249529a2c037039e064c0c79343a1fa01429a0c4bb0fbe1b6a99fc60d08894cf62f4843aa677142421c533982ea4cde1fa81eaa66b18342245333908621043d8880ea6630fb43dc880ea3cb17fc8f2532f8bb218da996c071007e0d1a995c4f70a694ca6466886301554c9e4398486a29b03f48a65325896e1834991c47108891fb63bb87eca643094402852f9805a4be298fc471007a014a98ec8030b594c6e2709256a633023409481048f771eec1c5531781ae036c0115315811a0412989c77b0c311afe35f8568a623005c029530f918e1504422530d8bce199a985d28b24d54c262228443260f1dec30953058056081c05585e30a061122981c03d0045253624d894ca603468422d52ff8912019a97ec50308854bee95a8050a5f31b1c8c692daa5ef219449752f58972019a979c49b0ded4bc615282ea8bef07d42fb491992422462977c14523294bb62318054a5d7095c17552e987fa4b9e45588bea5cb105c38f82eaa5c722c44b752e1827e0094031517d828a45f22fec5fd0c1e1d5296fc63323494b762a8894ca5b7142421e52d98bb2184a96bc803107d4b5607a90fca5a700f42388054a5a315040468108a59f187c22952b9849a014294ac1f70465493e20292b8a46712d428b8448849309241755217a1fa485a916c54312a903e614f834681e303c407c8346a42f0d1c15482eaa3f7136422d51f789c2490a2fbc5f70c4e1782157c2af09c201d28c2c4db008601da8bec091017d44c62a385490bfa1d52895c62b046544a691992448c5318a422e50fd848e094c1a3496589b6010c038495d896a11124adc03d085a4b1a491c4271245255e01b917c925b016c4964955804a47da4a6c4dd2459202e26e880a928b017c8fd49438f0e485a435c12510d525063bf9184927f1e1c89446258f0e1892310c7870c41188e3c386228873109c21c443d884e10f221bc427086d10ee213843a86ff0bbc1bf437985de0de2295c7890a551e5e3c187968f371e0c3cd47998f061e623fdc7850ff51ff63c287fc8fef1e143fb47f98f0a1fe2084c05f0211041e02f8106889f10a422744538852114a49dc6432261041602f810486070bb4181430785da0c1a036c05d00d91146214845092630f34895406380b6018a489c4e12529243e26290fc918b137492748b1918a22c2448c8c51121222e462888a91bf253446f4329929a0ca245dc94d1225220e45d888290cb22ec43248db92ae236a43dc95710f523d648788f491e3243c47849159276245246cc93b11b124864ae893e922325744ad490792ba2442455c95d115522364b2888c9173241c45c4903928a248246bc94511ad21164aa8844802b255400a48e392aa24c2470c95512051cde4a1873691bf250439b448791c2121a46ec8df090d236e46e8486914b238c243484591b6121a194c8a5065100564228014a55f12ac95752038f16480a907c3dd241d47a63c791e8a3db1e3c8f6521389fe484a3d0c36f0f4146e63c791b8a2ff1e348bf51878f16461a8c0c78f230146263c7918888c310b42304aab86ae2aaa407c78d101d140621785008f4b1e2c3d244438856110a04cc2fb01310c5e17a83168c731e3c31c51338f1e44ca31ec78f0c7918d63c78634a25f1e3c89746378f1e18da31dc78f0c75117e216845e88b710b422d45e188621782224c42b0891111e2158446888b10ac22242558f220952299c7910a6514ee3c8853a8a6b1e4429a45398f2214e2964c42b25910aee27082baa43b10ac90e51e1904a47828cfc685233d44e62159138a59b010c26d915ea3ef016c092808d23ee018a965c01d04c6045a185c30b01794b2625a85150c1e112294fc549253d4b1e0f98022a58b094c123818b030e0d1a961c0fd04a6014295dc0f724a6094c12392192576078a960c489092615fa95fc2a7068d24de4838936a57b17d43028754a46b138491a52bba432101416f8347007e01ba958c0f725614ae620892b580724ad295bc405055a0baa95ac03b068d4ac695880bea56713742a285c70b5d4ac600b8050a55f10ec956d18d0d8d464e25a9192a557095c02c52a98f86159a15dc041057601ca953c66f0ded4a963ba87f0a5470d8405e52a183320d1a94fc5470ea94a760ba9242a537489c365529986d20d7c060529784b20d1a453c329118a229a932c83f24ca2102437c95710dd4a5615c9284a4d71ad493552938d361a642ec863c9f1f3e3c6f78ddd024638ba7c7cf8f023e04e47de4f8fa01a04b47c7485192ae214289ec42f093939de89e812f028239da89ece87024e3a8249ac2f72279)) (q (ReplayFast.packedGroup 6 0x3e8c9ac8ec4985f1d0439c853d28864e842f185ff04de517a2fec4930a9615240f3816302ba058492b85710236151c2a2853d285651341528c2f0bfa510c13a85e328b6517494f93a10be6517ea2f8e191c46369c7108dc31bb600b4250846b02fe023421d886d0209517e03e8ec11dbe3b5401384a708d64d82a2ecca700fa31caa2dc5470a9235cc2f9929f28230224a084d738bc60224a2a8d7322ca4e84a08c08318c945960418daa9ae7020c6b950c990fa21c26b9c02d1b5236946da84a108d60c0411b8ce38876334e8b28206996717cc94f4c2f9966020c69646f39b4202346cf45fd8926079c0b1815d02c2495ca15944d054a0a3c37985fd093617dc94f86070a96151429e90c88bfb124c2a5854903ce058c0ae816124ae50aca2682a5051e1bcca0881eb04220adc2a385450a7a516c2fe8cb11afa338c6698c81185e35caa2dc4150c221d4497d51c781b2008a379d42b289a0a940f3816102c60a3c2b8815d238e1bcc93b544f85f207e494f51c7a38e0c5c1b2921e8de70944249848d0936079c0ae816124ae50ac2b78449289a15c4a279377230e1bcaa2cc02d12454dcea2c84a726e6022476a5459804a12b4031937310a6232c21d94530bca022476f544f8a96151429e929f2193338c6a88cb119a632048648d72a89b51645d4542b8a9615240f38163055f1b4c9fa81ea83cf15242a58493289e0ae4a2c942b055e079c3ef94430f7651345d454598936124c3c7878d0e01515e3bf8318a8ab020c6cf5453a8a638940418db6a8a7022403e8ee0a89f152c0f2945328221f6ca2754538f760ea40f6545181ae008aa08c54b0a8a125ca2481ad068a036c06b94111751513e0f6854b0a8a123424b840f0812105c03381ad068a036c06b802303e609741478ba9289a510a707ce0f0bda39aaa26c7db0ef61602a25cf1501064242484d1fd1211512619f83ef1751511e6ef808d262a04140938e28a88b00cc268806c971f00b4a0e46638cc62e3aa21c49b091a1c5c36d53a98ebe4ea2938c651168925664548958a19312b49b94d338936124c665c78f0f1a1bda62fcd33199632a463b8c2f894a4dca5fecc5f17fa0e5c5e84ba9a48a49ac17c929e8de71bcc3778838972719bc8dc4b9188d611a4864466397222e4c331865517452e4e5c88ba90cba31725c8c65f0cca19645d04b8f971e2e44611865b185d2e4632b866118492e3e5c88b930ca62e3a157c5490a96123424b849305720abc0f387bb247a44a20f3c1e727ea49c2a20c69f09922112918c803246150fe47388c9267550f601e845a8b0f115c38044538066114a2c0c581091a161aa1dc0db01a2014aa1cc7b70da550de02980550446455a8a4c4b32292018aa1ac14b0fe511460198450a86715440c685aea86311c44ab52d1a5a202ac1cb8568a85f1f0c2b453198a824c62a16c8fd0ad150ae20781eca853213c0315427887223f42b25343830e4d0aa12c0f7080a102c208935f256a023c9a15423897a019aa10c1892485507e25f8066a83b128421c541b81f60c2405e46bf8d7e10f2a0cc05300aa034487e5417a5fe4982a0ac21d280b0d4ca0254138706045aa08c25d0045503e01b9234a81b0874323823ea8171a3c8c354098eb61e52a03c023244208a41a35405848246d68da8400a2c71d343a1822f22c51ece3d987b50939500e1ee87f8a803190c49f42bd857a064c03a462988e600f431453ff885612d424e53fd897a05842bf53fba33e466422353f9908220fc3b69186a7ef1ebc90053f587c24a2a1dbc1df076e10729a3c043268d4fce3d487f8a7e31d8c1aa839d23dd4fbe3ae80e9239a1e5a9f6c3d307f94fae1e883fca7d31ce43a38520878b0f1490653e78192028407446d382160e2a2bbc6d30aee1fba9f2c3d127c70d5c3cb91d107f94f861368e28a7bf151426e849c91af10a446b53dd8b7613c2157c2a30d66138491a82af093a00640c493dca283200c8a053dd8f7649129e7c147279d4f6e42289250d914f66444889ca7af052c2a5857ea7ab126c2bf53d38f3247441fd53d18b8a4c729e7c18d03c94c7626e931c890f121c8b88562a79b05140c69194a7971e2c34953c989be065403846ab8fbe172c2c1849b0db51aa635586a90a2a143c3aa53c7908a2392441c883125d235e967869f11ad4f162a088daa78710b42ee85d90046117c22e84d724254f0626b845ca77f15440d552cb81224b2a8b7c4ab22dd4ef635386fca75f1df49d753558d664d529ddc7b725154ee634f93b327394ede8b28202a76b4afc0d0c1a100e11ade2a786b709394ece2da88a491bb00bc2f6843c91af235c46e53b1829a019a9d7c2150629180623a8600a75b490c1f79260a5974b2c011495789b600f44ab53ab897a055403353a986a21e62957c5e5255d4e9e0469384a67700b499d53a589be067c92153a392221f1a9d0c5f90c121d52940d28100a54e7e3038216a73b17b48aa539b88e248729cbc037257e43f49cb53998a2e48cc05f80c30efa03ec18a419d90b2018a0ccc06f0332067487e8347272f03ec92951558d3e45529cac03722bd4a5e1259296a7271dd4309495788b6255c22e52bf80e24afc039539186c60c5a9b0d36100c521964328900a51f0ac494752bf87de4afa9c7c4ff0a6d4e361488072a71705449c4c091022d4e1e1068022a70b) (ReplayFast.packedGroup 6 0x18aa33c1291bc55196216842f0e2d518e0c4814724b6019c00b848900e150ee1f7805300aa50ec94080fb04460d1aa30c05528764a5aa2fc7712305517640381970b65516e113825aa8b30eec20f545788ee014aa27c0530d1a0142a26c54b28251f9e3f38754a893460c0f6544789321c02a21c82d03d950ae1b18312a7c313dc06053c7811640729e0c03d00a94de601b9417039e01ba9b9d27d0acd4bbe24c8022a41b4f1c27847f38ee648322a9c09125de154c3f99359a6de146c05f52778032186c22e526f8c6a18ec3a4926b24ea0cec2a8928aa4af00f422e52378bb218d290fc0e30b7207aa205c03704a6091c90c806e830f102c91b4095812a061c089520b86c20c4a8fac08f01e603022fdc60b0bf61d528b7c1d312c945261a883069f471f0c34f91489efb0bbc1eb88a69e57175c3124efd92d21fea2dec13b0b7a3bbe29f84af25513b3e256802908713a6e23a84449233175c2f286a3123224fa719c5f90c124a7c2be4479890211e43634dd3887223f42b14da1919e16d43614d7381ba14d2699c66b2301338606a921a812f154429780970a0114ae0438f52864313247be40ef819a14aa073c0ef0642039a633c3510f2d0116022937898bf12e42214c2f901618f25fec54509ae16b25d4c23b12ab47243cc4907a4ee0a3a44ac65b23ad21ce02184db08b521761b4841c8e2f035429b46cd920e2522362c1a9060d19b625a844888a3134422845fd82ce03122f9c75d0f2d15c62b987770fd115be2b78ec51d9e1794768456f8ade17a42f68f2a8adf3bf42f38efa8adb14dc9e085348a8f1e0c1ae80c9065102c605880228a330234012810923ea018a15bccc9060234220fcd0f508ca435a036c1f90cda01b424d84930a32205c4168d33056e1bf228cc06d03f21f8c3ed85190ae207a228cc54b0a8a1eeca24944d057203440d641f9a47a07e2157c0b928ad07e6362856d03f219b42f9806d09360abc2078843107a487c38b871b0f1a2014376856f0a324a7c9bb8271084514662a3854b092e146413180f5256a0264011456f8ade0f243bf944c855f15b42f9866d00da15242a585fd055e1c5c44a8d330ef60adc5d442af8be6152c2a485fd055e01b443984090ada07e43369129056603dc9f4914c8d8b03f4036456d8b0205844aa40cf81a6033c011447d8d8a11f436641f980da151c2a5848d092e48f407b80f5013215b42248443009611d442e802303f225543ef87db0c25255631385f300da15242a58581055e17f40ed88739086487c38b91288adb152c2a3806d01ee03d404c80fd0cda17cc2a484930ada14544aa883d1072075420793f50e2e490c036866d289a0adc2f982af0a9603dc91e85450a7a21ca4aac4970f1a2014a2792b5004521cea29887118be3382438c0890106319a336c74105ee513415c82a5247a25122f9c06d01ee17ca313c1630fc616022fbc61104ea185a2f9c87100da0dc43c5854709361e9438d85f302c6103c3f1883f0b0214842fb929f235a0bd41e445f78bea189a2f9c87100da48f41b887a50e361e2c24d849310e619b437d82a50be60ae44a2929e8be717dc2f9828e928b5044a2e4873862e126c313929f05f60bdca2682a510e60a3c44ac7df2885189e313937690e301b42a3854b0fb61dc43b9876f0b02510c0b1815d02c221c407a809910e60a3a15bc2b3056e4532439c85d009249da438c06d0fb61dc42c081db0e821e2c24d8493054a1c7c972883f0df6089c402914c90bb125c96346f390e623aa2fec93527ea20f2157c4170e3e210a0f3c2370602081a036c5fd0e72124c2a481e702c605740b092570ae2151c03682af288617fc3058d72855f079c0b1857102c2124c2a5854902ba495c157806d058217f43a08739023614f4a29912905220acc15b828f259202248b284ab28aa00b438880831b523684379885d1b6a179406d88cf118e16d444a914b0d9a0414084839302ea0b5c0f58235082a4bea42ec71b264200e493740db89561794235843a80db036c2a5854903ce058c15785fd0e821ce4249815d02c2495c08d85450a7a09a49648e7d04ea2554a298da71c42376c70c84a5099605fc046802d128a21c443988cb10ba369c0f9924504ea0a44a29806d00624c840298e2308c6179421d49559cfa01f42538e971dba25540ba81eb082a102413a92fb256a0944029846326e5036e2fe873d0e82124c24d854b0a92079c0b1815d02c2495c2b8811b0a8e1514617828f082e0a9438f81eb25ca1bf437d884302ea1b4c9058235044e201433c913f0c721e4c3b9876f01ba036c98f845b08c60a9492281ef0936124c37d861d02c205742a5853d1ba62ff47198e5700fa129c4aa8ea69c6705840b1854b0a7a1294719807d1d364184703870f0bca516274dc02b03fe21e4440914b119e45bca234e339d3625546d28db51c6636aa74dce951d4a3a6c719c5e722cd374e6e984a51c6601f47458e7b1d021c3c2f38027124538ce2528dc11ba2371c38785e7005e248a6e9cdd300fa3a325fec16102c62ff471983011da201f47084e339c6601f47774bfd8936124c15286fb0c3a05840b1854b0a7a12945fe8fa300564d6403e89551d314d66252816102c64f8471885e90e1e248a7d1ce0500fa3b0a5fec1610ae2152c2a2830120c21c3c3348bfd123e17944378e0720b6))) (q (q (ReplayFast.packedGroup 6 0x3e7e82790531f3e349434f94eea10b13142639084aa170cc412d550989e23494a83c5c121315416107836107820c4aa81d02f0116424aa80d33b22110bce25e82f2a67b00bc99e54ff85ea0be43a087510c22085a047c0f3011e02fa127c24f048a0d1aa7ec0d1068d53ee46992ce821b03cc04780e081af01cc248849509be008c133806f01ae0432a28c03719ea10b426d945124c248844ab847329f6424c26d9261006e10b4910895708e653ec045902ea9f753ec84885e50e1e412c01782b929f24252a7dc711011640b47f685e5005e357c34f82b9206100c69508030a9f31a7c6af545184e63d2aa1dc70f0e0e42a2893c70d0e26449a7a5d43b1c39349626385bf09e133de26d8f4a99eb33d43c8878f08c600dc22f846519ee022c6924cf5a8a21194a7b8d23011633d2a7bc037085a48829edc69f0e124f6a9dcc427277153d647b85bca9e74b7447254f18a961612a28c46528a242040459022a04b022c81254efa99e2392a76c08b1c3553ae02f8543264e4e9a008c87d0022080a914c5bd0f8648a2a74c54b0229533e02f94cea8a3118c26d938aa877022c6fa410d87d604340d3538b806e490ca1d92609f2f152c9c54f35806e4882435c86b1e6a04c409f8f969e6b21ac79a8f40834305cca28816e807f00fc0d054e780824afaa72c04312ca063c95f4f4b8f1e1e4402184609e8b3d2c0a1813f1e893d2e806813d1e95538e8088143207510e603191f108710aae155819300dd53869f3805890db4cec4369318a1f711ac23290faa9bf03dc92954dda67647c46c450278992131481354dba7ce4d1c15582a712ca136c21680372786494c91080fb272e4fbca6cc78f08c14f9e1298257268e0aac153896509b610b4a07803724424fbc230878f0c364f9aa6bc47700a9535625d86db093615f2a69c4c90e1613c2a68c4c7299f150c42253b589be00dc9da41078a8605e4083515b806e456aa57c2fb05ee045aa4fc1750fea1672a35c06328d60e8aa4ac24f00a14d2e2aa934aa92700dc92c419589be065403a545d89be01daa28c091023151063be8314a7ef1cec3a48616a65b486499653ef8f2203741a353cb8f1e4f2a9f3c03728a243f29f2c7750c2d4f0e0799252a76f034495f539d81a203fa9bbc02f276d154e0a2855283cf00ac0f352f98e8a4f0a971c4af25f14b86168949e8a33049428c52dd894a5102355c4bb0d554b6e1ae93eea5970d3c9f352ad8eb24f920d4c3510351491e2e4945c80db172c03643b786be0eda909c4ab2739480e01692daa3e70f94971517d8c8252ba8a4c351292913461e9948a88a713442294fd187b23f426cac75f2291189e2e586268aef20ac2bb48dd895623726c9c3d927ed0af627082bc9b1312c49704d6b831a4b724a1c6471285357e25592ad087535261dc94929a77209c9014d1789721122681c6b526ed0abe1b182ae878b1de41e24ce981aa47ca65fc79124251e863b787a0802b005465f4cdd81a206aa648c54b0296160a45cc1d7286922de1f182be90f3094402c448391c2167223dc0f722f90fde0c5840503d10e962ec8671225d0bc62e3857e806305449234015802a34ec136807d1921005617882ed299e09dc13d82731a92365468b8483002a00ac0178cdd1abe12e40b28d890f86534410082371b2611d4221850300620bce08d806680631f0c25782ef05da0e9445c88b711fe24ac2b484850d950056a67827b1b2a09cc68b82771a92120c02e82f305de0bc4176847b040a21e443f8015116e00c40198d6b085a53443e18d89247a340c1fb83a3023604cc0908cdd19d2152c96554d190fa24a4388847c8907178c2f685e71abe364c25c8e9a88f70bc4176842708f6120c2148d5f1ad612e423884450bc6081443e89290e221b1aa67c07b19214dd69ba80a4a413482427852d5a99e014c96a8054a99f00ec01c914d21fa0162a66c193252d532e30f8922a99311d48ad54c7a876490aa62c46522d9530e2498070a98302bc01154bf8a7e159a931c42f24c54e9e08e93a6a97b1acc38e917aa97710a429f84cd10894f362a893cca66b12dc99a47bb88e2110a087c10f0f754ede9db843aa97313dc29952af884e4abaa5bc469259d4b8e0ea885c8dff0f643d7837b25c61fe237cc6ff092a1be20d4d49503524ea2777c5bb288223dc77754b581220442a59c7ab0f913e3e3b087ab0d821f1a6eccdd91f1d52c62c880eea7231dfc05c9390a95f087c370893ea95b1d6c32d94ab86b61e62a54c35d0be5529e1ad86610f35529636e87f8a8df0f64a3754a38eb21e5aa50c0cb01d1521e3af9486a93f0d4c33093d38ebe4f4aa4ec7712815526e3ac86610f3152663b28304a92f0d5c3ac83930f560ff446187c6a92b1d7c181549386be45863bc831486d720a41b59160a92302d407f548f816a05a2633c75f18cd523637187af2805522e3d487faa91318542b85487a3a2319aa42c8bd290747f43fc548186aa25bc8df8400a8ff46cc073547d8f2e1f244888948a8f7451c1025479825604f479f53e38eb24f8aa3bc7e30b053f463d787fa82f705ec7e8547586c21df41098318a8df1ebc2ca87fa9dfb1dcca37432986523bf2a39c3e5083946d61a991b5047551c61b28316a8df0d943d2546d86ca1dcc18a546b916e21520bfc17f1d6a05e4789417f82fe05dc81554698966) (ReplayFast.packedGroup 6 0x4f478f8e8b0b96469a96fc03d08ed330e66181ec9f4b0aa496f492d925a1602661c0d103d124b6a2f88428d7f01f412b84ad2a9e17b49788cc308c6016478c80f70d3e1c1c74286c70d7e24b409e89291e223ba44658fa50c4d330e978954f0bda105c39292eb005212b48b694f911a23304661885900c6046c150829f04d6453477881ed0286172c791554f84d23b22978c4170e4a095c978554d8d3e1c1c364551f8d3e1c1c363534ba6960462a5ec4651e054f0624485aea71b05d4a22528988e64f028d3c0f7234d3f368a692fa9f47050c7d146f9855a201437c46eb8c3a52f207cccb5196e03e235fc029027e14249718d89090a21548b88853119612ac35f4439805215f42c18503023610e2186c26724d64a220fccfcd21263f340fc84ad061a412c2f680372a3e118c23584652122420426d862908ba425430e870709921a7c363892511c64e34375551f8bda00dc01494f924aa4252186cfcd061a118c235951321210c367e681f92a9a3d7ca6e908d2a9e34b46948029086600dca8f94952a8e03d484a869f29f243dc2f1830d21215536219954d1f9a07e4aa7c0871ff953e638394f8aa9b03dca8f53e1997e4f8429a554b84b2092c90c806f251e54de086808f8a661cfc27b808f23ea056c18a430d861a3222a14c12509a650a2186c037292a4c8412881cf03ae4864a9b81f10619501e01b949526d610b467b8f35280d5516244849309be4b04aa28584aa93126c28086aeaa8f00dca4a9368aa8b1f8c2e851798d3e1c148bc54e9829653a2a17c5090a7e50baa67c15d0b01133626694ceaa2700dc8a741f5886207d40115511845e18eaa80c54b02314dde4b187f8a55f1fec484c9090b85489e2649226a487058c2c0518d86be0d1a88dc5e926ed43de38792ae9f9b02240fc4fa58a062372269c4d3299d3dd62e38545101535f60ac80bc99eb00dc03743098e121a7c99d918d252107e667a83091f4a11949b5911b08c610cca31923d03f200dc92c8d7d085a48844ab4d7d8942109c87890ef21ee3f347ba85bb2a4e23dc7d441f988c607e46be8956a44f1a7c375511b88ca118c01b91f700a603f40e7806724464da44ab8d66a0d7489c23e50658e0e54427d4c5410a1204a42b24fa599ea0c2498d911b26d648f4a318fa5211a423c7d4870721293ea6250842716d223947d8952721293e96a31936b0942109c388924304ee09cc7d48b6911ce2394464916d1f4a549c8324fa98e2241ac2648fa8a4871c4491e82732216544c82e511ba636424c9b584a104e6551488884c70b76490c47384f10e1a446a921d23d09422324a808d7d1afe3dec831919129be4cf42449117275a490c0c79296aa8b48f48844927924e13c2aa1d14d218f4a5c02842bd85760af427082f506be4cb282bc7c308f93ea682b869f2a1a3ea282bc54100be1c44250842720d61a7ca9393b9124a4a4482b506ba0d6431caa0d16d0bda1f0ca91553f8912490aa9ec20f01890c2667a830908c611ac2328c831902395472280372a73136c22e89650c5a064c0c79533a52e453402c4309861238729eec61f0ccd305e3e1812f0acd2da626393dc861300dc72b95390612395c3888cf526d600dc21994952a3e03dc6418b6904a201542398c1719024da260bc90f0942372c7298e512a664cea184ccf5182e057407b8c8306120bec17a80bc861310cc67a8c1701ee547c01b925929be05749b5830904b2092c239921900de078c1f19297021a52e4047430999ea0574219828f08ee4d1c4b2822324320c241b380c503da15cca9dc25f0791305e72b8037182e54e692a87111cb2544c7054c1799ea10cca8f8c1716d2320401b8c8301ea52546449537806e094402a80f5292a48640eb81cf03e254d410b866f251e08caa9ad391062e1de42c04c17990233d401b84332a3e320c07a9495182e3226947806e982f33d49b584332a3e320c01b949526d22da4128805502c6064c0ea921903ae07c460b830d0d06396c3f18842861b085c18683c30b02148421784fb0045305e344867f0e52085c31387e3061a148441e874b101d2da66418c8119ea10cca8f80f5006e525472b871126d64da439394070a7211dc6448055182e0914127921900de2da41f885991861501e21684db268e25940c99219280e08bc65f8460aa3f00dca4a951f00a210b426d8cf712ca091479a81932659525607e9494aa6716ec90455318446096a7a5c4f11b9f249c23e4c89a6d6322c6e78c891cca00b49b48f4b1ccd54be255843b231a1b2aa96c69f099e2112a95c837083d54a613b8934aa4f017ca9355258f861a7c3645389829a4e22a68c05f29a1540e3f8883aa8a310b423b430b81f60c2a7cfc3c1042d3d2e2f2870929f133d667a94511e96540c7cf95251ff9549e2a092dcaa4b3e7c388827326365492a79d4f309e154967f695132061548e46795218b6a11f2a8fc053264211daa8ec5ed26ed546e1f283bb08313fce2f685e51fe55466904916c9f3f3e7c383808b2a2b4c6c84a5509900617144204f9f81161284a8a908504e64c6c7cf950911ce23248b6904a9f3f4eac7cf55158116137c930827305725452a8bc39d0351545682590952a2700bca88c5ed29f1543e2f68a8caa1b00bc2f68d5ea9df0bd417c82169f3f12842138f9f22da00bc2f688cb1abe23a434f8d252149)) (q (ReplayFast.packedGroup 6 0x12d42c1444fa59a1f9415392eb094a42c4227951f0bce4edc703444f8e0e129426489250b6a234c476915b262a37c4809805b085211a496e94d30c3e162c22753159a4a11a40438e36a2b738f40439018a16338fc043901a854f09b41534f5781aa14e2153c03729921f9471c826b26fa00dc155936b26ca1ae43f294c91eae4c5438393bf229a0a9c03781750312456c8588f6b1f463dba858c4b321623e8c86f53bf806e095c028537da6fa00dca6487e51c714ede0438feaa6f71f949bd537d8fca00dca64937b810e40529b2c7e5006e532413790d6a16342c49168fbaa69b0c041024f579eae371c0158e069eaf009c0128f569ccb10a4a754905827a0c04a3d80628fcb09a413689050fca382a66dce651bf653ac6f4490584da241266cccdb19b20d1a880c46508d64402482c905281e1f9472c4905920a419413787e51cad4c5615195429b23187c2f48d90a0cb00bc83252eb89be4e52482c7e508ca4b34722459d90de24142ce52df8bd2532a942c46b1ca921fe431887ea49f11942358e4a9c131194704524d88d6554a733c4c9098e399a7c9d42b00b13d3e71881211bf53d2671681211be9334e99e85e919a5339e0928fbc8fcb3d243f294df29b610cc7a78ce68fcb09ac3f247e7831e501a3f2c7e7006209bc3f28ce708663e4c7a4825704de00dc219805122b700dc9ca82a300de550c0eb81cf249a4b043a5873b0a4105260c481489f274b3423b4f41882e172c0f64f399e7204ac0a18f409e9f095c23b4d918e16248a67fc08702ea3d3c81e922d19fd339e7a4803724b24dac3f38031095a4e54151849500de4ccc0ba818924e6102c1378d9119ce48b466d4f4984de1f9c0188087205d33fe6808cff25423e623f3c46b22b64b34aa947d78fae1f9a79ecf490262047c79e4f499f2604947a4524d89261224960924d0b05456e231915aa43f00dc03782eb01a20da407f4d6588ca35928b3c11902e114468b38eb7026e3baa049c511012602fa7d4d3bf022d21b61e080c08fcb3deca6e9108814f4cec466917110c61424436808d1f5205d490f80a687070e0c08c47d589761f942c287d5269945ee1378fe485e315140ae82f0a2cf04e40a18eb0a1ef126c2c24fe580fa3f92836c0f7249e50927f2c0311e2d357e0fb826691a311cc22d443b8e8e146a018c087087600dca07826b01f212b401480310bca357c06d870f21ee233c46888cb090216d442c88e9054611f403184f100e61efc08d94e30b7212242498582806300c407c902c8877021c21d4f9d80aa4df402c4479885a00f4028802301e603ec9bd443b84d200c413580f9095a00a42198ff30876233c46888cb22f601f468285b510b223a475d8ead00c61c3c0a1812b027a11e4a9184f11d6e3a4c73c87bf074216e42a5809108723afc8b3848b0e3e07bc01192df29c100c613480309a0b021c6824f53868e0aa41758d0787ce1bf2682c07d1d6100c604380311fca503c13580f9095a00a4942916d0bda2344a7c88592022555c7a940319fca095c043925301f64f0c01b940f04d603e42568029250a45b42f688d129f2216468390111a0a018c95f94e3025612447ce809126ca00c27f2c08720d90aa61548fe482cf059caa2528581f23fb28c6c78f0f161a628bdc02900fa3ab48328ebca24b1acc8bd506d81f201f475a4fe5855a0d1a7c4d3b700e1055e0ab944c9b3b0bd48c64d85854a49126bbc2a52509346e8fe87fa81f303e468d8d772ade346e07c8433006e3614a7293471a360934a6b4d1b81f200dca72806f031e498424a82ab0d72346c20b8d9d05d6105c999826b21fa1e2caa785cb2a05367607c94e51b0a10cc1738d9b806e4d1ca6b4d1b81f200dca72806f031205d46c2940f26d600a4256906d1a3655c421d8d9b224a3f94463840b0a86452ca6f93151f11361607c80370556095ca72926100de1244aa18d9d2a264c8479a81d525d619cc8d28d852299550e20b872525d5367607c825729ca00dc0378d9d25d607540284d9d805203e4a07825729ca346c01b806f031e0624930849509261224a6f82ab2a8607dc11982670ce619ac135838b255643043db81cf03ae160caaf95610bda2c4a68dcd1b20ca3672aa1d3332a85540e39c87430f1a540a0a4c14903c54cce17b82f904cd461e99993f9230e1cec4074d5f8d3e17943828d5eaae341b4a7c5353831e4d4aa72c2a301f1538635c84330846558c6114d7788c611acaa98d791aee136ca7080fd29c92ea61ad8ba8aa5f17b4a97556f88c6456c07c556d88ca43c2836c5ed0bca41b28f8c4ad1b1247c4901556b8bda4b8aab4c509178d5486a908856aacf01f4764530f807a117a95cd30f2675493e92792b8aacb14fc2b155638bda17948305561827a050c7c1555fa0d253747ac555d890a158a07cc07d01f1556e0ae92b0aab303dc95555238bda548c8b640f981f23c6aaabc13d00c5555601e915081f301f407c555388ca43ca35fc5ed20c103e635f80f92aa311ac78a554f8f161e34420492da442453207cc07d00521ae413484330d7e15bc07c871f0e06357c34f8f1881f301f41348029095a1ae421986bf0ade10ec468885900c6046c46588e9119e16d421184172a9e1c3c87b847d184612043df84f10b72157c0f681e9198620fc02780fd125a0fcc07c82eaaa9f105c1358eed0286) (q (ReplayFast.packedGroup 6 0x383e7078e118bca17a4708534585c254c2993c4bf19e14be69918471007a4be49335315a53e1f52981c7df26cd4bae2f18d168d6b1114221877b0d694b5e26e87010df6200c39652cd89ae4b1e01e845d074a0152178c51705e11ad635a8612a5771a7c257870925214a862e492d6a4cf4c8c98387baa43f00dca2e45df8456177c31c515b8a2e556a858c00b22f5023e0478538a08319849d44ff781aa115c9c78639009608ac0114f71836a4faa7a4c30327b208fa79ec34f01420c1a70bc51d01220c2c21d8e1723164ad479e80b901e60d1c12781f1042e008c3bd92629e7b1474048843b1c2e462c9b79263258d10ee39c843a9c2f1d4c3a0851a81a7034406980709bbb020c70b4d999c5e37140948ddc9b0f16ec8864d5b9c3a351e03e8ed89a2b01cc1f7807099b31ebc1bd4cbb89fe036404c4bc988e255525dcc07d19612ece5d98bc900fa33645dc8cba99b3002c5e480891a51323e02184db08b92f265d98c80977309bc4a24bb3991e356c0078f3d010648f4725874d0e820cdc19a832b0ea60ce417b82f50a4609ec66c8d391b0e09f42848d150502351c3f8830117922ecc1c98d99082e2ee279ec27b191e356c65d826d03f1392e0b281591bc1392625c9190991f2c347248cbb010601f469c826d191d39261378b0d04f625126adcd5b1c92347c044827b18f93926142800b18fa37ce03e8cac9bc31d043a982f505f6146c0614d9b89ba499a6bec2f505f635f26c2c00b03f135e625c8cf1828e019a64fc51f1a2d0be617c82f726a931b60248022850715142c2400f8506003c045808918d90a0e00782c10506022c0418cf1175e327a6b3c2f705ea0b5450c838f145d319636c86188507003c0458282976f0e741c98bb685070a0c00780370106327a007cd6718ca0204007807d04da31b26b3c00b001d31960078c9f010e09b46324d6588ca3f92692c02b2699344e17c82f71b0933b66b28d5098e70be417a939e97970be417d842d26052c3601b828295fb2c341cb8afc801f33b40078087179631ca66dc765296532ce080816a979700dc1418d1f175f09ec0fc400f994e020467640098012003c96e46c7895e249447b86c70aca178c2818446807f04ec01f492f908620fc3cf8807068d2416303895c91c74f6418147e5a9f62492382c5ff19651b962328030820f150c99381068b3b140c62f459786c654d2295c94b10e90aae1808bc082f305e49d385430b3906760ce892e807f1f0c2b5400b84d2503c0058d83001609b4641800b19ee359c005852b26d635d400580370a560aac68982a300de06246728543007e09bc6bf42ab801600dc15594c91af114ae136800b1906002c241c08719f10aae00587e51aa500fe253805b0852179ca9689252a3d002e3f28037281e002c01f82831ac100fe00584830556503c01f800b010e40c2155c2ab0016120ea07840b84da3962155c2ab006e5324382800b281e102c0438ff68817002ca07852b0556021c253800b281e00dca649041004e0a8c06b81ef04de410c13585e7120a4042155c00b0fca503c1558f71007e102ca0787e5010e407a155d40f0fca002c155840b84da3902155c00b281e1f94043901f26d643942538037054601bc0ba8189245a3f22005c00b006e4884153c49127290a0e2159220801709b40054253894a128c86e4199a5ea014c05b8c5e80170a0c01f800b29b63914141803f0016536c66d41678256133201fc03f29b600dc15594df257643f412993452a6d002e141803f0016394c141803f0016021c815400b801637d414185970332002c15384690e164e546f181671ca2128c0918b69081623920b3c4690e16059c7a4840b11ca113c1378e56854f00dca648e54807f137c01f93b5065a4e5a005c1990b2e00dca6484cf0506503c2c493950546035c037801d0c3605d4043902d0c3e129c38584691fda3e542a1800b0b9e40a42dd8b69054e2ebc47286e50905002e0b3939902361334427914b11a6002c08244cd804e018a0b3c51702cd06662cb803708560a0c0488023006e0a8c0fb8198854f10a415394d28817452c469800b27090a9e26688e485070a0c15382a30e0a102c6cd4705a86210ac01b82ab281e0a8c037840b031e0624028914d03ee008c11980990e9e18d2141c26d0505113e2528d248507238c70588e30b2e50c472288e31bea238c6e582a7089e165ca1888e305463954a0780370e16187c037870500e6137c72b8e530b7e2f2c12982472542378c08e8e5b0e460a0c0b48b4497972f2c14183011c592f2e01b807309be01bc028939d243e0d8c39185d11795336e043902291c7113c043826f205d002e00592ce8e0b462431d8051065e4e722cbc7e526f638e2227c44f1c16021c7f6444f889e1a7c15380370b2e08d4129824727ce4ed447187050bce12943638925125224bc8a588d310fa240c42c82a300de4a8466d8cff1bc239246e493a71be533fe23493dc99b7009c03182031e7a0034a5b48e3a81e0a9c227859727ce094c9da890f048e1a7c01b84a511c63744725842919b64a8416c806e91c7129412993b5048e00dc1518cff00dd165e34f803700aa118c23890130e0a179c15180730986137c252951f124a16d446988e311da165c6fa8d251ca5165e02d8087204610a430f9363114a1ba42cb902aa0273954043902c9c0f) (ReplayFast.packedGroup 6 0x3ce2568cad10cb62c5a597c3170e7e026255fc143027a3dba16fc363062a1ce416f8abf1b392cb65968b2f18b2197c62d4b2f8c9e192c62e4b2d984a30843248c229653195432c8c60957f0b941f38363062a1cf4a3694410c7e2afc31c863709b20ba46bb42df86c650ac057946d28820c2416f822101ae2afe1748b2c91672d1c3238adc85c73ea408840d78456035a16fc02109320b8c16f826685c7008400d88b304660b8c59648b3845e127e24c802104cd0c261b183e1061250ac18a80b50e721cec6ce93f503ee2afc459863f16520a7c24f84910036122c24b8499232a47cc0ea82e5008208cc0d5923124dd127e0fb836305ea127a596cb9f174e31745d18c5a965350ac1b18b2891670f84184942b06c622cc594c0f708312afe1b182f5085a0114a6048b387c20d8c18483150e72367439d81f7053e09bc160821927ea50ac05a8d4928da4e4417a8b2d0b124f34920855110ba091c95a826d298210ac24584990a5622cc2c2923105d23e742318b290ac22cbc5338823157d2ca65948e3b215e04dc80b4b2f8ac2157c52f4b2d9b3a07dc05a82f5284a02d41b182f5256a002ca6081ab092e465206bc231298101060fb804101ad2ca67f28e0d1cbe41947304abf8eb22afc4ee8a6514d62ca44fb4abf8ac22afa594c35b27a92afe7288087205122ce53489eb1fea2a92295c997134626d44d7876323ad0c261b183e1061209a420c449fa56a53021edd24d1aa504e609c8c6f190e04ec63d41398272351409b8cfa827304e40a18cee861303dc18443a387460f6c594859916710f6e2ca8591165d0e8e5608abf0b1e2b32184c1db03aa07841b183e103e60dcc9c883f505fa0c5c2cb91db0e721cfc3ab873b0ee61df46ce93f5020209cc107827504d2097c8958309093e12340898017046618749bf844707b60e8c04490708747118ca2984710746050c3e1946b15be2bcc01282c51cf90e8e29583a328d622cc01288d31eee114c743452b827a01f474343dba25637741ed94551b850f6e8959453225606bc9af93dd02821f0c56f8acb169e2bcc59b8b2d07b60d6c2dd852aa7bb387c0418db09bbb37746d4537f83b607842cb84c0861307541f08363062e1ce46ce873b04be44ac13482730e7e4e4417a937f061245969ee808922c94f7670c807d1da94e1e388870720fd44ae020806e896712bc2598e3a86134e441b183170e761ce439f82f526fe0f840f081d503b609a412f8275041e09cc6ce859703e64ad402a806f22560c246ad512b846644ac31994d686131284231808906114d7e22b8536a59b19cc39343099b96394472b8e2d06123962951c7c3028214245924225a70e5102110c22504411676231859ca41b1294a7946e58a7e16ec37250b3aa4e24949e146bd80b24c44951935e8ac714fc2dd84a90a124cec46388cd119652ec8b888e90ac61af45b448a5a59a4f72372c13f094e00942328509284d00c60188e29001601f477240318dca42cc0188e2c908b229490688450b6a231c361855b086d42de6f780811b5142ce234846b21591b9685990b70dca38c29b2c20f26c908861108022a9871d6c3298798a7ab1b8c1ee879912c61ff29d1c6291dad40fe11182be814f04a4053417f891e4f520bdc17f1f2a05ec74f42078af20efc3f742018ebe4ea49d18948800b081c00282009fd7403c2f38fe898173fac80d4bcf979e0e3c60545578e9e1d242ab4ff388663fcc7f5903ea4a312ac8b694c3119a121492854c3805e54baa2ec73b0e92186280ec74f0e7a146a7fac75d23ad2e969fc82ea974719345d14ba1895e51725cfcb9f1fea2e843218ba49feb196c3288c58973f19843248653173d3fae7f58ff50bd240727f5c5e50bce3faaa4dc67923d1525e36e9132a8f712dc3dd545d8a7e4ed4a7a51a3a642552a644c10d19113b3e046802d024a468c767544d84ce007408c543b89565472461c39307f6230c7c754318f561f1c4acc95924014d961b091608f9b088c9b247cb8f961cbc3e6540f8ca65022295c0cd030614ac3cb540785ea0d841a353e787ca07640d5440387860ffe107946c863b100c18e83fea3c71d7c8f193a8a7bb00f4238931f00aa46841d2930ea7b341c40058ee885e312d41784f6d88e200f402b46bf8d7e42ca098c13902623db2981c4bb2605336e1cb8cda9ee30d547b853c3894a547a9dfc4a52a99449e3889126a76f1c44a1d4b6989462da29c7c1d12a35480e1e6949692af53dc4ab4f3d8ed63cf266cc3d919b1094e25082529eeb2c34a184197832e3dd2086c03902193bbe1ad949a923312a490145a381ba168a06cc0d9271d235e2518eee8bd717ac48c44cf899e235a9a4c77b0a3d4c7601b818929864d22979c61d0a4e200c98e84dd25e54d7e02c931126be083c05e52278e0e489a9dac4292a5948c626e92308c0f11c401e82510c0e015c980d323088e1224980539f84a24a22924c4752491043e270810ea7331a7c9d99154a72f1d3c309532b8e9e1cf428f410fa4aa1acc15c80190036127403a810f248934ce3778d328d9f1b3c9c945a38b464caa053c02d014d4e5617a836124314e1607b815b03c545d609f91751b114df60a184cc9e930d347a4537b802e01529b3c3ef057d4d961f793eea6ab443486c85091efd4d3683a908d0a123d7a88cc65f22310ce619c87530a69))))) (q (q (q (ReplayFast.packedGroup 6 0x157c61f4c37986e15846284d879fba40ec09090c49aef42f481c81211fb531ee7f78fa702424152597d3af1a2d02be18880af05ea53040fa84970932519463d41b1965e06c480b81211f892cbe8578fbb024640220d8c13b025e3e4203ac30903ee0f9408d8b19296a05a400e841f067e0894630939106c6059403384890916123c9d7807503624584416936504161bf459794c09a8b198c34d8d44965f0dac025803d0cc64a4c6a241b1965e06c4673812f1d26020c7c641b18362070c5b6856116e92cbe6bb81b103862d7c5ba8399165e41c26bbcfff01063ada673d07101063ac258cc01d184915562aa93dc8b2f046ca15926d0bc2082c0118491092e16ca00ec1f707ca08940b4830901ee046c2cb801d00ce12242468075022a17462e8880d16322cbe0418eea9633020c73b480da0e23d840938fb28ba317440419071028204bc79b45d19cee39fc0948e98803b046c6438111022a007424d82668aab155403d9071027a3d822aace87027a3baa295d0711ec204f470f4479a0e2050c0978dda85c7122424685b28507379c85d41f782d20d8c0fb422582d20d8c1f181f78832367439c81f181ee0c5a0b4cd7700960d8c58c826d0a560c240b4880d0bc20d8c14184891aee0bd439c92bf05c6089439f81f1091a1554231804f08f209540fb8c61231e3ce223cc5af0b6614dc1f3847883e320342f085d103e117861b180af165d17460258d7683e30d8c0f88739163107c66bb847103e10b7e6c3911483e30a0c2468d770916008c0f8822509120c240b4836305ea4afc17185af0aaa0b7c23a81f718c2463c1d1912285c7075417141f1844a0a0c246848906c60bd47ab85370e7e0c540f88c61231e47cc2d94225844a0a0c24583631aee012c0f080ff015e530418482f504160c5439c81f7231d0896141848b06c635dc02581e101fe02bc112800b091e122423182df0ba6059491985e119ce3662141c36304d20c5439c852b015e35dc18482f50506463c02581f7853e07dc9778266850747cc1b18269062a1cfc9c89441089235240b480670aaa35dc23182df1b6e01a46fd8de9080a013c7a992890e2e3ce42e882830ba53d4e87690b11cdd37a66f4852a9e730e8c2d88e6922f6439a6fdc52b07ce37a607b885c9b6f35dc1b1826927225104224816900ce118c0058f0122f636ea6dac91b0c4514ae4068363062e1cfc04c87730e7235dc0b491db2856155416f82c127220bd4027804b01fe10148a6820b043214ac0114169901a076c05a8db702d12036184880d1b6a02d46dbc27d285536d6033827d091a4e24a15480d8612203405780b5296a075400582e2901b0d8c40680fe99cf02046734d99801636d48588efa99cf3aec03e8dfa901b0d8c18b873b0e7e1ce4a1585551aee118c184939105ea078420281d503b6105ca74926d022a203412a9381074644747348f8529ba439a643c11b0b2e2282615cdb9010237fa55fc3631f311ed624584970afd155608d855503c22afc3da80f70b2d2afe13e80f728551ed61848d7708c60b6c2aa81d5082e1ed407b88a191422afc79c813f19cd2afe4508d988f6b046c9c894e9022a52d4249848d285601d4033821508921ed46eb8e63028243023dad17b157e36da2aac11b06120d8c2aa848d0f6a045c05780fe8f6b1ed41368dd88f6b1554247848b09120b7c25e8de90bc30ba41728d7706c60bd402580ff25125304057820b044a0c54a3693cb0e7a1a4c0fb8f530c79155608d93910aaa17840338dd90b0a125c2aa85e105d20b9408d8d7705be4e441b182f50b02151402580ff00ce53040578de9041608949e5946d0ba23e7434945e182364e44a78836301fe046c184836305ea02bc0338c2b0272321c6ce455582360c241b1877922c2476c13f80af0bc23e5c08b85550fe1178608d836322c209f41058f6b04fe08548ed877905d20b9416f939105ea37a46ec93cb0afe05fc24b87b5253e1fac2f08f9d81ae463a7b5d1db1aee012c41794c123e62174248849728ca0f9c2db85d09a0b341485b4d7785d235da643d4b5022e075464382e29b6f42bc714813f1ed536ae24790f681df16640774d779b6e09a4a1580b50e720bd4a128269285602d40578db70efa1dcc39c82df06124e4417a8d77080e3e726bbc44705ca1a6c13690ed00160b8ca5a8de91f3a0f8c6d58d769f3b43f47ce4dab880e36ac59f911916793e662cb81e101fd35de0058ae3157642c46bb4f4fa61e116c26c861a9bd33e647a78de89f333ea47df81371f313ea6095811f201d3dde3c5878d10713776216924d134136de1b18b1984d20c52588d5490df92c3e5878b190ab62c426a2cd45201e3efc09190c29a8b35147cc812f206d36ae21a84ed164135de0358db49a8b04ec0908fd8990f124ca7346a78c661a9c26c8c610df92d1e5a38c8715b2192456d4c878cc249c25a3cadd169219345a342e387ca0b8a63dc5010f7a1d52630c78d07ce367262ec1d5273908e61ad823923921e5a62dc0af03ea5304216863898b30f8c3c7822f1b390b8e17181a298570f9420294b51bb111662ec80d708b218e2594c1db292124ee49d8b291856194c6144c2586c603fa610c07d010e3aca5d3cdf1010236aa5d1cdfd173f02046db42df84d20b7a58bc1732a0205a2450cb17114236f40978dcc9143049c4504b17827a) (ReplayFast.packedGroup 6 0x5a48ed882d15c50b1e00e8195127600640b4939106c60b1c3bc8ae50afe13a4573882d0d362c743ae8b348d371a543ae8ae08d2b13bc590457f90521e8a274c169058e2b9400e8195127600640fb83e5067e0894630830905ea1a545739225105a0d8c8b0877927221a6c67a83cb052e094494484e915da081417185b10a6e1d2c3a784fd101615fc31e87f10c061a4a34dc69b230a4e7c14b4aef8dc6500a274cb0109d22ce2576c1b9157205fc5664ae782d20b1c57191da95cb0784417841e8d2b006400e819512761a5459a4ae381ee107a34ac01903ee0f9400e8195127631841848225058e05a434a9097105a2b862778b488d2b2c1c5648b510b2a2bc49b28694956f165455b4ad196062b0c5a18b1f167e2cc42ca8acb02fd2ade3ca817f128e2c248fe948a8d2f2b842ca8ab48d2b0b14570817f15b91406107867504b50b1e34a830918c208940fb801d032a0b1c2f081690d2e140407b828f083e20e439090128ecf1d9c5a94697803a065449d9391058e160400c81f706c6038c17e80ff08121a5a3b3cb1902fe2d3a34bcfd51cb63dfc886808d004a4dd46c44501a7220cfc10580af01ee00f4188820f04164e441b193af067e0bd434b8267061a126c2804717896e112234bc3e5067e4e4438b8f570e9e13f490f880b015e18f40258697052d1a6e2c48f5707451a561638363275e00740ca893b003207dc1f2833f18c205a4184939105ea1dcca3683170416083c3d1922510663bf494486951eae0e8c34d469587ca0cfc2d880af0e2e012c3a784fd185e1a5234dc5810d3640d472e808521311a6e05780370096111c587956d22c90b1e1b193af003a065449d801903ee0f941e5822518c205a4184939103c206c420f883515a20b1c5728ab715ea2bc45758aef0ece2b8c56794ab128e47f4a4593f30b12166436e86df15ce2bb412a8f570e9e115c34d863695c70d8c9d78aeb27222b94107825b051e0124027860100de2c4c57142c786c64e441e593af15a20b1c5a18b1f167a2cfc9078acb16510b1e1b1939107964ebc5688761058e2c845a48b05158e2d345798adb041e096c1478049009e18040378b15162710d48b24af38f560bbc3c1821b06b652ac4a388a923fa228ca458ae982fa0dfa163c36307964ebc568876115d22d445798ae104360d6ca5582c723a92bce1b193af2722083c12d828f0c020124027806f16264592574c6c10dc6483c4b58939059a1c52568cb0916a62bcc5a08b4b169e1ebc37187f912d2252ca044acb8eba1d8c5a7493b83b6523a384c35b043608fa0cac19502ca1c22274c7af09d121f61ad85f289d32ce45748b1d166a2ccc56a875d0dc64ddc15ec661295506560ca836304e645820cac01903ee0f9419f822518c205a418484e9083e076c0f081af27220d8c0ca8aff157a2c745728b270b2a51bc84b896d059a0b144868b2115a6170c107825b0d1a13ac5874195883e076c0f0893b057a2bcc58c806b222a065478d42bd90fa2ba403590971e360b3415e941f0e522cca49dcacb158221f62ad910c89d300742f0801903ee0f941e5833f044a31840b4939105ea489426a893b01362b445978abd156e2b2c3b1887d15762ddc3ca8ac9106620d456384e915812dde3b18acd128e25248fe88ef241e522c563858903620e8c56082550ab613cc285487d932a013c43e8ab528da086c16291d715912cbe00e82f503ee0cfc91284d5044a505c1b1801907ca0f2c6308b2f15e62bd403393af15d605ec2c482e3291620dc41a896915de2bc44a5940e965f007417a81f7067e489426a8169044a505c0358b2d9d6a022c76c4b2992d2252c3ca4b19966e2b2c2ca8b5296272c9c58d843516852b4631f83632722007417a81f7067e489426a8b2f00320f941128169282e3bf4139944104b6507c5688aeb15862b5c162806b1db12b4631f856f0cca196c567806b15691996564806b15e11976332865d26ad199659f866515ad24ee17a81f7067e4894612487d8096082c011470984e650aa26ac0b502d900760fb83e506120d8c00e849b1652045214bc2970106022c75d42f3a0e2022c673401d86c62ca400e4297a006020476f4205a002020c75c41b183c254aa0bfc79512c63f420bbcad11625048659a8b310cb62b5200ec225061207dc1f294b5245e50aa00cc1f707ca0c241b1811b003a078400c94b501fd01d649d8b2c80334e4400e816903c2107c417811b0032123c1b18309044a20dc033807480330d8c9c8830902d2089400e81e1083e20dc4178075023600649d78121284635da090c4bf0db500661b19391061205a46308225003a078420f8837105e01d40fb83e505e604840bb86fd003105de08d92fe82430d8c9d79391061205a4630801d03c2107c41b882f106a07dc19f820b041e351402580af01fd00661b19391165e06c49d782fd04ce07bc00c807702ee0814090812f1ffe3fbc81d817f1d6d08161028c7b02763e2a102c02f0bda081443e892927863f4a0bbd07102ee3f0474c8fa102ff1c2414b85ed176105de255805f02ee40347f490111d62150426a93b882ef048c6c38c7b1dd61c242f6817716ed01d608d8dd91b5601d4917828e80eb4ebc9a0401d823607dc1f2822506124e441b1801d163252d403a8dd90b0205fc91791609aef35dc85e813b025e3e6a61bcc370aba)) (q (ReplayFast.packedGroup 6 0x251c4a891a9121a52c42e185890b2a07d20d8c01d06c605a400c833b083610640ed81d503c206bc184856103622fdc5b18b8902fa0b4c5ff882103ee30120d8c01d0ac20d8c0b480190676106c20c81d503c206bc18481b1170a2d540fb8b8d104213bc5c341f78f5216541ef92ae836315841b1816900320cec20d841903b607540f081af04320c240d881f7145205f416982c517ea2eac9d7882118b208b41148bf117f62fcca60865b295a0f7c18b89470e7e245c8fe85971e56522c22585990a762faa0bec17d020203dc40641f7861205a41b180190676106c20c81af03c207542b081b110fa251c4a891a9121a52c42e185890b2a42341b1816900320cec20d841903aa0c240fac4ef010607dc41081f517d907de5f781f59eae259478841b196be21f44a8890d0b8613bc2c48b6110422d9c2c78b5d1eae42344b2819581063c4206bc12106c605a400c833b0832076c0f093910b02007406b8561073242e208ac1011b2504461eb837c81af0bbc090836302d2006419d841903aa078410c811118ae2e745428b750f061d741ad83d7022a035c62a86512956251c4a78917114622240668c4b032a0c540fd823e832b1cfc3be853718a2112c795411586b60d8ca15831703f61df4628865b295a253c444823e82230074090855d06c605a400c833b083610640ea81af02222df45ac93af0eba21f45bc89490cb623bc0ca858909de2dec4108b7f0b1e2dcc12a84f30e7e142c04d831682230074090810302d20d8c00c833b083203dc184816906c6006419d841903aa076c0f093910b021574a158111190e4bd41458fc503f21742088c55d0222045400b8493091a01c4033855482fb3ecca5a81150a561234033412186c605a400c833b083610640ea81e106124e440908c3b188a2f9c5b88b9b275e30fca56894723fa51bc623882109de310a090c36302d2006419d841903b607849c88581003a07541848121172e30e45b68bdd0eb20f5c08183990f56480445688b112962584a568177275e30da090c01d06c605a400c833b0832076c0ea83092722157c0908b6f17ca0f5c08183990f5648047de88b1296a258418b875702ed048600e855f06c605a400c833b083610640ea830927221d64090835b02fa196c32881b102ee257c0f8c94b0f2d06c69c88363144a2f7c5f0877d01ae0c5a0bec7590abe0754a558947129247f4488817716b605f44108be902ff16541ef948a82fb157c3ac94ab129224440bb84ef17c505de1cc94b282432d5c5c183d702060e643d58959296500761b1816900320cec20d841903b607540f0830927220074090817702fa2bfc55e8b1d16462b4c3ac94ab128e47f4a378b2710421a520bec36302d2006419d841903b607849c881770f7e1604090801d0836075410c834306122b2c0bf882103e206c4570855b0f061e544a984ef02fa0d6c56d417d8b1213bc5828ac71efa16440be8b2b197e04447e741f184322cd45998ad5057a0b4c1ad91d483631efc56581af0ab62b840cac7951216170a0bfc7bf159620e40bf8ab916162c0458383df156d05fe3df8acb035e0bbc3d5817f15822cd459c8ad507ae1e0c1ad94ab128e22a48fe88a315d21fea0bfc55b02fe2b245a88595121251ba0bfc55b0f561efc56593910b020bd43c18795128e25244a88953122224343e285c30d7216241d1869709d60d6c0bf8acd1efa09540be873f0e9e13fc9a58fce82ff0e8c2c491fd0f560bbc3df939106c60f642ca93f315761b749d792cd04aa2b4456284f30bae21320bbc121003a0d8c0b48019067610640ed81d503c2106c184939102ee05fc5848b2516962b2c410876682ff205c4168b2116922c145638b33169a1d742ca817e82ef05a400c8363067610640ed81e100de13bc59b412186c605a400c833b083201263b981f0803b18fc77e801d06c605a400c833b0832076c0ea81e127220b7c62c912b009201be07b91da809304842c0845506222b3c56f8ab515a6156c0358f10803b0d8c0b48019067610643be81f080330b1c31f8efd003200742f0819512760b1c0b4806f0c7e0d8c12d8049009e084c1048075015e19644d78022815f26a401140759342008a037c075058e00740ca893b003207dc1f2833f044a05a49c882f5015e06c42c081f50cba04840bb804b00de11541888acf15be2ad4569855b00d606e479292251d6d0c4632d8b4115d62b0c58f855b00d60c4222acb23169e2bc43328add0ab60c461628eda85bf0b7c4598b3e85bf0b7c56b864315b10b7e328865b16750836248944683eb0d8c9d740af858e00740ca893b003208949c88363015e1df4a20820d062d02be00c801d032a24ec1638b470c7e08940b4830906c602bc18a873d0c6e18e43539128815f006400e819512760b1c3318b470c7e07dc1f2822518c20d8c0578317157e1cf431b863909b2115c37e849b0b6e03fc0f0840905be0482057c075058e18fc00e85e103ee0cfc1128c6106124e44025831105ea02bc0fa80210bbe186c7fb8455162101d69c88019003a065449d82c706c645848ed84e9044a1de410684590c7e0824024804f18b601d222cd391044a006400e819512760b1c3bc836322c2476c274820d0cc62d1c31f804b03e6316a106c63f18c208341098b472372176431b86a7237a10b426c86fd18b6123c22c844289d3) (q (ReplayFast.packedGroup 6 0x1eac08848ef9a2a069a023c0470c661172459c4a324fe13c2451c5e32681227606780fe90d711d4482484b83f200722cbc3a10146165a406c3510ebe22b4455889b129622fc8a494ab046e0fea405c35d0eb251f23e2c357036706cc9f547a387d603442d381d726620aec0d54767837e4f8a077c75d01de23cc3cb409f837e027c9f1832525b51d463ae84f512410a8e15181f88e9f0fbca7e469b8eca0e74181469783960f4c07487fb23fa219a285c72f0e6a142a34ac0cb01d919962cc83df01de522c47a896c81e30bd400c83b506820d14a1580f124bd03961aa889f1132212445f914301c90fd61fa883b2181198e3b9947086cb1dcc1b2831881bf037c8e3465d922a22722e8c4f70ad90ece1d993ba8b2f1d8c182889f109623c44b0850b0e6a1f222bfc7c3277d158e28192ea8aab155401d80392a651556029805504964532295c417254105862b9851a80cb0194136806502c215542958065009a1d343a082f5001e2ecc38386b90afe31f413e8e4b247a158c1408d0d199e35543e187f106022f522bfc065001614ac6f945559b02344c032452b80ca0ade0058bb9056d11be30e92268643200c93242b784d22ecc35c800f0ea21d0464084b9232646442bf861308ea0c82032c2b71a1209cc03242b780ca07ec3a8874104f609dc69c8d1d08de347c30c85ed001e347c0fd87410ea60bd491e8e4b1a5e332429182b72ad111be13b8d1d04f634e40fd804d0ea21d343a082f50972003c2e8923d2322184c69787f1056e11d43e18bd509da2f0a032cbb30d7214ac4a2404d80ca002c0268bb9190105865d9800f01f23202026c065176601345e5827d02c233b46a890651a210ce601994b6809b01345d986b9001e019416087030aaa09a468c8bb9192648f45e582811b1635b46a587c302c23584232952282c32ecc35c800f0ea21d042e884b91c92184c33f859708850196381804d02c22ecc35c87270d021a3400780650cba2ecc19c846f128a1ae4241852a88df2ecc34f82510d72003c91e866308de07e46a846639a12347cab58d2e88df2f2c1288ced0e9d01965d9833909921ae4007865d0cc6251491e8e4b19920194237466383f2524c667465d961a17444a243399a7a2ecc35c800f067235842e88482867334f45d986b90d2905860268d2902c22ecc35c8727067219940fc8b0d1ac10ce65d986b9001e026c19c86970cc611d432e466397661a6c3a7802d0cc653e23a7cbb30d3641940418ca08d37020c656469797661ae40fc8b0d1aa10ce600784630d2e2c349b58ced067221ca34bc0831961197624183218b2e317a0b0cd29009a1c0c0078bb30d721c9c190865d02ba058434b465d809a2ecc35c87031a521c9c190869b001e022491e8c688643197466f832100ca11bc34bc08918d111be2378277199911be5d9869f19ae1ae4252800f0e9a1d041c687c325221fc4492846f025e331ca318083193511be5d989b11366549c96e8cc70a7a52ba032cbb30d3e335c252800f02360224634814702be331c666805f0a821f0c94893db1256109c2149171199e3344032846f0ad11976007865d0d2e1a6c0ad808918f11a6e00782fb85ea0bec8b44697801e056434d465d801e1a5c353865c8d2f003c34b86a701123212353c0f71af91a5e5d9869f0d720e342529291124a022434b8bb30d72003c0ac814518d6549c2138c7d18e60a3a34bc697051e1a6e97a8de08d2f31cc6f0469583f219960418cc08cc7178ca77465d8112324a30dc8c112961e6a2f0c55f0f91174691e8e490afd165e3a08753247a147a026c459009a120c2aa8d1312891556005852a890750440448482809b013422cc6b9176501365d9855508b2013217cc64f151d0136007808305f248f45e587510e821d4c6578cb9196a11a42cb86111c9632b464d85230bca14245308c0f24420134a7f8b99046e32822cbd23d0ea21d04724857f04e6184a2aacd130aa916062f38f4a8aff1d043a98c9e8ac70a046a045558aaa11643964555979611643a8874d0e820bd438f8d351a72348c007923d1a5e14ac2aa92f51c92057c68e87f10f8609cc3098d09056e179c5e94555994e0174697800f1a6a11a469c86dd0ea21d043a982f705ea347c72586110a46179466485630a1234c45e38bdf1006310413982b70dfd14ae6c28b0d1a3d13fe0af92f489d309dc838446f88de4bf222cc71b0e3a1164274803723ee003c911944f09e7073c03344e99a52020c66244839b0a2c3463e44598e3a0be44a24455807601521d1d0010b763ffa1bec0811b4d0c466d98df900fe3882184c3091b7e01f473c4309810e02046cf42ef8f7a498a16fcdbb010e3afa091c123025a31ba163c21d0481089643582251bca373408e8df6845b377c71d81291b8d00661da801884531d1c28f4225844a470c6df4225826a048c6de4209a006021c71141f7a0a2558c82341f58bce41ea0b4c48302d106c68bd8c2082fb493486a40b986c602e407f416998de022c63b41219bee02046d840d78112372a037c0891ab501266e594671ca10076043808900fa3aba00cc36302d2006419d8419003a03dc122942a803b0d8c0b4801906761064037836302d2006419d841900920d8c0b48019067610640ed81e12722160400e841b03aa06bc184812101ae06c45fc8c0316ca2e2c2ae887d02fa) (ReplayFast.packedGroup 6 0x309c0fd83fd0cb60c8c11f43f9986606ec5e280b31292244460f8c35107a1d6486083ab07822f6c58d855f2965072e1e691aa81db0fe45ca8c1f180e2ab40e58c3303762f140598953237e25444248357059e100419280ec87f306ec5e2820f03762f141b08c1f180e2ab40e58c330166254c8df895110920d5c45d838d06260c548b0877f186a20f460a855b221a533c81940b3980e307c1ab8a5d0be630541fc8aad03961e5c3cd87590eb618fc61a8c2708062e54a3a83610426026c059916104420e3412d82c101ce46cc18e440386ae1e5c3ad8c270eb230d43cd863f294e19446188c2d0bb2085436743f9980e0d5c1fc840317290fe6603835707f106ee61981bb18cd03561b680d5022203fa0ddcc07183e30cc1ab81bb12a646fc0e683fd079e0f3457848bba28603b20ddc357071a0e6c1ce838f163630d45ed825f28722eb45b581bb18ce254c8df8b208ecf15ec8cd44038be652b460a8c27042a0aba1fcc5f3182a0abc1098c270eb61e5a0f8c1f111810fae264920c869f042c1f583b282230d24603811118620fe4619834f09de307a1a7c1af069e30d43b3831d1182226c2018efd178a2c7c3d0c76506964fc4582476786de0e341ce8b011789100e3428c270d821d8433c8c2d123622ec8be912d175a07ec201831d071a0e74a368bc4880722fc488825f17b60e4c7c7434f880634ec4138bc5155a425c8d887a1069e0b6433c8c2716462eb461688c1123645f21fcc11118620d2460381af06ae0fe43b38b2516462f14460875f1296530c3cc8c270c7e192410887750db24b646164767980e30c41ab8793035e30d441d8759212e0b645d683cf16422bd44608c271136252c10887990c7e192461685d9044e18dc8dc84d9277a184c3bd877d182a2f141ce8b2887f3301c1ab87931082425c16c8bad164223044a583f9294630d21fccb2518ce2f12088c349180e06bc173811107f230cc1ab9097107a2c945e2948716450fe608882e70692301c0d791e10d1630d457f8b1d178a1d941ce9071063a230444d8305013646649fd8c1524864d32088cc0702220d2c1ab8bc5127a30ca088c2e70692301c0d783f9178a0d841078b25186a24f46198767182a2cc455681dd03ae2c6c5b5839f0f8a41c445e83ab115204445ed4b31a952254c8df8b2396422c8c5784767980e1dfc1578315155a0e341d583c117b62c6c1e68766927b20c449e43f987f21d943af8c3523c230ca1fcc2e70692301c0d783f9186a0e7484b8831063a521c6194b2b9296319a594d4a9160b2af455681dd16350fe641586d5160a0e341e383b116362f6c1e683f8960b1fbc838857907362c6a1a4cc07059e2e541648bad05aa30c41a48b04964b0f0c9b2434986922ca2582cb251182252c44d8c0705922eb41678b9505aa30c41608b0506c20dbc5e28c6718652c16598822304b6083c5e28b2b16092cc631f868b0d0230cc6138b2f8eb61e62595c38f164e30cc8f0868b186a096c0fd869a964f4ea48a4863f03f6096a592cc0705922eb41678b9505aa30c40d78b2706da2c94594c34b06ae2f14619820f0d164d12593cc0705922eb41678b95035e2ab41aa8b25960a2c8e1e683fd071a0e3c1c98bc526ca30d2590c2c9079e100258fd19918292c763458efc963300dc0294b159cfe01ee03d8dc48aef083c90544c383b6497a1fcc3f91182226c1828abd013630542b9948888fb1fac2bb90bd0f6611f426185b511da12942784b1386ce0b9420c4b1187260f3435c828d240650c40d78cb2961f0f3c1fd488b978a07f4619865b035207f432d835b071e2f6c12f8bad1242222c4a994ac961752b44a7888904852c1e1af83b5083125564aa824283070f8c1de8182960b097c5ed4b03863e0c8c20091d129592c063b9820f06292bfe1a58efd17892bd61ab840123a2530a579c92115e32f6c576c25f17592afe8ea8eee83070b6c20c4045808a1182024c049024a2afa081c10303052bae8e7879895d31d2c39d86151c0e1482573c34f29312b96a5e8ef495c7265c4cd81fd135104768f381251be204746ef480b8abe202a074d3a9239a03a2117c78f045e0d1a570c67f08ed2b7e6f687111bf92b7637b822f0df92b6e09a813b1b892b6625b84428bbf177c31c843100452b5e37390a895ab1504097906b0acd2b4e111874e95a348cc8cb92c922612b3e2e5947695934c0c3908ac895971dc4a24438187020f22092c125159601f40058e9e959b12d423a8e9b088617d4302850f253e1f5c2c14acb824a02247d84ac98e0a1aaa563c18f29992b1609f812501123ecc005807d1d412b0e11b92de9583179c23e46afa53e143c35793fe957f3de40968f3e957b028c1824abb81a20fcc89f4ab9865a0cc40e9810b034d21b643680be956f106492f91d8956b0f844d9c3e304cd26c6340805492db006c02a495986a2478a4a2c7770a3524fe12f87bc919b1f3c3ec9262915f23348b888cf0b6a05043e185690d87121436143178ef20c5a431c08d0a82142499d88c7119a452c431917125a116a62d48d72912b087c373893e90ef1d6c44a43d7816a50aa0c1c3d72402060c43b88ae92770f940d5492184360b0c11d4845884e128c422490b89724be247ac8f504da38b2484c71d04ae4adc2aa49058226228247ac07d01124f62479c3850542099c24d81188223)))) (q (q (ReplayFast.packedGroup 6 0x3962ac8cdb1656257a05acc33013e2f1404e80ed0166301c05a80d501ca2e5460380d5020606ce1648bac8207301c05c8c3501aa18fc3af83570206309c12f8bdb079a1eac088d1ab115a22c444d89610606179c3e34103858208441a49437006e0bca072cc33111619441618c27185a34cc5d640d586ae521c06a40b98af2071205ac0b91865027e04e80ed180e30cc1e0809f016a02e6618820b07e902d631f83c106ae430405a907101aa0b9c38f88c1172a252c32d86510172309c616832f265d02d631f82c9059e2eb45ca8361041e4d1204fc09d078203b40598c33180e0d5c04f81b5186a1d643cc895112a621248df80e5172a15dc05a8aad038e22ea072c35707820b3c06ad071161e0b745d6409f813a0f040768c33180e0d5c61883f5164a0f145ca8aad05a2186c7b883fb16d60f34a1c8bda813b03b40598c33180e040c61a809d178a1d641ab809f0f2d02e605c93af184d02e6a568643172a30b417382270a01027e3ac8b1b06ae25244a98911237e06cc5b5809f155a075c06880b9182a15840bb8bdb04be0ec204fc35712a646fc0d98b6b12a221240df809f07fa0c7460a83cd0b462f6c60c83ab2942026c2bb82cf172902766198c07020630d43ac8b1b01da02cc1ab82fd01aa30c404e95170f32478c0fd8947129e254c0518917111246fc60a81b316d60a645ca888b184e1b44072866b185a0874167824081cb1dec30985d50bb230b410e82410c460b0436e8726813b30cc05980ed1636040c61a80d51862301c3ac83570c7e08bc5b58379184e027444c88bf02222e54108829907862ab40df80e487870db49a283b1975a0b24587411186ae19446168d33175a0b0c587409d957a0c0c1828c1503f6026c04e811115590de617e8c33180e1d64059835711162e54633894911320c1414cc09b013a2ab40eb836d273908be31f8c33016603b458d8103186a035461882fd180e1d641ab87c51182226c55e8303060a30540fd809b013a2ab40888c271116190c5ca8c2d05ce0db4a2d41118c7e29743bd86d10c2617742ec932b185a19445ca82e706da1cb42e5889c81ab301c3ac835702222dac1e887c525c223045ca889b12960c14a6193a901360274613863f0c922ab461680d5045d04461ab8111182a15842cb41118eb20d5c2d181111dde530c9d48b95184e18fc3248c2d045f089c2ec83a50c721364a1e411186ae253c4a4888911320c1404d809d155a075c9ce836d172a0b44330822e82072c6c07680b31866301c1ab81031862082c14c8c1502220de45e291e3275202744a98aad237e075c0d98b6a86f32c941e18b9505a20b2e47a90708533082c1ab875d0f3225244a98899237e2af45e28b25172a0b440e0831c8417194c1058775184d04466038c33186203b41ab877702222f1410591e32752026c04e894f12a62ab444491bf03662dac9ce836d172a0b44117d2e106460902105c63f0cc2194c3248b95184e30b410886d925b104461e19391155a06fc8054103963603b40598c33180e297441586d5036a082c60a85730eee15c490887a717b6040c3d985d3180e462c2208c27111604445ca41038ba606bc2e685890b4a167c5b58c19019a040a105cc33180e02cc0768b1b045e20ac36a81b5178a1d7c1ab8abd113e23c444c894907622f6c44b88a9079a0de4105837b0e6a028c13b82710a16156409687e90eea309c3af93a91c221432117c0b301da20ac860420b8f4e1edc1bd8bda836b1b5441587030f7e16e41ab8a5d0ef22c941e192110fd62e5423e8bdb0f4e1d6c32d83cd06f622b44a5879881db02cc6038c33071a03b461a81b516360e441cd8bdb178a1edc3bc820b0ae630543ae822f186220ac8e2422f87222f6c12f8bad07362f145928b9505860f3c1ab82bd129e254c44491bf07f210040df8aac841703b461a839117b6097c5d6839b178a2c945ca82c3079e1edc1c68357038a06ec6188c2729862bd44a781bf11120fe455641b59866301c05980ed186a0e342bc81b5078a2f141c78bdb04be1edca1c8bad16d60f3c0dd8c27038a30c416581b715e9071641591d283771b6495241b59866301c05980ed186a2ab40da8bdb071e2f145928058836b0e340768c350af2097c3db9439175a2dac0da8bc5164a06ec5ca41b581da30d41c68c67036a0f3c1ab895112a621248df92cb0802305416587ed105630c2076c38d06ae0e7c1ce839316362f145ed80ed155a06ec5ca83610aee083c05d8315182a1ceca5486d312a22dac424820a83770e341ab81bb184e1df410a93af06360cc419680bb182a52a44a38953111a46fc0e2420b819206d48dd41bb86ae52b44a38953111a46fc0dd8331065a071657683cf0586086c20081af036a2dac08581a300d20a620ddd4ad12a646fc4a788890cb60e341ab825f175a0f3c1618921080207ec0da831516d61cec36940ed85ea29741b180b507ae4ebc2bb81fb0416309c5ca80cf295a196c4a78889281a1c246168bad07d208ba059cc33180e0d5c0dd8bc50166253c44480ed06c607141c693af184e0fe461a839f07262c6c5ed80b52a0a0f5c5ca81fb0cb6248457643f986c60e349d78c2706ae0f14592916116362e540fd83910cb62bca0e2c1bb178a03b41b18c330166254c8df894f1112301c60f835707f20f1459283c316362e549d79161038a) (ReplayFast.packedGroup 6 0x10b4a4d4aed803612441b48f8895cf45ec5d14adba26a2a5a569c3a904cd2b1655189ed153a2a4c50f86c1069a07f40594abd843608744ff493d885610bc05d857512792ab62ac852285df126424b833f07c20bba4edc42b085e25024b0c42b28a101de00d849100ee27d443689c292bf10c42168a5523da276a49ec77f0a45248e50980a314bd248653280a3143123c624b848b085610bc2c287710a410436215801b003e4a5c12580e1021a453408e48d18eee10ac217851a9177519451d48b1892e007ca09489f87da099a44bc01b25d91bc61f886f1207d1b3e217842d0d9d22363be8618911703442d381aa90db06dc0358eb4909302f4290480d85b62802074c9cb131a2a7c5328a1901920d4405080e88fdb1ddc215842f0a41165e01087750b2d0ee61dc917682a3006c028414f893212441f18d06829b05340a78151083a51cc1f081a08fd710ac00d805508c606c45d3422d8abe0ba420f41b5836a08b2377c42b003610b4a6b431f886210b43779132848707f44f7423d84860c7c11e47e994ca05863bb81608f8b38a4044906e8f6727cc16a8a008f43022c80d473587c2099a38cc431085a2a748f489ec8e1310c42168a4123d22762379c431085a2a248f489e28d9f168429945dd9532194c54445018a02177454f46b58f1a1ec4931469b948a190c51f466b8bc2283432ec34b0d351786548864514b50be62f082f914a5178632285e08c9b020c740461b8ede185a2f0c64314b1177632889e68bab11dc52b45d390ba0cf407f45cd8036124416d80728b6f125c00f81cf22cd169600d8052860b125c18245a3892e1244a3285b68b3f26ac22689a48a03192432689e885bf089c31e42a78a020a9c16f45978ef2085a16fc59705be002c84b808b011238022cbc07d010238022b9c48b00ce0a14a2c457194160e5c510454d8aea02dc28e45018a0215322afc48b0776019a280c27b05820a9c215808b204207e40418eb48807004c0ff42a7854e10ac20185711c85100e2809097054e10ac005807d1e010a9e280909704da10b42b982a71cde12842af8501212e10ac00d94d7049a38542f4933d0806108c739870f05ce2a322b9c2a70abe140484b842b003610b4014857329ae002c7a98235049a01f42508f331e1e36447694573854e157c2809097003648d47f2849109321c64218842b003610b4a6b91e90ae5100e2809097054e39bc2168e4f118e234c2cb8e750e32100a2cbc3390b2d100e28090970806165e0058dba8807231c469842d1c9e0a9c737855f0a02425c24c842b0036124419c84531cea187437d82d929ad0a9e1538501212e157c8bd8403050a396a201c48b0856100c91e919126aa100c91e8501212e0a0486087ef091609f41408067232248f4215801b2586095c28e831300a229a450781db073a28e2201c2a70a02425c2af842b08050a9e28082a7212d15ce16c86fa8ae314042a6c26d212d140621590d9091614042a691911efd15360448e5a8a03022472d85010916006c248923d00ce15346c68d8f01063c949d68071031e073c863454d8916019c0a3923d0abe057c860850b0a9a1c4413d8fe28a9b4cec46588e90a16026c5b480831fbe4dac2a645698b1214ea2afc42b085a436423290f88a030224245842b003612442168501219e43b4721871308d2020c91e8cf100ce464478090df1f96046c7b98071279202340ba90e727061bcc5b44501885a006c21594d70a0208d4160801b092210b4250846b0e26020c2b48c991c9e325c6dd81f900e234540c7824f0abe00bc2f489230c3e495473a45698582122c91e8cf100ce46440af90c1175e1532280c48b085a39bc88184a1247a33c4033919108ca44847f0811b02be14047c3455f8916385491e8cf100ce464414690691f56046c7ac85018a0243022a6ce911e4a142c755450d8eba1e52285c127095214060168862887312b421c447d885610bc00f80f726b111062c789b6880743647f28e5a81d7032c1ae80eb0f2d0fe601e88d0824337dc090808b0016387a1fac48d0a9a11149a4844287872bf41c7839d16110ec627d851e86f3123c35a43498b8e469a182c01f070506d65628f3b1edd04de2548dd2822306d40888137027604cc6e6430386aa51fc20042fd818221b4a36427f8c2e09fc30842d1895e317c89c85030bc641ac2b442c38daa20943f742999136252c3cc85e7060508be1b68ad284171d643d485e083970f940e88418838b0d44a6141bf81422b9a0dacf45022236fc0a08df683671edc3f841318eb24f8c3cb8325239d0446088813115b638ba088cf451bdd040e848800b1e2903b6849800b1e2d0396337923681ab0d6c1a88b808173481418e40b586b21d6c32d879881670c0c32e912c813f0b441fd409d816630cc603835701da027404f8bc5016a035461a83c7017230c49d48953237e0b544988b0f15e1035605a809f178a02740768c33180e1efc0728bdb075e0fd406a825f036503969d489471152072a05acc33013e2f1404e80ed0166301c05a83af078e2f6c61a83cd01ca20348d540e5980e0f1c61a83af17b60f340728897115246aa072c3af17b60f1c61a80e5180e1eac1e6863f0ebe0d5c181830503f6026c5888103182a4cac9838111184d040e3af8c0706ae0c1404d8b950f4247bc556836d180e4e745b581b72559)) (q (ReplayFast.packedGroup 6 0x9f216ec953072646fc1fd427d8932122c16e86db04fa09b4209427d819a0b7413e8a8d04da0b64248801b00e610ac2e28e3f00fa3bea2e2c24d2ac509f62488499085a10c406691e905b21bec16e848b0db609f454489fd04da2c8a13ec42d086203348f4842b0d822a6c50286e121d62c8c13e9562882739ac005842d21fe10ac6b290e885bb0334215841304220b72209c25701990f7e36e93f285030724575427f886210ac3ab87610eb2186454741a394b2288c506839712b104864df8397137903360a8827f054e230c20b82810dde1c9431f82c1092e1244a3280cd0f1620d440e85ad00ca2bb41948121150e29b44e283df0b32522c4b48887054e20d420682c1047a07eca368a13069a090410d82db13f5048609081a28653034449d41a389de272a090c1b91d6a01ac277880c819b09fc15386ef0e4a033441c82c1050218fc09081a3046713bc54141a3858209fc377863f054e1c9414080cd1072048455f821b034606c627789fa83470b6c4614121886210b454f875923ae086c10e8adb14010336a3288c3050209fc15386ef0e4a18fc16088230016033454f8aa316720d6c3ac94ab0f5203444a3894f27ce47f4444858904820c8c3fd40cd84fe1bbc14088c3001610ac15384170c7e006c02a84630362208c2038413081a1c94160849909160084066939d01a2068c9f393b10b8a1fac68281210f862b9c36d866f05b608cc59f40cd84fe1bbc14088c3054e208ca32863f05822d041a0821900322afc53a8aa7139a286c3c487a9019a0f7c2cc82ed069a0ca25a0c27f0dde0a04461800b08560a9c20b863f0036015423181b110461c94160826d05b62cfe24c8431092210b437e863d157a2afc6158a030dc22a6255fc35b157d2ce65398a9f1546272c3ac94ab0f520f7c2cc8d1b128d2cce0fd86b90c312cc61ce83931411230e13f82a70dde1c9417582810c7e0b04218842d118620ec89a8b3314862a7c54b83530eb22cc4a554b3391861bbc13f82a70e4a10b421882eb107644d4140863f05822ccc12f88f186a624fc46088f116722afc51848f186a623c259cc3530646087404f839314592cce5228a4106b63bbc598c21d23a924fe4a588871dde090410e8a9891e30f341c9809e91870b0415386ef0e4a0bac461881b0f160194218842f0f3a1d5424c8497127d230e15386ef0f3a1c9417582810c7e0b04218842f085a20fc89a91ad11862a5c5218a81145e08740e683cd2809230e218827f054e1bbc3ce842f0e4a20fc8d68281058213b42778a51147a28a43418353079a230c53d4561879a0e4c1fd42818ac22ccc4ec827f1662006c02882811671158613f82a70dde1c9459982eb13b2006c028863f0582265c0e0839f063a230445f889b1296244447889dd0ec615840bb8b3b84be275a478c997073e10ac4ed89d5069652649d4809b13d223c428e4b398036014402a8463001610ac0ee81b1166f37d459ac0811b5d0a06245827d00ce0a041eb89d5073a23d2599cb3100361bbc028827f054e1c944f3863f082e20d441189e913da2ccc59a82a7081a122c13e806707ae0b6c4ea89d32752258c9074b35801610ac00d805508c606c4153872513ce126424887eb15ce1b0438389e3254e30aa599cb31054e208c4f6800b08561bbc00d805508c6105c0d8872513ce12642458491050a1b6c33789e50dee1b7c6154b318dde0a9c392896d93ce1dce27789e08caf27541ce89d88c3747d40d543ab886210ac30d42dd84de108a13fc431085a27ac13f8a9104d20eac16e90610c8e195c54d8aa10c6a1c7c15342dd875609fc54882dd154a27ac0fe8efd14390eae31f826904fe2a4416e8aa50f1627ac1608499092e10c4217842d12da07f450e82f50ee651b49a78755078210341d58725136a291c17587bd1466070489a83cd282a2a6a4b6c63f04d209fc54882dd154a27ac160896d0cee2a6c10e8b31143a51b49a783c1081a0eac4da8a47146607041e691b496630b045948885110e245c46082c1086210bc344867715422a6c8be8943140a1b7c16d82a71552291c3ce91ad126228ca594c63f04792c8e215801b092210b414886e100e643ac8808fe51cd909fe16e8aa5086210ac3b7827f16460b74552801b0d06453a591c2dd154a1dbc218842b0036185c391c68300a90b764f582c106b62c8c15382dd140a086c3918aa105d619842068413275e28748ea90408e470b04218842b085a1c7c3918725246e18442118a9b0eae07ec3288ba885bb0b7415389eb06b61e4c1608431085a2a8433082db107644d454d821d23aa27ac550866106b6006c3cc93a90eba287453489db00a12c8e4f58b29140a086c5918a90965327ac3c98431085a0a9c594821d15360c7c89a82db10752ca654889eb1647196ca56894f11120d6c160824085f70bec8364b0982822c22177c3e705dd2aee1b68aba959f058c567452b8e3e14aa241c48300c92c7e01e8f4e80830ac402046f1809a359a2d4c36918b912ce25584b2840f20bc10344fd89fa16a2023c4d9008d0b8617086f0963b0fc481f492faa9e24ba083c05f020d24b625492b88097012c4964b1b804a50a246bc53f11ad17ae34f85ea962300bc6694b09895e50ba582c4af24512c068c69292896312c48ba4aff8e1633fa01fc4af007d2bf6257929095e707644e74af18862) (q (ReplayFast.packedGroup 6 0x294c528832700e2270c81f817f13ea25a448d8894864f008400d801f271e075403a89810732202a15fc40f009a10ac00d8491057e41c4041832700e601c40fc818f0446350c9124327885610b477284651dcd0afe00d8399072e0afc172c1db00a50afe24580671336083c14741a3813a0d9c06684990042068c4d98418834718fc346868b013a20dc24b848b003e0e342af83b50776160c08b82dd09d6007c24b81170042006c0d182bf00e90b765418a13134e256415fc09b04490a4e52e84eb150d027612882a70e421a2c3468431085a47b402680cd003612441728293013a07e403980711a2a097c21a82dd1536296c15f8a7685bb006c2488d1500e207e431f827f05ba0d5c3cc894711520bf45168a23057e289a17ec7ab079a0e4c1bd42dd8036124468a807103f22a6452c8a75057f1134193409d85ba0b941498251054e1c6c34580cd085e10b4164809d06960d5c1aa8a1b154a280c4c782af04460b8415f859f0b46299c553833d139a14ec3328a74813b0b74172829305920944153871b0e421a04345863f019a0bf404e88c112960e7c13f87991406088c17082bf07d22a9c1b28a3085fb1a04345863f115a252c17e839f954a2cbc54842fd9156259c456894b04a20a9c38d87210d1618fc066827f0f32280c11182e1057e167c55383cb139a1ea43fd82fd0b3229d204ec2dd05ca0a4c1648251054e1c6c34580cd013a2a9450182e10b3e0e7c553409d85ba0b9414982c9054e1c6c340863f019a02745488a050eb6088c17082bf07d2167c3cc8aa9079628cc4e7894705fa1ebc8fe8a770b321fea04ec0cd04a20b9414982dd05920274153871b0e421a04345863f086210b48f6827f0f32253c46c83ab086a167c4ff89fd13f2104c22687f5107a18fc00d842d289e11b40eb85ed2049167e11193668827167c50343ab8c7e0a9c128868b0e4209fc3cc894723fa0334172829305ba0b2404e871b08260eac170859f903e134627589fa8757281c4e883ab07a206dc1ce83fc88270b74172829305920944153871b019a13441cf89bb0b320bf44fc439f87a6088c15f83e907560e74209409d854e1c6c390868b0d1a18fc52d8a5913ea09fc1ab822305c20afc1f48799013a0f2c1f78a23128e254c1c988a9237e104a16ec2e505260944153871b0e421a04345868d0c7e08d4066842b05ba257c52d8a5914a61e1c13f83570bae1e644a38953237e0e7c0e681b70382071c52889c31342260440f854d086a02745268081149e1ea427a8ca510990e7e1ab862516420f2c81f89f485bb0334216908105ca0a4c12882a70e361c84345863f086210b48f680cd085614b416e8a9b153209fc1ab8799128e254c45491bf073e27fc11182bf07d20eac4988a2c873f2a641ab8a9b00d62c3c59089c9071a0e7c1ce81c7086a167c50b83d713150b7621580cd0a5a113415386810d1618fc16e83cf0b8a01ac21a89cd0c4218961ab84011182252c3cc87590eb62a42310c1b7038e51944ba45c5879e29d453b8a6f0eb20d5c3cc894712a6245c8df8895080229e40e6881f14d90b76153871b0d1618fc06682fd14ea29dc4fc875906ae088c15f83e90f320f2c16e8a2685270a9c39086810d1a10c421691ed019a28fc5208a370526171422682fd14751716215842d20e617b4844452d88ca3b5221ac42f085a49e2149c68d146e10c421691ed14820a9c390804d019a10bc00d8491052607e40388d15064e113493c8a3a864f10ac00d842d1a9a5182149c681147e10c421691ed1482175c3468a370d162914153871b0c7e033417e8a3b089a50244a3891723521884312829304320c9c4f9852d05c20afc1f78a490b32270217ec01b28ca513a172c251054e1c843468431085a47b402680cd00360bf41728a41146e10d4a2785c5089a22ea2e2c0831d8d0bf6215801b092207e40388d151a1e5182172c2fd04a20a9c38d87210d161a34066842f00360b9452c84350592280c11182e1057e097c55383cb07de28c43d489cd289e0e4c1bd85a3115609544b38a750b32134221ac42b085a4124232904685cb1a2c13f863f06ae1e644a991bf129e24544a388a92a2e1a043468431085a47b400d82e5075627bc4ff89fd13ea175c2f8843513ee0abc02943ab8036088c17082bf04be0f2c1f7944f075617148d58413146917161c6839f07260f5c4ce441387fa33640db89be8757287c50483658726336217ec251054e1c6c39086810d161a3431f8431085a47b402680cd0932125c2178a9b14b62a9454885d706ae1d6c3cc8947129e254c4548915237e17c40fc843514d20b94502822305c20afc12f8aa90f7a0cfc519875519b21dfc1c78a1c85cb0b2459080811d8104c65488a3f151e545c50a40cd82620b9c06640b99312298451f8a150ec6071c1aa80b884fb08441d54131885a10c4066827d0c7e47a4215824d08262a8454b82fd153e193c3218a57151a013c30b898d0efa0d741728a190262290a17ec42d0862033413e863f23d2104c54b8aa1049a0b0400f83ab151a19143b08a57009e52744c68a6505ca0bf45218365038e0d5450c80b9873a028405c4131873a071c0984413819a09f421684310c7e47a412682350b8a2584209464b89de29f22e2c63f0c96197c32a8a9907561bca209c63f14aa19243208a590756294a13ec0cd04ae) (ReplayFast.packedGroup 6 0x26b42c1847927b9061604e8a81019a2a5c2758a57043e124400d80730932122c215842d030a3b5c76a861f1dbe1a1c36d8a8d1dc217b41288ec0830b16241538491003601cc0458089052a3ad4207849f251606344e58eb5092e007c080811324b606140ed8c6310ea151c4c6417d891610ac275817d1dc63bfc04580891d6a36e42078067247a051c8c88ef11e463aa42858e8e82fb122c041808100d601f480389cb02fa389a0dec491003601cc066848b059a13bc53e86e11dc601f4040806b1c4e401c4e2817d83a2019a085c431085a0b7a03bc17d0922006c039809d019a14ec29b859f00ee3ff40668065054e10b408585e10c9628dc0d5c78d0856006c00f842d08ee168c94b804f0b4e1684070410b9db20a9c03589c1035606940688101034625fc40d81bd148a267c3ac83270216251c51088a90f560f541bf40778b3e027429d8537054e124400d8073019a21b43108491003601cc21680770c8a1714325c42b010214b2322c077038e1e340328491003601cc24c80810c8a1bec771864b009e295c3708a548c972634370898a8c8b10c400d842d0c8901de2158491003601cc245842d1ff63fe400e84651bda01dc0334645844e18e433d9461138501de24c843100421244216826704ee1ee499886d30df601dc11386258cf618e2310c491003601cc04e853b019a10ac21688030bc218847fc9007003a11946f6827304f63f9c83290048c430334305c0811db117867fd85c581023b5a2cfc9f3013a14ec29b80cd0b3e3ff40db81cd1376169c4fd45a3813a10ac21688430d1e11da2cfc491003601cc7fe81c7036e25e466e89ba8a771ecc16482cd148514de248801b00e603346ad849909160084033814709e754a413344d18c962a5a0bec491003601cc04e8aa1140a0b3426882a7148e0f3c0be81af085610b427684ef14b62a1440d8477154a18fc343862482fb291c1e782a7013a2a84166842d10da273c27984ed09de296c54286cf1036169c0278a77154a06ac4c880cb15ea0d040be8a9117262a6a279c1c7039a26444458a8489a3027455082a70527208c2778a8482fb071c1ae8787043e0b24590915311821cc44a58326813b0a4c0be8a5b086210b48f68a9b013a006c268844d14ee519402944d194b610b487985e10c9e467c552446d947a27ec43689c481bb125c2178491085a14cc29b80dd0b65104e05080ea87d30d443628c6687b710bc21680dd0a750eae553858f15050c9e1ae879685f31d943ac8a1a85cb190ca8b417d813a10b4215847702f907c6139816882fb0b940f887f5054e0274218842d23da08d4066801b02fa0ccc1a1878b04b620f4029832704220be2193c42b085a34dc6b48d5908ca022c1d581d71a0105f604e81f105ca033419383db085610b40be43db809a10c421691ed046a006c4af8a3707b6014c11783aa87b71fd424c84910e0227d41648ad687571fd4217801b092201c42d189c304aa293c2cc90a101063c9a193c09d03e208d4066832712be0eac36e86e70e4e27d411185a504ea455a1d5c01b00a607c417280cd086210b48f6809d064e28dc1e993f312ce22643fa84990916006c248836d07560f6c039870113ea3b8c035808100fa270c80384f31c4d0f6e1b6896711324d140fd865d041e28321d5c23512be0b244fa934503f60844107866a864f10ac2168b9085cb0a4c00d80cd00a60a9c0268491064e0f8c17082e500e20d960ea8169045d0b96066801b00a60f8c170809d06ce4d1441b842b22ca09c417243278526006c066809d03e21fd41b38053086210b48f68235093210ac24880730e021c9c19391570516459492686b9054e20dc41987a9009a257c52c89f50eb2087c37382bf12ce25a4488891b0f8e50041c68a5305ca182c1774327819a02740f887f5086210b48f6849109321c04393801b00e60a4c1b38053054e20dc215833b05c2459413c82e485f30be43798a550cb22a62172c0cd0036014c17084970916007c20c84c303aa49646ee858312090b8624580670abe130a15fc6e7280507c6153809d085610b40f8883710422a1c23b84eb14b907c615f82a7013a10c421691ed046a03340f881af05ca206440f82e10346013c1938709148a28dc3278296864f073453e8a83064e2942172c1af046a292438c81cd038e0a5c543899310622a9c327804f14b907c615f809d085a08d421581f10e3211dc066842b003610b452e805328ca493453c844d20e6020c77941f1813a10ac216847705c20a9c40f8819013a10c421691ed019a0b941b28a99148207c44ff436586ca13ac51e4365864e13ac5414327885610b432791eb05921342172ca3713ea29640f8c2c9079e0d5c3ac81f108010afe04e804d00361244039807105260afc3c6822f00a50afe248801b00e201cc215842d14ba014c1ed822e852702744b041a38346071c0e48a3c834725fc0e68986813b02740d1868d06ce03341d482a70e42006c149914f051d0a4e1f084190916006c17280668347068c38d82a683471a3404e83670d021a2c31f8431085a47b402682a7106e208414981a315362a945488a33150a50244a3891723fa22547e8946f140a163c4e787cd14ed068e31f868d0d161a0404e82a7106e20841498721019a068c15f8a2309d628a215fc40906ce20dc3d482350036124415f895f14b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c45d980c900ce157c170938f0832014c038923d2322077c3478687116e14742bb827d9072332c3ff927a8263005411180cd06ce096c1f1809d0932122c00d86db0d0e014c13c841903c2072a059c2110165032621582bf28a502ce04e8079054e0a6c16f827d0932122c36d81fb002a088c066820f01660dbc09840b3854e10c4216883b226a032403f80b285bf1e2c3c6883a8537126404e848b0db6005411180cd08560d9c14d88b7057f07e46ae829285370d9c24c809d09161b6c00a8223019a1244665813182620a4e5d9842b0036124403881f924320a069e3907c84fb126404e848b0db60054066801b092209f41f182e1050201c4a29428187c60b845d9836484fb126404e848b0db62ecc00a80cd0036124413e878b045e01c4098427d813a2ecc15380150036124441d878d045e01c404e849909161b6c066813184e6514a059c1310ec202cc5208a45141644b436681c481671d84555827d1532286c1ce80b284fb1d843cc9517129e285c48a912c817328fc16a80b883b32a7c539898d1432104c53241bd80fe2a7c0bec07f152e190c54640c9952e290c54f8a8d05ca286203fc5dd0c8219245474079813a2a842168431002a06f489a8a9b00f205f416a8a4700fe0764552864906ce013c4c8827d05ea28743af80c908b2120a064c35d07c6033424580670abe4e3c20c89cf035e0324575427d954a013c4c8835d154210b42189135153619241f18367092212646658223085e0d1c15380c70ffe208c3aa8a850eae0a020ecc81d054d01fe04e807f154106f600a809d1542124424c8079044606f20bec079013a2a8400a8223093212440be81bd8dee021403f417d813a2a8403f842d0862005489a8a9b00ca0274248849900f2332c36e8aa112c21a1c3478a91154a0a9c0be8293148d05f61ab94c3128e245ca00832315ea071c0db8991045e273a042c431085a189203cc09d154200540668499091610c4215842d22662a6c03c86df15520fc481f80850db605f40d8c1f9270e41f20bec70d15410216248801b019a0054218842d22662a6c04e8aa100f21b7c55483f1207e01c43c68223010a0b54523821106ce096c343946100a6075400740858922006c0668015086210b48998a9b013a2a8403c86df15520fc481f80710f1a10ac0c28aa50c92021452d868708ed02162158065003610b4231946123d501e600a8431085a44cc54d809d1542033403c8185154a19240be8085215105f603c809d1542005411180cd05aa291c108836704b60216343807f89da296a03cc09d1542005411180cd0932122c00d84910db601e416a8a4704be0d9c45b8a3300e24e3c4da806700fe2aa437f838d072a0a3c1078a1c80ff124400d80710f1a1c446cb8e71243202148214079802a10c42169133153602745508a910c82126424586db019a10ac83f90ab215217b4128905280ef0f643d793772751005604e80cd0932124403b86fd021600540c280791542281454d8a9115520b343718641215213b43478a5a80f3126404e848b002a061436d849100ee1bf408580cd00f214ec0be8aa3153a281c03f8a9282fb027403b849109321bf40858015030a01e429d848b0db6033421587a902fa06c454b8a8d043e1b9c15f85d720fe42ac4b485e51b6906c6066809d0922126403b86fd021600540c2848b0db601e429d817d0dc642ac36084ed276e1a3c529417d940227fc4fe86df053501e624c82a709221bf441a80790362124400d8073019a06f454b8a810dce05f203ccaa309de2a1a00ac077054e027424884990dfa042c00d8073019a122c41d8839002a1b6c13e807915462a745038a93059a01fe370829a80f3124400d807303b228044ff89fd00f21b7c3608f31215601fc82141d98f52076454b8a89059a1b8c14dc6c12155076610f86e7057e25a448d81d9153e500454641d9857e25a448d86e7059a45f4771806b138e0764040900684fb124424c86fd1542281454d8aa9059a1b7c771808100d62bcc8034015813a124424c80770dfa042c00d8073019a20e400a8aa1140a2a6c13e8aa4802b01dc04e88390922126437e810b003601cc0668015066a0cec1e582ef07c20f943be82df05362a8c54e827d154d0a6e085829b152e272416686e300d63b8a14dc7a906ce0afc4b3896912d622644a5888f05362a7c5178a19072e2c9a14dc2cd05350b7e5008a07140627fc4f786df27e619244b193a8802b0d9c24c8021002a281c16f8079892e122c217801f085a103c2e485cb03be076429980671332044c4dd89f90b320a0a00ac49109321bf4085801b00e601e454b8a9f1546087c3d486e707ba0afc00a8969064e07840ec898d0a8e272a193c3670932008416fcad3083101e61b3810b059a0b7c370827d1dc601ac03c89cc85bf0b3454e86e31dc601ac4e4807983b21064803855f00f2389a13ec2cd0dc219248548ee30d0e01ac27680811386076480341858d0a09f203bc0770042126444f4077813a12642188491085a0a9c03b8823030a1bec1138639052b19ec0e5c1cb150213ac52b41cb89da13bc5284185830a4cc424f4185813a0a9c03b8823103a20040c281b1836228020c2c10b013a0d9c1538491003601cc06681bd153e2a040be818501060204035807d1396072c2af840f1bd9072e0668497091610640e5818d00ce) (ReplayFast.packedGroup 6 0x3eda08ec0b303fa28643608a1c81d32a4450a839d147d02ce4f586c113cd027600a849909161b6c03b838d019a006c03f890700a201e624580670932008426180c90e6901de03b8078810b126400d8491003e10b456e85df0ded01fe03f89e7059e290a03fc2d305aa276203cc0150856006c216805508ee18fc34180790cee021403f82a705a60b544ec88350ee501fe00a842b0036015421684770c7e1a0c03c867700fe02164f38a8d14322a5c0fe8761043a3d2203fc42b002a006c02a842d08ee1a0c03c80cd0932122c36d807f13c61b04849407f8856005400d8055085a11dc3418079054e033424c848b0db619dc31f849109de01fc50b8a1514261d84360881b158a1bdc36f90aa80ff01fc3b2834d054e2a2453d821d103620d41208ac5147e221c1e988c1013d01fe0fe86c120a101e600a89eb1542287454882d3069a1da40fe88e3165101de00a86ef002a008410b801b0e45005606684990856124404e8015044601e415380b30d72048403b81fb010a0844074807f15e2207437b88b703f209cc13887c481d303a43608a19072e043612f8a2e81d328541cb825f145501fe218842d01d21b045478a15035218fc8f4807e81d310c42168a19153e06a431f91e902f9038650c81a9153d02e631f864f0ba9021603b8121016601e400a809d019a09c412f80b880ef01dc05986b9019a0a3c03b812101661ae403c8015013a0334215801b04be0214211868700a602e4064c3e305c102162458015016601dc066825f00ce02140908079054e088c04e8499086210ac217801b092202e41b383e308320b849c7825b247a077c8c8805300e21474347827d116d02e60d290710e22022c5218a19145e0d2c1e692e905f9021603b812101661ae403c801504460274066843108560bdc195874100ca096c30c828f010a06946858d410e22543a042c48b00ce18fc0328741066a0cac217801b08320b849c781af247a35f4029851f0d1e1c44074407781661ae405c855f090602e400a855f054e103c11180cd06ce096c064863f07c60e3409080b30d72027424c8497091610c4215801b0922007c03b86190ce21a1c3bd873900a65184a63929701e622dc37b88230afa0e0c010801b003e05ac11282dd00eb13ac03a407780f20a9c05c840f0abe005409080b30d72088c04e80cd0932125c245842b0922007c12f83bb022e061403b8085009e02f408e822503f2160c45b88230ded01de00a8223019a02e41b3825b07c601e4153840f0abe02740598169252e0eec0c2801f092e097c08b80c90c7e0484218801b092210b4348805328c2531c31e913528ca03cc08683090dba04940708a8f142a28ac03b8a9281c310b436085ed1c12295a064c0b30d720a9c00a8223013a033424c801b09221e2c578881d0d1e1bdc45b8483298d02e609080b30d720a9c00a8223013a033424c8497086210bc00d849105be02e41b7825b0d1e1e7412f8053079203243aa822f0f7a1ffc0388b1c8173048405986b901720bdc1e480c9801e057c24140b9802a097c216842f054e027442180b90b9214cc24b848b159e005441d83f1086202cc35c82df0242088c066842b0036124400f83c903ba056c0e9851d00e2038481f83470ffe1d543c08259084502e6215801b085a02e41b6825928ad02e600a809d00f20a9c41d83f101661ae413f82df0446033412d834704be0a9c04e88430b72005441d83f108621fd416f812101660334217801b079202e481f82770ffe200c3aa80c90b4a51840798305061205540bd89ca82ab1ae400e871109ca2b7c18881791bb50326153809d1086048434380c90aea1e0205cc079054e027442182df024202cc00a801b092201c4a6380d3086a1a1c064857503b21b0405c412181661ae403c82a7002a088c04e80cd0932125c218842b085e006c248842d05ea0d84107812104b6097c1da82df02aa1d5418c87bd10021ffc04d83f10a6640fc1a3807103f24e54a6380d3270e1a3c54f898d14e609fc0754155813a02cc09083c10d72083c09880cd0916019c15383b505be125c00a822306c2096c17a843108561244216879d0efe20ec2c2913507e21a44064932d22ca05546ad41858042006c00f80af0d8226b20aac7110106022454685ed1b4904c6218842b1119048617a80b30d720054066848b0036083c2bb83ff051e46440b293b100ce135402980c907c62c1a064c2a7002a027441d884307e206ac2e740b3819a027424c848b01921b6c0c2813117660054153883b05be02cc1f882a70856006c248812127ee1ffc343903f28c201c2090c42b085e006c21691e508ee50da064c12104ee048409880c906c20054a9d809d054e0dbc42180cd0856006c248945300e207e40e982808193048400a8223019a09dc06441218166005411180cd02aa048412d4155a17a04c403c801506c2097c0d24121a17a2ecc09880b300f20054066848b051e019c12f8155024251b40d2cb310ae10486248801b00e2005411180cd0166027403c82a702620b7c41d83f1068e40fc401801f092e0464217801b085a14cc07083d7229a05ec0904155819a005411180b317660274153813105be006c1f794610d1e20ec42181ab09160a3c03381d30b9e055414981a4826302cc1538015044602740668499091610c4215842f003612441b383e304b6)) (q (ReplayFast.packedGroup 6 0x6c0288077019a2084419836915522a94098817f030a10640d280d100322874633894723fa3f441d48a32834b05fc153807710422a145548131092e12442d989cf037240aa0c2ca85054e01dc4108aa9026200544f580cd092e006c24883e31a2a0f9450285b3139e0b140358edc82ff2a14153807710422aa409880150036014406684970916124400f840f03aa10240ed85b302260b844da8583050505f62c4858f07b6277a0bcc2c906ae1e644e989471152097c17e89d682ef27ec41b89f2826b01dc18f8a41104220cc54e8a990eb252ac4a391fd02fe272409a8fd102ab097c51641358b12163c1ed8a70826316242ca858f139e0f6c53b40d5871a0eec105899a81670d7c24c848b00420ed418a828f06261cec8c893b1160e4fd44d9407980f207d486b40798bd217b4853407780f201dc00a80cd085610bc00d8051128204c4849801500360144a32807706c610ac216805508ee035415382df05ea126424b848b086210bc36d91e50c0602cc04e91af078220ec42187d501ee20042e741318d7201e4066842b20ea07e409880cd00f201dc00a848b0036356c03383c10fe60142098c0cd00f23b6406a82a7002a122c00d88431ab602040338ffd03ba0142092c2150261047e51c81c1134504764c181c71471035603b83b500ee005404f807706be033420c833d00320552059c49909164ebc36d409f8036014407a801880f301dc00a80cd0932122c00d807f034a0d7c03c89e7030a0f8c1da93af0db6278c12f80b313ae42f41cc811f02f901e60d28077002a01fc1af80cd0932122c21582d3058a28041da93af07c61b6c12f8a2f00f2019c0be83990112020c71481f91b5101e600a807f019a01dc1da801b023d01de00a8079034a049403b8397013e0b4c1628a2f04be280204fc01500f206940928077072e279c4eb825f030901de00a8079024a06940bd863f00ee03549d489491222226417c807f019a10c421589590352026c0fd809f0abe04d41698185019225dc0df89dd02ee42f408e931313c505de24c848b085610bc35c86db0bfe2ab43e54135802a01e403f80cd02f618fc0d2807705f2035404f801b13ce0b1450080c900a1027e09281a903f6027c09a89e7058a280414786b904be08043d58a2e826b06a40fd82d3030a0a3c35c825f04021eac4eb412593aa0b4c50c409f87520a9c20783bb013e05f206ac9e905a62a7a04fc01f092e045c153848b275225644a4809b122208942ac85830f9205dc41187a9146901e603c817b00ee0054066801b013e27ac4ea89e905f2035409a838d07420e5c0924135802a27ac15385e3019a10ac31f90710abe103c09a8ff91bda05e43d583a913ad05e64ac83510f32252448891f10f9104d600a89eb0c7e256404d82a7019a41c41a88799129224440bc882313da1ea43e481350776265a0bcc015003627840dc80510b5226e206ac17b0c7e005403b809f13d227ac4ea835105f21e644a991bf054e019416f883b108605e44ec93d3063a2c3c49883d10382071c4e989d71372265c4bb87a30b4e2ae43a7409f80f205ec31f8077019a035404f8a9f154a286c52c834d0cde074c522839d20e224fc47888c1075e0c740e089ae83a701dc04f817b00f2035452c866f15322a7c06684990922074c55386f70dbe42520e9c077013e0a9c54f88230465027e00a801b013e038c028409f82f618fc03b807903a60be4a558953237e253c444835b002a006c1208323043a076402a866f1482285c54b839d013d07660bd863f06b6033403b807901aa074c17c94ab129e2224120821904fe07644a391fd054e019400a84990922208c0f08369050219bc37b8abd019222dc0b480d3251d0a061918219085a29741ef8b0084ff05ec31f807700f203540e982f92956253c444835b130219bc163898a84fb07e477141d982f601dc03c81d305f218fca55894f11120d6c00a801b04820764107c66f00a9076610e84d083a705ec03c80d506b618fc5508a1d14b6410433781ab929e2a6c44482c682af07842104125932e275c1f0811f89860142074c1f91c3103863838e2681ab005444b40af80524d8203cc17b0c7e01dc00a80cd0932122c2188021003610b436d82170d2602bc83882a7120e03a482880d500a201e407040d5819a00549d5904d0f8627ac50e8aa501aa1d7c4aa40e98932122c36d80cd002a02bc074890681c320ec89a84f2815f02bc00a807702f61a4c0108499086210b41dd83af054e047c41d40af819a005403b817b0932122c36d863f00ce241c1c680af116203844f58a1d154a07f40d4411fa26a099a070c38d0932122c36d82a7023e047436080e0823f008410b8e2520a23edc5718497091604b408f909d159e4012057c38d0856008400d801f151e285405789590136028c530851d02ae049470e40e981d241c20d2c01513d60b4c550418585a60b344e9417d932e0b4c4d6417b885a0054215801b29ad05e632b89ea82d714044f28a970cc22a620aac01502a10486218842b0c2e0a2c3084077802a01dc04ec76f003601540288683230501de03b838d002a033424c848b00421b6c10b828f019a027400a8021042e01dc82580e9819a0e3400a849909161b6c00d805100f203a402a846300ce046c215811d20fa00bc0fc84a11dc2020480280f7247a33c47b3909d10c6) (ReplayFast.packedGroup 6 0xefc1b481db23e603c420e414d802a0354024809b029a0396218842b105a20a450c8a9f0ed60fa40fd81fd01ca2a320a6c01f0a0603040ed8369002a0efc8f9841d083e0ba4078c3e707c60cec09880d5086210b450089cb029e2a8c54081b90c7a03c482241318a06005424b801f105e04c41df81df0af2081c0aa857302de4a640a641318a06005400f816b23b604c405f833d003105ae02482350a06006c00f80c300ee014400a882f06d207842e94155802a20bc1df81df0af2081c2b981728263476c417801f076e0ee40f080be81cb1dd463240d5802a035441782a681ab012416981310cc20d6c3ae89550e060054024842b026205ac06a80850eba10c40fd8d4927ca0b4c0aa8a8903fa285a06ac4ef009204c43ae801505a610ac03280d502d60af44a789391112251c8fe835b0cc208d42188a8702f205ec0be80e514fa087436f823b16661c52072c703085a03940e5417d8e06126424886f70cde072a0bdc703086210bc21693cb0d261d543d387b715de28a44fd83d9294a44ca0bcc04902621d7400a82d306b619843ba877914f6284c0bbc1fd12a905ae40b82a6826303541194085886210b4042863481e31b8c3738a9681ab0dac00a40cd8036496203bc3bd0029012600a82a7105a20bc03b804912d902ce0be85951371012600a82a7105a20bc14a80b3002a0a9c414882f0a06122c00d8491003e09446a480cd00e24f240c481d503a20f6c06080670f6a01244cd89af12e626943af8412819b0a9c05982570812005440b8491093220b437b903f04a2103c4178503091610ac010826726661edc9fa8cf127ae11ec14788cd10e24d32059c015054e205c2488499105a1bdc12b80210166092c45b83bd0e6a2c4a059c367002a006c248818300e5027e53d8a8314261d6c1f44077802a0a9c416882f00ee103420b8407162625b203bc015054e20b44178829102e10ac00d842d00ee1054204840f29ae10b421880850c6a0a9c2818015092e10ac248809f037a02cc06680d515462a7c54b8a8d0a1a251c48b8895140240fc111932d03f2356206ad127276e429a066c7410e9a1fc49fe84828167005435c80b317662332059c3431a6e096c044828b1919027e00a8431085602763ba86d90c2101e64388ca900fa31da03bc42d086200544168817010a18d4414842b085e01dc0b581bd06ce1dd430881210c2e1f3c3f081690bf60cd420c4077802a10ac00d8491052e345403b81f90fc2106492f836702a101de3d0907a802b02cc03b80150036015415380c900a20334215817b0d1219fc5478079013a05e40bb80d4813b41d484985ed209501e603c80150036015403b817b0d1202cc33f8a8f0bae04c43b0805128ca29d44f482a70c7e1e1c06480cd0856008421781fb042e250404e8a6720ea349c849823d09ea3614442884d1ab61f041439070813b005406682c5059e280c52283e3013e2c1a03cc0b300ee005400d8055054e05fc06480cd085600844f28a99106602743448a4115123bf41678079042e07da059c077002a006c02a82a702fe032409880cd08561d6405980f106b6055483a909312c218fc33f89550bda2a220bfc42b085a19cc23b415586b6087432891ca81e302cc00a801b00aa25840668077002a006c02a82a70192424c21590750262122c010867f1b0a278c6ad8ed90bda019c040904b1f3e3ff4838923d0f864232059c15502621d6403b80150036015415380c900a2125c245842b004210bc05989e112c218fc339867f0f2a27944f1894f0bae24540bc8d8502ee03c410b894113ba15f42ad819482f3122c215801b0922022404580831c72405477a8067039e01c20bbcd850bda04d60418f1681e317c406ac0831b0a3b22064c42b085a1c8423b40b3859e0d6c0aa81310eb20a9c00a801b00a2015403b80cd02f205ec31f86730cfe52ac4a78889058a02cc53e8a7b02ee50340fe83e303f603c450940b3854e04c43ac817b0c7e52ac4a48911129e222400a801b00aa01dc33f86730e42055424b849100a251940bc88210b5a0d6c066842b058a04d410e823f02fe03240598a6f1526163c86982a3242902ce0fd82a700ee20840988015019a07f4059890701aa287a0bfc1fb13fa02cc121413582620a9c09a89fe82f30d6c0aa8783002a006c0288131054e015403b842b085a0b144f994a3063e253c5208889043a194411f8477043a519451d8a3d08c61c0c24b848b085610bc390867f147e07f450589410afa28e42ad84f5221243446b885eb2a19055609887590f06005400d805128ca0a9c02a846300ee10ac2168837103e2b8423b863f0e4219cc0aa817906b652ac4a3894f1292245c44482cf149228ec51f8a410f52175c4a1940d03fa282c4ed8a390ea2353c8328d7a82f304c43ac801502f227620aac1310eb200540aa89e513b227b44f183570f32251c4a98917237e22542b08b3b13a50556098875906b652ac4a78953111246fc120821d157a29042b0815482630a9c00a801b00aa01dc215842d13d604c44188837154a291c23b8ae106b60b3c31f867303560e7a098c015003601440bf80f713d604c452382cf01c6015423180cd092e122c2158f5f20ea06142be8583247a052c2818e1d1d9e3ec20c2c42b0a3a4d34534417f950a04c452381cd002a27ac16780cd1ff904c65428015054e))) (q (q (ReplayFast.packedGroup 6 0xf341bf88ab12ce1fec2c4858f07b629ca09cc6dd0dbe44cc520412380920054218842f003628f4541878b104a2a0416a806520e21d543db8a29071e03ce50983c5164a014204fc07b00ea012400a849900421e4c153800f0d6a21041e3816f02e6027c080809b147a2a1c36a835707a606cc3f8828f14521e9c0fd826706fe0c7c4568a7d1136252c6ca80a31426049453d40b38f6e05a43aa409f80ea05cc04d816f020201ec153809f001e01243c980150d6a210407984970daa06cc3f8828f03421e9c0fd80b3113222ac6ca8123079a0dfa091c015141202ec5928125144a275c515875d059e2c0c11c40b386ae259c4a485f3016628d41e987fb0b12163c08bc3db144d02ce45f8967002a0f341fe8401071e037408b8fd10b1e02cc5084117943e02ec53540f3802a1ad40248497149202840b781010daa06cc3f881a114421e9c1ec837f1156259c7e880e58b120f6c066409f802a01d402481a3016e0f1404f81cd1472282c3ae80a102e6026c1f481fb051e032e36a80c989de290a050c3c70029027e00a804903460f1451e8a13036e319c4e2894912a60d3c44c91bf145224c41c782d522922a040fd83c70daa0a3a03dc075009200543ab87750eda1de403d80cb054e1f743ec8173013603240e680a1013d03260648a0a8197012452281cd150501ee153807500f600543bc876d0eee01d40248a0b141e286c1ab85f312a646fc59080e513dd01ee2159015002a1f740b9809b0fb21db43ba87570092032c5228a8f069601ec1838899117e2c8450180e58ef2007c3bb87dd02e603043ec87750e821ce424b890704be08bc0d040cb813600543ec87dd0eae03261f480a183f60a3a03dc5ed205d01d602480150856007c03a81a303da0a9c03d87570eee1f743ba876d0ef24dbc3ec811112e6268c4d489af133602847a38f510bda0fa203dc0c9009201d40d181ed001e005435a82a7092e10c4217801f00f6267c4b989b701aa1f4c466875503661e9c08b8f9501ba0d544db8497085612442d689a50196163c34b90bb203213ac285903481ab125c2488791247233f42c789a480f70a9c0248075034607b4007801500f604e467d812311623e5203dc431085e1f4c03d40c9854e012403a81a303da003c00a8431085e269c064813900f7053c3aa4075802a01d403d87dd054d01ee03a804900f628f44d381c1054e03260248a3d071a0054218842b085e1f8424187d30d6a1e3c3c58a8714fa2a0c1e9835707fa23044a580a314f6184431f879a81471d6c321879880f70a9c03a8015086210bc3f084830fa61ad424b8491247201240b481e900f2062419f83450f2210ac23e8d8500f6355c22089a480f706b46c281b480eb01d400f8015092e4d4408b94af009210c4217807b0ef20d8c18b91c103661d5418a954f0036032492c81f080f70054468801f092e045c024842b018601ec4cf89a3269a0b2412f899880f70054468801f0186125c0898117009204440c4807b01ca035451c855d01463de2072ca0f0aba3de485c813d1ca103561cd907105922c54051825f13ed01ee00f80c3147a284c072839b1cfe01ec83840cd9476163c52440b3859e2c9403bc0b313d901d60248015085601d4027807701ee234445089a3133e265c167934c80ef01d402780491bb2267c4d38997059e07347fe40758042006c00f80771bb201d203bc0210036007c07b88a100eb01d44d340498932008455a8077029a005400d8049105e055c8ec841a8093053400d8ab7029a012400a80cd14be0354079841a81ab105415340cd82a2033400a80d50856006c00f842d01ee02f40288d4904a211da0a8c7ed0029053e24b801f0f6e1f4408b8dd8829b0054153882f105a10342038417102e122c06a80670092006c58985cd05b601440a7814d1d6a01f42778150829b122c06a8067002a0a9c4168817105e105c20684071626173416d814f038605320a8c497092210b45328aa3135a33a40e185ad14e6163c6fc414f80360154231849109321bf45438a8113f61b8c3f590b11855053602480d513460a9c20b8015105e205c24b801b092210b40e481b912e6265467485ad22be0ca207fc42b085e0582078c42b085e1fa206ac015085610bc00f83bf01fe053c16080f100ca03542bc820702aa15cc0a683b710ba251406040d5829e0b04078806501aa03fc00a83bf0092006c52f857b016e1fbc2b9814d23b21072078c0d5002a0124215842f01e1053e06a80ff002a0efc024842b085e107c078c82f01e2297a0a6c3bf0932125c245843109220cfc1f083e5227a068205bc0b7026103ce41680f282631ddc06340ff802a077c02480d514be15ec00a804911a2297a06ac0d5002a0124215842f01e203ce2778a6481e31ddc2bd851a81ab005441682a6818f10ac217857b0a45012602482350036031c00a80d5078a014206ac015018e476c281801f017e03cc00c40c78262140c00a80c70f6a035441683bd23a5039649189a681ab140c00f80c7018604c43da80d5009200544d68921150215740728f82818f03540248015029a03c441688171052039450c8aa3153e0bb41a680a10f0a21f44c6895306d2076c0c18a0104360f7445380c701fd03c60a68015077e007c078814f06d2076c8f9841d045a0f8458b414f809208d40a840f1809208d400d8051002a) (ReplayFast.packedGroup 6 0xe3c4d68a1902a306841e281ea8223005403a82c100ca0a9c024809f085e10c4aa787d301f649943db87a70222032403a80fb058201941538049013e10bc00a84312a9e1f4c93287a70f6e04440b08075058201941538049085e0054218954f0fa623d403a80fb058201941538049013e10bc00a84312a9e1f4c93287a70f6e04440e680a110820e441c7816b02a226b20bdca1f02f310c42168aef0ff227bc36e86df2266285a0b5c07505820194153804901f610bc00a84312a9e1f4c04f92650f4e1edc2778111802a0b0403282a70092210421784312a9e1f4c04f8a3d15022a1c51480a10222055c50986630136044c1c889a7078a0c0c4c3411382260c720abc38f1262044e85e88bd0e0e520a088c049147a0b040328015003612440d781a303820dc406889a7257e0f14682838f142503ee03a82c100ca0a9c02480150036124440886b50eea1de40ab80fb15062a045098a7b06ae07144a38953122e46fc4988a2904be01cc17589fb164245f40d781a314fa2aec23640fb82ae005403a82c100ca1ad43ba842f054e10c4024954f0fa6027c3d8919b1022073407d816b14ce29945308af5079e0f344fb825f144903ee0ab81cd002a01d416080650d6a1de421782a708620124aa787d3013e1ec48cd84970922007c08880fb0b5e044c0b994650181044e24b84910b5e0124a3281ea81f7055c0e68111092210bc03a82c100ca0a9c00a84310092553c3e9809f0f62466c07d81eb01ee16dc1f69331054a44941758227229903ee00a82c100ca1ad43bc8049092e007c0b981a1018247d407d83ed242e4cc2088c491003601c40ab801500ea0b0403286b50ef21dd421782a708620124aa787d3013e1ec48cd8811092e007c06181e90226044468289351f2a26b44d789a9133a0dd457a416b82ae073400a80750582019435a8779085e0a9c21880492a9e1f4c04f87b12336006c00f83f302d6203c91a8179018605ec08884ef135905ee00a87b107e6203c1608065009212440f682a5224a2aec17541798582019400d801f02f2073c060934302e105e630d817282d70fcc0ab801500ea0b0403286b50ef21dd421782a708620124aa787d3013e1ec48cd8811003616ac0b5817902de066c0cf941921fa118c3f58fe51be905e600f81cf031a4a320b5c589003e030c0b58111031a22820b5c9ad135e26a44d283570ca62bd419291dc82af012403d409f80920054aa788cc80eb012404f807500f7032451e407580920a9c04f954f00ea00541e3807b01e741c42158089010631e47148da9119a07e203dc01500ea0f1c02482a7013e553c0798157119a0a3c03d8a2902c313bc517407b80920a9c04f954f002a233403d80750f6e0d3c0d9926503d6165c1f6824522990436024853b05aa0432079c049054e027caa7807b035e00541e6838f02aa03cc46681578de201920aac0150eea1db43bc8a151436286416a8af481e70e3c00a8075078e027c15380490fe21ec442080f300fe0ffc16a8a1881e70a9c024809f002a01d41e387f10f6221041c783cd00f606bc079815194320f14331898d01360c0a079c38f00ea005400d84ef01e504c646880b2818f02dc059cc670f2e028e3ae8a0e81430f4c1e68a34813f005403a84310856006c1e386d5051e027c00a8075078e1b5414781fb01420a9c409882500f606bc24c80210166165c10b81b30fe2099c3d3831f0176028c5478a99154e27a410e864707a60b3ca0240a386ae04c406380a3129e053c4448a9d281a27b2063c3571526278c530814f10f902ee05d80c6814752b405189e4829f0f4c4a3895323fa46fc3fd807788020b3c03b413186ae278453d865b059e2c2a059c01500ea0f1c36a828f03f602841538813104a10c421691ed164a02cc5418a8714f6284c53e83570c86028c0d48947071e245c514889504be27ea059c015164a10c421691ed00ea0f1c36a828f03f602841538813104a01ec0d78049092e124405987b70da606cc12f919b03d616cc3ab820d0246280c54c8aa7139a0b2437385952149048e248842f092e16cc12a83570f2e251c4a991fd237e04c40918b21140d048e1ab83d30b1e048c3fe8a630dce27da098cb2113f1048e2c780ef0ffa272437389ba816706bc0918357016628545158a93071e4fb48db91488247286c5538a3106960e3c9f68101a5ce3362059c1af06ae1d6c0598a9d142e28b41c793ed217a0a6446040b38eb60d5c0d787bf0856190c2eb80a3128e253c4a4895323fa245444c91bf0bde12cc0598a091b2a026c09885b7144a3cf44be40b3884a0f3420083fd071e25c450f87af1fa21fe42c9858d27b5028615380151026209403a8049086210b45228a49078e1b5414781fb014228fc05991ed164a2904505869b2752251c4a489171152226444a8d9513e6026c12f8171144204041ec87af06fd02ce0248a3f03f60a9c00a8825148a1264010859713b206cc1ad94ad04ce253c18f8889281a2902050c015086210ac00d809f8eea17dc108867f00a901ee03a80a100f60054218842f013e0bdc059409f80ea05bc08082a7013e012400a84970342048c4128813148a28c455383cd0f5e0dfc45589670ff616241d5814d87b629d2091c00f00920a9caa7849700ea068403d809f024605bc0808015086210bc35a87550f4e13bc5218a2f1546)) (q (ReplayFast.packedGroup 6 0x45200fc2a70f1a1e4404f807500d6156400a81cd003e0d5c063895112a624348df85c309d602cc53c8a4f07a6013c03b40b3839a163c2c88a5d13a2013c1a789ed01420b3c200401f892e124491c878d0f160cfc3c8801f154e29d4089858f069e0ecca1a8cfc813f02cc04f8497092248e400f8075018201240d1806b002a1f7c245842b19f233546ba8d7f1aa607ac9fe93d7095605d4641922d19c902ce04f801500d61f443ed87e3092e10c4217875500ca003c16086f127fa03ca04fc07500d600543ed842b085e007c2bd884880eb005403587d10fb61f8c0248431085e0bd43aa8333062e01d40d1809f0af607b467c409f8f6a057467c4075892e122c1e291de80d7012400a848b00ea019c1e380b305ea1de41e280bb164a1ad40d182a700d6027c0d980a1016a264c53589ed06aa0b3c20083031182026c4a586630be62a9a05ac06b01660bd400a87790d6a122c03a8067078e0a9c04f81b3014204941e2804903462c9405a898713c228a453d82cf016e2c0c43b40b5802a122c03a8067078e02cc3bc82a700d6027c3f887a705ea1ad40d980a1024a0f1402481a3164a02ec06583550192053c5128a6113ba02d405b40cb92fa25dc1678353080222f48fe946f1fa225d42c4858f07b62612064c015091601d403383c701661de4153806b013e1fc43d382f50d6a06cc05083c50092068c5928355029e17cc06582cf016e0c0c0648a3081970054059848b00ea019c59283c713d20b0c27789e6816f0d54217842d059e100418188c1117a026c43491fd062e198c34a8fd1066215a453a406b802a02cc17a87790d6a122c03a8067078a01240d18b2501760f1c51e806b12fe28e44ec8a4914420d6405b8969129621a42f980e7148a032604d866281670124059848b00ea005403383c70192292406587ef102601ea065c049016600540658a3c81930124059806b1442282c51e80b712d2252c0728049147a0054245807500ce0f1c16180c881cb319c52240b78f5e0f643fa946f0ff603944e0406b809228f400a848b00ea019c1e384970856006c24887b7069e097c0dd8071138227cc51f81b900d63ad40a38935149216cc139827b0b2a3be479485ed1d9902ce00a848b00ea019c1e380b314260d2c15380b70586204c5418a870ebe1e5c4a38953115246fc06e8a29069e097c4e289fb036e2c8206ec38f19b102de153809f06960054245807500ce0f1c54082d5016e28a41e6838f217a1c3c9e98a830eda20443f88111150d02de153809f002a122c03a8067078e01243db834f24ca27140db81008167073400a848b00ea019c1e382a7013e02dc3d8881110261d9c3f880dd0696040408b83cd071e0ff446084ef129602cc54f4117802a0a9c409816082030054409848b00ea019c1e3801b09220dcca94834f021a4ec40a3807104e609b47a18fe706020bca06ec01502aa0f441e689bd069e282205bc1cd00ea005405b80dd0e761e9c3db80a102022aac0898121128e254c8fe91bf07fa045c1c78a1f0ff651bc2c4858f137a0f6c5084117946a1fec2c485950b1e045c4df41018246005405b80dd0f6e02843d381cd091601d403383c7058604c41a5814d021a0b541c78aa302020ff20a6c34b002a122c03383c7058602840e68431085a05ac200838f117a28bc51a91fd029a1fe2098ca1912f6054416a94808247005405b80dd0f6e02843d381cd091601d403383c7009204c4161853b02d6048c4bd89ef02a20d548ff8b20824702841a5838f024647fc0ab416b802a122c03383c70595055e5178a3515de27c20a8c17b143104c600a80dd0f6e028405b81cd1556044c09188c1129604c2090c79718ce1e6c3ad863f02422852091c3fd164227bc1c789f08233100459083d3140d044e50d81131461037605b82a7013e122c03a8067002a0f1c02492650036513c05b842b003610b4a2b40b7854e027c06e80b6813f005435c86d51766027a06ec015039a10c421687a70f6e028408c8123069603740868a2f146a100445e91fd15de1fe44f8814d8dba1b7c8998a2c824713bc50c40dd839a0d2c1c783fd117a13bc8fe8aa31fa203742c78a728233073400a848b00ea019c1e382c3024604640898a1a82331edc050874d0e8607341ab80c7128e254c8fe91bf164210041fe82cf0231048e00a848b00ea019c1e382c30f6e02843d3842f1462282451a8c67128e47f43fd85890b1e095451340b7854e073400a848b00ea019c1e38049092e006c24887f124ca1db405b8a1b154e044c518834f04be01c42d989cd140601ac2ca82c904da3b72089c34b154e0e3c9f688bd23fa3f44a378589075605344e640b78eae07341ab8797128e254c8fe91bf164202dc050840107fa0b3c08987410e7204661c789d5143e27bca37822f1379044e4eb804f09d6288a05bc357039a0054245807500ce02dc3cb8953237e2c84218842d069e097c09189bb23da44dc16789d282231e9c0ab40fb87360c7203ac0fb00ea10ac00d842d05ce0a9c39294d681f701d41608049002a125c218842f00ca0a9caa7809f0fa603ec93287a70f6e044408c8a3d15022a1c51489c50142055c0db8a1302260e440a889a68233007c24b801500ea0b0403282a70092027c21784312a9e1f4c07d92650f6e044408c84910b6613bc5218a2f13962a8c2ca90bb0506) (q (ReplayFast.packedGroup 6 0x4f4c3998589128e254c1cd8065122e46fc3118401043a087c0d781c7036e021c03f806712e6265c4ca8999192a08ba03fc01f002a15e42e7407b80d6006c1ab8021003e005440a882b14322824324807b02a21cbc3cc8953237e10040e081b713360d3c4de407b86ae10ac4b4896f129646fc3cc84010eba07040e38a0f133615344bd407580d60f4c00d80210c3a007c00a882710561ebc03d8a1900ea05e203dc357086210ac1c7893127a6230431f81bd11361dd430b81fb229101d61ab842b12d225bc4a591bf12620fec2008a190722071c324899b12f61e642a680a280370084035801f002a2054413882b153e2a9c16a86df07a601d450d801b14621ebca428930803701ac00f8015104e01d450d834b102a2a9c1e9802110562a7c36f82d50922126430e86f7086210bc00d82f70f6e097c0398a03043e01ec3aa8775151e45f448e91bf11221004040829c80f710ac21687911a7e358c6b78a75089a09b41378fe5192901d600f8015102a209c553802110562a7c36f806b05aa124424c861d0dee10c421782f50ef201d451887b7075a1d541998d3f04d2458203ac3d30f5e1fe44b791bf013a0d4c59289e8804301ac00f8015102a209c4158431085a008454f8aa715320b541e9808500fe1e9c3db8a3109da01ec52c8a1b0cf627a41a98075013b0fec2008391038e26bc1e2898e80ff007c00a882700422a643c78431085e01fc50d82f50ef21d5203fc01f002a209c0108a990f1e01ac4158a9f05aa20545538431085e01ec51882f70eaa097c010801f002a209c3ba8a8f00d620ac54f82d51532205455380490932124437e8a0302161b8c2cb82eb13d207f4829407b87a610c421689310f5e01d645e91fd291a1fe4a4b8a02804301ac00f8015102a20ac218842d06ae01d454b8aa3010a0f4c31f807b14324ea44a3894f12a622a48fe8889237e01fc01082f7066e28bc31e87af2949008600a801f1056286440a80850c7e1e3c551806b093210c421784910eaa1dd406e8a2f021a097c37e810b004101fe035801f002a20544158aa307a601243d387b70ff228bc36e8931021601fa03dc015003e20ac40a80850c7e01ac55183d30f1e0d5c0248431085e10b417a87790eaa1e9c3db87d1145e01ec4a3895323fa46fc3fc80770dba44cc29d407b88561e643ae918b14c901de1fd84010722071c4d683c5131901d6035801f002a2054415807500f601dc04e80b70176030450f89d507a6031c50a94ad15ea251c0e081b723fa266c4de8151069e1ebc50440c78036083a060c78f017602dc0358357002a10c4215842f0ebe4ea44a991bf126203043ba8065119a1d5430c87b703f625544eb40c18176027405b806b2752254c8df8931129e22243af83570042097c4eb817714550086010878f00d6007c00a88151056012424c848b086210bc248842d0dfa0bac08c863d00ca06dc10c87d3119a241c1338067069e26e44e381fd047502ee04e80b70f1e007c00a881510561264218842f0922042c33d86fd00ca1f4c035825f05b241c405d84ed141902ee1c784ed144502de16a806a813b005400f882b0092027405acb2500fd027600f8015102a01ac3c78779086210bc17a87550f6e02841ab809d128e254c8fe91bf08021e3c3bc8431085e0bd43aa87b701421e9c21681c1038e06dc05a83c513262bbc3fc949712f102d63d389b712e62654577836301a2458c4cc40b3927a276c4b9409f8092005408f83c50239027600a878f0ef210c421782f50eaa1f4403583570856006ca6187990eba462c530866f0ce2015203bc07500d60d5c00f8015102a2a7416a83d300ee285c04e84011182252c3cc875d01fe298a03dc07500d60d5c00f8015102a20ac0428a9d05aa0f4c03b8a170ef201ec4a991bf080202760e081c713560f144c5407b886210aca61879915121d743088a630fbe234203bc35727524f4c4a9839b071e46fc4d58a2d08020d3c0db89c880eb0054218842b0c7e194c330809d0de501ae00f8015104e20ac0248a43148a01ac31f86490cc21c22035c049002a007c4158a43102a29240358827148a01ec218842f013e1d543db8a2100ee25a44a587d10a1a01d204fc049003e005440a8a49104e29144158a430eea1de451f8a0b038a251c48b91fd00ee288404f8a4122fa097c4f9409f8092007c00a8827148a20ac521877914161dd451f83510ca61d5c04f807f02ee276204fc015003e20ac40a8049148629244138a450ef2282c3ba8a3f038a251c8fe807714421264248810b04be1bf203dc2f505ee282c51083510ebe01dc4b4894b057a1e6431f86490e1101de3d783d9086210b457787f9027227ca03ac8d1147101ae024801f002a2054524882b14861e3c52086df092212646658d82803f01ac024801f00f501ae024801f054e005403587d10fb628f424b8431085e124402688130eaa1e4491c80cd1ae9007e0358049002a10c4215842f054e1f8c3ed87d100ea01dc35a8755003e15ec04f80b3234e1482059c497092248e43c88cfd19de02cc05a839b01aa26da05aca1f0b1e2842059ca130736269a04fc1c1039a269a03bc06b002a1f7c241923d001d007e03587b5054e027c03a8015092e12443c88345067e1e2c3c69239003e284c52f8a8714da2a0c1a58c6701de251c4e288a9069e073c51481a7071e) (ReplayFast.packedGroup 6 0xc040f3887f0155082e037820b1b5d0866148938d0b61085ea0d825a842b08dc1808b1084270ae44899255126a4972107c4030155083604580a8831702246d7414581ee11ec0a285530316385a105c0831ab507368a692aa812703dc0ae80930a2e48cc29981cc81bf037c29c41a98352429a103c46508d243520bbc4651c7102ee0cb84172a9e02ec462950903221e7c15493ef0c5605da100cc811b5e320caa341fd88d239520fdc4a30b7655920fbc541182d07d623a951283e3544431a8cf504e21d2493581890715077e25084a31c7507660058db883ab002c78841d380163c620e7c4150f49073630485f92629072e0c588f2839312942518e5e838f057417d8348838b1c74160806504ae463448441c3870e0c320e0d10b0b76444a0dfc0371a2a15520dec2b5032633d20dcc94d1b3505360a68f20836f11a488b41b58a8203320d9c1e72189045e3598116835705b419040a5811a217c43788b5014a4c641d380e3267106a6387870b2155069e2e080a8834b00dc58684b91d3611d43028c5f24e6014c28f825901ea4de43a3928e834712e427f810e8343002c73d419f8d660a94918419b8b76423a0c2c50b014e41c42079096830743240ff417f8fbe3ddc564417d81ee54f4958417b8b763c4a0bcc7c32aba2bf20b6c4dd02d905de38f914082db153c3588110829b07e486e403f829a158c01f414d8f861b0c0a6416b84da41d2028c12300a1038638880e082c351740dd41579d8a002c8234155a0b6361476641518f8612e462f84450a06178c94d803e829f15fc838414d8f86492a09cce390c023952098c05f278904a689d949f12250496a9084cc802b005498b40df802a037a091c0151139048600a8c6c823f0054110404b802a012a08ec0151e6902c600a80b0823300549104117802a4f7a08ac0150d6d044e00a916a8223005424e4023802a008a085c69f0e2211a430f81010bce08dc2928666815302a4085807d00163ad2086d20b1f2502a60548df4821702a46fa80891ff9041e00e8ded0106368a080c4a50e1e4512054c26d015103fea16843681df1f0c07740fb8a7e22ca054c0a901e33ad40418ffc81df4944277952281cb159443280aa81ab14242b240cd8e221f0c16840a984da4c6c81180d504e609dc97a811b0972033421480a902ca4eac0688f952062033c23a900b01de039480040ef8d3e12942698925278640b42f38fec81cb3d3481e8ff101e2023418082370192247a067c015006e014c90d9281019e097467a40a98852035413b92f502360334252903101523ffc83887c3277e2494495952722e23e549d283a3297e4002054c0cd01aa09dc13990310e0e00dc02092f50236129435c902701ca4e9481480a90e4e18ec07795250f8624a4495890322e203c4079c53f0b76159a078c707207a3fc430f8469046e4c32077c707094a3fac85d900f278614fc30f8925152a4ed2054d3a50e0e09dc97a811b097211d474d85e320161f0c16880a90a7e4412072c42925ea12947ca816d00be0664231847501ca150485993db0f863faa072c7071fde40dc30f82370bce199c29293c281bb118c36340d5819a1ae40fc901481a3005425e84df0a8a098493040cd84f640ba065c02f1585032642f887b2609031e9438050818309dc08740bb8a8a4f4205cc143255102de3e184a50d9211fc4934091802a024401140b5844e19c48dc40b380163bd2056c49b1145027e13b90710f8604ec25c8f75013e42142e080a9021e4292054c4af0e0e4f0c49585b522e223b42b5859d09e1028e3e18ad4814304a4431409f8b82178c68b85032272118c257847508e24284842870f0bce13c482788e7050e23e401f9070813b020476e4085a0f207e476e407f810636ba001c0ad000602a203dc3610426510203bc089010e212c7fc4075802a08ac118802280d715141fa404980fa3b5a021c043268e136c148846f08c100862078842803f1194722401b8eb603aa00ac2a7002a007c4158827004201d43bc809d00920bd4035801b06ae124424c88150c3a1bdc2188425085e01ec1e9807f07f610041c681c1038e02cc04f875d0f32251c4a791fd127201dc36f87f90ffa1c543d387af0f5a139427380870eaa041c64a86b90fe24eac6754077880201dc042409d8c3a10c4215863f0a0206f4109861680ff22f48fe88c1129601ac1e9801b06ae008400a801f10561e64397875d0ff21b7c078404980ea005400f882b009202d203dc07500d6006c1ab801f002a20544158aa305aa01ec03f8953237e10040e081c7136e0f144c9407f8036008400f8015102a20ac551864900d60d5c3cc875d01fe29aa03dc01500d6007c40a83cf0142097c503407580360084035801f002a205441580751546287c32482d52752254c8df8931146a01ec1e889d1069e26dc0e080fa80f74ea44a991bf126228d41ab93d308020e6c0db89b7069e274203ac015003e20ac0358075021a1ebc1e9801b05aa28641c7837b165622b203ac06b07a6006c1ab8021002a007c415807500f601fc4b4896f129646fc9d484010c9202160428a2e80ff01ac1e9801b06ae008400f8015105610ac216807f145e021420088c1129602e49d44085838206dc4d6834f139501fe00d806b07a60d5c00a801f1056124424c88150042187437b848b0dbe19243fc87fd2752))))) (q (q (q (ReplayFast.packedGroup 6 0x1f9c4b2407580ea033407282e101bd0396066820d013a01d406681c104e64bd47248d7909fe046c85e8083036e11d40d28c5f1e423b447468ea70a06128c2dd853f00560c0404680e4836f43d488480831e2e14fc2dd8e4925ea046c27f90bd036e131c98d912703e22da42f188e710f6445c7bd81e720c5070603a80df8112395a066c211045601d603a82e5019a48f410640cd85ca083403a80df08ea027497a81a50236057c0418f110a7e033477441b38b76065206fc2e5041a01d4172809d04e6129438884c725ea39240af82f508c6070427888e710f6020c0d980df1e3e3b2c7438eeb036a079a06fc711098e129427888e7240e23e406f8ee8836709cc72482f508c61c4426384a5038213c4473887b240e4bd40af811b034608040d9905d0bce441a0d9d3c3223e3e040d9906684031c4426384a509e2239c90388f90a7e037c0f885e3278642fa0e0c5bb04024174883810b010607040d18f1084531ce411442e5842201d2170d193041908062dd90ee83e344e468b850308c622ca0dacecb0bce3c7a06fd0570ac605e203ac075041a0b9403ac0df053a01d404481bd006e49545868e451906382c72c810b1caa11d42aa40df813a01d4044808301be0b840da87111c8a396c6d782011caa394472c861f0b9607c462942e183ea36ba0dac53f0106037c3888e451b5e080472a842903fa396430f82a703e22a5206fc4a50e22131c7228daf0402396421481f50d3e395430f81f303e2037c54a8c4d0b16163c46d89330dd101d6182847100ea18a498f82e109120fe496381b4860b181c17b41cf839e20e2181c5bf1be90bf65b4927d01e50bee01e84fb09ee2c7c01142558b96058c20780211596189a116c4890f7508ae7ba94528133026408f4205a6620f22061ccbf040a030a047c5390662023a03ac471007a4be4244845b245632fc03a822d09ee08ac223422d84aa08b2051c5e701450bd625c8c5f26564c22010c5cb0fc60082075c75d01d508ae39f939680e700dca1b8072842312e43dd932325a608ac14d4199806e44e40cc927300a6486c108834122ad08ae108822a859f46e405a845482d305a49c54205a34202f2008d1552732004449440cf88ea00dc0cc80ce82ab4ed4363410f8a120ab499d409da11e027410280890106043c167815521c607e47944155894a1c4491e82f51e4e3be478e85e508d60be40aa82872176415c49488cb086e4cec2818e8902b205f217cc46b0e22548c3e1827721750bd691e81f928c6436c7e3827321c200dc388842305ea2a2c859925521c9043e88880831e26027410282f909fe443c7ba8273021e444c82f810b21e10be60448e5285ef11c401e895b179632fc8fd930f08b61e3c2448495088a110c2ec860f074a460499784fb0eaa3db49178341071203dc04c42f58bce179482d42e7807a11c498f939b19c247ea0dad1a1088d027604e908e813f48f484c90a31c9213fc92484751ec642ec827810d18be1f0c180861523362f0a04ec09d013e06d40448083247a0b3a0dac09f013a02248c98e52813f027404f81b505ea438c0fc82e685eb0694173c0831e5106d60da80831e2506d60da81f921a506d604f809d034a06d2002d057110600120dac4b925ea33c423a811b02be42ec0418f1d036a3a8a0d2ce490349027e04f808901060b3e71e81f91b65027e04e84750112020c2418c8b1b6606f42aa409d859e081404e900101023b741778084813b400404e90992002428c034809f01090816173808b04090bbe23a9283019d0b9e0fc82e701164062176c47312ad0b9e7ba820c85c33a6c314829b0f750b3e170810703f20b3c80c42e185c20b967ba810685c30b3c054410f8972043a16ec4b71c66535216dc4b726460a6ca3d42d9820e3dd405480870116389a16ac07d1cb10b4e169808700fa002c75e42d39bfe02040ec42cf810e022c71042cd81063af2164c27b1c4d0b1e0448e44858b022471c42c388ca420206ac13f1b1245cc06a429d811201fa0d4d3b70351035625480d4817312bc05c40a1805a028202fc05f053907de25781f6838b11d40e242bf806e4c8208ec11d2a8d0af638f86f88393129c0e442b9889602a215ac02f19c5028e25780a2855b12bc45742a78e0e0faa151c21b25ad0a76213892c853710fc45242999fe6302a0d6c1dd00b1005600a81ac852b06440f542939bc6049c6e5405789b200f41308047229a015a141c3a30b7e541a12ec25d17b22ef41cb8c0c850341dc0a18e1884ff0f0c57b8afb07262be2133c03d09b21bb48bf846084c31e44a6c425f84be2f3c5fc425f84be0e741cb8bd684bf2ed41c98bba820f041c00e808b06f909765db8bd5071e3002122c25523f5090e1f983ef0df9077e25381de8277022c09d907081e7128c07940d3810e02a2038c0d300e109068398601210d01c64778070847f022c0438e1a84374c6c10d422b8c5208aa11ec511099908ee04080a88473020c741423388d64242118c0831ded083e180813d041d08be8d0822d8a6a542c7b6422b88e24c7c969804722ad01260248dad0106386a024c0890091034e01b8d150662034c12d92fa844b0ab440284071749088629f81411165087e36d87bf03f504ae095821c843709bc10d407b81ee48cc28b815d22b601ec062421d8bd202be25680ae843709ec10540ab8056) (ReplayFast.packedGroup 6 0x16eca6940458b961f7c7bb803701ee524c929815d234e046423b93030d560794204841509b613f41d2804480ef00dc07b949324a6046423b8cf709b64d1c4b28d150446063ca039225230e45bc06280c3203a44bc23040578fbe12ec21c80ad015d00760a5818900ae03f40f24009803a0024849401d8012027400e8077023a04a410880a901023b64054816527560bbc0cc846321221c3c22788e710de3d7c9d38fb08253027408e801d00ee002410881290152033c0cc846309d24244387844f11ce23e42de908c8253182c054411d801204740944137a4aa41fa094c00900ee182c7fe40ef815202045964077803a002403b923d211901de04e8009212e007403b82110a7e13fc83887c325ea046c05185bb094a159c8b888eb16d2156407781a503464eda077c53f09fe41c43e192f50236028c2dd84a50ace45c44758b690e1e23fc2da8e490ab212e4032909108ea3a6c3028c5f0bc6147c11486150d9613e42aa87670d3a04442048c1d09c606b440286851075028e23184ed05a101de04e8009003a09dc03b8273247a423483880ef247a1294263853f0b761f0c09484730146035402e851d269a292c6098c11090e058435d8c0e82531f0c094907b208e1c3c2f38dcf16d104a63e1904b21221c3ca9140efa47a118c06a934d01be4e7c314908d20e21f0c0fd88ff11f616d446580ef029e41fa077c8dd2095037e119907480ef48f48468077009241c484b80df20e21f0c91e80652322056407b80d50912123c23b817d2642140c21d8017007600e40fd830b244a0d1c47f81e30b6a090c9df909481bf41d40e08f5e81ab056407b86bc80ef012403b9070814741c491e84c700ca16ec0728d211daa028c9a68f5b03ce06c41104077a47a423483a87c30b7614fc0e0904b1ebe00bc0778137025e140c23d8fb080930b0c83a4021a3d611a42359072803b002470e801d0012019403b810701a6136c2388168803b02740049097003a3874207806500921f8c2e581630c4e008416f883f0ee202e403e91a704aa330c0f485210f3e0fcc3a58347101e0aec76c40b9881e1f8c16f80b88093012406a8f751ab5035602480d51ab6423429f85bb01be11d498d805b094a42047af9095027e1a7c383815481bf01f402d85bb0a7e4c6c8408103212a10a410082a680e700dc58c807300aa50dc8ac84e119ea0cec0eb918681ab356c846853f2926118c20780f702b607b42dc805b210210a415395148093103c252804901be03540fc896503123d6c0ba922d1f59035603e91651db639f429f85bb01a9037e01e80f702b649642398d5b03f203340a4907720f6411c2118fad0e1e179c0968b3c8093037c024811d83f241d2024c07d22ca012476d86e51cf9037e2078065270a356c0fc94df2926063c0c98d21252e11da05cc5cb02c62b3412a401d8012425c04e80df003a02e4094811d0152021c70e412980ee386208ec4b50f760b9c070c29b264502e600e85cb20ea12d405c8471007a1eec991931f0a1e091414d40b99c3a01946ad8037051e525484084a5085234b4568811d00ae3d7c84a8fb10d3e2c6a03ac78f08bd007603a801d1c3237b48388e1f0b7a23dc470853f0506131c08380371eea386c09482d901c22e842e78a7e803b007404380771eea02a203ace1d00ea41c40db80b903ea0a3a05cc4a5050241dc29f87c30b7602e425889011eb6216407b84cd057e411a0dbc07d094a3b5476d84750a7e1f0c2dd8143017212c44808e7d10b203dc26688791d8101d670e907100ea00dc0db8f7503ee1c3c100807121190806234908083ef016c84d9087028610a446b931b215106de25284c720ee41ec29f87c30b761c3c05c84b122e23d6c475925908c613c203ac07d1db63b7c29f87c30b761c3c25880751cfa118c2349259007a0122072c1f91db1037e00481f91ab501d676d8da700e31f0c0a182fc8013002413980e480af052c2a58189012a4a3c67a4011849e015a004c011001201d406f803701ca48f49d5800f0082022c67980a909b60bb403840df8022002403a80df247a022c0418eb281bf004403a91648023020c06f800903f2022c91e8eb4801301d4004801121ad028ea6f9191158e54fa008c1f9026a002603a801121a20394139809d002201d400480a30116020c05482ed1d65028e2dd87110846022c14c81b68013020c0088075013a0394004804305da3bd2021c2770b761c4477a803728c64c6c0de81190086353410090ad1f86155434f812f08c602da021c5bb0e2210a40218b6911ce239447c920703ee4aeca938fba8087118c6a98554801314fc2dd8711098e09dc0048ef528c64c6c4b2895702ea118c5b488e711da239447c893711c207dc2cd8527008500262dd8711041a518c98d800920b2432c85680a31f85002629f85bb0e22081c5b488e711ca23e490388d303ee002495d93c3296e1afa0fbcfc903ee42d2106c4230e223bcc2b7820708ee308a100d0cd26363bca008c0e504e600440fc819483e317b434f92e28023039404e853f03f2109c03a8253098e07c410092890c5208d40418ec91e3200bc2f68010840307e4388808328963b24235952304ee1f0c77441f184ee07c40418ee883e31c443e1808315ca548c76441e7a8c609dc10941c1961223f499d41b78b9e313a072c075058a037e0fc829c819b)) (q (ReplayFast.packedGroup 6 0x32a055d23d1ab5029e91e818a814b09ec0c540a383fa391204ec4a5016e11fc242937309e1025e26584c71b65024e0b184b50886143c4ae85f5159a4af42aa87d703c20e02047c03d08c6554492c86291d923c4474281f11e3101ce7638f051dce3a0c2f6807280ef09dc7754045806e04da016c4a5098a119490494c4803712ac6d089188033006c9b58019212e00760418f1a8033006c9b5802d1db2027413d802d013a006400d827326d6025c97a84ff0972084491e801d1e2e3c0c78a8ec902163c6200ec5c9003900b604e827b013a020c91e80452119007626e8803003a1acc159802d0ded01160419093013a09cc022405f814608042a08fb4808b027400c92f50422006c04184ff20e2128c04b811b1c9235e491e936b05ea118c3e1805d0b924204a258f5f1f62412c0198541060200ac26780a5212a235406c401980364dac00c8f1b0032020c84b4019813a09ec00d85c926d6017c00c8ef5008a2f2c01e84d708e64a2422e8261011d011604e805f247a094c00d936b297a02742e4804500ee48f4053401980be027491e801b00ee14749b5809301be118c00c8ef504a6029e78880a19d3e3a1405080a7081e3ba2049c05f013a48f400d80770b924dac022847701723b6428e82531dea3c4408c87131fae304202fc01b0b92017c5e5803d09ae098404980aa811f023c2aa40ab810641d404e923d0106017c846809d247a006c03b934d01be118c28e936b024e06a436e80ab0e1e424a093d09328963d7c2f2810f187a41c4143842281bf00f426b82611796172492b805300aa03f407a822704b6093c912880727f1017e04e923d003601dc12985c9008a049c04180df269a017c83a40eb91a6036202fc4cb0b9204a446a80d9211a03ac8498fb11ebe1a7c02f412991922e3c7af41278106012208ec1270942047474e8f051d06142c77341278e1a1c4c796411d823a3c7c79180cb1d95047608c811d01963a5473d850b1d8504767548e8f01423bc208ccea51d160284053840f1dd902e610380b881d73da40c28fb881bf41cc8418faf1eba0284053840f20e1036622992f308a102e6779846b1e11027604e801b26d6356a055d0950c52424204ec01b26d60a7204dc5c9247a051c678818d05c607a440b809a80ef172472480f702b207b4207807681371474951409789fe12e472485c9247a11d474d8c5f0ef608a430a851f23361d4c2aa833d06761024497409388e64a242aa9257011f201c20486791081006601e84d704c22f2c2e4814719e215440c68d6b012e4f3c04a81e905c600649128801102e2074139808f084611cc963408f8f021d543188d02808b051c6788551031a011491f40778b92464407b93cd02b21a9c06a8489091a123c91d81ed03ca491c20a8191068e4bec95a92970446089c23b84610b56357c9b693f510721ceca0540738a120ab448c4063907e210c49a8efd04b9015e07b931e808b03649e0402d8c721cf43a49269039e499200ec1b903a206aa00dc00904f6002410d802d05b6002402b802d0036387435c8bb3010618046418e5b1caa36bc04985cb0fbe02e400e8dcb05ba38b46f185030d52049c04693410bc618340558e0a8037015c70e80571ca6006c02b8009043600b472c8e450436180425b80770c0207f43868e551ca2187c2518b6918522a5447388ed11ca52ec47c88470d3a018c13a87171c16178c11b8afe8037015c7298009005a011407b80570436180472a8e5900363912031c4b70a0610fc10f401b8e26020c30f8469013639446d78b6924a623b411a9189108e2bfc3348c4d00362ac202bc02d0012180410d86b91766015c04490970b961f7c7bb82dd0a2e143c28a86a9268210fc30685f927424a7c574811300e60b6c2714057801200b4300821b0112015c047908f21220804253908d013a3d7c09f88e7004a214403140578112423c004802d043603dc02b8089210200240168089043603dc02b860121220804022809b094e4254385861f211a356c04e853f0b76494c98e88e711da08d48c48fb111f2211c3348c4d156204b4075856480e72c640ed8072811f12dc30084710f764c8c30482fb0a3d01de91b86352656112202bc4b70c0211c43dd93231eda4c9401e85130bf244bc22f856d068208ba022d4b9266a023a016c0571c3a011402b800900ee38e425086b91766046425d8c831cb6372c06f85cb0fbe00b408d8163029638b46f1808d0d5a09d49a08e0b0bc61c14180857d0a064ca421e41198d722ecc0ae80df99062b2472d407780ae38e402b8e5303be015c004821b1cce1ae45d9804500ee01fc05780c5803e02b67288e591b9616ec99d870d241101de35c8bb301ee01fc05782bf011e03dc9298259006e320c062404580ae387402b8e3900ae002410d80ad00ee4a142508e5b1caa011412a8dcb1c5a09d4061c2151c1501de72992851cb6395472880770e262da4a1f8dca815b01fc02bc00900de02b4044909720ea1ae45d980af0092030c2e5817f0236015a061c0c3211d03165638c8881871ae45d980af006e34b484690810dca3d7c07b91a324a502be01b847319ee54e2056c06f001202b4044909720ea0954838821b008a037c2e584bb0fbe3244a3c8056815b01bc004821b0112425c03b90750053423c014934d01be507446588e9094e0276848908d212a) (q (ReplayFast.packedGroup 6 0x11c401e91fb09b214c403592470021001604180a70032004c002801d0c021ca40418475009a062c97a8e49249244e462f810d0d02181433e82290c2a06b402c85550fe2076c41e880707da01dc0d98f12803b0064002871b0039001600c80050e4e020c05240298a2e533a002c08900d20064381821b0026020c14e8f171dd2392478a8f111d0a09cc0028ec88043216c469845308a2187429382190545004e0099075015a09ec056821b00864dac0098019009a008402480cd015e026c0968028809302b4009801900920084056821b00864dac0098477292602fc014c0291c3902fe05680430512026a010c0131c3a006402180ad0436008402680af01be03149b580d909b65084066801320e200a405f84bb0fbe172c06140c5809a02bc9a380cd29be04b411185cb26e2469a010c0210026006402480ac8043004c70e80ad0436010c9b5801308ee524c7af80210032037c838802909761f7c2e58275018704f49b580c50942030c82540c5a142087482740c3827a324410e84391f6a124c94e922c817f3d947aa812b1e6d02b60218d850159010e02180ad802641d2021c0ad0026006402180498e42425a021c04304ee010c91e80ad002600640269071009200f49cf862908e64a24029925920961ca4086824b0cea1a0407a934d0a3a4c3c3c8856d244a1cfc3a590930fe217b45e38c3f073a3022024c013008648f400c8703009202fc06182732095030e061909f20ca4272061d0712a82424a05fc013015a006405cc71b212d02b60099075015a09ec021c01300863872056c0ad0086004c13b8e1c815b010c00980ad247a3872056c0b904e6004c8498013015a423205ec30108ee04345df40ad80321c0c00980ad20e2550482540b9802641c400c87270942010c06f8703035e31d46388da71c4638942608e1f00ba132c23585e50f86043c6e180f72a82380c0a28ddb08f2150442280ff0d421a8c283850511be21344b4886701ce0bf436e8e210fee200c0b68ab303762aba056c013046501ce2648ee28087351c009c04300e600dca4a80ad002648f400c804d037a022463f80b92a260afc128867301ea012c94791a48173010c039803724aa006413a8726815b010c039827503f1028601e9257261e17449604011807a136413080108137006406f87e3081e189c0b185cb009a4dac8d381ed27d203f4a2f82af26d2081441e4073802648f400c804d008600dc9b59255037a02240398cf7268e02bc26d82b101be1c9c089932d229a172c3ef82790a92105440791a7107a0dbc02c84631c7212846e58e551c1608547164073808601cc0448013247a38e400c81f90e42023e91e8e5a80e7010c01b925500321c9c13c8013011248f471c80190e06004c91e8043006e4954044924f0942023c23b949300e6030c72a408f9c6238ac71a80cb1c0901ce0948dd4806b150c214802702ce48b428c8b1b10ae213c429818106ee1a94440884711a6218401a936309ea083a034d23d00fd019e02c937b1171010e009923d0539004e03390d1015a09ec00c806721ae004c9b5803700d202b402692550e4e0bb4a27804301fa03d49bc8d57251d019e0568baf002702b413d809b010602b4039803d0032013438180130c5211cc9cf9289289e1ca411a824b0cea03d492b930f0912135c3c8856d197e019c912873f0e9604840af81dd07ae1fc40f7826301420534765808f287502860bd807784be3ba2009c019015a01cc041955104a600f4381827704e6028478f814d1d963bac03b8237267a446ca8681192a463a1c463801303de12141d08397229602440848ea081433c5caa88ee92a823b22039c0730137020c77a4073815a09ec0ca80ad04e602e405680190e06020c05e94bd01363c2c13b807281371c0c13b81371e2e128499d88cb11d22da405f80a11dd2026c78940bf9da6550486040bd8e0603dc0ac944f002e02fc05e80c501aa12042628ec72a1a3c2a06ac15901ee09dc28184a126ba0d7c0f685b909e2239c47c9207119250740178ed102f23b0a062c46304ee035205cc0b9046202b413d80ad04e602e405680c50c9a006486b870301063bec762800504ee3b9205cc01901be02b405c90fb027e086c25f932705160a348c8811c827f02b413980ad018a02e487d813f010601de25080ad0ade3c7c7658237056a0c0403b413f81063a1a05cc01901be02b409f821b097e4c9c145828d2322047404180b8823b020c08e413f8032037c05687030e4e0314139924d094204fc6b58083014104fe13b813f028e020c0398f0a828f1194041933b119623a45b48f271e520be4766413f847204de23280831cfe3a34aa08e7a818b03dc0ac847700a60354988805900760a1c10b40ad858a0a740fc821b26d6077c00c804d0112399c06280af01b202b4096c965031e00dc26d9421009a02bc9a38cf726d603dca6f8223272a04b49f08460825b1ab431b85570dae0442062c29d26d607e410d80891cce077c00c812d02161c840628e68825b0a749b581f90436022473381df249e11dca4980ad815a394a094cdd11b92032c6e041279056510a002c301046e179c00241198bda0ad2085c03701ee513a06fc72d04361caa06cc1f90436118c926934710e6323c4b282b126a500d630f86690cce4d8c967875b0a52003401a873703fe0bfc45340cb88ce) (ReplayFast.packedGroup 6 0x400580050152005c043808b002204ec0d380371c4a1c1c01287270412010430f80210c762d140f9816f012205ca00bc00f0002002c00280a9047e09ec007800100160014054823f0866003c000800b002e004400281a7094602a497a811b011641c4844869f00510046007800100160014054808b010e00441468e1c8023000400580050022010413b82710043003c000800b000a02a4043808b085213240d384a3006e389434f8707004a1c9c31d91590412118c30f94d318a6239c2e78131004100960058005161a00dc23a805500a605a424484df1d36110c2e780b50d0233a46248c1b089a314a010d3a51bb5004600780010016001405480870021005e386870700424222008c00f0002002c13b800529da02a2000c0011e2201f40008017002209b4728400d9dda4df48304001801a00441378000801b0004006827b020d0086386870b0481005e007823a801b003c0548087001e00040548081050a36ba000c001001e0084054801103a6003c054801100fa102a000c001001e00840548f17002201f4003c26d1cad00060078021015200441368017001e0084054801100fe001c0128daf1e2a3ba423487c3001a00043f293be804b0b0413484752ab236bc165800d004e00d2003cdad1dce016c3e1800d0286001c01293bf11ae3a0c4928f07279a549c74e4017801e0084054801104da010c03e800f004202a4008807f002e00cc72a8e2d296e47e42bf401780fa1c1c13484752ab2043400b84eb1cb6382c7168dcb0e4a0aaa00bd4c9002e11d4aac915d0852017415b8e2d1b96320c0a085550056072c6f1407f801e0084054826b0021010e007802101520044136807d001e3912010c4a3001e06bc2e0807f0116041c04092f500863b847718ed702361a7c383842901320a5c2348021016e239c17981310125026634f81af020e12e497a80810116170425184751d3605442f182f32166024e0a98e96811b09b4169407f84da01260438b34801f003c238803d00ae0044a6482b725aa4964969833d06760124997912f2656111a007c471001e4c7c03b92c7053608b203bc03d08e24c02007cf75001e00f423884d700ee116c2988107263e5324963921b24ee02c422340799eea0844083407788e200f426b845b0a5e48ac02b84b92272317c2ec877b022a1d5203ace510b76394a039c71d049101be34f93b3278501ae26584c7010901a62e38e4d0176393a001c30127864bdc001405f9ca653446f140578f2201d2014c029016d013638180088087132c0394035804a0682015c69f0e0e1504a9380dd054d00a62318150804311a4a69401d804e067408040198e924c2a006c7071f450016009800d003218040268005002212d423a895d0c0a17d433e801d0e524c6c340844310d613fc03c8059055e024a00ec40f0fc62b3c2e5883d0f1a4a7a008c013000a13fc0088e1d0022004c006800509fe006400e807e8023003400c80130022007623a804d006e0082008c00509fe01ba006c00504f2004c002800d09fe387400c87272636004c00284ff00fe003600c800d0e4e09e4002400da63602246a34005802600640028037003a12d4006847513623a6a006c013003a12d40028f7500321c0c06f85cb0052004439387df192200348389081247a38749b5908f04ea129c7af8025027a00dc0218463212242546958d2720963ec418084cd006a0234429823510c2031a006c01d247a015c00e801901be004c0088727000a09d491e8f75058e4dac91e80891ca648f42e580290112035c72a8e59096a1f7c6488293009a1c0c0448c831c16378c11b802b060202342a180c91126235402f94b702ea00340c1810480bf06f467a829105620b5c8a69336808700dc58c805515b2456407a850f013100a62e580f702ba049c014401d800a00dc0098019009a007423a8021821601543408e9b088e122411481be803b00149b580131eea006438180110e4e243c021801d0042118c13d908d20e23d7c847814109462da402f88e70a06214499a8e1d099a412a00ed08d2926118c98e8e4926d6007202fc5bb01f5007684784790039010e00c80110e4e09ec00980051eea4dac00c80110e4e243c021802108c6015c38180891cb2394413a80891ca6022402f81411b95017e5b488ed108e14fc2dd84331166140c38b85e30272391457f82371c15010e00980051eea4dac008890f00321c9c0218057811238b2021c0891ca24c740448043025e378a021d49308c602249b58e53003b1c0c2dd853f003a22ca010c4b7006e2c6402a844508864cfc8ab86090762047a00ec5030da21c5a008d31b000b001400880130c0218a400e40118026001400c801105b61c9a008c01901be004c002804d0436015c0088042800b00140558021000a41c40098019009a017c30084750e5201a497a8d791c92492489c8c5f021a181433e86810452185402c81ad0aaa1fc40ed883d2a52201c12f84eb013e16ec846405f80420064393827b00d10086010923d00d1008600280190172086c00290710026006438180df00d24bd46bc811b2126086c03588030b9242343e1908100be424476c86b304e600848258925158101ae849908d0f86017c0cd809c80d300146ad404988e200f4915930f0ba208b2021c211051d007600980190e4e4b4c33a868124561224991401185ee)))) (q (q (ReplayFast.packedGroup 6 0x2ec7218dbb22da231c46986eb08a5005691e80010026067c004400f8002004c007826d1cc1003e0008013247a171c72081d9192a39347368e131cea45b420b9543118e0a4442d944502ea0a7c15081eb00960732006c0a900ca003c006401181d6231a007c00f00220004009819f1cc5003e0008013247a171c00780150e3a02ec047401d800238e200ac0010026067c737400f8002004c31f842304d6000c2f3863f0002004c2a284dd0b8e48e40e3923d26d600c4007802f249e036ca9188cf118e1efc44088d30a5636ec6eb8d251c9e07bc22882a5248a149c95985ad286620241c5400f8002004c31f923d0062000c2f3854509ba171c91c81c71c6e371c23480bc801b02a4006800f002300041368012801f000471d8e611c8e38342329064801b000c000923d26d6003471b8011003e4192006c001247a05dc71c923d20ca3962001d23d1c150006001800500f2000c00280a90116000498d800d00063b62006c0810006001403c80a88007000c1608001043600a4076400384d6003c0138001002a18a400184a7001609a4014800c801f00a43878027002a003c00184a7001609a400e80871d621f0c75685e72a4208f200ec0010436005426c922b0c5e18a41349267091a0a94359800f08e200f402b91fb0006018415b92d524b24c7c969810d080a00740128020801f0004314803d08e2086c8a8800e804f00a400a8001043618a4134800f03a9005601380030016000400a80291e12071406940158006009c1348015094e002c38780291dce3b1c0a187c30bce0492013c0150006021c0548001038a000c03e84a7001609a4013800d9dda00340a187c310aa45c40798f27033e3cba013c4690e1e000c03e800105820b2c00580711e26067c78d40158006034c1608001038a00a4081870f005200040e282b7001609a400a80271e0a32dc0da846900564b5438f833b057a46e46114027802a00041348029038a0adc10d84b512ba4c24167874525aa0af40154015805200041528003094e00ac972804f03aa0a949728235033e105c38f800b04d2071403d85cb1e8208940f5811b029605d400a81ef0066009c2f38203228e51a2019c1a11d9a48b474a402b80163c6a014c07d000709ac13680030033002c59b4003856e00649698bc90002086c0e2847106f200f402b931f008e453496180f505521364915862f24ce12340128003003a10144859259285647ec010c02111e900969628385289900860b888a1197609fc1318120803b46743f7819f00ed00661368e4504da09a4000821b038a028c00c8e57000601d4000821b039213140e282c11ca20b2c72a8e0b0f861c3c2c040198002005e0cf8e5a80131c3c737400384d2000410d80030c52003a001c26b056e0004001847504ae1c748c684b51d36181422185f525060714a64915d00b200e409186af065a0dc41b486990dea01ca001c0030152002c1368b34800701ec012923d01460b04000821b1cae0b2c72a8dcb1c161c3c18080090006396a004d23d1c160b04165807b1b960c04000821b1cae395438785e7004a12d42dc8e5b0e3e2f445e08225087e0a9403693d70afa00649c940038e3e172c5e640018002005c00482db0002000c00280a901160b22004c0010011005e002807901a500060008003011900060008003247a0b540e940119e1a01f47264003800609ec008801704de000e00180098002004400b8005003a0bbc068872700110076225800501dd005e22580168007004422580010016000c0b2801d049a456c014401d8002000c90e84630a2e48cc00881652506002c214844b003a03dc03d82f1030e17f431384e30b720c3c30985db27fe14f478d805d00fa0a9c739401d889602a40438020800709b4134826b000600ac005807d00663c5c03e82c102061a7c03e84a700160b0400e82cb027a3a12019c00b2acd00ae001800b002236bc7058e570d3e395419c88d5240e0402012d35b06361454336400384d60adc00580110896000425a847504ae3a6ca64915d088601642f1803b0a06143c071802b010e01f40548025195632f464e813d0006328a015c00b096a3a6c2f184750886140c12b805901c600ac28794c90076457415b8c83004b181423a92bd004a0732015c2b9061234140408b9f0266000c6d24029809202a2010c44b00162cd405440118042004416d827b005100460108001002200ac01a8727006603440044035800a033c019c00501520b842e2402b80420044014c005047e02a2010c011004202a4000800b005201f47814029a47a3912012c2a103850086008800b0102021c1368dac8023000425a80e10f75003e25a92f880030044007800100160014054808b2119004600780010016001405480110042022c04382c8804300440078001001600140548b0d011642ac69f8021276e013423a84df2715008600880010016003c00280a90042022c855802520e21f0c0438e2725ea046c0d380cf013a11a4854402580220004005800f000a02a4045808704ee389a010c011001e000400580050152022c8454011801e0004008827b0016005e00280a9010e022c70e4011801e000400580050152022c00b8011019e06a2008c001001600140088017001e02a404590710992069c2518037008209cc067915908c613c447388f9240e00fc8494017801e) (ReplayFast.packedGroup 5 0x3d6c7328fac803700040ab8d851d81005600284a5000202a431482ed1d5e3acc7568eb91d7a109c34f9213124a534400a4019801e020400bc0830021003e136800d803a3614105801d1b0a36bc0408df50006394c0068269003a36146d78e510a7e00740048e0b0bda01740018d85012e109c252806f001d0036134800900060074705800d001f39649788e5a801b17b464182c100ca109c252869f20ca4f0c00f892500be11cc95580f504ae052c03380a107ee18b40e6400980123614006826d002e0024006826d001d00569d58f94801b00246c2820b04d200246c2829d001236140018097094a4a1400680750032232c474801b09e1003600a800900ca361410580091b0a000c04b800d00371c3c72a400da50a003459a801a801b003413588f48037129418195191bd5003694284a5001a13c447388c9003345b4705400d871a4a142dc800d1906382c72d90652a46105c72c87bf00c60894152806d0296025487e82ea802b000c729400d9c16396c832871f1cb1002600482c100190026004801c801f07e400a400d81160032001c003001e07e400a80178116182c00ac00501e100460028ffc801f000c006808b000241d2006c001000a4052004c00102d5000e136826b0032005c00e800304d20b04728800908c64a1427682cb2ab2396470587c31b961a7c2f6801a801339648328e0a8007000c00684bd022d000e0018009001a003c00881f9002a022c1664015a00e020413e40118002407c045907e801f09cc00781f9097a15149d58165002200f426b811124ea09940118cbb07f2118431b912f065e0142008c0010152022c0408ed71d8214b4832400f8002003c7fc808301a23aca007c001011602040688ed4801b000c004800d03f2041a006c0011be20004083808b01d10026136801900070004009800d007a135c1308003032e002401e82c100ca0934a4a8fa51f990026001800d0c520004009923d0846067c004801d1c1e4a140cb803d09ae09841608065001e10441748c23224a18cc22b834703224aca007c197007a135c13082c100ca171c007824721fa453414a400f854a1acc0cb803d09ae0984160806505d6003c8a686332529003e26b85c700b207ac133858717f9000e0008013001a00f426b82610582019491e8545000611cc92b862d039a491c72d40038002004c134923d00063952006c001002609a40008013058206bc2ac800c8007000c91e84a5003a11ac99e88cf0b6a45e472c400d80ca0004054801326d6003438187070e1e13b4007801504da38ec6d88e471c1a398c8b685c90021005626e87070e064dac0008013247a171c001801500d2)) (q (ReplayFast.packedGroup 3 0xc0438003001a003c6c280091d69003e00080f9002500360068089000500360018087001200340008ff900163aca006c001001202cc009400980fa000e00182730019000e007800500120064001808b01520bb475a4003802a0064001800f009a00340048001010a039400d80011daa41dc022869f04ee2c14838401b800a02a41768eae802b0064001800f001a002400a808b00060024006800f009a006400a8001010a16fc00d801d003e361401693a304f9007e25e80011daa030483f401d801a003c0018001010a01ac00484a50d3e00742138d850bda4f0c49294d127563a5a00ec0011daa0bb40b293ab20e6) (q (ReplayFast.packedGroup 2 0xb04002800c8003000400480871c3a000c142800b0092000600880070016000475a4007810201f4003400d9bea002613d8002800f000c0008df5050a005a000c003000209bc0094003800600246c28135000e000c04080ec800f000c003807d01d9001e0068003000d003600180052009002600090d70007) (ReplayFast.packedGroup 0 0x20224000808b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34370 : (runProg 6 (evenMask 217) (s34370,get4 s34370 0) p34370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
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
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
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
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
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
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4555 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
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
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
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
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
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
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h40 h44 h64 h66 h68 h85 h86 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s34370 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3240,Z7429,(R u1 Z3 1)⟩,⟨(R Z905 u22 22),Z4408,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R Z1631 u64 64),Z5703,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2579,(R Z6945 u64 64),Z2579,Z2579⟩⟩,⟨⟨(R u40 (R u8 Z362 8) 40),Z3495,(R (R Z7653 u44 44) u108 108),(R u40 (R u8 Z362 8) 40)⟩,⟨(R u86 Z1135 86),Z4660,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u37 Z1880 37),(R (R Z6074 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2686,Z7043,Z2686,Z2686⟩⟩,⟨⟨Z618,Z3749,Z7792,Z618⟩,⟨Z1324,Z5131,Z1324,Z1324⟩,⟨Z2112,Z6336,Z2112,Z2112⟩,⟨Z2858,(R Z7136 u64 64),Z2858,Z2858⟩⟩,⟨⟨Z740,Z4084,Z740,Z740⟩,⟨Z1477,Z5350,Z1477,Z1477⟩,⟨Z2378,(R (R Z6646 u44 44) u108 108),Z2378,Z2378⟩,⟨Z2998,Z7281,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3299,(R Z7452 u64 64),(R u65 Z33 65)⟩,⟨(R u91 Z964 91),Z4472,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1657,Z5774,Z1657,Z1657⟩,⟨Z2615,Z6977,Z2615,Z2615⟩⟩,⟨⟨Z475,Z3570,Z7678,Z475⟩,⟨(R u85 Z1176 85),Z4716,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u40 (R u37 Z1906 37) 40),Z6114,(R u40 (R u37 Z1906 37) 40),(R u40 (R u37 Z1906 37) 40)⟩,⟨(R u37 Z2706 37),Z7062,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z674,Z3795,(R Z7839 u64 64),Z674⟩,⟨(R u27 Z1365 27),Z5161,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2167 u108 108),Z6456,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨Z2896,Z7160,Z2896,Z2896⟩⟩,⟨⟨Z768,Z4152,Z768,Z768⟩,⟨Z1519,Z5404,Z1519,Z1519⟩,⟨Z2414,Z6885,Z2414,Z2414⟩,⟨Z3100,Z7309,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3315,Z7484,(R u65 Z126 65)⟩,⟨(R Z1014 u4 4),Z4536,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1755,Z5806,Z1755,Z1755⟩,⟨Z2648,Z6999,Z2648,Z2648⟩⟩,⟨⟨(R Z509 u66 66),Z3616,(R (R (R Z7717 u44 44) u64 64) u108 108),(R Z509 u66 66)⟩,⟨Z1201,Z5066,Z1201,Z1201⟩,⟨(R Z1957 u104 104),Z6162,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2764,Z7083,Z2764,Z2764⟩⟩,⟨⟨Z690,Z3837,Z690,Z690⟩,⟨(R u91 Z1390 91),Z5181,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2285 37),Z6494,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2934 121),Z7182,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4212,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u86 Z1543 86),Z5613,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u40 Z2450 40),Z6903,(R u40 Z2450 40),(R u40 Z2450 40)⟩,⟨Z3167,Z7351,Z3167,Z3167⟩⟩⟩,⟨⟨⟨Z247,Z3415,(R (R Z7548 u44 44) u108 108),Z247⟩,⟨(R u86 (R u85 Z1072 85) 86),Z4600,(R u86 (R u85 Z1072 85) 86),(R u86 (R u85 Z1072 85) 86)⟩,⟨Z1817,Z5863,Z1817,Z1817⟩,⟨Z2665,Z7025,Z2665,Z2665⟩⟩,⟨⟨Z560,Z3666,Z7759,Z560⟩,⟨Z1234,Z5087,Z1234,Z1234⟩,⟨(R u101 Z2000 101),Z6248,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2813,Z7115,Z2813,Z2813⟩⟩,⟨⟨Z712,Z3879,Z712,Z712⟩,⟨(R u91 Z1422 91),Z5254,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2348,Z6562,Z2348,Z2348⟩,⟨(R u57 Z2951 57),Z7232,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z822,Z4288,Z822,Z822⟩,⟨(R u91 Z1580 91),Z5675,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2537,Z6923,Z2537,Z2537⟩,⟨Z3199,(R Z7394 u64 64),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3251,Z7434,(R u1 Z8 1)⟩,⟨Z911,Z4424,Z911,Z911⟩,⟨Z1642,Z5719,Z1642,Z1642⟩,⟨Z2584,Z6950,Z2584,Z2584⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z3512,Z7657,(R u40 (R u8 Z369 8) 40)⟩,⟨(R u86 Z1139 86),Z4676,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u101 Z1889 101),Z6082,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2690,Z7048,Z2690,Z2690⟩⟩,⟨⟨Z643,Z3758,(R (R Z7820 u44 44) u108 108),Z643⟩,⟨Z1345,Z5136,Z1345,Z1345⟩,⟨Z2135,Z6354,Z2135,Z2135⟩,⟨Z2863,Z7141,Z2863,Z2863⟩⟩,⟨⟨Z752,Z4100,Z752,Z752⟩,⟨(R u85 Z1493 85),Z5360,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2382,Z6665,Z2382,Z2382⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7292 u64 64),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3303,(R (R Z7468 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u91 Z973 91),Z4488,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5779,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2626,Z6982,Z2626,Z2626⟩⟩,⟨⟨Z482,Z3589,Z7683,Z482⟩,⟨Z1181,Z4732,Z1181,Z1181⟩,⟨(R u37 Z1910 37),Z6124,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u101 Z2732 101),Z7066,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z678,Z3813,Z678,Z678⟩,⟨(R u27 Z1377 27),Z5165,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2188,(R (R Z6466 u44 44) u108 108),Z2188,Z2188⟩,⟨(R Z2909 u104 104),Z7164,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z774,Z4168,Z774,Z774⟩,⟨(R u86 Z1528 86),Z5412,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2421,Z6890,Z2421,Z2421⟩,⟨(R u57 Z3106 57),Z7315,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3337,Z7503,(R u68 Z175 68)⟩,⟨Z1022,Z4552,Z1022,Z1022⟩,⟨(R Z1763 u66 66),Z5819,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2652,Z7004,Z2652,Z2652⟩⟩,⟨⟨(R u27 Z518 27),Z3633,(R (R Z7734 u44 44) u108 108),(R u27 Z518 27)⟩,⟨(R u8 Z1209 8),Z5070,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u40 (R u37 Z1961 37) 40),Z6186,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,⟨(R Z2777 u22 22),(R (R Z7088 u44 44) u108 108),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z700,Z3859,Z700,Z700⟩,⟨Z1394,Z5187,Z1394,Z1394⟩,⟨(R u101 Z2310 101),Z6525,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2939 121),Z7193,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u8 Z795 8),Z4236,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1549,Z5623,Z1549,Z1549⟩,⟨Z2471,Z6908,Z2471,Z2471⟩,⟨(R Z3181 u64 64),Z7360,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z300,Z3434,(R Z7556 u64 64),Z300⟩,⟨(R u86 (R u85 Z1122 85) 86),Z4616,(R u86 (R u85 Z1122 85) 86),(R u86 (R u85 Z1122 85) 86)⟩,⟨(R u40 Z1824 40),Z6034,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2672,(R Z7030 u64 64),Z2672,Z2672⟩⟩,⟨⟨(R Z588 u44 44),Z3691,Z7763,(R Z588 u44 44)⟩,⟨(R u86 Z1242 86),Z5108,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u40 Z2028 40),Z6285,(R u40 Z2028 40),(R u40 Z2028 40)⟩,⟨Z2827,(R (R Z7121 u44 44) u108 108),Z2827,Z2827⟩⟩,⟨⟨Z718,Z3883,Z718,Z718⟩,⟨(R u91 Z1426 91),Z5273,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2354,Z6588,Z2354,Z2354⟩,⟨(R u57 Z2955 57),Z7236,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z827 u72 72),Z4304,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1590 91),Z5679,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2557,Z6928,Z2557,Z2557⟩,⟨Z3205,Z7400,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3291,Z7442,(R u1 Z13 1)⟩,⟨(R u86 Z922 86),Z4440,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1649,Z5757,Z1649,Z1649⟩,⟨Z2588,Z6956,Z2588,Z2588⟩⟩,⟨⟨(R u65 Z437 65),Z3543,(R (R Z7669 u44 44) u108 108),(R u65 Z437 65)⟩,⟨Z1148,Z4688,Z1148,Z1148⟩,⟨(R u101 Z1894 101),Z6093,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2694,(R Z7052 u64 64),Z2694,Z2694⟩⟩,⟨⟨(R Z665 u69 69),Z3776,(R (R Z7824 u44 44) u108 108),(R Z665 u69 69)⟩,⟨Z1353,Z5150,Z1353,Z1353⟩,⟨Z2150,(R (R Z6374 u44 44) u108 108),Z2150,Z2150⟩,⟨(R u40 Z2875 40),(R (R Z7152 u44 44) u108 108),(R u40 Z2875 40),(R u40 Z2875 40)⟩⟩,⟨⟨Z757,Z4116,Z757,Z757⟩,⟨Z1503,Z5378,Z1503,Z1503⟩,⟨Z2389,Z6680,Z2389,Z2389⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7297,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨Z88,Z3307,(R (R Z7472 u44 44) u108 108),Z88⟩,⟨(R u91 Z982 91),Z4504,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5785,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2636,Z6988,Z2636,Z2636⟩⟩,⟨⟨Z489,Z3596,Z7692,Z489⟩,⟨(R u85 Z1186 85),Z5047,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1914 37),(R (R Z6142 u44 44) u108 108),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u101 Z2740 101),Z7071,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z682,Z3818,Z682,Z682⟩,⟨(R u91 Z1381 91),Z5172,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2214,Z6474,Z2214,Z2214⟩,⟨(R u57 Z2918 57),Z7170,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u8 Z779 8),Z4181,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u86 Z1535 86),Z5573,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2431,Z6895,Z2431,Z2431⟩,⟨(R u121 Z3132 121),(R (R Z7336 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3373,Z7509,(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u68 Z1031 68),Z4564,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1787,Z5841,Z1787,Z1787⟩,⟨Z2656,(R (R Z7016 u44 44) u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u91 Z544 91),Z3641,(R (R Z7748 u44 44) u108 108),(R u91 Z544 91)⟩,⟨Z1219,Z5078,Z1219,Z1219⟩,⟨(R u37 Z1971 37),Z6198,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u86 Z2792 86),Z7092,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z704,Z3863,Z704,Z704⟩,⟨(R u27 Z1398 27),Z5191,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2317 101),(R (R Z6542 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2943 121),Z7199,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z806,Z4252,Z806,Z806⟩,⟨(R u27 Z1559 27),Z5639,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6913,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3187,(R (R Z7378 u44 44) u108 108),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3445,(R (R Z7636 u44 44) u108 108),(R (R Z348 u69 69) u72 72)⟩,⟨(R u86 (R u85 Z1126 85) 86),Z4632,(R u86 (R u85 Z1126 85) 86),(R u86 (R u85 Z1126 85) 86)⟩,⟨(R u68 Z1848 68),Z6053,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2677,Z7034,Z2677,Z2677⟩⟩,⟨⟨Z592,Z3713,(R (R Z7777 u44 44) u108 108),Z592⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5112,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u40 Z2032 40),Z6310,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2841,Z7126,Z2841,Z2841⟩⟩,⟨⟨Z722,Z3922,Z722,Z722⟩,⟨(R u91 Z1430 91),Z5283,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2365,(R (R Z6629 u44 44) u108 108),Z2365,Z2365⟩,⟨(R u121 Z2975 121),Z7255,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4376,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1597 91),Z5687,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2565,Z6936,Z2565,Z2565⟩,⟨Z3209,Z7406,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3295,Z7448,(R u65 Z26 65)⟩,⟨Z936,Z4456,Z936,Z936⟩,⟨Z1653,Z5767,Z1653,Z1653⟩,⟨Z2592,Z6972,Z2592,Z2592⟩⟩,⟨⟨Z455,Z3564,Z7673,Z455⟩,⟨(R Z1169 u21 21),Z4700,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1899 101),(R Z6100 u64 64),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2698,Z7057,Z2698,Z2698⟩⟩,⟨⟨(R Z670 u69 69),Z3786,(R (R (R Z7829 u44 44) u64 64) u108 108),(R Z670 u69 69)⟩,⟨Z1357,Z5155,Z1357,Z1357⟩,⟨Z2162,Z6394,Z2162,Z2162⟩,⟨Z2889,(R (R Z7156 u44 44) u108 108),Z2889,Z2889⟩⟩,⟨⟨Z761,Z4136,Z761,Z761⟩,⟨Z1510,Z5384,Z1510,Z1510⟩,⟨Z2401,(R Z6706 u64 64),Z2401,Z2401⟩,⟨(R Z3076 u44 44),Z7303,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3311,Z7476,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1010 u4 4),Z4520,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1734,Z5799,Z1734,Z1734⟩,⟨Z2644,(R (R Z6994 u44 44) u108 108),Z2644,Z2644⟩⟩,⟨⟨Z501,Z3603,(R (R Z7712 u44 44) u108 108),Z501⟩,⟨(R u85 Z1190 85),Z5061,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1938 101),Z6154,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2753,Z7077,Z2753,Z2753⟩⟩,⟨⟨Z686,Z3829,Z686,Z686⟩,⟨(R u91 Z1385 91),Z5177,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2221 u108 108),Z6482,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2930 121),Z7177,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u8 Z786 8),Z4192,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1539,Z5599,Z1539,Z1539⟩,⟨Z2435,Z6899,Z2435,Z2435⟩,⟨(R u121 Z3144 121),Z7341,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3380,Z7522,(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u68 Z1035 68),Z4580,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1801,Z5853,Z1801,Z1801⟩,⟨Z2661,(R (R Z7020 u44 44) u108 108),Z2661,Z2661⟩⟩,⟨⟨(R u91 Z554 91),Z3656,(R (R (R Z7753 u44 44) u64 64) u108 108),(R u91 Z554 91)⟩,⟨(R u86 Z1228 86),Z5083,(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨(R u101 Z1996 101),Z6222,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u86 Z2797 86),(R (R Z7111 u44 44) u108 108),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z708,Z3873,Z708,Z708⟩,⟨(R u27 Z1402 27),Z5206,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2329,Z6556,Z2329,Z2329⟩,⟨(R u57 Z2947 57),(R Z7214 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z813,Z4272,Z813,Z813⟩,⟨(R u27 Z1566 27),Z5659,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2516 121),Z6917,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3195,Z7384,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3488,Z7647,(R u8 Z355 8)⟩,⟨(R u86 (R u85 Z1130 85) 86),Z4648,(R u86 (R u85 Z1130 85) 86),(R u86 (R u85 Z1130 85) 86)⟩,⟨(R u37 Z1873 37),Z6058,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2682,Z7038,Z2682,Z2682⟩⟩,⟨⟨Z603,Z3743,(R (R (R Z7781 u44 44) u64 64) u108 108),Z603⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5116,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2096 121),(R (R Z6324 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2854,Z7132,Z2854,Z2854⟩⟩,⟨⟨Z728,Z4068,Z728,Z728⟩,⟨(R Z1468 u21 21),Z5301,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2371,(R (R Z6640 u44 44) u108 108),Z2371,Z2371⟩,⟨(R u121 Z2979 121),(R (R Z7272 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4392,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1627,Z5691,Z1627,Z1627⟩,⟨Z2573,Z6941,Z2573,Z2573⟩,⟨(R Z3233 u64 64),Z7424,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3245,Z7430,(R u1 Z5 1)⟩,⟨(R Z906 u22 22),Z4412,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1632 u64 64),Z5705,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2580,Z6947,Z2580,Z2580⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z3496,Z7654,(R u40 (R u8 Z363 8) 40)⟩,⟨(R u86 Z1136 86),Z4664,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u37 Z1883 37),(R (R Z6076 u44 44) u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2687,Z7044,Z2687,Z2687⟩⟩,⟨⟨Z621,Z3750,(R Z7793 u64 64),Z621⟩,⟨Z1329,Z5132,Z1329,Z1329⟩,⟨Z2117,Z6341,Z2117,Z2117⟩,⟨Z2859,(R (R Z7138 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨Z747,Z4088,Z747,Z747⟩,⟨(R u85 Z1481 85),Z5354,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2379,(R (R Z6648 u44 44) u108 108),Z2379,Z2379⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7282 u64 64),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3300,(R (R Z7454 u44 44) u108 108),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u91 Z967 91),Z4476,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1658,Z5775,Z1658,Z1658⟩,⟨Z2616,Z6978,Z2616,Z2616⟩⟩,⟨⟨Z478,Z3572,Z7679,Z478⟩,⟨(R u85 Z1177 85),Z4720,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u40 (R u37 Z1907 37) 40),Z6116,(R u40 (R u37 Z1907 37) 40),(R u40 (R u37 Z1907 37) 40)⟩,⟨(R u37 Z2708 37),Z7063,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z675,Z3799,(R Z7845 u64 64),Z675⟩,⟨(R u27 Z1371 27),Z5162,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2168,Z6458,Z2168,Z2168⟩,⟨Z2900,Z7161,Z2900,Z2900⟩⟩,⟨⟨Z771,Z4156,Z771,Z771⟩,⟨(R Z1521 u22 22),Z5405,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2415,Z6886,Z2415,Z2415⟩,⟨(R Z3101 u108 108),Z7310,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3316,Z7486,(R u65 Z127 65)⟩,⟨(R Z1015 u4 4),Z4540,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R Z1760 u66 66),Z5812,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2649,(R Z7000 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R Z510 u66 66),Z3619,Z7719,(R Z510 u66 66)⟩,⟨Z1206,Z5067,Z1206,Z1206⟩,⟨Z1958,Z6164,Z1958,Z1958⟩,⟨Z2774,Z7084,Z2774,Z2774⟩⟩,⟨⟨Z691,Z3841,Z691,Z691⟩,⟨(R u91 Z1391 91),Z5182,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2291 37),Z6496,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2935 121),Z7190,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u8 Z792 8),Z4216,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u86 Z1544 86),Z5615,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6905,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3178,Z7353,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R Z272 u22 22),Z3417,(R (R Z7549 u44 44) u108 108),(R Z272 u22 22)⟩,⟨(R u86 (R u85 Z1073 85) 86),Z4604,(R u86 (R u85 Z1073 85) 86),(R u86 (R u85 Z1073 85) 86)⟩,⟨Z1818,Z6029,Z1818,Z1818⟩,⟨Z2666,(R Z7026 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z565,Z3668,Z7760,Z565⟩,⟨Z1236,Z5105,Z1236,Z1236⟩,⟨(R Z2009 u104 104),(R (R Z6266 u44 44) u108 108),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2815,Z7116,Z2815,Z2815⟩⟩,⟨⟨Z713,Z3880,Z713,Z713⟩,⟨(R u91 Z1423 91),Z5255,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2350,Z6564,Z2350,Z2350⟩,⟨(R u57 Z2952 57),Z7233,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z824 u72 72),Z4292,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1584 91),Z5676,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2541,(R (R Z6925 u44 44) u108 108),Z2541,Z2541⟩,⟨Z3200,(R Z7396 u64 64),Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3257,(R (R Z7437 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u86 Z914 86),Z4428,(R u86 Z914 86),(R u86 Z914 86)⟩,⟨Z1646,Z5736,Z1646,Z1646⟩,⟨Z2585,(R (R Z6952 u44 44) u108 108),Z2585,Z2585⟩⟩,⟨⟨(R u40 (R u8 Z373 8) 40),Z3515,Z7658,(R u40 (R u8 Z373 8) 40)⟩,⟨(R u86 Z1140 86),Z4679,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u101 Z1890 101),Z6084,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2691,Z7049,Z2691,Z2691⟩⟩,⟨⟨Z647,Z3760,(R (R Z7821 u44 44) u108 108),Z647⟩,⟨Z1347,Z5137,Z1347,Z1347⟩,⟨(R Z2140 u44 44),Z6358,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u40 Z2865 40),Z7142,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z753,Z4104,Z753,Z753⟩,⟨Z1496,Z5361,Z1496,Z1496⟩,⟨Z2383,Z6666,Z2383,Z2383⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7293,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3304,(R (R Z7469 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u91 Z977 91),Z4492,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5780,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2627,Z6983,Z2627,Z2627⟩⟩,⟨⟨Z484,Z3591,Z7685,Z484⟩,⟨Z1182,Z4988,Z1182,Z1182⟩,⟨(R u37 Z1911 37),Z6128,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u101 Z2734 101),(R Z7067 u64 64),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z679,Z3814,Z679,Z679⟩,⟨(R u91 Z1378 91),Z5168,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2193 u44 44),(R (R Z6467 u44 44) u108 108),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R Z2910 u104 104),Z7167,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z775,Z4172,Z775,Z775⟩,⟨(R u86 Z1531 86),Z5525,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2427,Z6891,Z2427,Z2427⟩,⟨(R u57 Z3112 57),(R Z7319 u64 64),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3339,(R (R Z7505 u44 44) u108 108),(R u68 Z176 68)⟩,⟨(R u68 Z1025 68),Z4555,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1765,Z5821,Z1765,Z1765⟩,⟨Z2653,Z7005,Z2653,Z2653⟩⟩,⟨⟨(R u27 Z522 27),Z3635,Z7737,(R u27 Z522 27)⟩,⟨Z1210,Z5071,Z1210,Z1210⟩,⟨(R u40 (R u37 Z1962 37) 40),Z6188,(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,⟨(R Z2778 u22 22),Z7089,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z701,Z3860,Z701,Z701⟩,⟨(R u27 Z1395 27),Z5188,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2311 101),Z6526,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2940 121),Z7196,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z796,Z4240,Z796,Z796⟩,⟨Z1553,Z5633,Z1553,Z1553⟩,⟨Z2477,(R (R Z6910 u44 44) u108 108),Z2477,Z2477⟩,⟨(R Z3182 u64 64),(R Z7361 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3437,Z7559,(R u8 Z308 8)⟩,⟨(R u86 (R u85 Z1123 85) 86),Z4620,(R u86 (R u85 Z1123 85) 86),(R u86 (R u85 Z1123 85) 86)⟩,⟨(R u40 Z1830 40),Z6038,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2674,Z7031,Z2674,Z2674⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3692,Z7764,(R (R Z589 u4 4) u44 44)⟩,⟨(R Z1252 u72 72),Z5109,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u40 (R u8 Z2029 8) 40),Z6288,(R u40 (R u8 Z2029 8) 40),(R u40 (R u8 Z2029 8) 40)⟩,⟨Z2829,Z7122,Z2829,Z2829⟩⟩,⟨⟨Z719,Z3884,Z719,Z719⟩,⟨(R u91 Z1427 91),Z5276,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2355,Z6593,Z2355,Z2355⟩,⟨(R u57 Z2956 57),Z7238,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z828 u72 72),Z4308,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1591 91),Z5680,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2558,Z6932,Z2558,Z2558⟩,⟨Z3206,Z7401,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3292,Z7444,(R u1 Z15 1)⟩,⟨Z924,Z4444,Z924,Z924⟩,⟨Z1650,Z5759,Z1650,Z1650⟩,⟨Z2589,Z6957,Z2589,Z2589⟩⟩,⟨⟨(R u65 Z441 65),Z3546,(R (R Z7670 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1155,Z4692,Z1155,Z1155⟩,⟨(R u101 Z1895 101),Z6094,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2695,Z7053,Z2695,Z2695⟩⟩,⟨⟨(R Z666 u69 69),Z3778,(R (R Z7825 u44 44) u108 108),(R Z666 u69 69)⟩,⟨Z1354,Z5151,Z1354,Z1354⟩,⟨Z2152,(R (R Z6376 u44 44) u108 108),Z2152,Z2152⟩,⟨(R u40 Z2878 40),(R (R Z7153 u44 44) u108 108),(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨Z758,Z4120,Z758,Z758⟩,⟨Z1504,Z5379,Z1504,Z1504⟩,⟨Z2390,Z6693,Z2390,Z2390⟩,⟨Z3052,Z7298,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3308,(R (R (R Z7473 u44 44) u64 64) u108 108),(R u1 Z101 1)⟩,⟨Z985,Z4508,Z985,Z985⟩,⟨Z1712,Z5787,Z1712,Z1712⟩,⟨Z2639,Z6989,Z2639,Z2639⟩⟩,⟨⟨Z495,Z3598,Z7693,Z495⟩,⟨(R u85 Z1187 85),Z5056,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1915 37),(R (R Z6144 u44 44) u108 108),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7072,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z683,Z3820,Z683,Z683⟩,⟨(R u91 Z1382 91),Z5174,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2217 u108 108),Z6476,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2923 57),(R Z7172 u64 64),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z780,Z4183,Z780,Z780⟩,⟨Z1536,Z5589,Z1536,Z1536⟩,⟨Z2432,Z6896,Z2432,Z2432⟩,⟨(R u121 Z3136 121),Z7337,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3375,Z7510,(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u68 Z1032 68),Z4568,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z1788,Z5843,Z1788,Z1788⟩,⟨Z2658,(R (R Z7017 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u91 Z546 91),Z3642,(R (R Z7749 u44 44) u108 108),(R u91 Z546 91)⟩,⟨(R u8 Z1220 8),Z5079,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u37 Z1972 37),(R (R Z6206 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2793,(R Z7094 u64 64),Z2793,Z2793⟩⟩,⟨⟨Z705,Z3864,Z705,Z705⟩,⟨(R u27 Z1399 27),Z5192,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2320 101),(R (R Z6544 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2944 121),Z7200,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z807,Z4260,Z807,Z807⟩,⟨(R u27 Z1560 27),Z5641,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6914,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3188,(R (R Z7381 u44 44) u108 108),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3446,Z7643,(R (R Z349 u69 69) u72 72)⟩,⟨(R u86 (R u85 Z1127 85) 86),Z4636,(R u86 (R u85 Z1127 85) 86),(R u86 (R u85 Z1127 85) 86)⟩,⟨(R u68 Z1854 68),Z6054,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2679,(R Z7035 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u68 Z593 68),Z3716,(R (R Z7778 u44 44) u108 108),(R u68 Z593 68)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5113,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2064,Z6312,Z2064,Z2064⟩,⟨Z2850,Z7128,Z2850,Z2850⟩⟩,⟨⟨Z723,Z4052,Z723,Z723⟩,⟨Z1447,Z5290,Z1447,Z1447⟩,⟨Z2367,(R (R Z6634 u44 44) u108 108),Z2367,Z2367⟩,⟨(R u121 Z2976 121),(R Z7256 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4380,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1598 91),Z5688,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2568,Z6937,Z2568,Z2568⟩,⟨Z3210,Z7407,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3296,Z7449,(R u65 Z27 65)⟩,⟨(R u27 Z941 27),Z4460,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1654,Z5770,Z1654,Z1654⟩,⟨Z2593,Z6973,Z2593,Z2593⟩⟩,⟨⟨Z459,Z3566,Z7674,Z459⟩,⟨(R Z1170 u21 21),Z4704,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1901 101),Z6102,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2699,Z7058,Z2699,Z2699⟩⟩,⟨⟨Z671,Z3787,(R (R Z7830 u44 44) u108 108),Z671⟩,⟨Z1358,Z5156,Z1358,Z1358⟩,⟨(R Z2164 u108 108),(R Z6400 u64 64),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2890,(R (R (R Z7157 u44 44) u64 64) u108 108),Z2890,Z2890⟩⟩,⟨⟨Z763,Z4140,Z763,Z763⟩,⟨Z1512,Z5388,Z1512,Z1512⟩,⟨Z2404,(R Z6710 u64 64),Z2404,Z2404⟩,⟨(R (R Z3077 u44 44) u64 64),Z7304,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3312,Z7477,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1011,Z4524,Z1011,Z1011⟩,⟨Z1735,Z5800,Z1735,Z1735⟩,⟨Z2645,Z6995,Z2645,Z2645⟩⟩,⟨⟨Z504,Z3613,(R (R Z7713 u44 44) u108 108),Z504⟩,⟨Z1193,Z5063,Z1193,Z1193⟩,⟨(R u101 Z1939 101),Z6158,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2754,Z7078,Z2754,Z2754⟩⟩,⟨⟨Z687,Z3830,Z687,Z687⟩,⟨(R u91 Z1387 91),Z5178,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2222,Z6485,Z2222,Z2222⟩,⟨(R u121 Z2931 121),Z7178,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z787,Z4200,Z787,Z787⟩,⟨(R u86 Z1540 86),Z5601,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u40 Z2437 40),(R Z6900 u64 64),(R u40 Z2437 40),(R u40 Z2437 40)⟩,⟨(R u121 Z3150 121),Z7343,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3382,Z7526,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1037,Z4584,Z1037,Z1037⟩,⟨Z1813,Z5854,Z1813,Z1813⟩,⟨Z2662,(R (R (R Z7021 u44 44) u64 64) u108 108),Z2662,Z2662⟩⟩,⟨⟨(R u91 Z555 91),Z3661,Z7754,(R u91 Z555 91)⟩,⟨(R u86 Z1229 86),Z5084,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R u101 Z1997 101),Z6224,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2800,Z7112,Z2800,Z2800⟩⟩,⟨⟨Z709,Z3874,Z709,Z709⟩,⟨(R u27 Z1403 27),Z5249,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2341,Z6558,Z2341,Z2341⟩,⟨(R u57 Z2948 57),Z7228,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z815,Z4276,Z815,Z815⟩,⟨(R u27 Z1570 27),Z5671,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2519 121),Z6920,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3196,Z7385,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3489,Z7648,(R u8 Z356 8)⟩,⟨(R u86 (R u85 Z1131 85) 86),Z4652,(R u86 (R u85 Z1131 85) 86),(R u86 (R u85 Z1131 85) 86)⟩,⟨(R u37 Z1874 37),Z6060,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2683,Z7039,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z605 68),Z3745,Z7783,(R u68 Z605 68)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5125,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2100 121),Z6328,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2855,Z7133,Z2855,Z2855⟩⟩,⟨⟨Z733,Z4072,Z733,Z733⟩,⟨(R Z1469 u21 21),Z5308,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2374,(R (R Z6641 u44 44) u108 108),Z2374,Z2374⟩,⟨(R u121 Z2980 121),(R (R Z7275 u44 44) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z883,Z4396,Z883,Z883⟩,⟨(R Z1628 u64 64),Z5692,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2574,Z6942,Z2574,Z2574⟩,⟨(R Z3234 u64 64),Z7425,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3246,Z7431,(R u1 Z6 1)⟩,⟨(R Z908 u22 22),Z4416,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1640,Z5706,Z1640,Z1640⟩,⟨Z2581,Z6948,Z2581,Z2581⟩⟩,⟨⟨(R u8 Z367 8),Z3508,Z7655,(R u8 Z367 8)⟩,⟨(R u86 Z1137 86),Z4668,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u37 Z1885 37),Z6078,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2688,(R (R Z7046 u44 44) u108 108),Z2688,Z2688⟩⟩,⟨⟨Z640,Z3752,(R (R Z7818 u44 44) u108 108),Z640⟩,⟨Z1330,Z5134,Z1330,Z1330⟩,⟨Z2122,Z6342,Z2122,Z2122⟩,⟨Z2860,Z7139,Z2860,Z2860⟩⟩,⟨⟨Z748,Z4092,Z748,Z748⟩,⟨(R u85 Z1487 85),Z5356,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2380,(R (R (R Z6652 u44 44) u64 64) u108 108),Z2380,Z2380⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7286 u64 64),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3301,Z7458,(R u1 Z40 1)⟩,⟨(R u91 Z970 91),Z4480,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1659,Z5776,Z1659,Z1659⟩,⟨Z2618,Z6979,Z2618,Z2618⟩⟩,⟨⟨Z480,Z3575,Z7680,Z480⟩,⟨(R u85 Z1178 85),Z4724,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u40 (R u37 Z1908 37) 40),Z6121,(R u40 (R u37 Z1908 37) 40),(R u40 (R u37 Z1908 37) 40)⟩,⟨(R u37 Z2712 37),Z7064,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z676,Z3810,(R Z7848 u64 64),Z676⟩,⟨(R u27 Z1372 27),Z5163,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2169 u108 108),Z6460,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨Z2903,(R Z7162 u64 64),Z2903,Z2903⟩⟩,⟨⟨Z772,Z4160,Z772,Z772⟩,⟨(R Z1525 u22 22),Z5408,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2417,Z6887,Z2417,Z2417⟩,⟨(R Z3102 u108 108),(R (R Z7313 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3317,(R Z7488 u64 64),(R u65 Z129 65)⟩,⟨(R u68 Z1018 68),Z4544,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R Z1761 u66 66),Z5814,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2650,(R (R Z7002 u44 44) u108 108),Z2650,Z2650⟩⟩,⟨⟨(R Z511 u66 66),Z3620,Z7721,(R Z511 u66 66)⟩,⟨(R u8 Z1207 8),Z5068,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u40 (R u37 Z1959 37) 40),(R Z6166 u64 64),(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,⟨(R Z2775 u22 22),Z7085,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z698,Z3854,Z698,Z698⟩,⟨(R u91 Z1392 91),Z5183,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2304 101),Z6512,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2936 121),Z7191,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z793,Z4228,Z793,Z793⟩,⟨Z1545,Z5616,Z1545,Z1545⟩,⟨Z2464,Z6906,Z2464,Z2464⟩,⟨(R Z3179 u64 64),Z7356,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u86 Z293 86),Z3420,(R (R Z7550 u44 44) u108 108),(R u86 Z293 86)⟩,⟨(R u86 (R u85 Z1075 85) 86),Z4608,(R u86 (R u85 Z1075 85) 86),(R u86 (R u85 Z1075 85) 86)⟩,⟨(R u40 Z1819 40),Z6030,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2667,Z7027,Z2667,Z2667⟩⟩,⟨⟨(R Z586 u4 4),Z3689,Z7761,(R Z586 u4 4)⟩,⟨(R u86 Z1238 86),Z5106,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u40 (R u8 Z2021 8) 40),(R (R Z6268 u44 44) u108 108),(R u40 (R u8 Z2021 8) 40),(R u40 (R u8 Z2021 8) 40)⟩,⟨Z2821,Z7118,Z2821,Z2821⟩⟩,⟨⟨Z715,Z3881,Z715,Z715⟩,⟨(R u91 Z1424 91),Z5256,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2351,(R (R Z6574 u44 44) u108 108),Z2351,Z2351⟩,⟨(R u57 Z2953 57),Z7234,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z825 u72 72),Z4296,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1585 91),Z5677,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2553,Z6926,Z2553,Z2553⟩,⟨Z3201,(R Z7397 u64 64),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3260,Z7438,(R u1 Z10 1)⟩,⟨Z918,Z4432,Z918,Z918⟩,⟨Z1647,Z5748,Z1647,Z1647⟩,⟨Z2586,Z6953,Z2586,Z2586⟩⟩,⟨⟨(R u1 Z411 1),Z3536,(R (R Z7667 u44 44) u108 108),(R u1 Z411 1)⟩,⟨(R u86 Z1141 86),Z4680,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u101 Z1891 101),Z6088,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2692,Z7050,Z2692,Z2692⟩⟩,⟨⟨Z656,Z3762,(R (R (R Z7822 u44 44) u64 64) u108 108),Z656⟩,⟨Z1351,Z5146,Z1351,Z1351⟩,⟨(R Z2141 u44 44),Z6362,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u40 Z2869 40),Z7143,(R u40 Z2869 40),(R u40 Z2869 40)⟩⟩,⟨⟨Z754,Z4108,Z754,Z754⟩,⟨Z1500,Z5362,Z1500,Z1500⟩,⟨Z2385,(R Z6670 u64 64),Z2385,Z2385⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7295,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3305,(R (R Z7470 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u91 Z979 91),Z4496,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5782,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2630,(R (R Z6985 u44 44) u108 108),Z2630,Z2630⟩⟩,⟨⟨Z485,Z3593,Z7688,Z485⟩,⟨Z1183,Z5020,Z1183,Z1183⟩,⟨(R u37 Z1912 37),Z6130,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7068,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z680,Z3816,Z680,Z680⟩,⟨(R u91 Z1379 91),Z5170,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2195 u44 44),(R (R Z6468 u44 44) u108 108),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R Z2911 u104 104),Z7168,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z776,Z4176,Z776,Z776⟩,⟨Z1533,Z5550,Z1533,Z1533⟩,⟨Z2429,Z6892,Z2429,Z2429⟩,⟨(R u57 Z3116 57),Z7333,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3341,Z7506,(R u68 Z177 68)⟩,⟨(R u68 Z1027 68),Z4556,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1773,Z5828,Z1773,Z1773⟩,⟨Z2654,Z7007,Z2654,Z2654⟩⟩,⟨⟨(R u27 Z531 27),Z3637,Z7739,(R u27 Z531 27)⟩,⟨(R u8 Z1211 8),Z5072,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u37 Z1969 37),Z6190,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2779 u22 22),Z7090,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z702,Z3861,Z702,Z702⟩,⟨(R u27 Z1396 27),Z5189,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2313 101),Z6536,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2941 121),Z7197,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u8 Z797 8),Z4244,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u27 Z1554 27),Z5634,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6911,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R Z3184 u64 64),(R (R Z7363 u44 44) u108 108),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨Z326,Z3441,(R Z7563 u64 64),Z326⟩,⟨(R u86 (R u85 Z1124 85) 86),Z4624,(R u86 (R u85 Z1124 85) 86),(R u86 (R u85 Z1124 85) 86)⟩,⟨(R (R Z1842 u4 4) u44 44),Z6042,(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨Z2675,Z7032,Z2675,Z2675⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3694,(R Z7765 u64 64),(R (R Z590 u4 4) u44 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5110,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u40 (R u8 Z2030 8) 40),Z6302,(R u40 (R u8 Z2030 8) 40),(R u40 (R u8 Z2030 8) 40)⟩,⟨Z2837,Z7124,Z2837,Z2837⟩⟩,⟨⟨Z720,Z3885,Z720,Z720⟩,⟨(R u91 Z1428 91),Z5278,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2361,Z6594,Z2361,Z2361⟩,⟨(R u121 Z2973 121),Z7242,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z829 u72 72),Z4312,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1592 91),Z5683,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2560,Z6934,Z2560,Z2560⟩,⟨Z3207,(R (R Z7404 u44 44) u108 108),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3293,(R (R Z7446 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u86 Z927 86),Z4448,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1651,Z5760,Z1651,Z1651⟩,⟨Z2590,(R Z6958 u64 64),Z2590,Z2590⟩⟩,⟨⟨(R u65 Z443 65),Z3550,(R (R Z7671 u44 44) u108 108),(R u65 Z443 65)⟩,⟨Z1157,Z4693,Z1157,Z1157⟩,⟨(R u101 Z1896 101),Z6096,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2696,Z7054,Z2696,Z2696⟩⟩,⟨⟨(R Z668 u69 69),Z3780,(R (R (R Z7826 u44 44) u64 64) u108 108),(R Z668 u69 69)⟩,⟨Z1355,Z5153,Z1355,Z1355⟩,⟨Z2160,Z6390,Z2160,Z2160⟩,⟨(R Z2881 u64 64),(R (R Z7154 u44 44) u108 108),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z759,Z4124,Z759,Z759⟩,⟨Z1506,Z5381,Z1506,Z1506⟩,⟨Z2392,Z6701,Z2392,Z2392⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R Z7300 u44 44) u108 108),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3309,Z7474,(R u1 Z104 1)⟩,⟨Z989,Z4512,Z989,Z989⟩,⟨Z1726,Z5788,Z1726,Z1726⟩,⟨Z2641,Z6990,Z2641,Z2641⟩⟩,⟨⟨Z497,Z3599,Z7695,Z497⟩,⟨(R u85 Z1188 85),Z5057,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1936 101),Z6146,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7075 u44 44) u108 108),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z684,Z3823,Z684,Z684⟩,⟨(R u91 Z1383 91),Z5175,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2219 u108 108),Z6478,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2924 57),Z7173,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z783,Z4184,Z783,Z783⟩,⟨(R u86 Z1537 86),Z5591,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2433,Z6897,Z2433,Z2433⟩,⟨(R u121 Z3137 121),Z7339,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3376,Z7516,(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨Z1033,Z4572,Z1033,Z1033⟩,⟨Z1797,Z5845,Z1797,Z1797⟩,⟨Z2659,(R (R Z7018 u44 44) u108 108),Z2659,Z2659⟩⟩,⟨⟨(R u91 Z548 91),Z3644,(R (R Z7750 u44 44) u108 108),(R u91 Z548 91)⟩,⟨(R u8 Z1221 8),Z5081,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u37 Z1974 37),(R (R Z6208 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u86 Z2794 86),Z7108,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z706,Z3866,Z706,Z706⟩,⟨(R u27 Z1400 27),Z5196,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2322 101),Z6546,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2945 121),Z7203,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z809,Z4264,Z809,Z809⟩,⟨(R u27 Z1564 27),Z5648,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2488,Z6915,Z2488,Z2488⟩,⟨Z3192,(R (R (R Z7382 u44 44) u64 64) u108 108),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3463,(R (R Z7645 u44 44) u108 108),(R (R Z350 u69 69) u72 72)⟩,⟨(R u86 (R u85 Z1128 85) 86),Z4640,(R u86 (R u85 Z1128 85) 86),(R u86 (R u85 Z1128 85) 86)⟩,⟨(R u68 Z1860 68),Z6055,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2680,(R Z7036 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u68 Z596 68),Z3722,(R (R Z7779 u44 44) u108 108),(R u68 Z596 68)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5114,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u57 Z2067 57),Z6314,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2851,(R (R Z7130 u44 44) u108 108),Z2851,Z2851⟩⟩,⟨⟨Z724,Z4056,Z724,Z724⟩,⟨Z1450,Z5296,Z1450,Z1450⟩,⟨Z2368,(R (R Z6636 u44 44) u108 108),Z2368,Z2368⟩,⟨(R u121 Z2977 121),(R (R Z7258 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4384,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1606,Z5689,Z1606,Z1606⟩,⟨Z2570,(R (R Z6939 u44 44) u108 108),Z2570,Z2570⟩,⟨Z3211,Z7408,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3297,Z7450,(R u65 Z31 65)⟩,⟨(R u27 Z945 27),Z4464,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1655,Z5772,Z1655,Z1655⟩,⟨Z2594,(R (R Z6975 u44 44) u108 108),Z2594,Z2594⟩⟩,⟨⟨Z471,Z3568,Z7675,Z471⟩,⟨Z1173,Z4708,Z1173,Z1173⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6104,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2700,Z7059,Z2700,Z2700⟩⟩,⟨⟨Z672,Z3792,(R Z7836 u64 64),Z672⟩,⟨(R u27 Z1363 27),Z5158,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2165 u108 108),Z6450,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z2892,Z7158,Z2892,Z2892⟩⟩,⟨⟨Z764,Z4144,Z764,Z764⟩,⟨Z1513,Z5401,Z1513,Z1513⟩,⟨Z2406,(R Z6712 u64 64),Z2406,Z2406⟩,⟨Z3089,Z7305,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3313,Z7479,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1012 u4 4),Z4528,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨Z1737,Z5803,Z1737,Z1737⟩,⟨Z2646,Z6996,Z2646,Z2646⟩⟩,⟨⟨(R Z506 u66 66),Z3614,(R (R Z7715 u44 44) u108 108),(R Z506 u66 66)⟩,⟨Z1194,Z5064,Z1194,Z1194⟩,⟨(R u101 Z1940 101),Z6160,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2755,Z7080,Z2755,Z2755⟩⟩,⟨⟨Z688,Z3833,Z688,Z688⟩,⟨(R u91 Z1388 91),Z5179,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2276,Z6486,Z2276,Z2276⟩,⟨(R u121 Z2932 121),Z7179,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u8 Z788 8),Z4204,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u86 Z1541 86),Z5604,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2439,Z6901,Z2439,Z2439⟩,⟨Z3155,Z7347,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3386,(R (R Z7546 u44 44) u108 108),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u86 (R u85 Z1069 85) 86),Z4588,(R u86 (R u85 Z1069 85) 86),(R u86 (R u85 Z1069 85) 86)⟩,⟨Z1814,Z5857,Z1814,Z1814⟩,⟨Z2663,Z7022,Z2663,Z2663⟩⟩,⟨⟨(R u91 Z557 91),Z3663,Z7756,(R u91 Z557 91)⟩,⟨(R u86 Z1231 86),Z5085,(R u86 Z1231 86),(R u86 Z1231 86)⟩,⟨(R u101 Z1998 101),Z6225,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2806,Z7113,Z2806,Z2806⟩⟩,⟨⟨Z710,Z3875,Z710,Z710⟩,⟨(R u27 Z1404 27),Z5250,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2342,Z6560,Z2342,Z2342⟩,⟨(R u57 Z2949 57),Z7229,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z816,Z4280,Z816,Z816⟩,⟨(R u27 Z1571 27),Z5673,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2523 121),Z6921,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3197,Z7386,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u40 (R u8 Z357 8) 40),Z3491,Z7649,(R u40 (R u8 Z357 8) 40)⟩,⟨(R u86 Z1133 86),Z4656,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u37 Z1876 37),Z6062,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2684,Z7041,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z608 68),Z3746,Z7789,(R u68 Z608 68)⟩,⟨Z1307,Z5127,Z1307,Z1307⟩,⟨(R u121 Z2102 121),Z6332,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2856,Z7134,Z2856,Z2856⟩⟩,⟨⟨Z737,Z4076,Z737,Z737⟩,⟨Z1470,Z5310,Z1470,Z1470⟩,⟨Z2376,(R (R Z6642 u44 44) u108 108),Z2376,Z2376⟩,⟨(R u121 Z2981 121),(R (R Z7276 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z898,Z4400,Z898,Z898⟩,⟨(R Z1629 u64 64),Z5694,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2577,Z6943,Z2577,Z2577⟩,⟨(R Z3236 u64 64),(R (R Z7427 u44 44) u108 108),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3247,Z7432,(R u1 Z7 1)⟩,⟨(R Z909 u22 22),Z4420,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1641,Z5716,Z1641,Z1641⟩,⟨Z2583,Z6949,Z2583,Z2583⟩⟩,⟨⟨(R u40 (R u8 Z368 8) 40),Z3510,Z7656,(R u40 (R u8 Z368 8) 40)⟩,⟨(R u86 Z1138 86),Z4672,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u37 Z1888 37),Z6080,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2689,Z7047,Z2689,Z2689⟩⟩,⟨⟨Z642,Z3756,(R (R Z7819 u44 44) u108 108),Z642⟩,⟨Z1331,Z5135,Z1331,Z1331⟩,⟨Z2134,Z6344,Z2134,Z2134⟩,⟨(R u40 Z2862 40),Z7140,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z751,Z4096,Z751,Z751⟩,⟨(R u85 Z1488 85),Z5359,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2381,Z6662,Z2381,Z2381⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7289 u64 64),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3302,Z7459,(R u1 Z41 1)⟩,⟨(R u91 Z971 91),Z4484,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5778,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2621,Z6980,Z2621,Z2621⟩⟩,⟨⟨Z481,Z3579,Z7682,Z481⟩,⟨Z1180,Z4728,Z1180,Z1180⟩,⟨(R u40 (R u37 Z1909 37) 40),Z6122,(R u40 (R u37 Z1909 37) 40),(R u40 (R u37 Z1909 37) 40)⟩,⟨(R u101 Z2729 101),Z7065,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z677,Z3811,Z7849,Z677⟩,⟨(R u27 Z1374 27),Z5164,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2170,(R (R Z6465 u44 44) u108 108),Z2170,Z2170⟩,⟨(R Z2908 u104 104),Z7163,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z773,Z4164,Z773,Z773⟩,⟨(R Z1526 u22 22),Z5409,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2418,Z6889,Z2418,Z2418⟩,⟨Z3105,Z7314,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3326,Z7502,(R u65 Z130 65)⟩,⟨(R u68 Z1021 68),Z4548,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z1762 u66 66),Z5816,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2651,Z7003,Z2651,Z2651⟩⟩,⟨⟨Z512,Z3632,Z7725,Z512⟩,⟨Z1208,Z5069,Z1208,Z1208⟩,⟨(R u40 (R u37 Z1960 37) 40),Z6170,(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,⟨(R Z2776 u22 22),Z7086,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z699,Z3858,Z699,Z699⟩,⟨(R u91 Z1393 91),Z5184,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2307 101),Z6522,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2937 121),Z7192,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u8 Z794 8),Z4232,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u86 Z1546 86),Z5619,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2465,Z6907,Z2465,Z2465⟩,⟨(R Z3180 u64 64),Z7357,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z3432,Z7555,(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4612,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1821,Z6032,Z1821,Z1821⟩,⟨Z2670,Z7029,Z2670,Z2670⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3690,(R Z7762 u64 64),(R (R Z587 u4 4) u44 44)⟩,⟨(R u86 Z1240 86),Z5107,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u40 (R u8 Z2027 8) 40),Z6284,(R u40 (R u8 Z2027 8) 40),(R u40 (R u8 Z2027 8) 40)⟩,⟨Z2824,Z7119,Z2824,Z2824⟩⟩,⟨⟨Z716,Z3882,Z716,Z716⟩,⟨(R u91 Z1425 91),Z5257,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2353,(R (R Z6576 u44 44) u108 108),Z2353,Z2353⟩,⟨(R u57 Z2954 57),Z7235,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z826,Z4300,Z826,Z826⟩,⟨(R u91 Z1586 91),Z5678,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2554,Z6927,Z2554,Z2554⟩,⟨Z3203,Z7399,Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3263,Z7440,(R u1 Z11 1)⟩,⟨(R u86 Z920 86),Z4436,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1648,Z5755,Z1648,Z1648⟩,⟨Z2587,Z6955,Z2587,Z2587⟩⟩,⟨⟨(R u65 Z434 65),Z3540,(R (R Z7668 u44 44) u108 108),(R u65 Z434 65)⟩,⟨(R u86 Z1147 86),Z4684,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u101 Z1892 101),Z6090,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2693,Z7051,Z2693,Z2693⟩⟩,⟨⟨Z660,Z3763,(R (R Z7823 u44 44) u108 108),Z660⟩,⟨Z1352,Z5148,Z1352,Z1352⟩,⟨Z2148,Z6364,Z2148,Z2148⟩,⟨(R u40 Z2871 40),(R Z7144 u64 64),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z755,Z4112,Z755,Z755⟩,⟨Z1501,Z5376,Z1501,Z1501⟩,⟨Z2388,(R Z6672 u64 64),Z2388,Z2388⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7296,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3306,(R (R Z7471 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u91 Z980 91),Z4500,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5783,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2632,Z6986,Z2632,Z2632⟩⟩,⟨⟨Z488,Z3595,Z7691,Z488⟩,⟨Z1184,Z5046,Z1184,Z1184⟩,⟨(R u37 Z1913 37),Z6134,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u101 Z2738 101),Z7070,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z681,Z3817,Z681,Z681⟩,⟨(R u91 Z1380 91),Z5171,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2207,Z6470,Z2207,Z2207⟩,⟨(R u57 Z2915 57),(R Z7169 u64 64),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z777,Z4180,Z777,Z777⟩,⟨(R u86 Z1534 86),Z5567,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2430,(R (R Z6894 u44 44) u108 108),Z2430,Z2430⟩,⟨(R u57 Z3118 57),Z7334,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3372,Z7507,(R u68 Z187 68)⟩,⟨(R u68 Z1029 68),Z4560,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1786,Z5839,Z1786,Z1786⟩,⟨Z2655,(R Z7008 u64 64),Z2655,Z2655⟩⟩,⟨⟨(R u91 Z541 91),Z3639,(R Z7740 u64 64),(R u91 Z541 91)⟩,⟨(R u8 Z1218 8),Z5074,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z1970 37),Z6194,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2790,Z7091,Z2790,Z2790⟩⟩,⟨⟨Z703,Z3862,Z703,Z703⟩,⟨(R u27 Z1397 27),Z5190,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2316 101),(R (R Z6541 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2942 121),Z7198,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z804,Z4248,Z804,Z804⟩,⟨(R u27 Z1558 27),Z5636,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6912,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3186,(R (R Z7377 u44 44) u108 108),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3443,Z7633,(R (R Z347 u69 69) u72 72)⟩,⟨(R u86 (R u85 Z1125 85) 86),Z4628,(R u86 (R u85 Z1125 85) 86),(R u86 (R u85 Z1125 85) 86)⟩,⟨Z1847,Z6044,Z1847,Z1847⟩,⟨Z2676,(R Z7033 u64 64),Z2676,Z2676⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3708,(R (R Z7776 u44 44) u108 108),(R (R Z591 u4 4) u44 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5111,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u40 (R u8 Z2031 8) 40),Z6308,(R u40 (R u8 Z2031 8) 40),(R u40 (R u8 Z2031 8) 40)⟩,⟨Z2839,Z7125,Z2839,Z2839⟩⟩,⟨⟨Z721,Z3886,Z721,Z721⟩,⟨(R u91 Z1429 91),Z5282,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2362,Z6596,Z2362,Z2362⟩,⟨(R u121 Z2974 121),Z7251,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z830,Z4372,Z830,Z830⟩,⟨(R u91 Z1596 91),Z5686,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2563,Z6935,Z2563,Z2563⟩,⟨Z3208,Z7405,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3294,Z7447,(R u65 Z25 65)⟩,⟨(R Z933 u66 66),Z4452,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1652,Z5764,Z1652,Z1652⟩,⟨Z2591,Z6971,Z2591,Z2591⟩⟩,⟨⟨(R u65 Z450 65),Z3563,(R (R (R Z7672 u44 44) u64 64) u108 108),(R u65 Z450 65)⟩,⟨Z1158,Z4696,Z1158,Z1158⟩,⟨(R u101 Z1898 101),(R Z6098 u64 64),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2697,Z7056,Z2697,Z2697⟩⟩,⟨⟨(R Z669 u69 69),Z3784,(R (R Z7827 u44 44) u108 108),(R Z669 u69 69)⟩,⟨Z1356,Z5154,Z1356,Z1356⟩,⟨Z2161,Z6393,Z2161,Z2161⟩,⟨Z2887,(R (R Z7155 u44 44) u108 108),Z2887,Z2887⟩⟩,⟨⟨Z760,Z4128,Z760,Z760⟩,⟨Z1507,Z5383,Z1507,Z1507⟩,⟨Z2394,Z6702,Z2394,Z2394⟩,⟨(R (R Z3075 u44 44) u64 64),Z7301,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3310,Z7475,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1002,Z4516,Z1002,Z1002⟩,⟨Z1733,Z5796,Z1733,Z1733⟩,⟨Z2642,Z6992,Z2642,Z2642⟩⟩,⟨⟨Z498,Z3602,Z7701,Z498⟩,⟨(R u85 Z1189 85),Z5059,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1937 101),Z6148,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7076,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z685,Z3824,Z685,Z685⟩,⟨(R u91 Z1384 91),Z5176,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2220 u108 108),Z6480,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2929 57),Z7176,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u8 Z785 8),Z4188,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1538,Z5594,Z1538,Z1538⟩,⟨Z2434,Z6898,Z2434,Z2434⟩,⟨(R u121 Z3138 121),Z7340,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3378,Z7517,(R u68 (R Z191 u66 66) 68)⟩,⟨(R u68 Z1034 68),Z4576,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1799,Z5850,Z1799,Z1799⟩,⟨Z2660,(R (R Z7019 u44 44) u108 108),Z2660,Z2660⟩⟩,⟨⟨(R u91 Z550 91),Z3645,(R (R Z7751 u44 44) u108 108),(R u91 Z550 91)⟩,⟨(R Z1223 u22 22),Z5082,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u101 Z1995 101),Z6210,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u86 Z2795 86),Z7109,(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨Z707,Z3868,Z707,Z707⟩,⟨(R u27 Z1401 27),Z5199,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2325,Z6552,Z2325,Z2325⟩,⟨Z2946,Z7205,Z2946,Z2946⟩⟩,⟨⟨Z810,Z4268,Z810,Z810⟩,⟨(R u27 Z1565 27),Z5656,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2490 57),(R Z6916 u64 64),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3194,Z7383,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3465,Z7646,(R Z352 u69 69)⟩,⟨(R u86 (R u85 Z1129 85) 86),Z4644,(R u86 (R u85 Z1129 85) 86),(R u86 (R u85 Z1129 85) 86)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6056,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2681,Z7037,Z2681,Z2681⟩⟩,⟨⟨(R u68 Z602 68),Z3742,(R (R Z7780 u44 44) u108 108),(R u68 Z602 68)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5115,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2093 121),Z6316,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2853,Z7131,Z2853,Z2853⟩⟩,⟨⟨Z726,Z4060,Z726,Z726⟩,⟨Z1457,Z5299,Z1457,Z1457⟩,⟨Z2369,(R (R Z6638 u44 44) u108 108),Z2369,Z2369⟩,⟨(R u121 Z2978 121),Z7259,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4388,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1620,Z5690,Z1620,Z1620⟩,⟨Z2571,Z6940,Z2571,Z2571⟩,⟨(R Z3232 u64 64),Z7409,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3298,Z7451,(R u65 Z32 65)⟩,⟨(R u27 Z954 27),Z4468,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1656,Z5773,Z1656,Z1656⟩,⟨Z2600,Z6976,Z2600,Z2600⟩⟩,⟨⟨Z472,Z3569,Z7676,Z472⟩,⟨(R u85 Z1175 85),Z4712,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1905,Z6110,Z1905,Z1905⟩,⟨(R u37 Z2703 37),(R (R Z7061 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z673,Z3794,Z7838,Z673⟩,⟨(R u27 Z1364 27),Z5159,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2166 u108 108),Z6454,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2894,Z7159,Z2894,Z2894⟩⟩,⟨⟨Z765,Z4148,Z765,Z765⟩,⟨Z1516,Z5403,Z1516,Z1516⟩,⟨Z2413,Z6884,Z2413,Z2413⟩,⟨Z3096,Z7308,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3314,Z7483,(R u65 Z125 65)⟩,⟨(R Z1013 u4 4),Z4532,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z1752,Z5805,Z1752,Z1752⟩,⟨Z2647,Z6997,Z2647,Z2647⟩⟩,⟨⟨(R Z507 u66 66),Z3615,(R (R Z7716 u44 44) u108 108),(R Z507 u66 66)⟩,⟨Z1199,Z5065,Z1199,Z1199⟩,⟨(R u101 Z1941 101),Z6161,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2758,(R Z7081 u64 64),Z2758,Z2758⟩⟩,⟨⟨Z689,Z3835,Z689,Z689⟩,⟨(R u91 Z1389 91),Z5180,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2278 37),Z6488,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2933 121),(R (R Z7181 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z789,Z4208,Z789,Z789⟩,⟨Z1542,Z5611,Z1542,Z1542⟩,⟨(R u40 Z2444 40),Z6902,(R u40 Z2444 40),(R u40 Z2444 40)⟩,⟨Z3158,Z7349,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3413,(R (R Z7547 u44 44) u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u86 (R u85 Z1070 85) 86),Z4596,(R u86 (R u85 Z1070 85) 86),(R u86 (R u85 Z1070 85) 86)⟩,⟨Z1815,Z5858,Z1815,Z1815⟩,⟨Z2664,Z7024,Z2664,Z2664⟩⟩,⟨⟨(R u91 Z558 91),Z3665,(R Z7758 u64 64),(R u91 Z558 91)⟩,⟨Z1232,Z5086,Z1232,Z1232⟩,⟨(R u101 Z1999 101),Z6226,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2811,Z7114,Z2811,Z2811⟩⟩,⟨⟨Z711,Z3876,Z711,Z711⟩,⟨(R u91 Z1421 91),Z5251,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2345,Z6561,Z2345,Z2345⟩,⟨(R u57 Z2950 57),(R (R Z7231 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z819,Z4284,Z819,Z819⟩,⟨(R u27 Z1572 27),Z5674,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2529 121),Z6922,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3198,(R Z7391 u64 64),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3493,Z7650,(R u8 Z361 8)⟩,⟨(R u86 Z1134 86),Z4657,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u37 Z1879 37),Z6064,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2685,Z7042,Z2685,Z2685⟩⟩,⟨⟨(R Z614 u108 108),Z3747,Z7791,(R Z614 u108 108)⟩,⟨Z1321,Z5129,Z1321,Z1321⟩,⟨(R u121 Z2106 121),Z6334,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2857,Z7135,Z2857,Z2857⟩⟩,⟨⟨Z739,Z4080,Z739,Z739⟩,⟨(R Z1473 u21 21),Z5312,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2377,(R (R Z6644 u44 44) u108 108),Z2377,Z2377⟩,⟨(R u121 Z2982 121),(R (R (R Z7277 u44 44) u64 64) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z904 u22 22),Z4404,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1630 u64 64),Z5702,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2578,Z6944,Z2578,Z2578⟩,⟨Z3239,Z7428,Z3239,Z3239⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34370 ok34370)
