import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s38002 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8523849851) (lf 286725) (lf 286725)) (node (lf 8412526040113757855876) (lf 1008913529116033048) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412670170696942895236) (lf 9150485867354883948574) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 64328745918533) (lf 107764152664132) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 1812111379) (lf 14167666970339759226976) (lf 1812111379) (lf 1812111379)) (node (lf 105015240155279) (lf 954870335063883822) (lf 105015240155279) (lf 105015240155279)) (node (lf 6376005711) (lf 9150422824656682041388) (lf 6376005711) (lf 6376005711)) (node (lf 66528037642341) (lf 11006345252) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 837756402579759250) (lf 3408183) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 134702322458773) (lf 1144030866671910996) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430036119) (lf 9371846814931498893376) (lf 14430036119) (lf 14430036119)) (node (lf 110016382146554406048989228) (lf 990869989521588238) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 4362346527) (lf 3318163) (lf 4362346527) (lf 4362346527)) (node (lf 68723839311901) (lf 8412490002516081475612) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053717661) (lf 9372026979807314968678) (lf 139103053717661) (lf 139103053717661)) (node (lf 132507057856689) (lf 8707745998485074772004) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1597603) (lf 8389566573) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 963877533110681628) (lf 1384489) (lf 1384489)) (node (lf 44535120453701) (lf 8486313014205142695976) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307766132933) (lf 90169483231246) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 83418980732527781374738436) (lf 3211535) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719401) (lf 1035935128759353396) (lf 3288719401) (lf 3288719401)) (node (lf 62128917192781) (lf 9371954890327439704108) (lf 62128917192781) (lf 62128917192781)) (node (lf 128108608659657) (lf 129754184122416) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10478020867438799962132) (lf 3408193) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564839) (lf 1035953271707844708) (lf 1564839) (lf 1564839)) (node (lf 16711852233) (lf 9371900862525073948744) (lf 16711852233) (lf 16711852233)) (node (lf 9298226494919463764140) (lf 990873288056471572) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 123705863938201) (lf 3309929) (lf 123705863938201) (lf 123705863938201)) (node (lf 4228341791) (lf 7084387479601361141788) (lf 4228341791) (lf 4228341791)) (node (lf 105784551419033653416149022) (lf 12013928496) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2007251) (lf 8781713125362212110384) (lf 2007251) (lf 2007251)))) (node (node (node (lf 4764852231) (lf 8523833455) (lf 4764852231) (lf 4764852231)) (node (lf 1044936279962468516) (lf 1135014319085289502) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 630851) (lf 9298059825442386935848) (lf 630851) (lf 630851)) (node (lf 61029942616163) (lf 107762072190996) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 2080579607) (lf 3244315) (lf 2080579607) (lf 2080579607)) (node (lf 97318524526761) (lf 1144021520219095098) (lf 97318524526761) (lf 97318524526761)) (node (lf 51132995510293) (lf 9298239972726016966702) (lf 51132995510293) (lf 51132995510293)) (node (lf 132506789159081) (lf 130855037943876) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 52231030431771) (lf 3342663) (lf 52231030431771) (lf 52231030431771)) (node (lf 12416622761) (lf 1144050657881211000) (lf 12416622761) (lf 12416622761)) (node (lf 6376087579) (lf 9371981927318366765128) (lf 6376087579) (lf 6376087579)) (node (lf 140203907735727) (lf 8707908119275567382548) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1368227) (lf 3473779) (lf 1368227) (lf 1368227)) (node (lf 4362575905) (lf 8855392004271011168284) (lf 4362575905) (lf 4362575905)) (node (lf 9371950412022486253726) (lf 16577708126) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 8389566565) (lf 8560289157077627813956) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 3154370575) (lf 8523817073) (lf 3154370575) (lf 3154370575)) (node (lf 15906218149) (lf 1144021519011135528) (lf 15906218149) (lf 15906218149)) (node (lf 1925315) (lf 9298194933431208296488) (lf 1925315) (lf 1925315)) (node (lf 9076870068535266394310) (lf 122056126218266) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 88520954929301) (lf 3424553) (lf 88520954929301) (lf 88520954929301)) (node (lf 434227) (lf 1035937878545055816) (lf 434227) (lf 434227)) (node (lf 16443416773) (lf 9372080995515052818484) (lf 16443416773) (lf 16443416773)) (node (lf 16846266603) (lf 127558247841886) (lf 16846266603) (lf 16846266603))) (node (node (lf 105014032031887) (lf 3539285) (lf 105014032031887) (lf 105014032031887)) (node (lf 1126004372998078618) (lf 6641584557038233780252) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725987057693) (lf 9372026976508780085344) (lf 68725987057693) (lf 68725987057693)) (node (lf 62129856913489) (lf 999887084515196960) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99517145063587) (lf 3539325) (lf 99517145063587) (lf 99517145063587)) (node (lf 1614019) (lf 9150620974244193681436) (lf 1614019) (lf 1614019)) (node (lf 123709958095008) (lf 98417297031204) (lf 123709958095008) (lf 123709958095008)) (node (lf 9298276040562678857908) (lf 1071984262045827152) (lf 9298276040562678857908) (lf 9298276040562678857908))))) (node (node (node (node (lf 548883) (lf 17114833147) (lf 548883) (lf 548883)) (node (lf 6912532515) (lf 1116999920173121560) (lf 6912532515) (lf 6912532515)) (node (lf 98530627489893313900199942) (lf 9298239963929923944478) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280612) (lf 1112516664463523908) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14161191059) (lf 3227907) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 1080971124630487086) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 9298023798844391161900) (lf 7449731143) (lf 7449731143)) (node (lf 66527500738601) (lf 120957285662756) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 981886983952621714) (lf 3522871) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1098977826827436180) (lf 1080981571400237142) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14430150857) (lf 9371954901322555981888) (lf 14430150857) (lf 14430150857)) (node (lf 139104396091627) (lf 8707854072781503954958) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 6509830173) (lf 3195235) (lf 6509830173) (lf 6509830173)) (node (lf 68723570745373) (lf 9371720694350722990108) (lf 68723570745373) (lf 68723570745373)) (node (lf 9298167940976811278492) (lf 9372081032898448162936) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 132507124990128) (lf 7305793455477668479024) (lf 132507124990128) (lf 132507124990128)))) (node (node (node (lf 303109) (lf 8389369917) (lf 303109) (lf 303109)) (node (lf 7046832169) (lf 1116999920441557020) (lf 7046832169) (lf 7046832169)) (node (lf 5436416071) (lf 8486340035802906968104) (lf 5436416071) (lf 5436416071)) (node (lf 128108474179749) (lf 108861181181966) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 99516339658901) (lf 3326223) (lf 99516339658901) (lf 99516339658901)) (node (lf 7583703087) (lf 1144013269854871604) (lf 7583703087) (lf 7583703087)) (node (lf 101553901350691461298487368) (lf 9150620983040286703660) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132506789404841) (lf 655420) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 121506840682651) (lf 3547567) (lf 121506840682651) (lf 121506840682651)) (node (lf 2023591) (lf 1144039662764933220) (lf 2023591) (lf 2023591)) (node (lf 16711950489) (lf 8412724213885960978504) (lf 16711950489) (lf 16711950489)) (node (lf 69826572574823) (lf 8117450179329202356244) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1008894837821505688) (lf 3260781) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12953575599) (lf 8412553052910864777244) (lf 12953575599) (lf 12953575599)) (node (lf 123710025162911) (lf 2023484) (lf 123710025162911) (lf 123710025162911)) (node (lf 2056419) (lf 1071964470836232252) (lf 2056419) (lf 2056419)))) (node (node (node (lf 13355901063) (lf 140204578824415) (lf 13355901063) (lf 13355901063)) (node (lf 102266259734690) (lf 878300894658461736) (lf 102266259734690) (lf 102266259734690)) (node (lf 876623) (lf 8412724196293774934056) (lf 876623) (lf 876623)) (node (lf 61029808365639) (lf 122055723565076) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10268893319) (lf 3490077) (lf 10268893319) (lf 10268893319)) (node (lf 132503030849705) (lf 1008913531800387648) (lf 132503030849705) (lf 132503030849705)) (node (lf 12544308438262509879316) (lf 9297996781644673400884) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8855486620552901755048) (lf 127556637229126) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 86441664369572614550765582) (lf 3260747) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953526425) (lf 6198817661073102192664) (lf 12953526425) (lf 12953526425)) (node (lf 14832853203) (lf 9298276015816687157320) (lf 14832853203) (lf 14832853203)) (node (lf 9372026984762366017742) (lf 8117360110635189665818) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 29139809902627) (lf 3408249) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115288670369) (lf 8265105201110486532124) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690051105) (lf 15839158380) (lf 53332690051105) (lf 53332690051105)) (node (lf 7852564533) (lf 1062958370958999622) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 113261375774854) (lf 8523751489) (lf 113261375774854) (lf 113261375774854)) (node (lf 26941189316623) (lf 900827139401121836) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448837) (lf 9372026945722454507560) (lf 5436448837) (lf 5436448837)) (node (lf 9076870067985174806694) (lf 90170691190816) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12416393365) (lf 3408175) (lf 12416393365) (lf 12416393365)) (node (lf 1482931) (lf 1135017065582231563) (lf 1482931) (lf 1482931)) (node (lf 121510330671253) (lf 9371846811632964010042) (lf 121510330671253) (lf 121510330671253)) (node (lf 1958123) (lf 130857453863016) (lf 1958123) (lf 1958123))) (node (node (lf 7010483411371519295630) (lf 3490135) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723839311931) (lf 8264898035527627112476) (lf 68723839311931) (lf 68723839311931)) (node (lf 105180088500219139439820828) (lf 8855473108646722584676) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 7584194665) (lf 1044923081460154400) (lf 7584194665) (lf 7584194665))) (node (node (lf 99517413531813) (lf 3309953) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 9298275991627431346204) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 98417297195044) (lf 15504023779) (lf 15504023779)) (lf 974935)))) (node (node (node (node (lf 1204357) (lf 17114816747) (lf 1204357) (lf 1204357)) (node (lf 11342766215) (lf 878294296783290396) (lf 11342766215) (lf 11342766215)) (node (lf 127007083520135) (lf 8855211866882985787432) (lf 127007083520135) (lf 127007083520135)) (node (lf 107598678076773038304034852) (lf 127555362160720) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 878304193998700596) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449731087) (lf 8265042159511796252716) (lf 7449731087) (lf 7449731087)) (node (lf 62129453998121) (lf 130852890460196) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 51129505521691) (lf 3506491) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515699) (lf 1026943873429831776) (lf 1515699) (lf 1515699)) (node (lf 16711950551) (lf 9372026958916594040896) (lf 16711950551) (lf 16711950551)) (node (lf 139104396091565) (lf 7231844334202947633172) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 6510092321) (lf 3506533) (lf 6510092321) (lf 6510092321)) (node (lf 95509714816837451367415836) (lf 9297942725255005323292) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 53332690034775) (lf 16577052686) (lf 53332690034775) (lf 53332690034775)) (node (lf 958563) (lf 8781532981377116962864) (lf 958563) (lf 958563)))) (node (node (node (lf 4630814725) (lf 139104664527069) (lf 4630814725) (lf 4630814725)) (node (lf 128104984289447) (lf 878300893987373086) (lf 128104984289447) (lf 128104984289447)) (node (lf 7047028805) (lf 7379562412976084877352) (lf 7047028805) (lf 7047028805)) (node (lf 134705543946405) (lf 127552879132686) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 117110136348821) (lf 3277077) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362477613) (lf 954870335869190202) (lf 4362477613) (lf 4362477613)) (node (lf 14698586323) (lf 9298276000423524368428) (lf 14698586323) (lf 14698586323)) (node (lf 136905372803301) (lf 15838576700) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 120957017759898) (lf 3260741) (lf 120957017759898) (lf 120957017759898)) (node (lf 3825639449) (lf 1144040762276560998) (lf 3825639449) (lf 3825639449)) (node (lf 1117015867253227672) (lf 9298167929425630068808) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 69826438291503) (lf 891794095449096212) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1008911880453062808) (lf 3211631) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12819325087) (lf 8265042150715703230492) (lf 12819325087) (lf 12819325087)) (node (lf 140202699612319) (lf 16577511494) (lf 140202699612319) (lf 140202699612319)) (node (lf 1859763) (lf 8707755023276515573828) (lf 1859763) (lf 1859763)))) (node (node (node (lf 335897) (lf 1148555360443678910) (lf 335897) (lf 335897)) (node (lf 128655344124066) (lf 954870334661230632) (lf 128655344124066) (lf 128655344124066)) (node (lf 1695949) (lf 9371954888128416448552) (lf 1695949) (lf 1695949)) (node (lf 108203214782563847118569510) (lf 87971265249306) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 10671546503) (lf 3457315) (lf 10671546503) (lf 10671546503)) (node (lf 132504104607917) (lf 1116999922857476160) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916741) (lf 8265042163909842763828) (lf 14295916741) (lf 14295916741)) (node (lf 1925227) (lf 14898937936) (lf 1925227) (lf 1925227))) (node (node (lf 122606352326811) (lf 3211601) (lf 122606352326811) (lf 122606352326811)) (node (lf 16711622809) (lf 8855446045267516456984) (lf 16711622809) (lf 16711622809)) (node (lf 16846151899) (lf 9150621006130030886998) (lf 16846151899) (lf 16846151899)) (node (lf 9372026984762097385646) (lf 990876586591518746) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 55528894308389) (lf 3506553) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115624206496) (lf 9150593952646429409308) (lf 106115624206496) (lf 106115624206496)) (node (lf 53332555735073) (lf 15973376110) (lf 53332555735073) (lf 53332555735073)) (node (lf 16712114389) (lf 8707908146763358076998) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 401423) (lf 8389599297) (lf 401423) (lf 401423)) (node (lf 11142328850567662002190) (lf 1026927928967725100) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 7315497029) (lf 9371729710346070769708) (lf 7315497029) (lf 7315497029)) (node (lf 57731273498697) (lf 108862389141536) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 32437673631771) (lf 3309873) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482805) (lf 1144024269602144328) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 9298194943326812946490) (lf 52232641372183) (lf 52232641372183)) (node (lf 68726792478821) (lf 8117234003248553295886) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 8191210140627843072142) (lf 3277149) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 33539064438813) (lf 9150341751067296202780) (lf 33539064438813) (lf 33539064438813)) (node (lf 105181121531399715324264476) (lf 9150666049822886068324) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 7584194609) (lf 8781695102167609573408) (lf 7584194609) (lf 7584194609))) (node (node (lf 99517413499013) (lf 878288798956634136) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 9371702681051725103134) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8634112179769926238370) (lf 1044933531652653104) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 2023639)))) (node (node (node (node (lf 1335431) (lf 16846119099) (lf 1335431) (lf 1335431)) (node (lf 11745419399) (lf 878304192388087836) (lf 11745419399) (lf 11745419399)) (node (lf 8486430125394151096454) (lf 8412499016312405999656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307497681093) (lf 135805658841168) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 46731190542357) (lf 3211529) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941189365801) (lf 954870335466537012) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040845519) (lf 8265105209906579554348) (lf 16040845519) (lf 16040845519)) (node (lf 108807751488355205487591464) (lf 11811815472) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 33537319477269) (lf 3309885) (lf 33537319477269) (lf 33537319477269)) (node (lf 2023609) (lf 1080987068958376032) (lf 2023609) (lf 2023609)) (node (lf 16711868569) (lf 8486457146985404858440) (lf 16711868569) (lf 16711868569)) (node (lf 9298240007368016167116) (lf 7231916391796985692180) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 106113677910169) (lf 3424615) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592303) (lf 8264952078723155656732) (lf 4362592303) (lf 4362592303)) (node (lf 53332690001951) (lf 16577200160) (lf 53332690001951) (lf 53332690001951)) (node (lf 111830139851395718072385586) (lf 1071953475720052784) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 107763146588293) (lf 139105000063196) (lf 107763146588293) (lf 107763146588293)) (node (lf 128105521225897) (lf 1008913529518686238) (lf 128105521225897) (lf 128105521225897)) (node (lf 15638012103) (lf 8412616109902717845544) (lf 15638012103) (lf 15638012103)) (node (lf 9003056068993060733092) (lf 87970862596116) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7822230218758660702340) (lf 3490073) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62126769446953) (lf 1035935129162006586) (lf 62126769446953) (lf 62126769446953)) (node (lf 1744981) (lf 9371846805035894243374) (lf 1744981) (lf 1744981)) (node (lf 136904835899561) (lf 120959433146436) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 18144022454295) (lf 3211591) (lf 18144022454295) (lf 18144022454295)) (node (lf 8120705081) (lf 1144046255204073483) (lf 8120705081) (lf 8120705081)) (node (lf 1794139) (lf 9150611991234194735176) (lf 1794139) (lf 1794139)) (node (lf 110621361578709332299202606) (lf 999880487445594132) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10699552943005363372067) (lf 3309935) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 17114325151) (lf 9150485866255372320796) (lf 17114325151) (lf 17114325151)) (node (lf 8265145767599913156766) (lf 2023504) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8389599349) (lf 1062957271447371844) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 9740205152083657146372) (lf 8523849849) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 59927477755949) (lf 1035935127954047016) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695939) (lf 9298185926231953539112) (lf 1695939) (lf 1695939)) (node (lf 131407277777063) (lf 107762474844186) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1253401) (lf 3309861) (lf 1253401) (lf 1253401)) (node (lf 1080961229026328744) (lf 963880284506996808) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 117112149942421) (lf 9371954894725486215220) (lf 117112149942421) (lf 117112149942421)) (node (lf 7449960547) (lf 122060555403356) (lf 7449960547) (lf 7449960547))) (node (node (lf 122606352326799) (lf 3375445) (lf 122606352326799) (lf 122606352326799)) (node (lf 94905178124558541550665754) (lf 8264852999531353325596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 8855464099248444571744) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7584211053) (lf 7231862355198526914592) (lf 7584211053) (lf 7584211053))) (node (node (lf 88255274378863047984037892) (lf 3277179) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 9150611967044938924060) (lf 565315) (lf 565315)) (node (lf 15101321437) (lf 98415820800014) (lf 15101321437) (lf 15101321437)) (node (lf 16980549813) (lf 1044957166320730192) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 401441) (lf 8121098337) (lf 401441) (lf 401441)) (node (lf 11879702671) (lf 1135014320024813612) (lf 11879702671) (lf 11879702671)) (node (lf 15906611405) (lf 9297969755648862617644) (lf 15906611405) (lf 15906611405)) (node (lf 62129454243881) (lf 127554087092256) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 85232590957988797898440714) (lf 3473717) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 93091568025198314593337364) (lf 1035944475614822484) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967038163) (lf 9298276008120105762874) (lf 14967038163) (lf 14967038163)) (node (lf 68726792429645) (lf 6493992582353198022670) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 2214846493) (lf 3211615) (lf 2214846493) (lf 2214846493)) (node (lf 35738221977629) (lf 7084324429206577840156) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103322218709) (lf 9372063007504822370404) (lf 139103322218709) (lf 139103322218709)) (node (lf 7583965233) (lf 882795691481989156) (lf 7583965233) (lf 7583965233))) (node (node (lf 8412526040113757855906) (lf 878300893584719896) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377247941) (lf 8264916051025648255006) (lf 125908377247941) (lf 125908377247941)) (node (lf 55531981545509) (lf 107764152565820) (lf 55531981545509) (lf 55531981545509)) (lf 16712114361))))) (node (node (node (node (node (lf 548869) (lf 8389615723) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 1026927927625547800) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 9298059819944828796958) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930162274341) (lf 135802840023108) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1812127763) (lf 14167666970339222224960) (lf 1812127763) (lf 1812127763)) (node (lf 131404458762415) (lf 963877534318641198) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449747535) (lf 9297996777246626889772) (lf 7449747535) (lf 7449747535)) (node (lf 62129454227529) (lf 107763145932836) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 981871590655615122) (lf 3424567) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 828761849185206420) (lf 1008923977362178134) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122609976631447) (lf 8855446067257749012544) (lf 122609976631447) (lf 122609976631447)) (node (lf 110016824881924623630434348) (lf 8781532962685419290638) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 6509830175) (lf 3342687) (lf 6509830175) (lf 6509830175)) (node (lf 33538661785629) (lf 8486276978811053899804) (lf 33538661785629) (lf 33538661785629)) (node (lf 9298167940976811344076) (lf 9298276037806919712880) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 132507124990184) (lf 990882084149657636) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 873787397950718084) (lf 8389566557) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3288670245) (lf 1008913529384468508) (lf 3288670245) (lf 3288670245)) (node (lf 57729259987013) (lf 8855247895680004816936) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307766132901) (lf 96766553096206) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 83418980840616371454885892) (lf 3244303) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 62125695688745) (lf 1080971125033140276) (lf 62125695688745) (lf 62125695688745)) (node (lf 6510223433) (lf 8486529189186280128556) (lf 6510223433) (lf 6510223433)) (node (lf 128108608659625) (lf 130853695766576) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 85837127663781805736280084) (lf 3440961) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564823) (lf 1080989267981631588) (lf 1564823) (lf 1564823)) (node (lf 16711852185) (lf 9150548940839411433544) (lf 16711852185) (lf 16711852185)) (node (lf 9298240007367613317292) (lf 1044916484390223892) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 123708011454621) (lf 3178861) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523341883) (lf 7379535384781250838556) (lf 8523341883) (lf 8523341883)) (node (lf 105785658228184424664121374) (lf 11812134960) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2007219) (lf 891820483057057852) (lf 2007219) (lf 2007219)))) (node (node (node (lf 10134610055) (lf 8523735135) (lf 10134610055) (lf 10134610055)) (node (lf 1044936280432255142) (lf 1144021518340046878) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 745549) (lf 9371846801737359360040) (lf 745549) (lf 745549)) (node (lf 57731273482279) (lf 108861583835156) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 5838675991) (lf 3277083) (lf 5838675991) (lf 5838675991)) (node (lf 106114751783085) (lf 900827140743299136) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327135043605) (lf 9372026949020989390894) (lf 64327135043605) (lf 64327135043605)) (node (lf 136904835670185) (lf 13288210502) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 52228882882575) (lf 3162443) (lf 52228882882575) (lf 52228882882575)) (node (lf 12416622745) (lf 1144052856904466556) (lf 12416622745) (lf 12416622745)) (node (lf 6107586587) (lf 9150666034429723279432) (lf 6107586587) (lf 6107586587)) (node (lf 140203773485231) (lf 8781695095570539806740) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1859747) (lf 3539315) (lf 1859747) (lf 1859747)) (node (lf 4362477601) (lf 9150539909450900865052) (lf 4362477601) (lf 4362477601)) (node (lf 1843297) (lf 15570722920) (lf 1843297) (lf 1843297)) (node (lf 8389566549) (lf 8707908145663846449220) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 81605370723245044522893318) (lf 8523817057) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 130304007577765) (lf 878300894926897196) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925339) (lf 9371981909726180720680) (lf 1925339) (lf 1925339)) (node (lf 9076870068535266394278) (lf 127553684439066) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10805780631) (lf 3457321) (lf 10805780631) (lf 10805780631)) (node (lf 483379) (lf 1080973869248479243) (lf 483379) (lf 483379)) (node (lf 14295802005) (lf 8855301948771138011194) (lf 14295802005) (lf 14295802005)) (node (lf 1941739) (lf 129757271130206) (lf 1941739) (lf 1941739))) (node (node (lf 122606218076303) (lf 3359063) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738222026805) (lf 6862945485923151052828) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718556749) (lf 9298276029010826690656) (lf 68725718556749) (lf 68725718556749)) (node (lf 62129856913457) (lf 891800692518862880) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 125905424130211) (lf 3383707) (lf 125905424130211) (lf 125905424130211)) (node (lf 1630403) (lf 9150666010240467468316) (lf 1630403) (lf 1630403)) (node (lf 6913040483) (lf 882803944261713956) (lf 6913040483) (lf 6913040483)) (node (lf 991351) (lf 1071986461069115472) (lf 991351) (lf 991351))))) (node (node (node (node (lf 548899) (lf 16980599019) (lf 548899) (lf 548899)) (node (lf 6912598055) (lf 1135014318682636312) (lf 6912598055) (lf 6912598055)) (node (lf 98531217785703672605851654) (lf 9372026940224896368670) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598382910851810972958756) (lf 1112519962998456388) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 10403111059) (lf 3293443) (lf 10403111059) (lf 10403111059)) (node (lf 12819226767) (lf 1116999921649516590) (lf 12819226767) (lf 12819226767)) (node (lf 5302181903) (lf 9371810775139363586092) (lf 5302181903) (lf 5302181903)) (node (lf 57731139051561) (lf 122056797306916) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1286173) (lf 3359035) (lf 1286173) (lf 1286173)) (node (lf 466983) (lf 1117010368419266646) (lf 466983) (lf 466983)) (node (lf 16711868629) (lf 8855473088855513284672) (lf 16711868629) (lf 16711868629)) (node (lf 139104127639781) (lf 8781650056275731136526) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 4362346521) (lf 3375461) (lf 4362346521) (lf 4362346521)) (node (lf 95507501207548606221221916) (lf 7822203199355556839452) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9298154428528259072156) (lf 9529876494) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 132507124957360) (lf 882802289357127728) (lf 132507124957360) (lf 132507124957360)))) (node (node (node (lf 565253) (lf 68726792364093) (lf 565253) (lf 565253)) (node (lf 89464347826477860678582308) (lf 1135014318951071772) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7047028807) (lf 8855274917277769089064) (lf 7047028807) (lf 7047028807)) (node (lf 134706081079493) (lf 9530114062) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 117108525703317) (lf 3178773) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737416605737) (lf 1144021519816441908) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 9150666019036560490540) (lf 5839167571) (lf 5839167571)) (node (lf 136904835915977) (lf 14764703804) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 121506572230805) (lf 3178821) (lf 121506572230805) (lf 121506572230805)) (node (lf 9076653869361316282518) (lf 1080990367493259366) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711753881) (lf 8486511190180933402696) (lf 16711753881) (lf 16711753881)) (node (lf 62129856897071) (lf 8191237155624174780436) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 8265006124671624773784) (lf 3309933) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575583) (lf 9150422815860589019164) (lf 12953575583) (lf 12953575583)) (node (lf 123710025097375) (lf 13154803780) (lf 123710025097375) (lf 123710025097375)) (node (lf 2056403) (lf 891820483728162884) (lf 2056403) (lf 2056403)))) (node (node (node (lf 13356032135) (lf 140204578693311) (lf 13356032135) (lf 13356032135)) (node (lf 128654538801314) (lf 878304193193394216) (lf 128654538801314) (lf 128654538801314)) (node (lf 876611) (lf 8855446054063609479208) (lf 876611) (lf 876611)) (node (lf 61029808136231) (lf 127553281785876) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14429659287) (lf 3359007) (lf 14429659287) (lf 14429659287)) (node (lf 132504104607919) (lf 1026927930309902400) (lf 132504104607919) (lf 132504104607919)) (node (lf 12544308434414017740820) (lf 8855301945472603127860) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9150634525732254580904) (lf 129755660517446) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 88521357615255) (lf 3293515) (lf 88521357615255) (lf 88521357615255)) (node (lf 16711688377) (lf 8264952076524132401176) (lf 16711688377) (lf 16711688377)) (node (lf 16846135515) (lf 9372062992111659581512) (lf 16846135515) (lf 16846135515)) (node (lf 9372026984762366017710) (lf 882790193923850266) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 55528088969251) (lf 3424633) (lf 55528088969251) (lf 55528088969251)) (node (lf 869299194036617376) (lf 9150548916650155622428) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6510338129) (lf 15838666860) (lf 6510338129) (lf 6510338129)) (node (lf 7852433461) (lf 1071965570347958342) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 113261375897743) (lf 8523620417) (lf 113261375897743) (lf 113261375897743)) (node (lf 61026184060943) (lf 954870334929666092) (lf 61026184060943) (lf 61026184060943)) (node (lf 6241787981) (lf 9298275998224501112872) (lf 6241787981) (lf 6241787981)) (node (lf 1908841) (lf 96767761055776) (lf 1908841) (lf 1908841))) (node (node (lf 12416458905) (lf 3440943) (lf 12416458905) (lf 12416458905)) (node (lf 1532083) (lf 1135017070347386952) (lf 1532083) (lf 1532083)) (node (lf 9003002017000365523092) (lf 9150611983537613340730) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1925347) (lf 130857722298476) (lf 1925347) (lf 1925347))) (node (node (lf 8191075032088930599054) (lf 3539287) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 33539064504365) (lf 8412471988117571960860) (lf 33539064504365) (lf 33539064504365)) (node (lf 105181121531399715726983196) (lf 9150621013826612281444) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 62129722695761) (lf 1071944679627030560) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 125905692598437) (lf 3342721) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042054213) (lf 9372062967922403770396) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789603) (lf 882803945067020336) (lf 15369789603) (lf 15369789603)) (lf 2040055)))) (node (node (node (node (lf 1335429) (lf 17114816731) (lf 1335429) (lf 1335429)) (node (lf 15503532199) (lf 878296495806578716) (lf 15503532199) (lf 15503532199)) (node (lf 127008023109831) (lf 9150359772062875484200) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307766132963) (lf 135805256138832) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 1220629) (lf 3547567) (lf 1220629) (lf 1220629)) (node (lf 131404458745999) (lf 878307492533633076) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966972615) (lf 8855337969871575646252) (lf 14966972615) (lf 14966972615)) (node (lf 66527500509225) (lf 11811651632) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 33537051025429) (lf 3195197) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564857) (lf 1035951072684589152) (lf 1564857) (lf 1564857)) (node (lf 15101255833) (lf 9298276011418640646208) (lf 15101255833) (lf 15101255833)) (node (lf 132507057627309) (lf 7231862348601457147924) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 88521357631641) (lf 3539301) (lf 88521357631641) (lf 88521357631641)) (node (lf 95509714830349899516968988) (lf 6862999529118679597084) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 69825498701915) (lf 12013748250) (lf 69825498701915) (lf 69825498701915)) (node (lf 958547) (lf 990888681219424304) (lf 958547) (lf 958547)))) (node (node (node (lf 11074183301) (lf 1139548161054703836) (lf 11074183301) (lf 11074183301)) (node (lf 101716705222821) (lf 878307491057238046) (lf 101716705222821) (lf 101716705222821)) (node (lf 7047094345) (lf 8855301938875533361192) (lf 7047094345) (lf 7047094345)) (node (lf 9003074085041039229124) (lf 129751902421006) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 6641530511650192507012) (lf 3375385) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446957) (lf 963877535123947578) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698602707) (lf 9372062976718496792620) (lf 14698602707) (lf 14698602707)) (node (lf 132506789388489) (lf 15972810812) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 120956816408724) (lf 3293509) (lf 120956816408724) (lf 120956816408724)) (node (lf 8120639541) (lf 1117024662070427760) (lf 8120639541) (lf 8120639541)) (node (lf 1117010369560772760) (lf 9371954905720602493000) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 110621361578709332567834702) (lf 8117459186528457113620) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1335331) (lf 3244399) (lf 1335331) (lf 1335331)) (node (lf 17114325179) (lf 8412616103305648078876) (lf 17114325179) (lf 17114325179)) (node (lf 140202699579551) (lf 655411) (lf 140202699579551) (lf 140202699579551)) (node (lf 1728691) (lf 8781541999571487998020) (lf 1728691) (lf 1728691)))) (node (node (node (lf 598041) (lf 1148555360443547838) (lf 598041) (lf 598041)) (node (lf 1417261) (lf 963877533915988008) (lf 1417261) (lf 1417261)) (node (lf 1679555) (lf 8486529186987256873000) (lf 1679555) (lf 1679555)) (node (lf 131407277777123) (lf 90170288537626) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 14429708439) (lf 3178789) (lf 14429708439) (lf 14429708439)) (node (lf 132504104607913) (lf 1135014321366990912) (lf 132504104607913) (lf 132504104607913)) (node (lf 14295916693) (lf 8855337974269622157364) (lf 14295916693) (lf 14295916693)) (node (lf 7449976939) (lf 15570108496) (lf 7449976939) (lf 7449976939))) (node (node (lf 88521357582479) (lf 3244369) (lf 88521357582479) (lf 88521357582479)) (node (lf 9150449853405299277976) (lf 9372026936926361485336) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14967070875) (lf 9150666042126304673878) (lf 14967070875) (lf 14967070875)) (node (lf 9372022478413690945710) (lf 999883785980477466) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 55528894341157) (lf 3539321) (lf 55528894341157) (lf 55528894341157)) (node (lf 869299194036617376) (lf 9298167905236374257692) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6510321697) (lf 15972884590) (lf 6510321697) (lf 6510321697)) (node (lf 16712114357) (lf 8781713137456840015942) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 663567) (lf 8389533793) (lf 663567) (lf 663567)) (node (lf 91277957943850287122137102) (lf 1035935128222482476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7315628109) (lf 6862999537914772619308) (lf 7315628109) (lf 7315628109)) (node (lf 57731273498665) (lf 10738073632) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 85231410240267290920763402) (lf 3375413) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 33538930286613) (lf 963886881576763476) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104422856248672278) (lf 9150666026733141884986) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727060930661) (lf 693632411967373326) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 8191210140077751713934) (lf 3293533) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570860077) (lf 9297915703657241051164) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218715) (lf 9298240002412830916708) (lf 139103322218715) (lf 139103322218715)) (node (lf 62129722499121) (lf 7231916400593078714404) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 125906229502117) (lf 878294296514854936) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 6641602572536254922782) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 1062947930162167856) (lf 1876069) (lf 1876069)) (lf 2039929)))) (node (node (node (node (lf 1597575) (lf 9372081034554964132026) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 878307490923020316) (lf 15503581351) (lf 15503581351)) (node (lf 8486466154191170060422) (lf 7084360464600666636328) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307497681061) (lf 81373390077966) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 46732801155093) (lf 3227913) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622125) (lf 963877534721294388) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966972559) (lf 9371909854331165917228) (lf 14966972559) (lf 14966972559)) (node (lf 108807751488355205353373736) (lf 120958090969136) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 51129505521685) (lf 3326269) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564851) (lf 1117015865977405536) (lf 1564851) (lf 1564851)) (node (lf 15101239497) (lf 8855392028460266979400) (lf 15101239497) (lf 15101239497)) (node (lf 9298240007368016167084) (lf 8117360107336654782484) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 123705863954585) (lf 3457383) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592287) (lf 8855247889082935050268) (lf 4362592287) (lf 4362592287)) (node (lf 69825498701855) (lf 12013830180) (lf 69825498701855) (lf 69825498701855)) (node (lf 2023669) (lf 8191345257408394657840) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1105927) (lf 1139548161054703836) (lf 1105927) (lf 1105927)) (node (lf 828759099802173604) (lf 1026927928028200990) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 15638012101) (lf 8486403086197690269736) (lf 15638012101) (lf 15638012101)) (node (lf 9003074083391570215076) (lf 90169885884436) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7822230220957683957892) (lf 3522841) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7583703081) (lf 1080971125435793466) (lf 7583703081) (lf 7583703081)) (node (lf 51132995625029) (lf 9150611976940543574062) (lf 51132995625029) (lf 51132995625029)) (node (lf 128108474212521) (lf 122058944790596) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 52229017165851) (lf 3227975) (lf 52229017165851) (lf 52229017165851)) (node (lf 8120639529) (lf 1144046255204073539) (lf 8120639529) (lf 8120639529)) (node (lf 6376104027) (lf 9371972920119112007752) (lf 6376104027) (lf 6376104027)) (node (lf 140203907735787) (lf 8191345242015231868948) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11208532131) (lf 3482023) (lf 11208532131) (lf 11208532131)) (node (lf 1581121) (lf 9298059818845317169180) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161194654) (lf 14765416540) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 8121131109) (lf 1071964470836330564) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 122891) (lf 8523849841) (lf 122891) (lf 122891)) (node (lf 59927477723173) (lf 1080971124227833896) (lf 59927477723173) (lf 59927477723173)) (node (lf 1794255) (lf 9371972902526925963304) (lf 1794255) (lf 1794255)) (node (lf 128108608413863) (lf 108861986488346) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2214797333) (lf 3326245) (lf 2214797333) (lf 2214797333)) (node (lf 1080969475564880044) (lf 1008916280780783688) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14832804037) (lf 9371972909123995729972) (lf 14832804037) (lf 14832804037)) (node (lf 8255299691) (lf 127558113624156) (lf 8255299691) (lf 8255299691))) (node (node (lf 122608365609119) (lf 3391829) (lf 122608365609119) (lf 122608365609119)) (node (lf 11585104751532957909018) (lf 9150296715071022415900) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810525) (lf 8855473106447699329120) (lf 1810525) (lf 1810525)) (node (lf 62129856946257) (lf 7231916398394055458848) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 88255274414891845003001860) (lf 3375485) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581699) (lf 9298185919634883772444) (lf 581699) (lf 581699)) (node (lf 123710025212065) (lf 98416223453204) (lf 123710025212065) (lf 123710025212065)) (node (lf 16443547861) (lf 1062971565098647632) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 663585) (lf 8121098305) (lf 663585) (lf 663585)) (node (lf 16040468655) (lf 1144021519279570988) (lf 16040468655) (lf 16040468655)) (node (lf 129757137707204) (lf 9371756731943835041836) (lf 129757137707204) (lf 129757137707204)) (node (lf 66527500755017) (lf 129753110380576) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 102815008792731) (lf 3506485) (lf 102815008792731) (lf 102815008792731)) (node (lf 93091568007182266614972436) (lf 1080980471888609364) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430134471) (lf 8265042170506912530496) (lf 14430134471) (lf 14430134471)) (node (lf 68726792429613) (lf 738668409583337486) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 35736342749213) (lf 3244383) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723839311925) (lf 7379472334386467536924) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709890928797) (lf 9372081021903331885156) (lf 123709890928797) (lf 123709890928797)) (node (lf 132507192107241) (lf 882795692287361060) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8412490009117514285188) (lf 878307490654584856) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172896167502018) (lf 9371720695450234617886) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 59930430971973) (lf 107760126033980) (lf 59930430971973) (lf 59930430971973)) (lf 16712016057))))) (node (node (node (node (node (lf 155655) (lf 8389615675) (lf 155655) (lf 155655)) (node (lf 3154452519) (lf 1035935126880305176) (lf 3154452519) (lf 3154452519)) (node (lf 1630279) (lf 9371846796239801221150) (lf 1630279) (lf 1630279)) (node (lf 64328208785445) (lf 1112511166905303108) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 10134659219) (lf 3162371) (lf 10134659219) (lf 10134659219)) (node (lf 131403519221903) (lf 1008913530592428078) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465167) (lf 7379562415175108132908) (lf 5436465167) (lf 5436465167)) (node (lf 62129454227497) (lf 108862657576996) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 981886983952629915) (lf 3473719) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1098979476296319140) (lf 1026938375871692886) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798001593970114710) (lf 9150593972437638709312) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 110016824868412175078228012) (lf 891790796914212878) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 35736342732825) (lf 3514795) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723570810925) (lf 9150359765465805717532) (lf 68723570810925) (lf 68723570810925)) (node (lf 8265136760400524181660) (lf 9372063014101892137072) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1085498367919587504) (lf 1062939679261327396) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1089541) (lf 8389501021) (lf 1089541) (lf 1089541)) (node (lf 57727649128485) (lf 1026927927893983260) (lf 57727649128485) (lf 57727649128485)) (node (lf 4899528773) (lf 9297969753449839362088) (lf 4899528773) (lf 4899528773)) (node (lf 134705812644037) (lf 9529950222) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 83418980840616371656237060) (lf 3260687) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362477615) (lf 1116999922052169780) (lf 4362477615) (lf 4362477615)) (node (lf 7583965257) (lf 9150611975841031946284) (lf 7583965257) (lf 7583965257)) (node (lf 136905372803303) (lf 13153894460) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10478164998020239958042) (lf 3506497) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2023615) (lf 1117018065000661092) (lf 2023615) (lf 2023615)) (node (lf 16711950537) (lf 9298122893429356281928) (lf 16711950537) (lf 16711950537)) (node (lf 1957999) (lf 7305793440084505690132) (lf 1957999) (lf 1957999))) (node (node (lf 123708011454617) (lf 3195245) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228243487) (lf 7822257242551085383708) (lf 4228243487) (lf 4228243487)) (node (lf 105785658228184424395685918) (lf 16577331248) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2056439) (lf 990899676335603772) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11208351879) (lf 8523735103) (lf 11208351879) (lf 11208351879)) (node (lf 1044936280432255140) (lf 878296496611885096) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 876621) (lf 8855401018067335692328) (lf 876621) (lf 876621)) (node (lf 61029942616135) (lf 9932767252) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 5838725143) (lf 3293467) (lf 5838725143) (lf 5838725143)) (node (lf 132503030849709) (lf 954870336271843392) (lf 132503030849709) (lf 132503030849709)) (node (lf 12544308438262509879364) (lf 9372080992216517935150) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9150666052579048063176) (lf 120959567364166) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 86441664369572614550798358) (lf 3195211) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16711622837) (lf 6641530511643681980440) (lf 16711622837) (lf 16711622837)) (node (lf 8255135771) (lf 9298239987019668127816) (lf 8255135771) (lf 8255135771)) (node (lf 140203773452463) (lf 720660606801412122) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1351717) (lf 3252619) (lf 1351717) (lf 1351717)) (node (lf 96716463925156082222497824) (lf 9298113862040845713436) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 53332690051153) (lf 16577790056) (lf 53332690051153) (lf 53332690051153)) (node (lf 8389566517) (lf 8781713136357328388164) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 95668115988614) (lf 8523817025) (lf 95668115988614) (lf 95668115988614)) (node (lf 129754184655012) (lf 878304193461829676) (lf 129754184655012) (lf 129754184655012)) (node (lf 1053962173398220994) (lf 9150666016837537234984) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9076843046387410583718) (lf 129752707727386) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 101715631349909) (lf 3522857) (lf 101715631349909) (lf 101715631349909)) (node (lf 417827) (lf 1080973874818842696) (lf 417827) (lf 417827)) (node (lf 16443416725) (lf 9298023806540972556346) (lf 16443416725) (lf 16443416725)) (node (lf 16040943843) (lf 130856782774366) (lf 16040943843) (lf 16040943843))) (node (node (lf 122608365592731) (lf 3408215) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738222026797) (lf 7379454319987958022172) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725718556701) (lf 9372063005305799114848) (lf 68725718556701) (lf 68725718556701)) (node (lf 7584211025) (lf 990879885126402080) (lf 7584211025) (lf 7584211025))) (node (node (lf 99517413499043) (lf 3211649) (lf 99517413499043) (lf 99517413499043)) (node (lf 1728707) (lf 9298239962830412316700) (lf 1728707) (lf 1728707)) (node (lf 7181475939) (lf 891811143516471332) (lf 7181475939) (lf 7181475939)) (lf 1040503)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16980599003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766243) (lf 1144021517937393688) (lf 11342766243) (lf 11342766243)) (node (lf 127007486189767) (lf 8412490009113151242280) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678058756990325784612) (lf 108863664291910) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 14161207443) (lf 3318163) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 1135014320159031342) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 7822320301741961707564) (lf 7449862223) (lf 7449862223)) (node (lf 66528037642313) (lf 127554355527716) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 18143888236565) (lf 3391803) (lf 18143888236565) (lf 18143888236565)) (node (lf 319511) (lf 1135024766928781398) (lf 319511) (lf 319511)) (node (lf 14430150809) (lf 9150666030031676768320) (lf 14430150809) (lf 14430150809)) (node (lf 139104396091621) (lf 6493947549655459119124) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 6509830169) (lf 3391845) (lf 6509830169) (lf 6509830169)) (node (lf 95509714830349899919687708) (lf 8855220867485170778140) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 9298167940976408625308) (lf 12013649934) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 132506990739632) (lf 8560172052492199690288) (lf 132506990739632) (lf 132506990739632)))) (node (node (node (lf 2483200005) (lf 114852565098911132447113276) (lf 2483200005) (lf 2483200005)) (node (lf 97318121824421) (lf 1144021518205829148) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874309) (lf 9150422822457658785832) (lf 57729796874309) (lf 57729796874309)) (node (lf 134706081079461) (lf 120955809267726) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 99516071190661) (lf 3195157) (lf 99516071190661) (lf 99516071190661)) (node (lf 3288703017) (lf 878307492936286266) (lf 3288703017) (lf 3288703017)) (node (lf 6107603027) (lf 9298239971626505338924) (lf 6107603027) (lf 6107603027)) (node (lf 136904835915945) (lf 14898937916) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 121506840682645) (lf 3195205) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362543157) (lf 1117019164512288870) (lf 4362543157) (lf 4362543157)) (node (lf 1117015867253227720) (lf 8855446071655795523656) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 69826572574767) (lf 8560172037099036901396) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1008911880453079196) (lf 3342701) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 17114341567) (lf 9298023790048298139676) (lf 17114341567) (lf 17114341567)) (node (lf 140202833862815) (lf 16577495108) (lf 140202833862815) (lf 140202833862815)) (node (lf 2056371) (lf 8117459212916736180292) (lf 2056371) (lf 2056371)))) (node (node (node (lf 891803995751956615) (lf 140203773386943) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 128655344124076) (lf 878307491728326696) (lf 128655344124076) (lf 128655344124076)) (node (lf 876635) (lf 9150593959243499175976) (lf 876635) (lf 876635)) (node (lf 108203214782563847118798886) (lf 129752305074196) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10671546515) (lf 3473695) (lf 10671546515) (lf 10671546515)) (node (lf 106114751766697) (lf 1035935129564659776) (lf 106114751766697) (lf 106114751766697)) (node (lf 12544308438262509764628) (lf 9298023803242437673012) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9150666052579047833768) (lf 130855172161606) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 88521357615247) (lf 3342667) (lf 88521357615247) (lf 88521357615247)) (node (lf 12416524441) (lf 8264979098121896673304) (lf 12416524441) (lf 12416524441)) (node (lf 14832853147) (lf 9372081006510169096264) (lf 14832853147) (lf 14832853147)) (node (lf 8855513644349823500462) (lf 8117450182627737239578) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 29140078370853) (lf 3449251) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115624272048) (lf 9371909845535072895004) (lf 106115624272048) (lf 106115624272048)) (node (lf 6510338081) (lf 16577822828) (lf 6510338081) (lf 6510338081)) (node (lf 16980582645) (lf 8707854103567829532742) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 927837191354310790) (lf 8389599345) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11142112670088899641358) (lf 963877534184423468) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7315529805) (lf 9372062974519473537064) (lf 7315529805) (lf 7315529805)) (node (lf 62129454243941) (lf 10737909792) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 828750302635278484) (lf 3457327) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1466531) (lf 1144024264971190283) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 8855473085556978401338) (lf 1761367) (lf 1761367)) (node (lf 2056427) (lf 5682263785514463297550) (lf 2056427) (lf 2056427))) (node (node (lf 8191210140627843104918) (lf 3178845) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33539064504349) (lf 8486258964412544385052) (lf 33539064504349) (lf 33539064504349)) (node (lf 105181121531399715726917660) (lf 9298194966416557129828) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 62129722695729) (lf 8191345248612301635616) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 125906229469349) (lf 107215269134347) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115943860034904130) (lf 9372080982320913285148) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15772475619) (lf 1112496871911751728) (lf 15772475619) (lf 15772475619)) (lf 2089207)))) (node (node (node (node (lf 1597573) (lf 17114816699) (lf 1597573) (lf 1597573)) (node (lf 11745419427) (lf 878297595318222876) (lf 11745419427) (lf 11745419427)) (node (lf 8486466157489772093634) (lf 9297933724652820332584) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108474425541) (lf 129754385449040) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 15944596496403) (lf 3383707) (lf 15944596496403) (lf 15944596496403)) (node (lf 8781505959783715618958) (lf 900818886352863243) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040714439) (lf 9150485875051465343020) (lf 16040714439) (lf 16040714439)) (node (lf 108807751488355205487820872) (lf 107763951239216) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 51129237069845) (lf 3244349) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515687) (lf 1080987063388209163) (lf 1515687) (lf 1515687)) (node (lf 16711868617) (lf 9372062987713613070400) (lf 16711868617) (lf 16711868617)) (node (lf 139104127590605) (lf 738671708118220820) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 106113677910173) (lf 3359079) (lf 106113677910173) (lf 106113677910173)) (node (lf 1564735) (lf 7084360458003596869660) (lf 1564735) (lf 1564735)) (node (lf 53332690034719) (lf 16577151002) (lf 53332690034719) (lf 53332690034719)) (node (lf 1007699) (lf 999895880608383024) (lf 1007699) (lf 1007699)))) (node (node (node (lf 13221666949) (lf 139105000128748) (lf 13221666949) (lf 13221666949)) (node (lf 128104984289445) (lf 900827138461597726) (lf 128104984289445) (lf 128104984289445)) (node (lf 13490512069) (lf 7822320299542938452008) (lf 13490512069) (lf 13490512069)) (node (lf 9003074085041039229092) (lf 130851414065166) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7822122132367603810436) (lf 3408153) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7583703085) (lf 1008913531397734458) (lf 7583703085) (lf 7583703085)) (node (lf 14430134419) (lf 9150422825756193669166) (lf 14430134419) (lf 14430134419)) (node (lf 132506789388457) (lf 108864805060676) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 120957017759892) (lf 3342661) (lf 120957017759892) (lf 120957017759892)) (node (lf 4362543145) (lf 1135039055815114819) (lf 4362543145) (lf 4362543145)) (node (lf 1117015867253129368) (lf 8486529204579442917448) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 110620845065368920025317422) (lf 8560181044298291658772) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2617548835) (lf 3260783) (lf 2617548835) (lf 2617548835)) (node (lf 12819226783) (lf 8486403079600620503068) (lf 12819226783) (lf 12819226783)) (node (lf 140202699514015) (lf 1466448) (lf 140202699514015) (lf 140202699514015)) (node (lf 9224480056518695862450) (lf 999906875724660804) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 598057) (lf 1148553160883421374) (lf 598057) (lf 598057)) (node (lf 33538393350181) (lf 1008913530189774888) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794253) (lf 8855464068462118993960) (lf 1794253) (lf 1794253)) (node (lf 128108608643271) (lf 96767358402586) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14429642887) (lf 3195173) (lf 14429642887) (lf 14429642887)) (node (lf 864788446912544936) (lf 1144021520621748288) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 121510330785989) (lf 9371846808334429126708) (lf 121510330785989) (lf 121510330785989)) (node (lf 7315742819) (lf 15838576720) (lf 7315742819) (lf 7315742819))) (node (node (lf 122606352326807) (lf 3260753) (lf 122606352326807) (lf 122606352326807)) (node (lf 1531963) (lf 9298275989428408090648) (lf 1531963) (lf 1531963)) (node (lf 14698569883) (lf 9298239994716249522262) (lf 14698569883) (lf 14698569883)) (node (lf 1974385) (lf 1044919782925271066) (lf 1974385) (lf 1974385))) (node (node (lf 88253503491431971867082756) (lf 3187075) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115221553312) (lf 9371954881531346681884) (lf 106115221553312) (lf 106115221553312)) (node (lf 6510223393) (lf 16577839214) (lf 6510223393) (lf 6510223393)) (node (lf 16980549861) (lf 999920069864292432) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 5436088335) (lf 8389533761) (lf 5436088335) (lf 5436088335)) (node (lf 11879702695) (lf 1080971124496269356) (lf 11879702695) (lf 11879702695)) (node (lf 14832738501) (lf 7084360466799689891884) (lf 14832738501) (lf 14832738501)) (node (lf 66528037642343) (lf 120957017227296) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 85232590831888008332066826) (lf 3391797) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 33538661720085) (lf 1008922877850550356) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419007622332438) (lf 9298239979323086733370) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 62129722662957) (lf 8117261024846317568014) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1318945) (lf 3342685) (lf 1318945) (lf 1318945)) (node (lf 68723570860061) (lf 6641602571436743295004) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766869) (lf 9372026978707803340900) (lf 139103053766869) (lf 139103053766869)) (node (lf 7584161873) (lf 792723699739787300) (lf 7584161873) (lf 7584161873))) (node (node (lf 125906229436549) (lf 878296495538143256) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115943859833552900) (lf 7379472335485979164702) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 57731139264581) (lf 1071955129416925232) (lf 57731139264581) (lf 57731139264581)) (lf 13872496543863466164280)))) (node (node (node (node (lf 1335443) (lf 2072701) (lf 1335443) (lf 1335443)) (node (lf 15503515783) (lf 900827138327379996) (lf 15503515783) (lf 15503515783)) (node (lf 8486466157489704943750) (lf 7379508369780556333096) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 125909316706469) (lf 84671925010446) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 46732801187861) (lf 3326217) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719405) (lf 1008913530995081268) (lf 3288719405) (lf 3288719405)) (node (lf 16040714383) (lf 8855446056262632734764) (lf 16040714383) (lf 16040714383)) (node (lf 132506789404901) (lf 122057602613296) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 51131384602653) (lf 3350935) (lf 51131384602653) (lf 51131384602653)) (node (lf 1466535) (lf 1135030264486920288) (lf 1466535) (lf 1466535)) (node (lf 16711950549) (lf 9150539933640156676168) (lf 16711950549) (lf 16711950549)) (node (lf 8855504637150434525356) (lf 882786895388966932) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 123708011454623) (lf 3539303) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523358271) (lf 9297969746852769595420) (lf 8523358271) (lf 8523358271)) (node (lf 69825364418591) (lf 16577232932) (lf 69825364418591) (lf 69825364418591)) (node (lf 2056437) (lf 8560280138883256778800) (lf 2056437) (lf 2056437)))) (node (node (node (lf 122887) (lf 139104597410012) (lf 122887) (lf 122887)) (node (lf 8560118009301034123428) (lf 1080971123556745246) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 127556839325892) (lf 8855337967672552390696) (lf 127556839325892) (lf 127556839325892)) (node (lf 9003074085041038983332) (lf 96766955749396) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7822230220957885309060) (lf 3162395) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7583834161) (lf 1116999922454822970) (lf 7583834161) (lf 7583834161)) (node (lf 46734814781461) (lf 9371972905825460846638) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905372803273) (lf 127556503011396) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 52229017165839) (lf 3260743) (lf 52229017165839) (lf 52229017165839)) (node (lf 8120639513) (lf 1144046259834699888) (lf 8120639513) (lf 8120639513)) (node (lf 6241869851) (lf 8855473093253559795784) (lf 6241869851) (lf 6241869851)) (node (lf 140203907735783) (lf 8560280123490093989908) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1351843) (lf 3359091) (lf 1351843) (lf 1351843)) (node (lf 4362592317) (lf 9371846795140289593372) (lf 4362592317) (lf 4362592317)) (node (lf 9371954918371161129118) (lf 16577691740) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 8121131093) (lf 8707854102468317904964) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 221195) (lf 8523849825) (lf 221195) (lf 221195)) (node (lf 11879686309) (lf 1116999921246863400) (lf 11879686309) (lf 11879686309)) (node (lf 1925327) (lf 8855473075661373751336) (lf 1925327) (lf 1925327)) (node (lf 131407143526599) (lf 10335420442) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3825410069) (lf 3375401) (lf 3825410069) (lf 3825410069)) (node (lf 1080969475564880040) (lf 1026930672914726923) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16443482325) (lf 9372026952319524274228) (lf 16443482325) (lf 16443482325)) (node (lf 16040960235) (lf 129757136912476) (lf 16040960235) (lf 16040960235))) (node (node (lf 87421577519247) (lf 3473749) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325083) (lf 9371657643955939688476) (lf 12819325083) (lf 12819325083)) (node (lf 68725987057749) (lf 9150666047623862812768) (lf 68725987057749) (lf 68725987057749)) (node (lf 62129856946225) (lf 792721500716531744) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88255274414894044026257412) (lf 3416479) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 9371972895929856196636) (lf 680003) (lf 680003)) (node (lf 15101321377) (lf 98417028759584) (lf 15101321377) (lf 15101321377)) (node (lf 16443547829) (lf 1071978764487606352) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 663601) (lf 8120967233) (lf 663601) (lf 663601)) (node (lf 97318524477583) (lf 878307492130979886) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 7084387488397454164012) (lf 1695823) (lf 1695823)) (node (lf 66527500754985) (lf 130852622024736) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 102815008776339) (lf 3522869) (lf 102815008776339) (lf 102815008776339)) (node (lf 101716973625493) (lf 1117009268907638868) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038151) (lf 8486403099391829803072) (lf 14967038151) (lf 14967038151)) (node (lf 110016824881924623630630988) (lf 7231916388498450808846) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 35736342749209) (lf 3277151) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738221912093) (lf 7822194192156302082076) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103322218701) (lf 9150666050922397696102) (lf 139103322218701) (lf 139103322218701)) (node (lf 132507192107185) (lf 8117450188125295378468) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8412526037914533249156) (lf 900827138058944536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7822338331541218279556) (lf 9371756724247253647390) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930430971941) (lf 891820490371940420) (lf 59930430971941) (lf 59930430971941)) (lf 1121531563521933496))))) (node (node (node (node (node (lf 286739) (lf 114248139091603012690067514) (lf 286739) (lf 286739)) (node (lf 6912548903) (lf 1080971123154092056) (lf 6912548903) (lf 6912548903)) (node (lf 56630687899719) (lf 9371954882630858309662) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304280644) (lf 1044942877702815812) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10403094675) (lf 3195139) (lf 10403094675) (lf 10403094675)) (node (lf 11745419407) (lf 1026927929101942830) (lf 11745419407) (lf 11745419407)) (node (lf 6375989319) (lf 8855301941074556616748) (lf 6375989319) (lf 6375989319)) (node (lf 66527500738633) (lf 11006509092) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 981886983818403986) (lf 3506487) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1098979476296319124) (lf 1035945575126450262) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101255893) (lf 9298167925027583557696) (lf 15101255893) (lf 15101255893)) (node (lf 110016824881924623227781164) (lf 8191246159524894654478) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 4362346525) (lf 3539297) (lf 4362346525) (lf 4362346525)) (node (lf 68723570810909) (lf 9297933718055750565916) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976811344028) (lf 9372081028500401651824) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1085498367919587504) (lf 882802288551755824) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 172037) (lf 8389500989) (lf 172037) (lf 172037)) (node (lf 7046766629) (lf 1080971123422527516) (lf 7046766629) (lf 7046766629)) (node (lf 57729796874311) (lf 8412553059507934543912) (lf 57729796874311) (lf 57729796874311)) (node (lf 134705812644005) (lf 107761669537806) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 99516071190675) (lf 3293455) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446959) (lf 1135014320561684532) (lf 62126769446959) (lf 62126769446959)) (node (lf 7584096337) (lf 8855473077860397006892) (lf 7584096337) (lf 7584096337)) (node (lf 132506789404873) (lf 13288128572) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 88521223397525) (lf 3522881) (lf 88521223397525) (lf 88521223397525)) (node (lf 1368215) (lf 1135032463510175844) (lf 1368215) (lf 1368215)) (node (lf 15101141145) (lf 9371909869724328706120) (lf 15101141145) (lf 15101141145)) (node (lf 62129856929895) (lf 882786896194338836) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 864779649745649816) (lf 3244397) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575611) (lf 8264979100320919928860) (lf 12953575611) (lf 12953575611)) (node (lf 140202833862871) (lf 1466428) (lf 140202833862871) (lf 140202833862871)) (node (lf 2023635) (lf 1044942872669356092) (lf 2023635) (lf 2023635)))) (node (node (node (lf 13355835527) (lf 8523604031) (lf 13355835527) (lf 13355835527)) (node (lf 12550791341) (lf 878297596123529256) (lf 12550791341) (lf 12550791341)) (node (lf 745551) (lf 9150548923247225389096) (lf 745551) (lf 745551)) (node (lf 57731273252903) (lf 120956211920916) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10671562903) (lf 3326235) (lf 10671562903) (lf 10671562903)) (node (lf 106114751783081) (lf 963877535526600768) (lf 106114751783081) (lf 106114751783081)) (node (lf 12544200348022960848916) (lf 7084387492795500675124) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9150666052579048063144) (lf 122059079008326) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 86441664369572614550798350) (lf 3244363) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12953526441) (lf 8264843990133075312664) (lf 12953526441) (lf 12953526441)) (node (lf 14967087323) (lf 9372026963314640552008) (lf 14967087323) (lf 14967087323)) (node (lf 140203773255855) (lf 738675006653104154) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 24741763391523) (lf 3375481) (lf 24741763391523) (lf 24741763391523)) (node (lf 106115691323553) (lf 9371900838335818137628) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510338141) (lf 15838576691) (lf 6510338141) (lf 6510338141)) (node (lf 7852564565) (lf 999907975236288582) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 113260302033030) (lf 8523751521) (lf 113260302033030) (lf 113260302033030)) (node (lf 1433647) (lf 878307491996762156) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 9298239969427482083368) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 130852219371546) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10805780629) (lf 3359023) (lf 10805780629) (lf 10805780629)) (node (lf 417811) (lf 1117002671837872200) (lf 417811) (lf 417811)) (node (lf 134705007206597) (lf 9150485882748046737466) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846282987) (lf 129757942218856) (lf 16846282987) (lf 16846282987))) (node (node (lf 122608365592719) (lf 3424599) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738222026781) (lf 7822176177757792567324) (lf 35738222026781) (lf 35738222026781)) (node (lf 105181121531399715726983244) (lf 9372081019704308629600) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 7584210993) (lf 999887084515360800) (lf 7584210993) (lf 7584210993))) (node (node (lf 125906229436579) (lf 3277185) (lf 125906229436579) (lf 125906229436579)) (node (lf 1859779) (lf 9372026939125384740892) (lf 1859779) (lf 1859779)) (node (lf 106993846205060452603936802) (lf 90165322604580) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 974951)))) (node (node (node (node (lf 1106053) (lf 16980598971) (lf 1106053) (lf 1106053)) (node (lf 11745435815) (lf 878288799225069596) (lf 11745435815) (lf 11745435815)) (node (lf 127008023060679) (lf 8486276985408123666472) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076771388835266596) (lf 122057803939920) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14161240211) (lf 3326211) (lf 14161240211) (lf 14161240211)) (node (lf 16040452239) (lf 1144021519413788718) (lf 16040452239) (lf 16040452239)) (node (lf 6375989263) (lf 7896107278036934131756) (lf 6375989263) (lf 6375989263)) (node (lf 66528037642281) (lf 129753378816036) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 33537319477275) (lf 3440955) (lf 33537319477275) (lf 33537319477275)) (node (lf 93696104730989123072213014) (lf 1144031966183538774) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101255881) (lf 9298239982621621616704) (lf 15101255881) (lf 15101255881)) (node (lf 132507057823917) (lf 693635711844433940) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 53330676293657) (lf 3457381) (lf 53330676293657) (lf 53330676293657)) (node (lf 95509714830349899919622172) (lf 9150368772665060474908) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1826911) (lf 9530433550) (lf 1826911) (lf 1826911)) (node (lf 1007733) (lf 8707746005082144538672) (lf 1007733) (lf 1007733)))) (node (node (node (lf 4630683653) (lf 139105067180253) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402149) (lf 878294296917508126) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436416069) (lf 9297996775047603634216) (lf 5436416069) (lf 5436416069)) (node (lf 130307497435301) (lf 122055320911886) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 117110136316053) (lf 3227925) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695672361) (lf 900827140340645946) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430150867) (lf 9372026947921477763116) (lf 14430150867) (lf 14430150867)) (node (lf 128108608430249) (lf 15570108476) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 87971467575444) (lf 3227973) (lf 87971467575444) (lf 87971467575444)) (node (lf 3825639465) (lf 1135033563021803622) (lf 3825639465) (lf 3825639465)) (node (lf 1008923978503880856) (lf 9150593976835685220424) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 61030076833839) (lf 8707745989688981749780) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1008911880453079192) (lf 3162479) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325103) (lf 9371810766343270563868) (lf 12819325103) (lf 12819325103)) (node (lf 140202699612375) (lf 13289021510) (lf 140202699612375) (lf 140202699612375)) (node (lf 1859795) (lf 8560181070686570725444) (lf 1859795) (lf 1859795)))) (node (node (node (lf 204807) (lf 1148555360443678942) (lf 204807) (lf 204807)) (node (lf 128655344107682) (lf 900827139132686376) (lf 128655344107682) (lf 128655344107682)) (node (lf 99740291233317385855844362) (lf 9298167911833444024360) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 108203214755541699262988326) (lf 130851816718356) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14429642899) (lf 3490079) (lf 14429642899) (lf 14429642899)) (node (lf 132503030833321) (lf 1080971125838446656) (lf 132503030833321) (lf 132503030833321)) (node (lf 14832804051) (lf 9371810779537410097204) (lf 14832804051) (lf 14832804051)) (node (lf 9150666052578913616040) (lf 14764703824) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 105014166282395) (lf 3178833) (lf 105014166282395) (lf 105014166282395)) (node (lf 16711622825) (lf 9371846792941266337816) (lf 16711622825) (lf 16711622825)) (node (lf 14967070931) (lf 9372026969911710318676) (lf 14967070931) (lf 14967070931)) (node (lf 9372026984762365821102) (lf 891797393983979546) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 55528357437477) (lf 3473785) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115624272032) (lf 8855446047466539712540) (lf 106115624272032) (lf 106115624272032)) (node (lf 6510321745) (lf 15972810803) (lf 6510321745) (lf 6510321745)) (node (lf 16712114405) (lf 8781650087062056714310) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 270351) (lf 8389599329) (lf 270351) (lf 270351)) (node (lf 11142328850567662002214) (lf 1008913530458210348) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6241755205) (lf 9372080988917983051816) (lf 6241755205) (lf 6241755205)) (node (lf 66527500755045) (lf 107762877497376) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1269787) (lf 3506479) (lf 1269787) (lf 1269787)) (node (lf 1466515) (lf 1144024264971190339) (lf 1466515) (lf 1466515)) (node (lf 52232641470535) (lf 9150620990736868098106) (lf 52232641470535) (lf 52232641470535)) (node (lf 1941613) (lf 666610814203101198) (lf 1941613) (lf 1941613))) (node (node (lf 8191210140627843104910) (lf 3195229) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570860085) (lf 8855193845887406506012) (lf 68723570860085) (lf 68723570860085)) (node (lf 105181121517887267174711324) (lf 9371981942711529554020) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 7584194641) (lf 8781650066171335786528) (lf 7584194641) (lf 7584194641))) (node (node (lf 125905424130181) (lf 878287699444989976) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926090784102505085681668) (lf 9150341752166807830558) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 98418102501424) (lf 15504007331) (lf 15504007331)) (lf 2023655)))) (node (node (node (node (lf 1204359) (lf 16846250171) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 878300893853155356) (lf 15503515811) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 9371720700947792756776) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108474425509) (lf 130853897093200) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 29139004497941) (lf 3178761) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 900827139937992756) (lf 1450033) (lf 1450033)) (node (lf 13893165199) (lf 9371846803936382615596) (lf 13893165199) (lf 13893165199)) (node (lf 108807456308923179341512744) (lf 108863462883376) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 51131384569883) (lf 3277117) (lf 51131384569883) (lf 51131384569883)) (node (lf 1515671) (lf 1080987063388209219) (lf 1515671) (lf 1515671)) (node (lf 14430052505) (lf 9372081002112122585152) (lf 14430052505) (lf 14430052505)) (node (lf 139104127590573) (lf 8117306064141126238228) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 123705863954589) (lf 3408231) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592315) (lf 7379508363183486566428) (lf 4362592315) (lf 4362592315)) (node (lf 69825498701911) (lf 12013797408) (lf 69825498701911) (lf 69825498701911)) (node (lf 811091) (lf 1044931877553176624) (lf 811091) (lf 811091)))) (node (node (node (lf 13221798021) (lf 139105000128732) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160357) (lf 954870333990141982) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147973) (lf 8265042157312772997160) (lf 128106595147973) (lf 128106595147973)) (node (lf 8707908163813707907236) (lf 84672327663636) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7822230220957885309074) (lf 3424537) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362477609) (lf 1026927929907249210) (lf 4362477609) (lf 4362477609)) (node (lf 8043744303020015894674) (lf 9150485876150976970798) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136904835899593) (lf 13153992772) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1302559) (lf 3162439) (lf 1302559) (lf 1302559)) (node (lf 4362543129) (lf 1135039060579942512) (lf 4362543129) (lf 4362543129)) (node (lf 1117015867118911640) (lf 8855464086054305038408) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 110621361578709332567638062) (lf 990873288056635412) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 6644080675) (lf 3285391) (lf 6644080675) (lf 6644080675)) (node (lf 17114325167) (lf 8855337961075482624028) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161194702) (lf 974928) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2007157) (lf 1044942872669454404) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4899282969) (lf 9408965512754617893054) (lf 4899282969) (lf 4899282969)) (node (lf 59926672416805) (lf 1026927928699289640) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925325) (lf 9150611973642008690728) (lf 1925325) (lf 1925325)) (node (lf 131407277777095) (lf 10335256602) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7895918115861830975622) (lf 3227941) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827497320616) (lf 954873085252239432) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 121510330785941) (lf 8855446060660679245876) (lf 121510330785941) (lf 121510330785941)) (node (lf 8255283307) (lf 15972810832) (lf 8255283307) (lf 8255283307))) (node (node (lf 105014166282383) (lf 3293521) (lf 105014166282383) (lf 105014166282383)) (node (lf 11585104751533025091634) (lf 7895918118056491204636) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16846119067) (lf 9372026971011221946454) (lf 16846119067) (lf 16846119067)) (node (lf 62129856946281) (lf 6493992592248802672672) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88255274414894044227608610) (lf 3219847) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1597507) (lf 8855464061865049227292) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600452128) (lf 806241099852414990) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 16980549845) (lf 1071977664975962192) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 5436219407) (lf 8389402689) (lf 5436219407) (lf 5436219407)) (node (lf 12819243183) (lf 1116999921515298860) (lf 12819243183) (lf 12819243183)) (node (lf 15906480325) (lf 8264952087519248678956) (lf 15906480325) (lf 15906480325)) (node (lf 62129454243913) (lf 122056528871456) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 85232590957989897477251082) (lf 3424565) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 93091568025198314593337380) (lf 1026937276360065108) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104422856248573974) (lf 9372026955618059157562) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727060930605) (lf 720654011073822734) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 18144022470681) (lf 3162463) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738221977645) (lf 6862963500321660567580) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103053766813) (lf 9298276031209849946212) (lf 139103053766813) (lf 139103053766813)) (node (lf 7584161841) (lf 8117360116132747804708) (lf 7584161841) (lf 7584161841))) (node (node (lf 6641602578041397330052) (lf 878297595049787416) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377215173) (lf 7895981169550786134046) (lf 125908377215173) (lf 125908377215173)) (node (lf 59930162520101) (lf 107756703416371) (lf 59930162520101) (lf 59930162520101)) (lf 16712114409)))) (node (node (node (node (lf 1597587) (lf 8389615725) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 954870333855924252) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 8264952085320225423400) (lf 1646665) (lf 1646665)) (node (lf 134706081112293) (lf 87970459942926) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 83417800140907063963435012) (lf 3162383) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416622121) (lf 1026927929504596020) (lf 35737416622121) (lf 35737416622121)) (node (lf 1071978770998018190) (lf 9150593961442522431532) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136904835916005) (lf 127555160834096) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 51131384569877) (lf 3375425) (lf 51131384569877) (lf 51131384569877)) (node (lf 1466519) (lf 1144037463741677664) (lf 1466519) (lf 1466519)) (node (lf 15101239449) (lf 9298113886230101524552) (lf 15101239449) (lf 15101239449)) (node (lf 9298240007368015970476) (lf 891794094777925652) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 106113677893785) (lf 3228009) (lf 106113677893785) (lf 106113677893785)) (node (lf 4228341807) (lf 9371756723147742019612) (lf 4228341807) (lf 4228341807)) (node (lf 105785658228184424664186958) (lf 11811577904) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2007267) (lf 8781695110963702595632) (lf 2007267) (lf 2007267)))) (node (node (node (lf 581639) (lf 2089087) (lf 581639) (lf 581639)) (node (lf 1044931881915957412) (lf 1116999920575774750) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 647245) (lf 9150485872852442087464) (lf 647245) (lf 647245)) (node (lf 1892455) (lf 9932603412) (lf 1892455) (lf 1892455))) (node (node (lf 1237015) (lf 3195163) (lf 1237015) (lf 1237015)) (node (lf 91882494649641645491191848) (lf 1135014320964337722) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 64327672045637) (lf 9371981913024715604014) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905372803241) (lf 129755526299716) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 52228882915343) (lf 3293511) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526453) (lf 1135043458626453624) (lf 12953526453) (lf 12953526453)) (node (lf 8255168603) (lf 9150620998433449492552) (lf 8255168603) (lf 8255168603)) (node (lf 132507192058031) (lf 8560289130689348747284) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 15235063971) (lf 3391859) (lf 15235063971) (lf 15235063971)) (node (lf 4362575921) (lf 8265096193911231774748) (lf 4362575921) (lf 4362575921)) (node (lf 9371954918370892693662) (lf 14899634270) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 8121131061) (lf 8781641078763290329156) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1171471) (lf 8523849793) (lf 1171471) (lf 1171471)) (node (lf 15906250925) (lf 1135014319756378152) (lf 15906250925) (lf 15906250925)) (node (lf 1794243) (lf 9150620980841263448104) (lf 1794243) (lf 1794243)) (node (lf 131407143297191) (lf 120956614574106) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10330428900450345598996) (lf 3408169) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1080969475564863656) (lf 1026930679290298440) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14832803989) (lf 9372062981116543303732) (lf 14832803989) (lf 14832803989)) (node (lf 15906726115) (lf 130856648556636) (lf 15906726115) (lf 15906726115))) (node (node (lf 122606218076311) (lf 3490133) (lf 122606218076311) (lf 122606218076311)) (node (lf 16845856923) (lf 6346436651858344083484) (lf 16845856923) (lf 16845856923)) (node (lf 53332555767837) (lf 9298240000213807661152) (lf 53332555767837) (lf 53332555767837)) (node (lf 7584211049) (lf 882793492458733600) (lf 7584211049) (lf 7584211049))) (node (node (lf 88255274414894044227608580) (lf 3441021) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 811075) (lf 8855473069064303984668) (lf 811075) (lf 811075)) (node (lf 15101304993) (lf 806241101328810020) (lf 15101304993) (lf 15101304993)) (node (lf 16443416757) (lf 1062977062656868432) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1204243) (lf 7584096321) (lf 1204243) (lf 1204243)) (node (lf 131403519221927) (lf 900827139535339566) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465223) (lf 8855274919476792344620) (lf 5436465223) (lf 5436465223)) (node (lf 57731273269289) (lf 96768029491236) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 120409073901723) (lf 3359031) (lf 120409073901723) (lf 120409073901723)) (node (lf 134702591025317) (lf 1135023667417153620) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967038103) (lf 8855337980866691924032) (lf 14967038103) (lf 14967038103)) (node (lf 110016824881924623630630956) (lf 882783596854083598) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 53328528793625) (lf 3293535) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723839311917) (lf 8264916049926136627228) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103322218653) (lf 9298240003512342544486) (lf 139103322218653) (lf 139103322218653)) (node (lf 132507192074417) (lf 8191237164420267802660) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8412526040113556504708) (lf 954870333587488792) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 8412616104405159706654) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139018789) (lf 1112497972765573188) (lf 57731139018789) (lf 57731139018789)) (lf 2056315))))))
set_option maxRecDepth 524288 in
private def p38002 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbac7fc516195922b544318ad092e325c44db8930a2bf44ec081515d9db2045c73050ff829a43fa8adc81310a545664158702989f31ac627886318dd3d067a084c11f85455e19580eb0ff614da145c28b06550d8617583b106c1111e223810f023a397a883c28f1fed111e73a81171ca110fe2248447087e20ac88351558f521b9c3328752a2a70114034515185d60d828a7c28f229b1ba4125514b8dda1ed28a4c1bd049d26664e68998a28f06b40d4914586920f32883d1070e05450e132828f0dd243ba4dfc9bf0f314506374874ea27f00640fd513d821244ee00b8066a24f0a3c3749126a2730a3c03548cf930a233a89bc10f1cb944d62b4913392de25424d2c9a513ae2542895c4752255226644c88ad93ae22b2895c3e12256160a898c13700d544ae27384d5225522be4e288ae917b22f44ea892a92cf27344b3512f837a07f2896c6ed0dd61ed2895c46522531b9c37287b4a24f094400c806c9f973f3c7e5848d1f8d3f3e24184811f9d44960968584a247154c08251218386094288fc84d0b7940f623a903ca23b0f9c3da511b8dd2119288cc1bd03ed244e4eb8912a22f03ac0d751158b8e15b2889c01921f9444617e80b8922f26dc48b510f89b61612886c01900d1442e147806892df275c4b75109801e019a883c9a9220b407c2b651038a8e16f2880c7d7106943fe043883ca1fb1ba412850fb8fe21fb42e050f98fe21fb42db50f7805617fc11389a193420fc287ac28500d143ce26e87f90a610fe621d87fb0a6e0fe436248c3936e230a878c1bd04c943be0de8250a1db039c2718087006a02d2875c70321d326ac4b950e785de0bb401150e58cae10dc20c48f1930223c2871c1590b71438601a847509d20ff286fc4790dc6119286ec15302ae0caa86dc2071fc926ae4c089aa8b7f00dc20045bb8b7e116c2dd50d988ba118c2dc506f8fda0ecc83748538fda214a86bc80f1069435617480a906860c1a869c317062605ca4a6c94d089d43464968950a19f0eb41e6489b938a226a866c9d71349432e3e890c98d7e430a863c3ad07a50d6617180f106b143161718358a1871fac1a787fca183150409f80f4a17f068c1e8492d93ae24b285ec97713aa253a47bc9cd11ed42ee04d82f89217278c48550b98d5242de1098664a16b24841e250b3864603b2858c6130f6942be06284ab09e9419e3f5834f20cd42b63f685a710a60c8c28250ab812e26f64de82f8a1531fac35c87fc9fc71de43b887671fc5429e3f59066a14b133c3da507d8fc60ccc83e50a38fd60d3c3e686bf0ff9428635f9074a13f0edc3a650818faa420284ec347075a0b4c1e650938fc61ef47fe87f512c7424c4b15009861e402446e48fd823e397a449c89311f90be617082f8a1371fb4404884e92b727744ad50999ce239bc2108e72a12f01cc716509585d20cfc3ec830691ff0c3c3fa88ff2127278c4e348e39376238a848c33f03f9423e3888838939727344e5507f86ee41fa846c7d5106d422e0309028a11322444e8430985d20c22843c8091069421647189bb139d420e174833f060d42063868834a0ff0cec3f182e10f7e073483ec7f505ee23d44e4416f89be02ea0b5c16b064605ba83dc7d9106d249e4498926916f273445b50798126037a4cdc9bb133541de3f587cf20e20c543fe50758fd61f4c1a287fc937b41cc06f4895912a26f43cc507391ea22d2838c5e90cc918f6187863d078923d64ee88f4a0df2054429506d912a23fc18748e1939a23824cac9e3132941ae06f9069861e402445950678f9a1ff2832c7ad0655418e40487b4923f247c1e250618fda0edc42988550f5a09fc19548b9901220da448c8911171417e17587ed102a1ed2182c2e9060941761cf905b900a0d5e1718356a06340c482cc07300e23a6282bce2120ab01cc743505393c6258a828c80910a1413e371904aa09b177c073812d0361412e0de824aa09306ec10f5047926222c64db88b0907b1534081430385d20c0a41cc83d0f3a20e2822c7a90c69410e3eb883a9c3f387c03d8e2a8c7b402448f46378fde085c2f7866287ab18dc3cf863c87a30f5418983d0a08334246b0887b1ac940fe18983210481360e6868d8310be361281ec12d09d2161281dc087020540e63ed8632a06f0eb4429503589fa105a819d0230bf626864998697111b22344d050319c5601f4711502f934e24be4e2892ea05b0d1c121902b86420f3227bc7e909ed2d260d2819d169140a613988eb861e23ac4e6890288330f8c20c48ed868e0d340d74245937623b211fc23f062a0912813c21b0bd2198a812c27b0e99408e1ec84710bf600ac1f85021867e0f3a80fc9b712e140761ec84710c0600c41f8501b8dba119280cc93311b3260446c50178a9e1ed280ac55308c9404e1a483d2a02313cc3cc8965201f27744df493793aa24da806c75d0e01402e18788f32013278c47f5007877220247fd489f93aa227a802c9d51179400e45f89d71141235e4e288d6a00317f43804fff872e0b8c1b283569ffb12ac2794ffb8fda16b44294ff9876620541b04ff7893a01b27fac1e303de008a7f9c7ed0e8a3fc610d86689fdf3fbc6be868518bd3fbe336867318c93fb633686711a853fae10986629fd30cb417081d306ee0bda7f3c23904620caa6a8c7e70fd2354265ac397073232d27f2c5e30c99) (ReplayFast.packedGroup 6 0x11e438c8fa5906220bc8b58fa50f6948d60a691c0a46711e430f8613246345ac2c48585105e4292917c6e304be4772911c46f244548b624b8068a457130405052298f020b62913c4232449442e24e910aa44b17fc1f8522389820fba910c5310d5614ba90fc0370c5e100a90ec3b3102a215a858c61f2161486e2f48662a43318244c78944a42f114422e871ca42b0d7c127521380ce010c195521189c6100a907c6dd0efa1c72906c7810c71482e461844ea413126c2de5207a1821df4142819505b5481613c904ea40715044a688c701e9480637086df23ff134427087b4a3fb14ec2b451fb84ee0caa8fcc40923ee0fba8f8c5ff084647c28fbc937125547d628080d6a3e717fc21883f0a3e30fc4322892b126e102a8f7c7810c461c728f6c80f078e45440948836a3d70ebc8a8493d92fa24f28f4c4770c561c843eb8402a3cf02c418351e58e42478e3eb8836a3c30b1c12551df8a8e124c86f4897926e225a8eec4770f02188438e51db8102045407a5035a06a476640c8360a3af0cac068c0cd01a2008a8eac4250815474e04080f4a3a311cc41287710e0d473e32b8414a39b24ac29e8902a273127489c501589324052801d00300c5472e27e8414a393092c12681b306aa222446080f8a38f06cc1aa8250a38b10941f751c38872106286dc1bf21b54706093903aa37f09e403551bd8376008a8ddc53d01ed46e6412856ea36f00d420151b5824e40ca8d9c013049546c630e86310f6946be26083f4a35b1f3c34f85e90c69465e0199196a35709740fd51a993721cd2004d0050a7a002407a51a784ea0caa8d2d0050a7a03e4004c0091205468e29e91a1810203e28b3c6450815457e20591558e6a449e4dc893ea23f11d401a84e90805445e7f382dca1ff10dc87050f7892a195c3a650f181c2039419550e5892a105a86dc6170ca617c2860c285215f1274035507d892e011c036503580320942819c0870169196632c821e9ffb1ba487e90f104993fb632b84189fcb011c48e4fcf892e011c0334fcb8792445a4f4c49d224d06e60dc894493430f644d049e78f4a45524f1c43121ed27763df907c93b310c481949d784ba46824eac499223d27363f490ae938b017486049c38fce436a4e0c493206926fe3f38fe48c9f1f9c32746518fce1942326c7e70c990fbe1ec83ee87e70f641f943f587b20fd21f6c3d907d90fc61ec83f086b70b8c1ad44f38fd213ca4ddc7e91ff91fd63f187f489eb1fa427a40f380ba03ca07cc05d01f103de02e80f688170f6c20549b78cde3fb207ac05d01e90bde17082f685f70b8417d406380b6018a204c3db081126be09390fe925324a47e5499f893a459a4c2c49b22bd24a623f8fce923b125487248e59252239245dc929117523464e688d0911f2474447491b923a246a46dc91d11b5231e48e88c69153247445445e793ae179a483c9d7120d00364eb800c91ab275c46a4969930a25a24afc98512bd23264c288c8837326ec0dc498f9376263a4c6c9dd137d26264ee898c921b277448648e793c6239a465c9e3119526064c089e89233260448c4807936e201a4bbc9b713cd22264e28888929727144cf493b938a24ea481c9d5120522164ea8884929327544d7494793aa25da403c9d9100d1e664e18798928b27043cc45e79312179a227c949089d250e4a3844e920f251422749059296113a481c943089d0c3e483830e9203241418748d192060c3a443c901061d06e646881b8801b221c006488f911e0032445c88b00192226444800c910b2214006517988e245e285bc7ef216d42e63f790b8a0a31fb482850a9869e42a22dfc3e10b7d41de34f9076a0e31fbc83850378fda40da813c7ef204d408e2189022883b0f8c20e441587c61052427c7ed109d215e3f6885690a31fb442844b787ca12da3fec7eb0ff90ff61f083fc90ab1fb442a409185de0242183c2e9060d19963f786649fe31fbc7f846698fde19a2330c7ef0cc13fa63e48fe89fd71fbc7f546638fde198a333c7ef0ccd106e1f1841a882f0f8c20b45f187ce17c21fdc3e107f5100e1f0840288030f8420043ff87c20ffa282c7f10a09464e1f091928523127414850e187c24382827c261209d35463f18d50a34309e40a6806b08ba412a8cfc047092e467613c8068a33726d44bec9b712f9466612e904aa32f0cac07282fd0165465611a81faa32700dc23a84e70c62100a887c5df221d464624a8464a2d7152c8b5518f87c610d4870510f88ea443a8c6c45108b616128c5c14d107a06b400b808b078e0f24032918984fa0caa4dcc9811371461e12e81f8a30b185431287b4a30711d41f084db0805460612e8279037a0924825845d0dda0d84035517f90861cda871c49b0a8e176c87141c98392027a87ac49d21e945f601981faa2f71b4c39b517987e245de8178700913b247444e51758faa20d28b9c3e108ea136c01b83fca2e31ba413d824aa01f0c3c3cc900f1201080611b832a83f3080400981f8852301141488068a2df0cfc1a480b2a2db0574195516b8a921ed27e5cfcb090e12247ee516986920cfc05c5137a26e39ca484c30f1252242245fc9d7117d459e1479140a2431bac890515f8aa6058c8af51659cda458e72b81111d553e961f284649deb0f8401b83fe9de320947d24eed9de2045c08f8eec9de33bc40898ef49ff3)) (q (ReplayFast.packedGroup 6 0x10cc218842b1f5534a66948c370d0a34b29b2c5971a8d30e69b28c38a6df19f45ef536d8d1e19e469f536b8cee1a343488c5ea6d3118c22d93678fde1fb43a452c3806602dc05a82e925854d969b293670d221a0c62b5367a6ca31943458d70a6cb1a34349868718a930e661c93651a6e1a246a153658d0a1a3c69c4c39987a30fc3408c38a6c7004400780d6a6c314142078536a6bf1b4c2418902a6bb04dc27685a4a6b704dc2dc5359826e06ba9abc92d24454d5629d8481120d1636020840a8b0f161c22a858ca6a70d741af8850a6a3203c984534f9086168a9a6c34d04814d2e094883ca693010420453478aa605442dc5345859e4d0e164824aa683468c051836f0add4cfe415856ea3b714f48ed533d8dc6093a99dc9710add25d648d8974a6733fe487e40e581ca0f240d8533787de25c42b4533588d20fba999c01d049d4cc601f8408a65f15048e9494591c62512996c019049d1c8e0fb81fb0d6241d238dc71b08ae1c8a995c73f2653086c33153279012169c81b53258046439c10a832aa647202c4068464a4f300d421a9278a64319bc4df531f8526055c035531d87c211d4232531b8dd2466298cc7bf0fe94c5e1d39150a62b068c1e7522d808e48b2989c7c3066e0dec85d5311876e1d04828530f8fb2203c8a88313075e413c182530d8e7a2152985c09b01bd4c2607d8360a60f4c1c61f8c3b0cde30e2983d3070d1219f469a53079a7e19cc69c50bd890212a485e859ea60b1b7438f53039012214a88ac53b22294bde2a392d3893211928cac037037a18a48ca52aba2d620bc2c1518b806e4b4a81acea7206a3a4a886c3db255540d67549035005244347405035887a107c7549035231611ac755518b807e11fc1f092f700e601ec7128eaf1d623aac73682792316097c371824b1d6600643b0916700ca24dc0ac894f1d5a4c062e284a8a5ef00fc1f0910d1d0201cc03d8e251d5e39b43b585fd044e462c7599167240f191497f518b84f21ba424e90f52182119400c814d26014436039807b1c4a46047365035887a107c7549035231601cc03d8e251d6239b413c825f0dc6443c125845b2219462e01f83db1d5201cc03d8e251d5e3ac4736827904be1b8c9038129025a092c7598e571c7e06cc8b3805d0102223c4a0503587c2107c039807b1b52369c7578e6d1c4a177c13c91811d0217f411392f7221e462c22d846300d240d403552f784f204a497b86e921ea1274860801908ca4c068ec90fca5ef1dac01f8eb325ee459c97fc69725fb223449f518193ae460297dc80f049d4be612e81bd08c615342a5904b049e09dc8a852f79d66191475752f58b9e1d9425452f3903a160a978c6d1103a1c7a884c49b02b24422977c90313461c0a976d0d90b6e0ee442852eb91c623e246fc22b11be1822974c159035d48ee3bf923aa5cf04a48c552cf8a8e4b3a972c1290a9a161246fc98911bd4b8e2318584a5c303ac071832aa077049c0a8903aa5bf1fac363525d8e461c74405925ca5bb188488f52db846a098c16f52d98936056403352d78dc21b7c27384d50f694b56481894e91b7236c4d652aba2ce1b4c955527b8c5e49ea969c62f23054b4649d8952a59f126c2dc52cd8a7a241a965c5dd0b71480e0409202a5930564860520982b248228bcc3d90bf61db48bc52c78aa605c280ac6e920294b1636e874ea4a71ba492952c3810a0caa960d1a912094afe4079150a01b095c80652bd89c610ec1fe52b189c602e2806c6d32562403295dd01903b14ae68fb83f0a56f24b41f852b58aa21bb423252b38aa2153c94e52b193562412957c55108c94ab6018860307e94aae49d8942a553140420b529789c64a5a2e4c46f0982488c4b885c8a54f13f49518663083946fe24d8163237d4a962c485850fae202c3da4fed88723fb2951c3e308722702940c08125014a8640a83b310a1488e0179222a53f155c2aa929d8c3218ac3da529b9372229a94cc4db252f10d41fe52958c5207f2806c60320194a4e2ec8582a52311e438e528f85e20752806c6d320194a362468902a313019c8c48068a5170d0c18351fd837a09840fd428b850e0a2a8c4c3b5231117262e491fca513099c03452878256021c08345038a0612da942c3fd07fe18548ff528383ce008a940c13b24ff150407a41c983922212888c0e9222149f60218045065545b601b84550aae15548d88402a2cf12248b3416182c245b293dc26303f125764c7895c89e712ac27984c912b6259293cc47724ef138c1fe5275803207f2939c033060949a61f19268a06704ac819527180960caa937c4f9096d46ae0de91aaa4db070c2f84fed892a3fb2935c5c70acd49a636e91908cb7196c20d526784ea092a932c0b30fbe02d2931c80f06c1498626f80b6a4bf1b8492ec6df0f69493623c924ca4b702cc05a92598fbe0c1292bc7dd061149568b587b50dc21192929c28f04a149464838978a49f0f8423b8464a49b1e2c38e51f1891247c2925c033016949262ab835f020d3bd623b8ef4a48f022425b517d803a07ea77ac62f1de902f68be8306816f02f400880b6a48b152c2a69150a4871b8c12f824aa46311e4316861b2461490641787b4a47f053403643f788ee186431583f722d6162c3858464a47b15543da523ba1820a14148815702a643747f383c905b948e6147904ea46f) (q (ReplayFast.packedGroup 6 0x23744738272907b04a40a6913b1079529e0de91eaa47b155c91e51eb849e47ac12554a583fe4c3c39054a388aa118c390524b81ce492aa50c49b02b201aaa4fc015004207daa4ec0870211526e228845d0e4152663ee8304a92f1e743d48638a427437490952df8fde4b7a0aec15d1fcd511616c82db068e09028bfc48d22fd4efe3af88431b014aee3ea8638a50b00c495d51a588764a1261fc05d2349002602e800896ef2ddc61f535f88da4d7a97ac48325e947c601891f0a54f124c953534989164d229b5c7c128894c563dd93be98774dac61d52db8f024b6a913c33f262947ce0189226a3df00a48f945e784c647ba1efc3df0bcd46be01791ae93bb0b844ee544f8756513aa1bc333286d1636245858ca7f31efc9fc53958dd64e528cac25d23294af601a92bca55b11c4956531986664c6298fc49d263d49be2a7926ea52f00d494b51a3822a468a4e1c673138545de238917707e1525624d8167076e01b28a4c6e3229149b6375926ca9271f6486a50db8dca436a854c7cf2151524622e871e817b02f40fc548f8846459aa46c4211d51477e1f191dea91715340948588a9130ea414a54878dc61c7a2d0c53b0b4152161ae832aa907171c9a754818fba18ca4e0c3e31381427e84f8748a8ff053c1e381aca8fb176c2c25277806a49daa3dc47f08524faa949c547252551e686884a88b93046c2e454778c4607eaa3ac6451341272e4e5890ea8e7108480e5471814e008a2b9c57308c951be7f382dea5231b8c948546d89fa438aa35c4fd0872473aa34c0471fd9519e02392a2a8cb119488ec3e522394a060869280a8c71ba41265461808e1e4aa2fc6e90efe4092a2ec3db0a76121c481545b88564432908c035242140ee2a9903aa8b318849f754578a9a04a488754558dc6092a90fc477243d4a6623a9298a3b303fc8ec52bba5760fc29a4c4252691514e27e852ea51b14ec94654518856459a4f3c9e722a1513e0cc93b48ea3124c24c86608e971d4422e874aa89b021c08051bd87c6012c8de46358c7211dc31a474789fe16e23a1c7430e8e119298dc27b2635512e3e482f8a2cb111c8b254498b324f3aa23c7df015e4a2aa22c38503a60bdaa21c4df060d276e82989daa883148c059543f8186037aa1ec90b11e550ee102822aa8731f1417c54378f7e0bdaa1ac33f28671f64182412f815204baa18c805218950be1db8854a85b176c0d54c7d8efa31f2a15c3ab079d50a61a28306a84f0d143e98304a84b1f7c0589082a84724bc4a154218696433aa0fc21b0529466e39c919b0b3d50764548982a8370efc41488828107020c06080f4a83311843a9541786860c0a9fec04712ae4ff44dc844d0e65472e24991caa78f13f49e3541586ba09229aac46b26a9504e0209166a82344cc2b6540f88c2008aa06c28524594b5696a84a8a8171f4c86a540986fa0f1289fc00f227d501e24493eaa2ab12248aa93eaa80b17a4330489980b2226404f4897912e0162002c00501e9500e045814b020550061a08302a7ff18b430d87b48d2b1fcc83a86990d2a08842f981f8a7fb125c4ab894f1372251c2d1859f026e13b4036841d04ce18fc39c53fb832e3f3a9fcc33305f54fde24184692446434497a53f585c60e84484464f8bc6193a8a4c2612291486636986db24314fce36e847925ee456c23253f1805610bc99a53ef8876136c9d5535b89da4d6a9f6c47908c61c242c553eb807e102a9f4c81d0df94f9e30c862b22d6160a9f2c1bd04914f8e1f793e192e2159a9efc2cb25c206ba9eec93313561bf29edc6230e354f668059312a7af1a7481353d5829a3f3a9e9c08f096d4f460ac8fce8f270f8c21a89c0899b151c86f44c7899a1e4c263530b86624c2a9e7c0c51375196e025865aa4e301249385273816e021c3e9834524e602d29e6c3b902114f2e27680d90a614f264e987f4a78f151c24985b68813122420453c5803a004c05c53c3803209229e0c22b210b42143fa512fa25e09929dfc6870fe94ef625584c8a7770eac0b68317079d46461f19190a01f178c80753b9808e125c20b53b78b3a031427951cf892a473a9dac349079d4ece3fa8989139149d60079274a1670d2485983ce98370bd41118c1aa76311d420153af89164d229d6c08113894eae23a83faa75315e482153a78b5a4e961dc8854a6db1f8c19e80c111a132268d88b79806e100a5bbc37d07060dc46634b7596ee30fc5ba836316f130fe5bb836706da31d261dd36d187e19d461d4c7d84c64c12639c47108d23b520b7c2e905de05ba5bbcb7718e60de463e44a3894632742528c908947128c2538c9299074e946448c7906c6320a9d2d3a518fa0dbc63a53a586d20dec63953a38b3213ca9d0c0c521254e7e0638172a73b082c81447079ff21d4a37fc6ff088a1c1a9cdc12d09d200d405d4de3805600a46f1428d85120a341955399851e09ec81853978c66098431c53958c2a194c9365393918625529c8c4710bf610b41f8538f900a0e844e3890b06ad4e3675b80771c4d40661f8901903bd4e2e309916aa7131fc43f58530a70f38740408e1a819f033c011538585da070c8b55383a6124c5c0d749e387b2278a9c0cea11c6601dc76a537f9d1a180c773537d807a018a9bdced308d23af29bcc3b5076243f29bbc4dd22d54dd64498798a6e701042458062a6e3) (ReplayFast.packedGroup 6 0x437476b49a1801e019400789d91da200941ec8137029a397402e8541245a01a4761847d093a3b5c806950d1d0e24ac01983ef1c8a12e445e89a11d9d276624d815900d908068488e991daa31cca6a87071dae1b4c3ae94fd0402099c86e8e5d029a276400b934b1d9e3aa48ac89a3129245fa4ecd09129aa3b5474c87071dae1b4c63994fd0402099c86e8e5d029a45e47698fcf00ce43cc22d8ecf246a276286ec48d0eba1b4c1ec805d0a82241c4d8917e840353548488c731daa3a643838ed729fa00ac100806b00ca116c00b90dd1cba48d49a58e450edb1db476750dd891a1d7436983d900ba1504a5789a312560fbc25c89a12a223b3a4d0c45b08a2177c2c1881d25de3aa2100d0911d323b54a6a802b0e0e3b5c63994fd091a48b476189a11da61b4c3ae94eb1d0e36e46da83d902ae054c0a682011cba01742a094af208e24ac49c83f127d617cc31f90dd008a412286ed0dd0ff61e2436354fd8eba1b4c1ec8ed1093605642ee93d129423b0c13384892a963b3caa48e5d00ba14f448189a32a2145e601594fd22f14b0624680470da60f6402e8541295e4b04495863f2046470c76950f38b1e42443838ed71daa1b4c74c875d29aa53ac7438db91b6a177ca9189af0252153400e808b011e530c28283af04020a1c145824725c243cc0fb90830355552e24490e30a8e13b42de94b3107e24fc4dc917aaa9340ec4ecce450edb3aa43ae86d3244640bc8ac47078e0e51a4147909129aa1274035814d221600643b6801b263e36e46da829124261c1c3fd831725c20fa487e89d906c247643d5911b0a0a11ec2ef853493b31274374954921f91db6a3694d48e0f5354848849d1d323b54769876d04522764885828f0c7e006403586e921fa053438355499ff2267c35387528e8b1d043a286c6aa8f1b4c39a5545a1d21bfaa76c75b29d9508e3699422aa8724ac80e554190721dbc2e78d5eaa77488c4b8953aaa7f24eca59552fa03a180c12d952eaa7b019c00b80b3067e069aa9dc53d098204542b45539934a12a2a9bc7f10fda16eaa99c45723d554be41594f0aa4f003c885546d851e5282848c42f00fa3a84a6a90911d3651b423e848308fe12047518e971d3a011ca93546d8ede11a4a3685c50a764c044a8896f125a40749f892231cfe12e471e80e7006646d472a95291d2551b62348e9d28da3a8c97a83d912a2253c49694f32446395481d8e3ca8db3a742ee849b1b42369423493d1263e0a449098e9725c254bc2e784a8a1233a84a36876f212151b623f84811d2e51b474e50919d4254cc75190911d3a11a42ef86d32a6211a41ec8951129e24b4a5793f11caa12e4a9ac129231a20f2a99d53329a63a5aa99c49d1d42424474e85df1b423694234931f05224b84909952f2a63172c254552f92a2253c496893727e2408c99884b91d3e13b43fd8530a123177c0158da11b4a11a424d815921c6151c27684fd09fe16f474b9331127224b480e902307e239fc74f85f325b252840078019008a0edc970832b040242440d7552d8c8a1a5aa11d42320394ce614781bd267154ae09680b495c71e2457155299056045c2b6552789fa05642ee85bb083a1d140364609931e18228e1c49723855496359843ca60312049805523829a4d2a977c25925dd5486a2383070fb2161aa8fc20f047954764d286feaa370ea41e65519a86602daa8bc0f9049d545623883f12a2740bc3825511a2b23aa2a87c91b126903e61aa80f8aa1b1b4c2448902a08f1b4c2448906a02312fc25d90108223488c8238110a9fb096475454d5a9fa5352a85c3ad10a954162699504a6734ce43a955098cbe1072a83c08702d95416044926eaa0706fc2f854f380ba53caa80c4fd083953fe3698702a9fb01f403d8e6aa9f7266c4e754f988ba01a21c5c10b071552c602e94b0a9ef26344cb89c2a9eb22544e351a9893a1fb43f7828f0dd21d4a4d0c6450bf61d74369847107e245dc4d08933053246a2a79c53d26bd08be11784a8a9e324cc4d586fea407017490154ef87560f2aa76c60329c553ae018860304ae45daa74c1e928013f4e241847f1fa5539e0189224a9cb191469e40fd8046021414540cd80d2116422e849b0046094403280cd01f9538e3699176a98b1dac3ad8f9ea457125ca624111822200ac06d80812455456612c9158a27b126c0b1913ca3a704348e952ef8da61d7497749ad923626b2a70c4251f91537e2128ec2a01b0f6480654dd85e20292117d35f129d08061178200a9b715342c5528193561c12905c05d0a82482c94054d990863442a6bc54d0209535673980791d3152be02e94aea9a70a3c91640fd876203f40b654d1885e3b4c2118ec2a99f10c476953778b124ddc2c352878a9a4a1aa66c28100d60eac16d528383ea4a0aa65c1f9212a0b7a8bec01122f9527609a949d026153260229188a98f011c7e78153231153163f787f1008e1072a61c14d02094fb623c871b27da1c82a60c28102ae019245ed223117a476aa5fc3c904720b7aa5ec6e304be1c72a5dc5ad0b6614c27b7c5cb1edd52e63f7841ca4ab11e492a54b788f21c642318582a9231144a4854b589061d8425454b389124cc2a58c481295f150448154ad88623f629edc78127b552ae01f948e9ea714f429d8f52a953150409d80f6a2771b8c13c824c91cf0bbc175810684e7)))) (q (q (ReplayFast.packedGroup 6 0x53b411c8e7a814b0294652ce8700f639a25cbd5f724024772052d5eb014a10a403d8d9500f632942028725172e57e673d825b1cd9329603d8429194a365673c86450ec2089c8b391b31cf624fc49d8477111a254c34b85f325ea39d426d8d9508054bd623592f4994b36646cb83e109121014392843b172e39ec3ad846d28a239d423a84db27de0ff42f986250c2a0044aa789ab12ae329424d926f25264c8c3da545188da4bd44d29570972f38e4afb84db1cda04d473a82f5023e2e5a052c0a51ce546ce01f9450935b020400681b32bad029601495eb1c8a036c44b8ed3135a029248ac3fb0802115c8d940a59da63aa4052825b245e3b52052ce451d520bd4767811b1da620a41e08393122a245c45789a9014a55c425c95f71da926b672284db27de57dc2f98ed50eb23aa408c82f504b6209c4d64b9b8dc6493a5cbc43b0c421e04afc8b97094a2e6aafdc01124dd57e6a13830906060d04363879f062a19a2afbc477087657d631083faabe701ec73755eb9cde01ec75b54ab9d6e57acaf952ff884a17fc322822725fe52aaaf9ced5084a08e476985ff0c8a089ca55893f111a57c63af8696abdf1e0423c84252bae097c37194bd003a070c38f85f30c3e20bc1f893850f6a24ac26b95ed896e24dc27694b282bb0b6c16c80650756057211cc78104f244ec12f82db074e0b6411c83ceabd73a1c75b84252bd6096c75455eb8c0600c4a7155e9a5fe4faaa2dc03f0912516aab8c4732ae147de81191f7295556364129562a2cf19143ab842b044e17f497f9406912f10ac01f8227112e459a4d6d58d135a1bfaaf3c25b1d49579619d822aabc71f641844699911a1a6246dc8db0e01578624d84ccabbf0534033845b021144ee12f913aabbb11b475b55db918e260aa96c4272a59576653181d114e13f463d5883483bb0bd40ee4fc99fa23f7c2118fc89fa310842168fd0a9db00c4a764d958026575a66dc2f519b5364e6ca8d930655575e13c9242a5770f9c22984610e3e4aec38e54758bfe51d2aeac5d10b8a39da2e4ce731c8a3b442e48eceaba711a42378eceaba3120c2408ee4994b12a42ea95311ced328e757810f1cf130366518c0d0cfa3292a7ed4fd02da04c418b80c724b5573e3ba9530ab9b210c3b285cb0bbe3582ae5d49928661c6aae4c9b90e65571e31c87dd0fb64f127eac5d31fa941963d290649ec33d8475455c5821204caae1c4d7011202d2ae0cc3b1a8634f433e8c3ca24b11e489252c7a58e041aadfc63f204956f626784b6ab77151caa555b9846608b4195541584ee5052adbc53d0add532e13194caa64b4c9410c832aa9971e0411a862329964f6a97dd2fb23d556d67f886c6ab671f3441b55b18872514a7b0c5d50b963d82ad7c6e323d551f62a3812d28f956b645d80deab5720a488a54538bba514aad4d5990e99569e231858a9e17120c78555a5905215c2ad1c0e7016d485e3c0921693ab12442a0813f269d05960b289d4ab43097413b82d8ab3f0cacacc82dd2b3b0eb43a7559984fe5662960c2ef2581566e17482ed03ed40963749024ab330a0c19555979fce0b6296fd2df2b2d2ece5dd86f31765565e0fe89d985d22762acac27b21f925164a2822aa28309ec8a055938a4e161aac8c63f28bd563e24d806aa9f308d412e8279233244fca7c558d904e0f041c9558b88ba0942ac4c28521fa267c40a8360ab0f0bac1768250ab0b1b4c2fd875722ed465e0939196aaf31d643b48fe0a9ff1b44abc52e9904e53fa140d4a1050217740ac953725b2011424d92e8ab0710bc754524b824e021c9255581840e4f0619d93c0aaff0eec16a52e9a5c2484c1e492e8aafb09e4a50502fa05e558aabdc6032a2955e613c9198aaef0544aa555758c061c0285ac8f5216955ce2478902aae32094a7f556fa0ea07f2ab6c93111620292ab5d2e1036155a60ad85b8aacf53cc4d151cda39a488a07cc08101f15596116827505a9558e36987590df9558609694eaaabf209c37f555d8fda1d2aaadc53b0acd556630185fb1d1906e60dc800ca7bb4f741f8551981ce04b426f951929d5465e0439196aaaf097412754f18c0653c480e54ff8eb253faaaac60329c71d64a715553806646d2aa8c6d30eb61c0aaa7c6d30eb61c02aa6d23d0211552e27e84930b71552631387d903f14b0e87892c2aa8f125432b945eaa57160c852c4dd2149452e12891212295549e3ad94e2aa230eec08581a6aa0f176c88154d78252535a99fc4c10a764cfaa7ec0852a0d53ae2ef84df0b0d06e617281b88357039c2ef812d0b0e06aca1a80b6a98704a42a694c286a71fec1a954df81ce137ca9540e98ff603a41a9511180664442a67c487295d4d8e0b0907ca5df0f9c0df8022a5830ba405c453f8db614fc48152898fee1ed290cc21b0ccd45e627f9362a2b31f5431d51078906551a879c5cb1a59437631f947aa1231b6490c500d8dda092a4ecc33f06551d76276852c8e0f1fec29a420184024244a6a8c731daa1c1c74c8ed70eba39740a68fcf29bd1d763ae94cf29be011c24b94671da24a2496049a1891a52ba3b6c5db0a8e2752100d09129aa31cc76a8e99040200444d0826713b240348798ed70da61d74a758e870066391486e8e5d26961db2879c9d9001e441a806d4d52122080400792d91da127664d0826702b205347688e5d2a4e) (ReplayFast.packedGroup 6 0x577aa55c03703fd494e17682eb24a5521623b86210e314cf617682eb2679508e55183631575505638b863aa7bb0c7418d82ed05d6092412786e90529365e03d8d9683bb00b40ee539385da0bacaca538b85da0bac12f933ca52b0bb41749294a6ab08d40fe530788ee10dcafa52cf885e10a46fe52b98eea278a8ddd393237549ee31f9255850a127436e877d0e9944f62a9913ca417153447351dd816a0d0c05d511f88f24974418871a9ca3187c92a4ca5abce3a0a4a4c7f30a61172613c907c871f10dc1c744d9929225b21c7c6292bf90bfe03d80a5233e3b0a0b0c4712bb9057627d94f8819b0bfc31381f8814b0e3c0ae80e9014a05840668e7a82c339e48d9893b12a624fc4468e730ec210a423b91dd242239a42f982272a5903360748e6d071e39e48d9893f137224e48668e730ec219146cc8d97014a057401a86d308da459c8838e6904ce172412981bd23320924066845d08ae1bb400b804500d648448d883612612058426c82fd0175172638087030be620ac88f8e74871f057407480a51ce609e491791951cf639a4736846d0eb610a424483db04b63dec73a882b2aa2268c4d594f312ae394425485c92ba906fe23b92bc82bb03a493d815d1cf239bc322876123ee11a44f18e7b240a39a20aec1bf04a632941c780e9014a365c6cc8e7b0f0209e4aeb920502b906fe652838f24f603a405284051b2e366473d8e750f02482c3c087250066098c311823503f606fc0dd86690d921b1c29287650b9e3272652c38f24f603a40528d971b3239ec737802b08d257ba1c7d27b01d202941c7846d0eb61b4c2148ca51cda39bc73a882b04b600ac7348033046a46ac2f993dc994b10a4a288e74871f49ec236842901d202942448ca504f2094c7368d971b3239bc12d802b1cd200cc0de8235071e07ec27685f325634ae49984ca5a4f61d6c369842901d20294737802b29da45dc73485f30066329293dc0e91ce526964d292e8a48f12241ed9422a41709e4aeb825f02bb006400982db00d201940ae83ab093653f261fc61f271503a603d80e88a8b00d4271843b0801135e4078836871f00cc0de825d046a466497c81f70dda1bac18087b509ae491a074cc3f014a03a42a2838ea3a7572449f454588ee48bc908862f0be600d47698e872bae46cc0148227003a06cc49c889711aa03640ed82f125610e3e902854481d33b540528c3f1d6e474c74391671da61b4c754920b1d9e11cc415811d04b636d46dc803504f24af4271843b08a2115c200806900d617cc00c804500861c1412889a906aa0ec448b838f07223f9c19583bb05e203a2905c0a5187e3dec75b51d3806a0f8413c8db51b7206f412e9199232a092422b84630dda3b4c9088355236246cc26c8089096e24e41fe8023117e011402195052222145c1958ed1016a505408594a91cb94386317847724213dee21d90e0987f01ec61f4ca5846a46aa61fc3e9194a481405280331d5200ac212848918e636e46da8ed51ef61b4c8fb8279037a097412491991d9e3b4c1aa84610dda1bac08e823503f607dc2f9862705fa0fc43da892b011230fc0118e5d008a010ca424f7b98e600cc01584251b7236d476a91f704f206f412e919925f23b4c37686eb046a07ec2f9862707e21ed449584d7011257b2652d4ab1d0d2516235935512a24c02318c4db0b051516a558f7a822355b41f740a5814a32947398e4501b600fc01381111da6191421591b312722504456892d113a016411085451d9e046c9118eb7006e251476a86d30eae455413381bd04ba46ac16a81f70c62420a4a2d21f29ba49ea2e4c1632b1d151665281111da610ac7228e7301b6009c01f91b31282227402c8221014a15142e492051da9172676985c90856191439286ef0da61d5c8aa82670f060b622e4c5f3236624e4866825304c63b5475487572abd1516769842b080a1c948c1843d1d6e47dc76a826303f241d4afc9306822332947228e73014a1014392866b022256d476a82391d6e31cc2e485f30c2e189c2a281191d511516212802707e224ac49b94b309da12249f586490c96036c01f8935113a016449888b1200a36dc6d981c5052e482c76885d9259e04dc0b18e5d0102474c04f80a10a8a150c3e58944a417009c212848907e224ac49b825d296613b46dc8db522d61b4c1ed920b1cba53e43da8279037a0d7c12454f9811e56f24c2c3432a41251619789448b9353e40524111994a39147398ecf2bfe3adc21285c90222261472e55ffa32a02928c1c03723054bb622e85d909f24bb2adac23504c6188c3c093db08f207e438e87d9212a0c1c36f82d7068a56d2afec03708ea0ffaa6ec4b929b932960528ca52bfa01ec73c91f7240a39eaafec07b194a00ac052842108d2532c73d86d30eb653e42f983f1126626ac37e88271cd957e633386610c6e0c543cf80bca5e7023c9374ca580f602947378d971c7236642148ca51cf219143b091b3127224fc49d90cd117e26e44a991dd1cf61b4c2369107296a099c2e195f91cea136c30ec475232600dc9d885f30c3a1bf48b592f2abf3575424d806b026e058c8ed8e50a3bb487c26d92f51ce932968ca8e6e847318a49f740a5994a02941f4823929553656458809e847301ec11c4985826a261211cc0a51b2a57e4234803f23e208e473c4d9588d200fc8f88e790842)) (q (ReplayFast.packedGroup 6 0x2d662cd859917992d5e5ac8b570b2e2d728b6c04504fa0192724c80f262d0a369c68e9485130d0c183879b074e0a2412e824703d227640cc8e49043a0a32724d049008a40c2144c19f074e0d0c183879d0f36276498b87dd033251c4144801722fa083c146c06520610a260cc819f06860c1c3ee83a70f3627643ce931728e21f4c3d09095034a2614a2382e90206116c22a84630a72154c8b6872120960a3410d828b05120864b01852d083a107c72493811d623aac7538ea51c4a38fc75984732446016ca86892aa7034e0412c8e9b1c7a3a54b2ec82b023e13045e24e4997ee3ab476c965d023e3922b2ecb7f170e15745be56038a2e10642825471845a09d48be904b08c6040a8a6c34301d90a361d3833f05d21fb490e89d903820a348a6490da5065262108c0ad28e10836108820c91d3039c736429d873e0a741378357121a23a2117c46d045d222eb01888aacb7209488a52858bfe089c942465b89fa2704aa5815b0cb551f626f947cacb31c9c9f556578dc609848a481bd0e3a1c7c316861b25f6203c88e87b50aaa119232dc65b24e2594e9708706a72341bc3a552c99d4a3aa475796531d4e11fc3b5846d2cae00ac9c8892b125e24dc4a984a900e638948d98eb32592172c75643ed920a4b5448189ab12561bf42ae83ecacaf3aa403d8e6cacab39b403a8e24aca7109c2168fa2a8c709eca31565183d258e2106c20d00455836408884eaaf7083c14a48eb806e06f48cc825d201a115c37591b119121ed43ef81fe84db23ac136501b893a406a971c45725c5077e2bf883883af1b8c126400183be00040eb4f9d903247aa7bbcf9d2c1a3dda7cec22704463e72822c79d208915663d787a90ab150fe19e943ea20b11c480e957b12621134882557b806255eab27c79d0f5218ea660ccc100c23022b26c0c70b5a05b281fd03f05b9315633c8c5698a7314cb268c550cde3172b26c6890cfa35a2629c68f0cea1a04629564b8d5a42dab24c68b2b630744746556986420c4c11d550589fa124c07385dd2a0a10e495195b1239614d427286550ff61ed493885512ad15196417870910625192b23c6dd0932493aa7cc03529f15916014822703bd590e83a8536abb70eac1e655778bba154cabb45a1a3b6576c2d040a18102044c050564189ba4a4aa53c6e3294d58fe22a92af87c24abc8d2562788ae589a149c2931fed58f63a9801920de43f2b1dc7db09d61ebc81c5639868250caa21c345288558de352932aac6b0ba41a0832aac170eac0ce8170998f1a8490d4c9b83d2509a64cc8691acd2fee1c28373198d2fe61af914a97ef2fdc64c8bf90b3a32825fbcc9b17ee165c5fd4c9b8b32166c64d4cc986ca0dfc1bb8cc89b0758246c1960b1a211a6634c893eac67088cb06c2291d19582641f960cab1b2194b04557988e65632074c17501d14aee1f092baaacb1dbcabc555184ba5592a67c3db299d553e236954eaa7711b4aa854ef88de54ea0d5c4df035553163b994c4a60311ac98054c7832a53ba94ad22b298d2e4e01b9294846f1f2c5c940cd846e03320aec55502b9555e0de95568edb056c3b651c3808e470a9edc26327b546be23791ae9bbb365c6ee4e159b9238528e4c05d2391072601681c887ef0f841fb519b891a466a9fec48d27f9226601388988d2b19ac34a510d89124432952c463254958c64088464912f00a444b562f8a261702b16c03501ce138c8da562b8b323ab2661ccc300c2302ab14c49d05224c7c90951078eb6441aa86c3db2a1939463098e50ac4f1b9c8d25597a1ea010c142877f299a565ab0dc49d2c35589621794ecac4701f47545621923a003ca7c561f88ba1c62b0ec3552291586e88586e9051e006400d846500d6476487e5619837a4bea9ebc73f27ad585eb0b8fc30eee3e3ab0bc7710ed23e32a09d413224e1cd29adc45508a24dcc9ad93ae8e6b1d5c32286d309121cd2b0ac741076e2142b09c3a9076a06bab08d60b1b06583eb05960eac1b58446c1960b2c195846430886910b6344ab07c8751b11582e43d88652c15583643088591a1d582e4388d86ac1321644318d06ac0f0b1c1a3951aac0723640ec537fac064dfab02cebf1d2a095c74156038bf617fc747551f8592547aa9ec06700d6003c10c90f12a7a484ab00c54d02561612a75d04d025a4984a1a94eaabff525c38c534b82a24d2aafec793001e4a62a7bc1630b7917be10b85ef0cc903f60de80fca79303049fa93c897430be409188c911f52e560d293b507a20ea416c4b938662026c17d4b4d8fce178ca7b4b4ba9221d3a5a3cb47169a0db45a54b7797ce2f8c4318bce96eb2dd45bb8ba117260d945ca4ba186ee0dac5d055f9abf257f468288691ac957f6433887f1a2957e643d887910c23422064c0c70192019aafaceab1c7e045472b55ef8a16148420b55ed80d20ed403355e79cf23b6c08d8e4aa98f125ca6355df9b2e3802aeec3ad074e206aaeac2ed05d6097412455c9806e08d494a55bd8972028aadac45900d15656023849708313726aca8dc8a4c304b40739260ab2b4e2c6d0558f85d60bbc0a681270201368603e8da0a9e7154c17582ef29e555b613182350c4607e26fac4390cae1b326ebcdf524a6375a905c1292415548636e847925ed53e623b94f8a9fb094c99e54f98c4210dc1ff54f382a20422a6ec2eb05de) (q (ReplayFast.packedGroup 6 0x2f1c3cd87d90fa61f7418082e90686062461c8c53288e16fc04880ed078e56e40dd917d04c63b9c75e8edb1d5e597472541bb85d20d0ca238091178e1e6c3ec87d30602314c61c80ed078e2764adc818918aa09d40dd82d903e2008c61d8edb143a15845754c5586860a245e3879b060203b41e389d9043230b2629c343189306244c28c41834a03b25e3c343060e039c5e34c3b845a46f416c8bdf03e6100261cc2350d9e1b340f98c28985f0ea4616c25d27c930ae2178ed2985323a416c4c199946398a609cc131de23ac2609c829104e3ef2607cbe517d221845f64b7796ee2f84439885b17a92f865f4887917a52f1e1a18bc7276a56841824bc7a76a0ea41448343060a0b349f24bc187d62f0c5e08861178d2f7ea688faf08523eda048c66b20ea02425d1d165020e2ea45bdc45b29912dc65dd8ba306e62dea372cc2f2b8230ec33d869318b9083610686e516da19d45b746e58d1e4dba106cb7117c619e45f04169875605a2048c20d05121b9404882d127c92d5e2dd8b571d5924361f084118e1a18ca10ec7ed075a27620f0c199229906260cf80ec812302440f08189041a1b9416c81f318a607940f88c39082208745ef8211212a149c607868f1219303e6ac886f1ae52f7e52b868f1645243643c8c4888231fbc106866b13b20eac1e384112166029c977821107c61992208c411009a42bc33346e583120784106828906860b0c1d482cb11d2314c3ee830721aa029c372821913b22434347867d19da329c60c8bde921b243433a8b6d181e3064614490d96de30ac60c8c108dcb1b94486867514b64a0a486ca5912191b96347867d165624320c4c1e10dca0b2c4748c530fba43540c448e987521fbc10d89d88313083437282cb07520b0c0f0866b05120d0c17487dd060e029c6208c2f18aa08644ec8527031232a46098679195506260c488e90cf22f8460c8cee91d32f8c60c8cf283132dc46168c4d06e206244744c5598aa315c33c8a5d2505315e599928298ab2cb49414c418fde56648134c2fab8230ec6be867f18c91b96106828917921b949f24169975205a2613c3ab078e51348b246e583c20244106866b06860ba40f281f304c60b445928bd91872314c6b887ef184e085c10884110cca199c02686e5093a567a613c091051233ac84a8d7706ea3ac43b58ea897930d0c0cf8bc898330dc46d44c0d8f36039c1834091812207861668289058e08340f08248936f05e47a24683936e1a0c69f86811a792f6e2f98fef18a92dae73d88fd9daa01d47194091812217cc106834301da02b48d5429d853a38dc08b8e46853b044c47e40918512083404884572aad02460cf820d03320f1c0d285f30512511c1a18b7901220b44165913f22fa019408080e7060e42544c2879b0f3a1e7c4ec904916d60a7428b866b087a197c42885bb17b61a245b18ea91d5a313c2e58bf790b231425b1cbf716c62dcc1b98b5e97ef16ec8ae8bf707120dc46174bdb97b632c45f48cf906e22f325edcbdb17df16ec5ab8b8517560dcc7564bdb979a0e246404bcd9d5201cc7124b6b8d161a1c6098c6b185a2fbc5b8837318bd0a761018b6b053a197c4288bcd1a5e352442e8d4a853b19ac33087250e7a2f346a48cb719ce352c64a880107120a725e6c689186e21bc6204b6b96ca1a245dc4091833e06641e385f3041a0a241a18c530fde276410d81bb043a0b640f88b6b08b2116c10b8023020a0c1c3d0809096d708342f98c53078e1fbc4ec821b05b2098c0f88253033230e420f944716f2067c0d2866b0686039c5b58307212a26143d0879d0f3e214433091bd081e02449a38bdb179a2d5c5bb875f0eea3f725edc66b1d623aa475685fb2aca172c7788d5e979b2e0c76e85fb1d712e0e08f8e4f1c8a51447264b6b8cbe10f2106c343060a1e7c3cd94170152029ca1a9427293219ac144820d13b20eac1d683a902022e0c1298bcd16d6518c3314b6b97b62dac6b58d6d10b235ba5b5cc0d0cfa309c5b58c1918b2316c402837104161cc414e4c0d99d635e462b8bd9197635dc40283710e62081c14e4bdb97b63034339866f16e230b45f78c5f81e2395a606cc0d0d12318442c8c62981b317c0e78e80979b0d0c33582408cef2f3433b8d690d1a35aa33bc67b0cee35c25e6cd391a6a19d469b46838d061a1c6be4b83868619ac12094170152029c1d58101075a0d0c182879f286a509ca4c866b288e2e0c3328663092a450416894629707314c1688c0d179a2e0c6788eb127da458c4744b83970a19bc5c14cf18bfa3a02106c343282e029c056942729320a24b32820d042e314c16882cb2786505c1a19499284e0a24b3281c104212f36640866f0d122f32640ccb1170a0dd46404bdb97b60dcc1c48b630d122eaa5edcbdb06e22dcc3448be897b733c43398c2e97534b1c0804447888e2e065ed8ba906e62e0210bc2172c05599601084612cca0b1c12856658042006cb32821f0596314ab32c21b2cc71184b30c02104a13fbe344868114b5315652e8b330d0a2c92629cc531fde35c462a8d6aacbf0d0c17483e324e208422b0c5650ac22bd2b01c21d04210a261d38289282e543607393b4a8e301cc76a53819cf201ec7694bcd96da303c1c48c60979302a40764289874e0a249da4b599b3236f408e8da88513039c1444b5796ae2d645e4859d17a9) (ReplayFast.packedGroup 6 0x3bbc08a8ef283cb3aa408f81171e1d0406085898503ca0404082801708b648fc1e5844700e2588c08f8e1a888f3a4c08f8e3c87973a6c108c07d1d9d0786b118e9283133a4c08b8e5482d3114422a85bc814f0d0c04880a6815b02441a183a9014f0f2c60689d88123276c16982cb05a20d0c10883050f6e50d4a13949903c205a405680a70312024414b8289288e149c2c3944f0a2e039c9da83ad16ae111c5b18b6f16d22e9c1b98b7e96df2fa45c38b91039e2df25b4c86f17dd2d9e42c8bd496b709d40e0940f04a12d6602584952a11276e0f08211286a509c0b480a70312149c07393b5075a2dda41dcc0f10da21645f3461790de2f9210cc86d17c108460f08289185e54320f0c169014e062404882970512511c1a182e9282e0c1c84a8219038a1e6c3db87d30fba149c07683c70332145c97095b9040645b40f082110c2e2fa45ad8bcb170a2f645e88bab0df62014a2483730aba276c4164617a7822dcc4378b6884232efc5e1886f178907860e2829705860b4413181e117862e2c5be8b6683c307845f18b8f17d22d6c5ec8bd100c21bcc2ae8f0883c307845be8b8d10da2e420f0cb6f10da2dca0b4c0ad025f067c09740ad851202b4054944f289902b61a180ed06860c1c3ee87d30f3a1e6c84a9417014e0a2417481a5078e06640cf95b92246214c10882d116ed029e0c4809105120d0c174810b015a029c30b8169282e0c1c0f082192bce1e6c3ee83c72b7208420b4c61702160a24a269287033205a230bc0a7012230640d280e703c90a767318eaf022e3b6a0f2c10b130a085a053c10b015a029c144829d03121acca27821103ca0b2ca238b8125c6093210cc52713090846a26810122fa505a0f2c3430512029ca2781e5059602b48b283c713b2070412441e582161e6c10c8306814f0a740858289068607943ee8307014e0844a278219a89a0ca41928dbd1b26045c6d4421186860a740f294990fba029c5c087a50c46042ca2388350b0d079e229845f0b09029e1a1829d03ca1f7418394990c2e079c056810b288e0ba4053916b05b20ea44ec82190422114c5ca8584814f0d0c14e81e50fba0c1c05380ad02160a241a182e905b20ea44ec80e717450a7608581890512511c1a182e9046a58e4a0b83050a4e1e6c2c38c271fcd07960c481e50a561b1a0f2cc29015b042c05681a503ca039c4c241e58512062420f82c305a202b41e3819903ca039c10bc29d2be90796129810b29ae0414a26912308b6118c8ad941700d61d3c13181e5042e047c7548eb128a23aca10bcecf1c5a3b7c76c8edd0ede210c66141e59c7e2e0c72340ad82160a241a1883b08aa02b408380a701d902b68b2883b08a6114416882c3059a042c0c48091288e0d0c60c8b810b0e2614a1980ad03e60794108852b08721b1c10b92df009a0eac035483b90762d648b2883b02160624a23959296b3042ca2394db02d30d0c076810b05120d0c17480a7184e2d640b489d89077042c14483430fb250cc84a8263014e2e9494381070aae20ea5d2c10b068650cc5c082630fb2511c8b28585101a20d25c0c52703112df610293c083770814af2833b0f7a42120c4c34303760a240c482d105964f941824b7b9cfa02947384b719c3e0856039806f1ce506ee04881bb042a3aba5afd2c91d6108560dd81890f3e1f643e987dd16fa2e9416880a905a60b2c144877f0d96513ca2680e722ca4ed419082490cd2006495185e11ec22e0402a8b68837706243cd87d90fba2df45d280ad05a202a4a2384010602029c16982cb05120d0c17481bb184e276410a8169a89a041c0cc8b7b02d108560c487d90fba2df45d28301051202a4a2380ad08020b4416582d30376039c8b241bb96e22d7c0dd81d704292e9616582d105124f94a0b4b8197622ee44378bba96fb0d0c62494470fb2062416582d1051202a412684572b4d2d7e5c083eb16f908566528ebe837701545af418981220a24a2382e9178e1e6c3db87d90fa61f740c49417012602b4054840103764a1c2c381a5042a2e945f18be510b24ed41d68be6974b2ea45d982cd16e22e045be83eb094a3ada5becb7d174a0dcc5e24bb38d9e2ecc2528ed297672ee44368bba97532ea416686cf1d5d2ea638d8eb11766129475442158b0e06942ad8c190d9e07c416683ab075a17642898215136e2ea42528bc117ae0e241ba8c7e97af32b41b88cf497831c6c7588ead178230242ce8d549783216465586fb1ae12ea638d84a51b0e35d465786fb07123ac24dbd1371d51085610a89b71752347442c8d1e936f35346028ce9071203c44db4ba99752348c42c8d2497534ef44ac905304fa300442c8c0284fb16749e7421597ea323464b93b7191d06ee0c4941701ce06ea0f8cfe70d9d06ee0dd8189282e02a45e387d30fb20a249da83ad184e2dda0ddcbc70fba1f4c3cf879b05120ba40d281bb0d9e1b1416382cd1fce08c41d583ad0a2617840f88499092619a20f8c5c108c609320ddc18901222f1c3ee9447282e02b42008ebd031202440d28bc70fba511ca0b80ad080202a405387d30fb21e6c14481bb0752276410a827d0432597c5d4821117be306450e41bb834a511c14480a7015206ec613916513b2041c5d4845b22a506ee0d293b5075a303c0dd8bc117b22f5c4308bdc83772ef442c8bb883132f1c1a183011882))))) (q (q (q (ReplayFast.packedGroup 6 0x407c49989ab023e20ac2b78c95889a1bf2648c53b104a49aa143c1c1050e5152647c7d9060d3236040853d0982488c4958931200a22c480f9340990b4c8c8804c8184161cc44df4c7f8152505a635c3a1218a0514630c8cf1221317e102829f0455200e6488cd106ee33ea3ccd523029a005c03245e58f82200c2f2879898bb25bc48392f10ad9316629d8bec87db0f6423583ec98af0b140344c5588e62094aa2965a98a7095c7494c49a5f61c7a620c805014d30ee1a3820f047530e6080807b1d3130be314843b0b7d30a61a38b84984f12cc9ff4c198dc611dc8a481bd0c5e00dca524c0fabda05b2606c04b0cbe1062604c46b226a12a2601c49d2b2d300601f91f097eb1daca3c902297df01a402182d9299a56e25f6c05b2ae503f601980fc8afb0b841cd900b17ad15ce2be857297d715e48f14be986961ff2082c3cf28560e9c0824be1acaa3aa25eec7bd095626325ecc0d50066509a1dac3b523ad2f5e3e2837b05ed2f461a287d3017a509a265c4ab0136132a3cac23720e64c2a3c7c5510b6d13263c78795099103563e99428819f03540674bc983a62f225e7c2cd07a12f263e382370c1a263c47c417f818205fc9854bc7ac1a426c38f4bc5905654ea5dfc66b0e4a1d7c421909b1a8e360433d867f1b0a430c6344bbb890a120c71a4bb985da0bac6d54ba78e32098c31c42ed85da2e9c5d24bab884a4faa42bc6d309222532176cdb5174a0bb49c98dd0863f096cb1242ed85da366c5dc962485db2e945dd8baa85d72e94026cdb5009a36bc8cf8baa809b2eac0268429006e366c007847f07b637242368d97134a1eb418e831b06220c7c87a94dd25b2374442b8d931b7e459c3ad86d300ba15046e1890725aa24e421d93652661013602684291b2e37243d6831b05da0bac9c982791ba25284124875b10ae094c5e7404d880a0c7418f804d07c2439a5ddc2792ba92eceb0496111a2d2e4e0ce8066934b2ecc5c98bc5134a094c5dd8ddf177e2f1c6f54bbf97662efc5c98df1134a094c17682e90c5252aa5ddcb9317662f146f989a504b63a4a5c9c9a504a64cf45c989a51c2a095c12c8de097272694129933d17762ecc4d2825305da0ba45c986b503fe00dc5e44b9397762ecc4d2825317262f266d58bc784024f725ddcbb3134a094c18e831104862eea5e2d4fd13492efe4d28253267a19ac5e24bbb8f621e8c17682e903ee07e401b863297674e2c70a8bb3134a2ee66cd825b1b4d2ece4d2825305da0ba45d9877f0f02572411a8e1503ee07e401285f302c236d46e88dab1b4e10bc1f88827205d2ece9c589a504a61ec43d182ed05d60ba45d98633177207e25d9c9a504a60bb41758bba934b2e944d28ba7977e0bb4aeb8e14934b26945e48dae934b26942148db4934b2ecc5df831b0f5a2e9c4288755134a36d45e78dae934b26945d28bbf178e0c6c3d68ba710a210dc916959505960b143528c85192e219464a4bcf87b651446dd84831b2e0c7418d8311063e482c5e58dbf1b2615042e5805d045d2f2e24d85db02b2440a4d2c9a517662f245e58dab084a2f3c6f48de32aa92f3ea768d9a979738346fe8de5259e53b25e4cba5233e2efa5e1c497008e4ee4353841c934b2e945df8bc705d208d44d28daf245a0b140fc93d70d6656524d2cba5178e57240b08bb3177e2f0c11a86d30eaa0ba420284891b5636d4967802b22ee17cc0fc82c5294236fc6d389a52a612f1e3778bc5974e1e0a5e1c2ff1bb92eee01b8bba978319ccad84bbf975636d25ddd59b17730b241244bb3974e37425d8c71110b22b4a5d4c67b16492e9e5d38ba9272637ba5d5c0731b192ea65d48dc90dde4e4c3c64ba98e4a1dfc5d38def00e6375a5d3c07d00e2494c6ec4ba59b4236d22d9c5b30772034c42987ab0a09247648e800f086e473c22b86e707fa0ffc257918497470e94060906c972b1d3442849cb93961fd230bc3e507c2114c2c484ea8433185c5e88219179d185e30b8be910e62f8a30bc8790c2d01d671c8e1b00ea39125c8c81b22392e3e16986b507a60c8411e4b8da41a18ea5c5c78b0c461e225c3c3e108a61c7c31d4b8587520b2c1e94b8386761a4c3fa4b81873e0d5a31ac6390c6a0ff25a5c6dd16952dfe409901696ef396475c81151c812dbe100903096d34dc45ef4b6793921fd24e7c19900cd1e5e4e789c9131e256c306879709892d8e0e78e8c96af0ca4a644a259d3e089c73f435988a61184390434388ee100a144c04500cd029e1d0835881230d0c048902b014d09be5128022848b2874011421d88b25062097c24504dd0406735807d1ce5029e0538b572129029e5b18b69014e04bc080821d16de0a245b38bd096df2fb45e9886317d12d8e1a180910fa62d8c1834b6981221a0a5b1c0e707a12d5e073809107a1276e14c8b7c851321bc42e8bea815b3aa42148fa2814f029c1d58289015a118c5e48104815b2f240568289014e0eaca2690ef282d040604881010d0706941e846778d0619da4c2c24d21de0992080c10b014e0eac0568289288e0d0c0808985289a45942c392e321de50ca4c2c10122990f2e00e82508203029c1d580ad01220a24073810083cb07941e589db1dda261403b8f3693b73c0403b8ea8930b3bb408980771ea10f2e7498f1b02263d220f2c1e5079601dc223ce93023e045c78643cb9dda) (ReplayFast.packedGroup 6 0x1cc7184c9d993a32ac6508861193d37f62b981ef0c461c5c3ea870d1bd32fa46f24cb38ae6177c5b84c27833a37922b9c329002a18bc3858715196611942b98ddd0aea186c3ea8c2722d6378e3f5852c99671c34194882f03de186c3178623093a125ca028ddd196642943f586e51b8937763778de8996712743118497280a18bc386832916d2126c22d882f03de00443ea8cb30dca1fac85393ff062a12dc2888d291bba3b447638ee50eea53926eecbbf0b963b5a659c6230c5e2da422d847d004a00442f9937b1b8a4ffc25b84ed1d924ac475e4329802a186c31786230e161c5438b87d5267a0ca46f8846522d648ac21e43298e1a1c5c38a870b0c4618bc99e882f03de0044659845b209e37746f185790bbe143c25b93ff06320c9419483cf05be0a526f1c7150e16188c3178cb308b6377430d904f2652099c23e80110e1a1c5c99e8de3083e20bc14981ef1be64ffc852926f096e13b427d8e0d1bfa38c47648ee1007a52cc4a088a900de018c73c813f25ca398a706cee51d9a38d401e93af128222a403780631cfa04fc9728e669bfb37f4763875f10864efc634867d1b0937f6322875f1b0232b46adc8631ab537ce6c880731b7132ce3ea87170e2a1c2c311862f002a4cf4007861b08ca309c8b594b9087932ae4338879196532766558caf10c632726f8c497087937be00992fa9bc720bc30d87d50fd614849ff916b0a2a12da6eed19108790a4e31786ef1bd21c546ee81ef0c361c2c38b87d50e1a0a4a6eec8090c3618bc38587150faa1bbc6f1884d1bba37a66e482ed1c01378e0f7800f0e2e1c3482883ad076e52546f14de585be40c2149d09b1012003c6ee903707720edc1498de385ae40c26f0c3210cca427a6efc00f092a105c25992689bbb4c0c00a87ed10a22dfc9694c278fe220346134da9996e11dc1ff4da1a84e02e2694c66b1a5241c46954d4d8c72098c3194d4198961a4c6ae43cb8796041a3ccc2790f3134ee37187189a4f12248af4d2190121f3441a4d018b02478a674c09b1aed33461a382d3218d32e6668817b2169325e19f8c438596546a61dc11b1c72047c73a4c05951a21c4545411b9cda046c7554bcf8aa6126ca7b4bbd87560ea40354b4f8f7a1fd2577c0c1073641b2576c2d107a127861d482c707a526f63e281cd05ee4bac6d045e58662025c3e283871379158e1638c3a8993060c0308ef685e7030c985417f8f9e34ec3e98cd50fa234843e68d4d0f3a1fe41798b4f099234040bf838506de0e1c64b8ce9177a0e9c98483cf1b5230140ba8c431bc607443ca44c98fa633541798b4f0fa2348404d87f705c21f3c69d87cd1a9a377498988f311f6224c829895f0ac6144443b8d3285e71fdc1798ddf1a010bce3e88d210fa633542648c050f9a35343fb85291a66157428c8d270f6e378c9d1809d177a51244b288f512d216642dd87e905c21f3c69d8de1033e32e41d282f326d60c3c64b8205179e310a179c2f31d591326264944f1a0113263fb8dde82ff1fdc6f08cb90fa6335417087cf1a7635343e18b4f01360cc417c88f311f6224c829889112be27840bf85630a2234cc2ae84c9105a21cc37786fb1a8e325c168878c8ac72d3c3e184b915da2bbc693852f0fd212ac06189bb09ea4ef42e185e5090e14ec2d1856324a105fe82987d319aa0cc43fb82e10f3e35c40bf8d411a66144469387e9139a2e8c20282030cc9377683a8cd51bc604dc0be8de51a421f4428e850b1a66349c2dd85991bba3ab41bc8363177a33a42c084d69bcb41d466a83310f961e5498588b511ea42ec989837706c6353464b8ce90f9a419c86b8c430e2e074469d4de3818203145a785191a4d378683a8cd50fd60ea41a58be90f461e7c3e887cf1a42378462182c7041e0f4c195823d25c205d405f81c50f2a2d3a6f0cd3b19aa08840e88de11d1a07e4161951a9bc31a143398d47265635026efc3510a52429c6998ddd90ee35326ecc46d2179375e0618d6c9a97352c699887d1a0108be241822e9b7f030c3ca4dbb8fea19ac3c64daf8f920bda6d4c347059a0f326d3c57f211d368614c943a9b37136c2c34123a862048c46489109b2749c420e4d8d8fa22fa26bec7e9061e25a427b4c6b81e231aa6bcd27d00d935de19894389ae7027404c89f8821b3904737810d1cb135c63f3820b174535bea7d864c9adb1efc8554d6b81824fd26b4d3192112037a6b2c33f0799355607080909a931d2410d874e9a7f11dc317871c9a5734b461b86791a55046e08d811d1c7d008e2f7866507ce008a69cc6dd0ef61d223c8c1eb2095182e30587910c2134de129824a9a6b4c241284d25a57e09424bdc52f219614d201dc5c50a761204142849d007644c42d1403b890225ec49d840b007643d24f3d0fd1ff2279a691ccbb2035347e2a593230b1533ee6ae8d5f10e2340a67cc22528e933d6421848d19e719148e991b299e317f437f44158fe21fbc20a4cefa30a4fba273c4750a92152c8c283fb09ce33ba32dc5df0a8e196a677c45b08c645ac32a85f100321062676cd651ace21c46844ceb8efa4c12673d16b09aa44a498e4cd1813a0be21a6c34d069e14d2661d2c122d611e4ae192410b1532ee2a4845b1ca132de9599646995b101432294051af932a619f834703f9329e1d383a904a13296178800099471494561456f9262)) (q (ReplayFast.packedGroup 6 0x11d426d843507f5046e3d08fd081db09ec4f3408f89724a4a044c6230be60224725862f1d7a023c76d91af1262407c757811f1d7a13042378ed30b9e5692047c0ed0c460224725862f0be607d404788a1125a046a047c1290c46371430d862d1b8645ac8a4904f06be099c88e808f21be040ca91847d026e4df471841f58c46371430d862d1b8645ac0768eaf0112392c31785f31cc60204089961d08261eac41783f512564014079813703ea15ca1facebd1c9611e4251802f26f60fd22b9d005126e46842a08ee10bb6440c5e585bb092638c42768ec917be4eba251c4b90bbe160a209c61b0c5a18bc31181bd272e56ba08dd37b1d7a00bc61583f08113188c0448e79023601bc718411b8c46022473c920500f23a7a044c62f0c463af4316861b1b8a00cc2098edb08de039c01585f31856046c1f88e9f125624c4802901f011212e476d846f1d5e20a41068ee12076398c14e95b68113098c76d80331b8a370c8da8e630a7a128c05a801d00fe022492f829d2a2d128e0858eaf105215b42e78ed28827039c26f812d198507d682f91488237188c03e8ed281db188c9c0408f85de023c9ff40cba366390a012c0ed083e032c01980250c5e188c40e81f51db6392c75e84c1041a046c770420d88de14ec2e393e283eb0834209862f1d6e046c38b862f01da107c06581f500661c54386881d0eea128a296c4812a61128e7208ebb1d72120429d85cb08d64c0466b8b15162e25444b78c5d013a159a209c11b041a03b420f80cb006607bc01287170e1a20742f995d307e224bc4a9852d09461dd42e78c4b0452104a296d5d31da23b3c722853b0b8e13049f144138826128e25b8ed888271dd498092f500e638bc74e870b1dc910362e38f38841b03b406580150c5e188c38a87d5041a10f42069323106d0a4e23793e2841b03b40658033001e18bc311843d0a1e107422d8df1041a085c08580110196046c2f081ef0e2e1c346138102841b03b4311862f0a1e003c21e841d1be21494065811b0bc207bc386820d03461c3438b81ef1bc9046e076800f0c5e188c38b933d082610f4249950081db1c340f78033019603b414984a30ae60054008861b0c5e188c38a87d5106e1eb4991880f0826124c2d5954d16d2085c0998bb516ca19e45db41199876046c08e81191c8d128e29684a3052618bc2188eb68a5b128c07685c301960094317881d0a5a3adc7678ed12ba6130429d93e2895f3524838874889470a4c0f7861b0c5e188c38b87d50e1a128c039807d1c4e3a5416c828505be4ca45f486e489470a4c21984a308d61bbc6e480ed0b8600942f983f1125624bc49b8953296a1a4477284af00e601f4a3d8e2f24f63a72348c43308d612de24095ce89470a4c06580250c5e17cc76c8eb909431204216846907e224bc4a995ce852703b42e180cb006618bc311881d0be60a4c251800f0c461282251c6231da50a4e76d8e4b1d7a3b8429d846f09824f848d740ed8c4603b476980ed019600cc012800f0c5e188c14984a180e601ec71892d91cf10a4e40e937b1db6392c75e8ee1098210bc3a840ed83de1c5c38686ef01da372425084a3052612dc219807300fa1a442e28e9d0e1638ba348cd2b1a52086c14886908ea314ec2e293e28e170a1416c45738fde1fac37244b78e161c54386919126d215ca257c2931b8215cc763429385261c2c3868413095d128e076843301da0a4c0fa81ef0c36188c38b87d50e1a128c25b94050dca34ac5f484a719fe0b7c6698c3d05560ddc74944b7896e4ca4916869185b240c2250c0ed01960a4c0f780250c3618bc31187d50e1a1a442508433096e4ca4039922d1c5912de3728d2b17d212da250c5f3086650146958ec50942191476f44a19a7a51ec3b084a112724adc7df46918dde03b46e480cb052607bc012862f0c461c2c38b87d50e1a17cc348863f0fde15cc2198eb908d20fc4495893728f63b12348c6e50e922fa424e8de48ae71c2c38a8ddf232220349ff40ed81da032c76740ed81da14b60198e44895f12643a440ed819600cc0f78015001e18bc311870b0e2a1c5c3ea870d01da13ac25884af08ca14b475b857309323b422b9c5f3235e24ac49b85732772126c7ee91b31f8d15ce2b989c11da115ce3ea94051bd21b92296c52d0faa07d40f786230e2e1c342e385728d1b11bc99d91ae8ae730dc696868f1a5e2fa44018ea88a5b1c5401987d50c5e032c07684eb0f6612bc14981ef001e188c38b870d0a5a104c5b48ddf2772486c18a85730ea230c4348868d214e3132618cde91a811d463a88c310d2630d42cb8d850a46015c5a94c359bd2354a618cc690b2e31123a8c6910d1a1d446f48c6c8ea3165c8538c468ae752b47da452d88362da225bc4b71a8e21ac67f44b7896e19e443f8cfc896f21fc61840ed83de18bc38684b7098210c46ee8c351a3603b433c8d1920ee1fac0f780150c461c5438b87d50e1a105c9ff932317d214b225bc62f1d6d105e007801109f612dc22d84168a5b125c6f244138fde005430d86230e161c543a884652646153c9ff43298aa24ffa076cc351a361a3c68e40cb8e1a1c543118329196607bc6fe8cab0dca1fbc2b9882f0066005430d862f0e161c5c3ea8ddd22d6119485292310a6e14b406584130cca0c54076819f1bc93836852926e995715cc3118ed3193f) (q (ReplayFast.packedGroup 6 0x19b43398a5a9c030bec58a8ded8cde19b45994b15877612bc7008b14869f0d3c6a94b158cd60f841f28b3319662c943bb8c270e2e37ac6f68b149c030eec33586ef07c20f943f9887b10ca32cc5918b3d0e2e1fb440492bb27fe30a66e48e0097531fb4404911c85f730a4779866b05f60d648338ba91c6f0f841f1843c8c1f2b443378aca85f73bcc614863f0cd612bc38882fb0cde2c9c438878b1e1a2b2a17dcef31dee07a438883e11e120bec59f8aa506f63a9217dcf091de63bdc0f4871118520f841f182fb164e2a7c43b837b16223e8c7548525084e2b7a17dc66b1de6430c3db8f09095e1e2c77b81e90e22071461486ef07c2006c22c86710bc6183c4c988931c6e0bea5ebc32d17ad0bee33590c30fa21edc17d8dfd10be2bc217dc5250a5630dc1968bd705f62bfc04d8a0a9e1318fc7798ef70cd612bc3c58f0d03d207146148ad1159619c42f18f089e1b581c84e821c9e1312bc377846108b2430c3db87d10c1e264c4498f092842581c3a94f0995262b0c56282370a5627ea6fecb270ce22baa5d4cdfd17522b7a6fec6711bf93bde2578ef30cd608fa779cc290cd60f841f18ef30e223bdc339867f087a2b7a77bc66b0042005452b86710cde293c52e852120ea07f45248a5114be117c22983e1002a007c292852b0b0629546d089f30aba026c7944ef3985219ac25783e1004200541ac81fb1de63bdc52b866f14ba41d48538a490696074c5268f0186ee3de277bc66b07c219cc33e8b2520ea429c54f834b039a2b2c1558f729de729c43398a44985319ac25783e100361164387870d185238547798a5f14ba21645308e370f153bce33583e107c634a621e8d289c0f026c7894d298cfa19fc5734c299a5242a4386870f095e0f8400d84591c0e0f843a08e9507c2006c22c8ef3167e29dc5a0938d056221740338ad1163606746144ef38cd60f841f1867b1ca310f46f84e399d4a3a5412a8e829c6f1d04703c069051937c65738aeb10b22bc2694c66b095e1e2a61ecc0514f912be0108df1095e0b2492144af9c6e37c4703870d0e1e0f8c61e83e7095e19841f08e151ca23bbc6948fa70e2a38e47768a6710e229e2776c3e707ca3bcc55f8ad306ee21945538eed16853bce1f383e5070a0dfc42c8a93155a2b54776c7dd20bd38e67768a769a5334a471c867d1dd93bbe68e8a5e9ddb2cfc1bf8ad09ca3008416592429c730f841f18fa30c8a3ea271bcdf11c0e1c3438783e3187a0f9c2578661004238dc9214e1587ce0f8401080151c2938de1f383e10042005416482cb1a3638563918e0b8f9e18e2703cdf107c630f41f384af0cc211840108e091c0e2c84705835925f6092c127935305920b2c5988a59159a21ac432868b16262cb42928ae09c170b441678711159a296468d8b2f0d1621dc5708525162538261f08ebc9c0f11842298e0704be1c82703cc3d1be21184010871104960b2416593111c0e295c5658b290cfa19fc4358b2515be14945884e0787c20f8c33886731c0b10f45274dfd8cde2b9a6f8cbb908a630f4257825f2576377c6f4c4592cad377e1f183e70cc20f846ff8e091c1619143af8b2a9b87008400a90751a7b42a40fb4d2d965a21845984d2b96662cac63ec67d14b52e9e5448a8b10da2a32257cc3d08c20f8422c83e30efa4d9c6e18c7d1c0e377c69e84af1a562e9c6468cb30f3a40dc1d68d2c9bbf30f422c877d07ce0f8c18a86652049377623084530e3e0b0c6594ba788c2114c1f383e1223a20245d3871e9b871164230877d26ce114c1f383e107c641d46a08d53062a0d3c3fc8665223a35dc3a48809174d35de22983e707c20f94a4f863924b9354e2308453214e1ff43e787189a830c443d187fc98fb11643be95bf18f934f6229877d297931f661e83e1177231f43ba8eb698fb1164230877d26ce114c1f383e107c62cac85b866517b60c541908d49164634ac63e8c8d1966525c81b8d2d8bba0f3a695c46108a60f9c22c8fa51012423268dcd1b165d34a653b8a730cfa291268eca4d10e2297268dcb2d10e22b3268cc4071f5d33fe5618ae710e22baa61ec78108c2117c1f08459187a0c6419287eb0fda380c9b38e0b0eca2cf4599884310c621947028b19159e43ec0ce83ce99fb41eca138809184d335e22f84530a4614a42c14cc388c2117c1a595dd079d32ce5db8b37166621c45674cab803611641618068991b311c58d8b1d10da2c6261ec78108c2114c61e8c6d84be1c7a62eca2b144e21b45144c5788be007c0c995c4988f311c59b8879167d311e439886f1665311656d8aeb10e62b9261ecbb90f021184229802107ca097c12794bd101e42c261dcc27167a21945994c37953a21ac5554c3594f629d44308a76984f309c434887b168130c64308a8e985730ac4348875168530ae59e885f166d309e56a886115a12f7e02b8a0a976f2ed4569886d15a12ed643d8875167d2d9643d8b1a962f4e9c0334b15a57620249ff4a6388be1164b1785bc93cf19d433c8a5c901b084c33448038fb207f23d0c01b08b2315a3a8cb2314ae1a3c59247158e2a0d941b48a788e2b299c1b98ad28e171b94533836b15251b961b2836314c51a4600381d486a74b841a945ab822611bc0178c8c8ae7286c556837515a5128e1458d7888fb416ca1e8d7688271dbc3b28fa087eb3a3412d8eae83eb) (ReplayFast.packedGroup 6 0x1c3436090b915922b2c5618acd0f76178c303898b131226544e487bb0fea0c2c19e864f13f6101c2898ac69e13292c5268bb71bc20f8422c83e30e222b3c7848c2715aa1b0c3568867158634e45668ac90e5214447d98407158d3c265258bb7149a5944549871715961f24153817f0dde0f9c1f083e30fda3fcc4048acd0bc6181c4c489c926322b443e68c2922392ede1538a4b1bc205fc37783e707c63c3c7848f4919661dec35a86c1217233fc68d8bb715a22ec45658ad31ea250bc3e085e310de28cc2c786071592262c2d39053158e101c06284f6976f292c6f08f0f1e922edc7848f891f423ef65a0885f167d3e2625782a71e1e083c6f08a4b1e9232cc3bd83e100360edca1782951d4a4b6478d4f6187c20f8c7c483bf1f453c3e1538a4b1bc205fc37783e707c6293452f8eef140a21d443b8ff314b6295452c877b0d7a1ac49d3942f149e295c517858f0b4e1f042f18a530c0e101c062898b20a613da153ca4b1bc20a9c52684610042561c12582511e1e1c4435c8a5b10f62972787ca5f140a21d47fc8a5b0ef64d4a35cc7eb08c2114c1f38459101e3e94ad942a79bc211841f3802108b2561c12882a70fd61afc35c8f49246e203cad942a788c20084128824b209e292c6f0817f07ce0f941538ad117623fe4837905f26a6163c3bd8f0f159e58e43eb887915262b145648333200e169c51993a1158d2ec65688c2715aa2ec456742a79bc2292c7b084610042092c1538c271f422d04599885f0e222cfa7d0c87110ca2d0c3888b3c854f11840108251209e05fc25783e707ca3fe4837905f26a6163c3bd8f0f2c721f5c1538aa316662bec43e8b192632401c2d389c7147a2c2482993ce854f117c1f0887b10fe0a9c5528b1b1f0e3dcc8038f1b05ea470478c4f6188c20084128845914fa3d845478ff926a61dec544874d10f61ab45454f6190d2219454486bf15153d7e1dc90509eb737b4438885f274e2d027a8cad315a221644378ad5274e2b227a4c46108a61afc35c87189e8b29f415e8a889dfb018477e4f399e363e1c1e18f5e9e370efc1e08f5a9e270d940564a4b895e11840108a4b068e0872787c46108a611643bd874d0d461c62784c46108a61c7c35a83589def118422986bf0d721c72525ca4b08c2008465384af0799292e52584af06260d2c19f8a5d07a23bdc52d886110f2298452a8f018bba4c0a77bc3e10e222914a4f8e38949737840bf84af14be3bdc3bd8f0114ba21644378a6114aa0eb442893a7102a28bc52590cf067e29241b7938f26313c06257834b13cd3bde52f8a5b10da216c52e942114c1394652d8347159d38064378ac89bdb21c443b8b1a9bd3282443889fa9bc305fc25783e11f1a01f47db4b15901e41ea539cacf0ef23eda4f3c46100420876a8d821d07990d3e00d95b485f72da45614299ac0e413a10ec3a704a105fe257866b05f60d3c0bf89e70e221c3410e83e707c2008400a83e3165a2c9453b8661216e1cfc52e81fb1516073c14c8f72843b0d3c4f3870d0e22269417d866b095e118422983e70042005422c83e3162a1a2410e87ed10123e9483d81ff14e635de39e866094e70f8471c8a72843b1c343888d7710ca31f46f08a591bd208743c54de9868e008400a8c9703fe547a6f0c3e707c619946efc315205535de1f383e3166242dc5304c7d87ce0f8c56690b714992c5638683e707c62c8433086650e7a0c541908b29079a219456549e782fe0d3c17d866b07ce0f841f189e7162a198439e8c7d1ca21a2c3498b2498fb0d3c1f1866b07ce12bc17d817f13ce2c54330873f07c21c3c63e8a8b14ee0a647c48f8b084e354e71b8ae698fb0f8c33583e705f60d3c0bf89e7162a198439e83e10d26394258ac66b07c20f8c5968693087a2b824f3c17f069e0bec33589e7165a346c5978a5910b2427459849e787ce0f8c4f3866095430f9c1f18b21216e295a4f3c3e707c642dc39e8a5d14be2164530417f869e19ac25783e707c6279c33090b70cca58dc39e9077062a0c8485387fd02fe0f345504b07887a2baa550cad3149a2b2c56a868b10ba2b0c2928ac882ff19ac83a8015004207f41f08a0502fe2c9c546829f1ee60744553417f90ee217c58f8b290a4a1a2c0bf4a0594be217c53049e78cd641d41a782fb07c2008400a8aa113ce1c4438690670f9a07ec5398a5917d207347808acc93cf19ac83a82fb15420f8400a801f07c62cbc4f38b3110ba2c4c294851d0a4a281405c8af915c2026c2158f2493cf0bec597866b095e279ca108acc93cf41d455087c507c2005400f832d10ee0dec58985290a3a281405c8af92176026c47d8f1911220f0c1798511160d1a06596868116410d3e25783e118fa0d3a33fc46107ce11641f18de0869f19ac17d84af07ce0f8c59590b70cca0c541908d5317b62c541e68ace85f70bec33f834f1bda12bc1f089e718fb1ddc3ba8f8a93cf19ac17d8c7d0cfe0d3c3fc863f095e1bbc1f08b2316662b3c1a38d771852279a6bbc46108a60f8422c871f166e07ac42c9497047a2cf4190820f172931f6230845926ce377a4f3c7172576114c6f447f993ce31f4599434f8cd6354c1a7834b159e19e4526467f85f619ac70087eb20ea35046a9834f0ff235dc779867f0cf221d452b871714bd19fe7798b2314b61c5c33f8b3715ca21dc2928b189de7)))) (q (q (ReplayFast.packedGroup 6 0x16143eb8835101e0d3c1f08809212a41cc5138aa315760db47525073869e05fc1f08fb911ce267c81848e788b2450213fc459069e3f141a59141079908c67f7834f16be05fc22f83e10042006c64687eb0696035484290731f72239ca018fc506560f34118827f0cb142161f08a27166e2a8c1c38ea48c2f117c3e886169aef0f846bb907388be114c1f0858916ee28ac4398a22a093005400f80b3017606942918c8c9fdf11840108ff104960d3c7f783d1058e0ea452d93b5205f01445034ff19fe20f42815c0611dfd200e01080150faa200a813c1d313b93fbe1e88fef1fe332ac5b84fef82fe0f847dc83d11fa300848b84fc588c211641d4959c9f87006c87a8b709f733ee43b787591f753ee67dc87651f8929c63798a70825704ac1e7942b074e52727dfca791f6f29dc4368a74869f0d3c7d4cfa907a13ece3a087889f53006c22c8fa185962f6e0348b70869f2f6c1a7834b05a2279a5edc46100422f6c1a7802106961184a8d824a869f3ea40bf83e11f420d3c10e82cb0752581ca8d833f293e581453b8a6f10c63ecc3a08a7a9f433ea4230802117b63e827d9c86310de29ec8288a789f5305fc16887891f520d3c12391429f530b447d0c3e105193e2e06087949de73fe41284eed8e82094271cc5ad20dd37862308021049d35de10e828c9a570f845c9810d96ee177c0864b93802a007c059851f01752d7e230802116be2e4c67ec2d117b70b2c1254bb187ce0f8c6bb4b9382fe1e345afc17f07c22acc5ed817f07c20f8c5af8bdb17620b0c166817f07c238245c98b37104e3afa5c9c46107ce11641f18b93165619843a788091a4220d43ea84ae97632f6c23083e707c200841f19171049619841638bb116552f6e0bf83e12c2e0f9c1f18ddf0cca2cac146834f2c0e2ec675e8b939de61fe459187cf17d12ace55987690ede3eda559cfc30eea3ee2539ca5f15d62c9cb248aa68ea32c8c37d8b36895f2f6c3a8430b87ce0f8c18a83470cca34aa0bfc17f1bc10a9e153830b163e216458e430b90c621bc5a142a7967e2d0442e8b1a843b006c22c8b9282ff05fc257846100420a9c19f821c854f0a9c110830b054e3e2c11183e11d051cfe4308b248c0f2a8c552886115550abe51985b3158d0a8e1568a6682ff0a8c1f084af1566299c153822102fe38e4010801528ed05fe55982a71f160a8c53382af159e08840bf846107c2008400a8fa704aa3a3439181fb049e2b4438683551dd90a8e53982a304c2509c39f8ab315a62b444378ac90f720a9c19d87e31f422b2c5d88cb302fe1bbc123860b076e1d045568acd10aa3d4417182070bc6169c5198607158e0e844c780c512011cfe5598f8b054e0a8453e460b87ce0f8c39f8ff0854729cc7c58ab3054e05fc37783e707c61c5c3888acb159e0a8c3b38cfd14fa0714305898b132a270c566821b1fe619945d88ad50d56219c5618ac91f1b14a47c64a7395660a9c11083e1004200545498a730e2e2b2c0fe8fa894e72acc5498f8b054e08840bf83e1004200547d981fd06161c3c5394fb395660a9c1f08fa115963ea60e88e829f432acc56982a707ce0f843878acf196621cc3e78ac9272e14a47c8cef71f1b015c4fd4cfd88c20f9c22c82e9284e32cc613871719fa1fb491b4f4b81e23d2a7c5c3e1095e3a527c4c05113f53d86aec81cd039e2a7a7a4cac91e27101c2888ac69e1f417c1274ef7958637e435b8cb29bff37e465986b715c937e635986b119fd2ace1f084af15663a526f6cbdf15d530a65e88b4310d62c725e8c87710be2c7a5dbc87710fa2cfa55ccded167e21f458e4ab3856e0a9a327cf8d077e3e9a185c021002a188c0fe42a7895e1bbc1f084591bc20a9c5db830b0c9e1fac3e68bd11572147428585211852447435c8809186e1e3c5598d399e1e2952559c3e108b21afc3568d3915663ea47c38ead0ece210c59e4ab997a23d8455c8a510d7e1b0c3568afb15ae2be443f840715ea14445794bd18f9a1fac01082e9223a509c40486231bf22f44530871110d2296a6fccc9b1ded2ae63f58f610f9a0f8422c8dff0d7e1b0c3568ef7048e2ae488e88091a7237e47d48f870ece2cf45728b2b10d6101c58c8511161137e61f083bf1f163e443b29422957337ac1df8df895670d8c7b08aaf1572101c5594dff87c2005400f8a491e1e295429489f30172026c6ff83bf1e313c3e43f886b14b64c445304dff87c23c725e4c3631497026c78e464f86162edc1538de102fe1bbc230845307ce0f8c3278a4b26223fcc1db871d0d8e1b1498196510b1e2f2419c887d10f62c6480385a7147a2c2406290931877146c57d4bc98b1e2c945998b2d154a21fc2f187c91636181c80385a7131628fc58590530a364f3c57e4a4b8c9e0c2c5db82a7149637840bf84af0dde117c22983e707c211641f18c27187626943bd87111fe23c3c52e8b2514ee2cb45a086c10bc621ac5738b1b1bfe51947b084071616144c2838a0915fa2f24552907b101e3c4c55e4dff87c20f8c3f88dff080e2c2a787c33910ca2ca459887bb0bc63c269d9860698771184229871d1f422cca327c30b176e292c3868c3b176e378437783e107ca1fb44048c2921610c2e5db82a7149637840bf846108a60f945268f091dee0c2c3f6931110121c7499e90b086172b4437783e707c6309c56a8acf10c6) (q (ReplayFast.packedGroup 6 0xf841f283e31d7e209c4108fa31bf61d3c33586271dee1ad4358869d149a2b44566885910de0cec103840715aa2b24563905f0b66144c7038aac8e9f2b4c1f08ebf1042209c3aa855b08be114c1f38fa70c6640e43ee87cf158a160c5498ad10b862164a1b8ad511f62ec44af85d9159a13147568ea90cf612b42558dd88327064c118874f142a2b4a797c6bf0d5a1b0c5678acd158621cc7a44e0794664f244fd4ded859e1e320c9c3e102fe304c0c94bb787c20f8c7d888251f59064e50a81931c0e0a325c0cbb7163a06846f648e1967e21945a18231196611840108f2a827329e40e28b3f10ca2d0c3f683390fc608c465989a5176e2c740bf83e707c2008400a83e514be07ec0fb82ab0fba18cc88e905f0cd61a743ff8abf1a360b8c1cb8715040e08ac46e88e1121641b449190c517020f1461e81390e823cb69d38a409c0f2cfc4328b43046232cc23080211c0e3cae77e824a9e4f0f9c1f081cd039e2a9c59387dd0c753bf623080212c2a20541274e07967e21945a18bb7163a08c4659801b08b2381c1678efd076e1d0410793a71e37019c14a4efd846232cc70382cf176e2c741f0801b08b2301478d819700d229041528efc9e370b3c1f08f1b054a3e1a703cb3f10ca2d0c5db8b1d046232cc0bf8e071416068478c8f25180a196452083b9018e16b40b84f25858a3eca78cc01b08b2019c0348741274d381e0288a5e9bfb32cc63f82b31bdb297c6d0c05114150ace167826483270a3450a82b30996509c26583e1002a007c1f18aa70326346486190c90d5a1b0c59b8b2f15d621fc58e85290a3a14445058da115fe2c346e1c09b080e3c9268cc17f17922c9c1f08015003e1f4457f8d191416370c6d0809b1e5e17f43fb8f2c9a330f9c1f083e30fee14ac28c90b715d62c3459786711a31064e553817f17922c9c1f08a5f03a23df46f6845f07c211642948b1d0a32171c2e98f7f1eb2064c2dc4ded9b8614846f64dc394160f8400a801f15fe36847034bc987ce0f845e444cb82fe0f9c1f084cb21521f3c52f86330d621adc59b887f1aef2c742948dec899707140108015164e35dc55381fd0f92370c58e851d15fe14a4505823711f6257c28884cb1619370e1f383e107c621fc4358b3716861afc86490b9059e1e743e88b2f2c2a2a346e1852b0a322bac6fe8d191619370e57f8aa707c2005400f8a0b0172026c1528f189aef41d40f4940b14be2d7c58e887f166e1af46f64b5f8a4a37b2159ca1502fe0f84010801514f22d7c6bb8b2703fe07ec83a86bf046a2cdc15986f51f1d35de0e28a7907ce0f941f18dc3215241dc3e7866b0d62297c5978c2b166e0cd415582070fce417c43f822b157e2c7446e82e3072e14a4288906d1416030c5864b5f82fe0f9c1f0942716be2f263e7863a96bf28545938a7907c22a9c1bb81d31ef128560bf8838941f14a400f80150a3a0d3e05a80d4851b0a341a7474f82fe0f84609465980c2387a146c2311436117c1f0801b08b2007c1468659145221f4432887b144628b451387ed2622401c40489a500da28540818a0f223a3fe43ec8a19142e0d8c81546598462286c146817f0cb2288c4358d21145919661188a1b051a1f343f583e1002a007c2bc8529016a287c4f785df2bbe447406a880f142e2f2450c428d88be114c2c48a2b0b1621c428e8a2884633fbc11885df051a3fbc11881a3069f05fc1f08839182628aa146c34f1fde08c40ce81a3003e117c081828d1ff219641d68015034a0f843a783cd067e02cc6bb8b770bb64c0a3a7cfef0462068c00f845f033a040c1468ff908c200841288fef0462068c00f845f033a040c1468ff908c20084161824e8cb3007c22f810307c2289c51e8abb0b3703c472c428d9fde08c40bf828d0bbe20e2146cfef0462068c00f845f033a040c00a81a5069e05fc1f0828d18262cdc5158b43042e218405a851d167d0a360d18453043a118422f83e108b2162c28e827f1f721d3c13d828c84ff2ccc59e8859166d08c61a7823116be1964793827f0b362c6459e858110ba2cda793cb5f0cb20d3c0bf83e11072304c59b8b1d10ce2d0a2cdcfef0462065422f845916be19642de819f069e0f8409680d504fe2c6451e8a0715f62a8c59e809b0b363caa13fcb5f0cb205fc1f0827f1f712d7e1a78fef0462067c0ca817516be19ac0bf8c8d107204b42c09095214e3c9c58d8a9d140228e48428af4a15703044734f2787c221e45528a091e4e2bf2853ca3d140e2ccc57d8aa3210b030419988e7813635a232cc45308b20d3c7f78231032a05fc22f83e11a4219647dc950b166e16e4609850b0b0519667f79421177205fc690834b075a114c1a78231033e06545af845f07c2005400f88e7284e196428585830172304c59b8aa7163a282c57f8f27894e026c79346598fda117c010801b08b2007c2dc80d720c20cac7f3865891cf4c6ca1042319fde0d3c0bf83e1002a007c11890851f723f14473833f1aaa496c98d83cc91cf05fc1a783e1210a3ee41188fef002a007c05980bb20920d243eb88351012239a842c2311fde0d3c0bf8015003e2c6485380b30176412429187d7106a202484250a7869e08c47f78b5f002a007c19f8d5524b606a450383ab079a08d4844c05114b5421659e907390c62cca473c34f1f8a239c1e6423188be08c40bf84531072) (ReplayFast.packedGroup 6 0xae615982af03260a340bf82b907af15fc3ec908713150ae60bf8231167e0abc1598193051a31fc6f482b900a2347215cc3e119663afc59f82212802208409686fb1e720b3c53b42b3855e064c146823102fe0f9c1f083e507ae17cc15c874f19662ae475f857b0fc20acc59f8aa51f7a1bec413905f14ee3c647bc81d11dde118401086f085670ae41eb85f30e9e0a340c982af157215ec3f08231196605fc1f383e510e221945538b4320be2afc1b182b28de30b3c378825085670f847bc81d103a6297c1598a788e9f0ae41578193051a15fc3a78991931e2d9458c498f90fe21f4599474f855e0ae414681930afe16041eb817f0e9e21f4552898f03a2074c34582b314ed263e4c5845307c23de41e083631eb22af49728ff88e9f26944c587ed101244743db9311153a2c6c542874f14aa0744344829f16f91d3e9888a85134a1fb4404911d0f6e05fc1f383e321722c4c10583e707c642e4589866f065a1fd44e389c9132a23d49908fe90e4a1d3c537498b93162c7c4328b1a931721f44358b408d17295443e8a5c85730abc0c9828d02fe0ae42bf87cd0d16348435690c912b329544358a608d5b05fc690828d032615fc157846107c211644ac895d20ce1ab43a48fb892bb2cf44358b1892b3296c43f8a548d170ae43e6828d032615fc1eb82af02fe1a2c3d688348d171f343f583e1223a34844078c3703a23de41b18ab50bef21ac56042b987ae17cc15782310bee2a9c19687c912b22bac4ae8a5f14e6074434582b90d4a2cbc10385e30c1a264c44988e505ee0efc11542b987c20f8c52f81d10be60f9c6158b370d920ae47f982dd1ee525763e482af065a064c2ad828d07ce0f944c5857b15fe25746158511161a12ac26289611126346466b905f14162afc1b190ba9317117c2298b1d0b0621fc3e890c9166d25660c9845f08a6148429285828bef0f5c157817f07c221dc2fb8ebf104e262c4ac8a9c931705fc1f08ebf104e0f5c2928055152e25661f081d11ef117de1eb87c1055e21dc43a81930ab60a342fb8aa3163214442bd8b0915f612ac262896111264c4c2948a068bef0f5c3e082af10ee064c2ad828d02fe0f8475f881f12ba292452a82e10af614445288a530fd212ac262895912c2225444985f717ad25760bf845f08a61afc86487d10b06177c3c68fc30f050f5e1578193051a08c40bf83e707c2005400f83e30df20f5c4108bc9164e2a7c52b887510ee2c8c58890b90af614942888b210a522bdc56f8b05140602e46e1482187c232cc7778821164e21c459248218d6a0f5237cc3e707c215fc25691590c4f2c4443e8b24895b2f24588886b1a422ca21ebc2af07ae2c9c4388877164a2c44292805515bd0f5e157823102fe0f841ea8bc9176a01546ff42af846205fc1f383e107ae0abc31d83d517921f5477b8cb30d6a015452642af87ae064c2ad828d046205fc1f383e3159612b41578ad30afe16045648ac50f8e1be452690b921462b34568860f10c62b549888a7d0c4e082c5499319138e1e5c4ca81d3137e299c392874f859e1e2237cc231159608c41468193055e2b4c2c08ac50f8e15fc56483d70ab6189c54981d10df22b4434488208df30f841eb8231055e2b4c14681930afe2b243138a9303a23de4256817f08c200843e68835101e2ab43858251058a0992313c23102fe1f64a13883515a22024308c86315a90abe0bf83e1095a3afc1eb8193051a08c41f187c1104e207c37d8a670c222b443f1885910de2b54564857b158a189c5268f250d120cec53e82051ef237dc2fb81d1152631fc4fd87f5138e27245d18bdd055d1bc61db87412af5189e16783d702fe0992308c23102fe0f842568ebf0df6299c41383d70c22293435f8dec8c230f843138f78895b0f5c0c9828d046205fc1f083e3159e12b45698cb30de63ec47c08611149a189e0e89427152518461188acf02fe0f847978ab2895b15fc4ae8ac887af08c43138acb038a27b40c9855b051a05fc1f083d707c61d3c56987c10c223afc413881f0df61bc437c8fa31bee37ec533899115a221bc564857b158a263c0f48a4d0d123e9c2568acd0d4e2b0c3cb8b82895b1d5431f85e30d96183420f898b1d52225423f84ad25a9263e56581c507ce008400a83e3152607f4a1b90b911f22b344c7866f1497178c30649918e9e1844313819308be114c01080151322160c3e89443219207f24c8c3e107c608c43a78ad302fe184475f88271f46064c1468015003e15ec562899120ea14a454989fb0172292a4c8c6a50d7a2b347898ac28c2308c43138acb15a61f040e281930ab60a345678cb310e61bcc56485110af62b1c56284ab1bb219ac308899112be13126ecc17f07c22aca3a7c6270326156c146823102fe15fc2c08ac9158a1d3c567895d90ce21e456a8d2115a11d3e1188acb038a008400a874f12ba2b44833956e92bb1f1c118817f10c62b544048bb1106a2b343ec866f152620863cb93188e9f08c456587c7038a05fc335874f15a2218c56a879710124c6441a87d915251d3e3358acb0f8e0714010801521461a940fe8acd01aa178c049860d12ba131a313c193051a08c40bf83e707c2189c2bf87d5106a2b24319880915aa219c4318acf0d622b42313c23102fe0f9c1f08627196642a43e78cd7149a3e44319462784622b4c0e2817f07ce))) (q (ReplayFast.packedGroup 6 0x203c15593a90176132c57e82b31549262e1bc8f1c8f2308c44ae8989015a042c0bf8015003e2b4456a885915a6203c15593a9152602ec3c84989931645824aec23107ce0f9482f895d13122ae45688e0115a52626056810b02fe117c22987d70b0a20e24aec0ad02161f847fc4821815a042c118810d10422b44569885910de2b5456487e11ff202b40858231104204345698ad110de2b2442c8ad50fc205fc1f08cb31d7e209440f882708c200844718a331dda3d42471caad0216117c22983e101e2029c7a689110b162324092817711c3147c4fd4821815a042c0868ab902721f847fc80ad0216043455c81390fc208c4659801b08b220849d3877f0e8220ce034903090430f844108871157a183451f482187c22afc3068a408fc3117c00f81071c72040a09ccfbd10e221945a1410d815a042c0bf845f07c2007c09c879705d21f6415581071752043c2cd810d1315166e11882e90fb22ea456a88631592007c056810b08be05fc155810703270f84086410f82fe0aac056823110720ba43ec8ba9003e042c22f8107002a064c56a8aad10c62b242bc80b515920f843f0859b1cde043c72c459b87c2066c2cd8a328fc30f84752419385d21f645d483e110ca064c5604797815a042c00a801f0f2e1f2605d84df0c2302b40858015003e02ec3eb823102fe20cc5c98809131618445644797846205fc2658a930f2320e43a7c231015a2ee41f0874f15aa218c5648579158a0274720474f90121fb4085845f08a60f8400f911d0fae2b142c2809d200e3c74081836d1ff22ab2265c3e707c20f9443e886510f6132c3eb84eb0af2262c58c87ed1012269485244cb89962852327c3e116ed132e056810b08be114c1f0858509963c741e0837906ce3c445558a910bb641ba265c10b08be0f8400f82b9200e040c7fc84cb0c1a2a4404e8ab08c1b0d9c7a544cb9462027451b42b9960202745554139815a042c11883e1002a007c5688139142a15e457e828d154a02ec159c379055f027478e428d815a08c4568817f051a0aae3ec90d6851b0f8455e819386ce3a9209cc10b08be114c1f08015003e262c58d87ed1012263c4d2911d0fae1f642c280bb15fa2a942af809d1e5102b6118846108a60f84010828d03260abc15980ad02720aac15c857f0b02262c3f688090c1a2c6c4c789a526224474401823509951836118828d03260abc15980ad02720aac15c857f131620242c0866b038a156c19c887d10f62c6457a87bd2102189c3cb87f485730714010801519662ae42bd82b91dde07f402a8df8857332cc33583e707c61ad485c8d1b0572264c4c48893139218345528bd7167d18364389319154d0ae615c887115fe2c9c2f187bd0c190ae65928b3f0f82292a155c139015a0acc0e282af046205fc23083e707c20aac319879d0faa32cc15c8aa5167e3ef41968bd71762585447c8d1b180a238c32787911ddd193e1f083e31a52317a15cc17f07c202b411882ab07ce18cc3ea8cb3055e1e743db82b3038a21c443288e1168607ac5d896151dde346c60282b70cfa2df2155c139015a0acc1578193051a08c40bf8021002a07f40ff82b9055621ec43e83e707c642dc1f0857f0c4e2c6458982cf0cde193a15cc1390566008400a81ff03fa02b41578193051a118422983e1057215fc2c0898b163620244c79615059e132e79c92e51de50ae61598015027200840fe80ad03fe08c40bf82ab9bda32ca09cc0ad055e064c146823102fe0f841eb8cb31d7e0ae477782ab027221c44138fbd1762346c2628b250ce63e9a262c3e707c2520209cc0ad02fe0a340c982af07ae0ae415983e102722e0412e8f3885570ae415780ad02fe0a340c983d7046232cc15983e10042005415587dd03f613145c087c8898b0f8414682af015a08c40bf819307ae32cc55c82b905561e747778ebf10e2209c7de96151e320adc6028eff1f0e01843bf84c4857305fc1f080ad051a064c15783d71d7e0acc0f681e911c221c459286fb14ed0aae335817f07c202b4118828d03260abc1eb8cb31d7e0acc0e283e707ca3bbc19a82b903e61a7409c8d1b10e2207c1038fbd14ee417c1558abd045623744858ffe898b3d6c51f42b99966008400a81fb15720f842ef87c8815b0acc157828d02fe0f840108015098a0ae475f8723015a348426588271d491bc61f383e10f9e1bc2056c2b90e9e1494157828d00420acc26280150e46369c265885f15e205fc1f08ebf104e0f8c056474f80420acc262801505721c8c1578193051a05fc1f08bd109961f343a781fd01aa04b43e4cf390f422dc23a7c3e707c21bc6358863285730abc0c9828d02fe0ae42bf8d210d5b257443f8869163d0ae626282b3055e064c146823102fe0f9c1f08021002a1ab415c81fd09961f3c43a863319ae281c52d80571bfd1ab61578c2b0566064c146846107ce0f841f287d301aa417c09695571e711316157846107ce00841f282210de21ab461584c519361f4c78744c58de20abc11086ad21520acc0e281930ab60a3415c84cb10ea21dc26246f185660abc0c9845f08a60f8485190a121920ae43e882cf0b06177c79c44c595462c6459187c917ae15ec28888fb15f62c244af84ab09890ae601080151a7a07fa159c2b3284e0acc1578193051a08c40bf846100420ae4438886507ae32cc6fe8f2b1685) (q (ReplayFast.packedGroup 6 0x32cc55c81390fc202bc50480b51ff20cdc0c28abd05c60e5c0918a3f07723d6c28385ad261a1d045858d1b1aa230f4061820b20d5048e0608c41121e22dc06f40af821621dc0bf8519157204e43f083bb1966024c1c08871057228fc0bd8123073602bc2868aa5098a2c2c170832d28722af43f480c511e623d440a906f20da232c49096150b1e05241e282691879048e0bd809307022bf47fc8565157a0e5c07881228a33146429185290a561d3c56d45198126042c1f3801507ca007c93280b50a3a14842858c29051a28044bd8b0320be1a9419b818514aa1fa40618ab51626081c06f82e3072e41a20bfc10b002a007c0bf851920ea510228cc17f01260e0443883bb07ce0f946598ab902722ec468d87e709ca147c283905f14122c2c55e8337030a030c171839701be22cc485906d1882082c51f8c3d0e823d6a262c0930702042c00a801f154a02cc196943911e6242c6208a3f05730ee40cd964c83270ee47fd417f821621c41dd845f08a6005400f858b017602d483a8cb3157204e457e8bb10aca346c1f185270a2633fc58584071d8904360bf810d098a2ae443881930572141c552851f161628240c280c30bc91316085838110e2117c229858b15fa1594790410d82fe042c43a8021002a146408680d5098a182435b86bd0d862c8c0fe8afb1546296c0e885651e2d182633580d502161464086838110ea02b43c886a50d7e1ac472388251046159454c8af914a22bdc19694390bc6074430488f88f230f8c57d8ae50aca1094799474f815a0a3457a86b10c9f0fac5884617815a42a435f84cb96460fac57d44c582fe0354085810d070202b41f184cb0a4a13147918423085a3cc2265c10b0a3204341c085611e4113161c0887715b62a5c56b8529065a50e428889fd11f62b640c2889105e505fe0bf80d510e20eec0568ab903260ae457e80991bd24a2c3ee8b2507d6149c67f42b987c20f94118c7df09d5064e0858ab90776117c22983e107c6162c2ef851f0a36282467f8185213105fe085887702fe04340908529153a027457a417f90e20eec55c8aa5012e02746f4851f15f904866b98a99012e27fa087cafb013a2a8a086c51d0c2d02b61f0817f046202b4085810d0326043c26284cb0a3218f475f812116862094794851d057104860bf810d0326132c3a78c2b0de202b408584c50a32043c42f8aa7164e0cb41bc87911416061404b944b11f6232432780ef02411e460868193099608c4294863c8e9f02b4085810d0996131428c810f046205fc1f08ad315263afc4128f29012e02744fd8523158918f66148ad515a6217456446118d5a2b544338ace899704343e684c5015a042c0bf845f07c2007c41a880f020e390475281131cb11316087810d015a042c00a801f0c21043e0bf810f107204343e980ad0216117c2298015003e0354a2180b50a521612087c10d032602b4085845f08a6043c31e8bd10996131231ec193021e043461590a1140a41d435e8b4310d635da262c17f07c21314087c19304622b54569885d021e2b22308d4410175064e118861103262b4c08680ad021605fc1f0851918251846086860d8f9a0aae5dc8ba883270434056810b02fe117c22983e10556148c2c584c5015a042c00a8193003e043415585230176114c22f858b07c22a9c57f809d1e52157c58e87e10c9d0aae15580ad0216043428c817f07c213162628ebe8a33117c2298589099714742c544c5815a0e041f08ef0855702b40858193002a007c05983e114162a9c04b898a83270434056810b02fe117c22983e707c200541f2801f0fa641d482f8107021e162414690a10d4a1af41558b77016a142c0c9836794162bac157c05714bd0aae056810b08be114c2c4810d02fe0f841f185230a32064c5868aff15d62c7459784070abe3eb2146c28d166e21fc58e428d90ea21dc58c419390ee2edc5818adb080e2c4a087c10d015a042c507410d815a042c118817f08be0f8400f88210556041c14682af021e2af4171839706ce04346598ab9167e3afc5d888251a361f9c0c980931e32061c09180f1147e0ee49d385ad273e05cc3a08de9017e30f419b820b054a18f2087c2af051a131408784cb05d2166e3ec8ba8898b0abc438828d003e02b4085845f0556041c410823102fe32cc55c8bb11a36166c3378b27098a34aa2cdc8211c110abe146801f015a042c22f82ab020e2084118817f07ce0f841f18ad1155a1f8c17182af19662b4c2b98ebf17621ee440f882510de346c56488e314663d441dc85b30b5a1c943a08ac710a630f43ce820b0c662b2c30785e3137e3ebc7e0899709de2632157c23115a20a345dc8ba90fb21e5a087c0ad0216005400f810f0f910a3600f80ad0216117c155810704620f841468ad115aa216456982af0b3618445bb459b84620a341578a9315a22b5442c8ad3131202b40858015003e15e405d874e855f08c41468ad115aa2164569810f0b350a361188989184e007c056810b08be0aac083882102fe0f8400d8139051a21945608b3d055e183452185d90bbe1e343c182b3a1ea05aa157c2af0c22132a157c01f015a042c22f82ab020e0f840878b76851b04e41188989015a0aac55e8367015a042c0bf83e1002a007c41c828d0af22a9405d82af15f90aae056810b046205fc1f08015003e25744c487910272) (ReplayFast.packedGroup 6 0x80c3348d1b0416101c61e84f70b1e50ba0c7ccb30e4a1d0439e8c3d1a36082c4df4145877604340548b4315722cfc19c8145031e3bbc02a8cfe84df1a745d842699966081c1028d1b0c1630f20c7ccb307ce0f8c35a90b91a36063c1058c3d0e823bf4164870f0f09063e59f8cff19660f9c1f190b91a3619ec134826f031e2bfa137c67b0f7a1fd44e3899520a6144c58684070ca227343928f2c84d32cfc67f8cb307ce0f8c85c8d1b0cf61f8c505818f15fe2d3c4e9853307c6169c2d9906f148235ac55f418f8d6a0f9c1f083e50fb640e482f86390e1e2afc0e281ed0e2a27745534145821a0eec65983e107c65492086c0a9021a42a40b88a5f051a14a45af410d815202b4593810d028a0a32086c0a9164e02b40868b1d028b149457583eb0a3a2bfa086c0a9164e02b40a286bf0d7a297c57583eb021a2bfa0a2c0a91686051459787e720ea2a9c170832d02fa2bac2908aff02fe432428a852b0f3a2c3450596150186063c546930b0732082c834417f954e2c9c010801514be07f45e0417da0ea2c9c0568021002a107c1f58aff0fa243240fe8a72828b1a945d8410d8a462f7a057c7d102f902a643b80af015204340a28c29051a58543ce90c902fd05f61a291e6828b043405780a9015a14740be81450a4a182c0c28511076e1d04b0a93a710aa1e743ff88150b1e14a48648269028e0e6c14f8a5115f227fc579826f15610a7e1f58a571642280c5828ab704df0cd410380c3080e0b8c6be4269949e2b5c56f89fd15b22abc5708335040e1f0c06187e909560b8c1cb900e828b05f443a80ad099605120bec87507760f9c1f283e321521f3c83b852902e230ac57d8a5b140e2cac288905f0f860cd43f3820716122aec25580c305c60e5c1b4906d061e23cc4b490bb09ea2a8c2038dff20e9043605780a910ea02b4086817d0a3a09a41378c2b0a4a05c40c2426f90ea02b4230845907c6144471c93a703261ffc294852504de41dc0b8874c84df1c941378ae5149e2b5c56f8ad9155e1cf43e184ab05c62d34570426f853e0fac1378a56853f2944138c05713fd09a605690a90a4a06140c9879d2192430c30b8ae4830b2bc459483eb160105f643b80ad07ce0f8c614828d150a16cc1cc8b030fd205f485490a10d7e430c85c8b11153a1f4458982e1065a2bd410583eb15b614ac50080c327b105f6146817f1851043605780a910ee0434614828d150a28e40be817f94aa09a40bf8b1102e305c40c24269851a1af456d874f0a46015c500417f8be62954010801520ea2ec40fe8a9d17822c4a0bec39910ee02b41f383e32152428435f90c321722c4454e87d116260b841968af50fce082c1f58adb0a5609a4500410d815e02a405683e707c605fc292810d04a606141ac851d02fa428435f90b90a5209c437d8fc914fe28d45708a9713fa1f9c105832d03a603042be427195ee2a1c51d8b21153e280c1cc87e704160b841968269a6260304805417d815e02a428e817f021a094c0c28525015a05f433586a504d22b7c52b852904df015c50142698f821bec13483eb04dd09a65278a7f04d22b82137ca8114a22be4134c29b066a08140e785e311bd05f6057817f021a094c05481850a4a02b41f1852920ea14740be94d106fe2bc45278a7f152e2ec419a89bd0ce62b820becaf71476280c52b8a9f02fa03040e68794830b42a43588e1482ff02a443a83e707ca30ac5448a3d0a3a14441cc8afb16121fa40bf8b2321521f3c52d852920be0cd4102829f140e2aec0be82e306d22bbc48f417f90ea02b41f581458a4a2b92086c0af015202b401080150036007c292810d142628740b8826f07d6147450f410d815e02a4292810d028905c638786f0828b01b42948144828f28ec1f58a3680db006c22c806d14fe196451a41458036116403681470cb20512086c0af01520684086852514fe051e02989f6821b02bc05485250342043451a814580a627c2086c0af015214940d0810d025f28340298af0821b0184152839902ea11840108251102a41bc1d9858f10a2454439280ef04e2051c46788ee815321c41dd801b08b228a46598ab90272043451f839b01522af440a906f076658542c785a710a230f40368b0b0e4a1cf40628d1b04164544077865902ea051446682a5025d05ae23080211a6d02a608683bb10e211840108355100a0da40b58de902e20cd41968eef154a02a4a74824e82e3061455c82e3077604e40b88a3f073632cc00d845902fe0edca1785a7161603141348a77058a0d5c48788d104063c6a134c139077632cc1298efc82ff2ae40d08a3f0776006c22c817e830b2ae40d08a3f02720eec659801b08b21d040bfcc3d00da19620b5c369100a0b8c1dd8871157204e40b8810d147e0e6c659833702fa03040b588d102f7052439e87411a36082c61e4149840632cc1f383e30cd2346c1058207187a3bbc1db942f0592163c14a805f029231841ab417199660f9c1f187e70fd2346c585873d0cd2169c190885482d721c40868a3f06d20e6c487905a821b04e455c83bb196621c41f183b9032e3d6c71c85ad0b664c343a08abd1616346c6a88c3d196a0b8c1b4820b021a282419b80c311a2243ca1880ef02473c640b5410d877632cc55c81390b5a0ee40638f1902e102be43b88710776005400f810b07020434049817f0a32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1841d2820b054209b2138c17d10de042c19283a7066a08741538a9d070e09c219ac3a71ac90c960be886f064a087455a4325821605f4437846100420dd412883a91aca0c941538a9d04e309c48a3432586ea042c0be886d02ea05141f0801507ca007c0ce81a501660c941a780f118820cd44878911140e27e447b88c92c2a0ccca1c81250f3a04842ad84ea869f067451e87410bba542a19ac375100a0f841f280f1188203044888c6b1192163c092950b206e156c2b287410f3a13ac57d432586ea2aac5218a0d012e0e8423e4271866605d41f181990b6628046eb8b0282fb05140548ad116820eb40be833f079a02a4568827101522b440a28b411452090c646819d0fc228fc7fc8abd055f03c41ba8e5682fb02a45688aa50f8a05f41388a29070e0abc5148aa5028a2d040548ad102ea3234824819d034a1f8451f8a091ff2085c1988097157a156c0788ba0855f2a94010801505a20b4c53b8a5d03ee073474042718346067c6468a0905a6014452e417f80a228220bec0a915a205145a083ad02fa4514504417d81522b440a28b41043a3234028909d14b90516054883f028a0a9c0be827f02fe216456882711f52087610e903084e30b4c52e8051141201542938ae6848711840108cfc82ff051441f82a70152117c2298015003e2b4c12182710a4e05fc0ce81a30206162c51580b5042d05fe0a2883f02fa09fc15380a915a605fc2308021055e489c85f83a705a2093a157c145107e02a4569817f067e0a9c138824308be114c22c858b0bc2143ca1585c084e3090c57f80a915a605fc19f8145107e05f413f89a5054e02b46f883eb164e1f7411e922704e206941e742718fba005400f80b52105090e0a2883f054e147c505851b00a637c211ec46108be0c941d38b9082ff051459f80a915a620fc0be827f07ce0f8c553833304e242e4597817f0cd61ad43608b271be24c544e389951902581c546417f828a2cfc41f817d04fe0f9c1f1827121722cbc153817f15fe146c6f8867b01522b4c1698347154e1efc19982e1047a080c121427182fe2bfc0a2883f054e146c1578a5e847b1f9428f85070fea282c58689c70186101c4ca906d108a19420bfc145154e20fc0be827f054e0cd40bf823d14be09c435982ae84e3297c59f83330f7e19ac3fa89c911ea2c9c36581d10a4e08dc505423d828a20fc0be827f015a1ad43608b2707d637c20bfc335154e02a45698145107e05f413f817f069e08f20bfc335165e2a9c0a28b3f107e05f413f82a707c2297c0bf867d040e09c40e281cd07aa1c3c53c4271954e0ccc3df87f5139223d452f93c127f20a5c138423d81522b4c0a2883f02fa09fc153834705a608f40e283d102ea06740d28a411f16282a1a7c46108b20d3c169820f0ea61e2a1a7c3150042006c621821e866b051459f883f02fa09fc05683e707c20f8c85c833514be1a7402a8b06866b0f9c1f190b914be2a9c0108015164e07f41f5868903a22bac3538e8c855f01546f8427181522b4c04e809b1456282c0d083d082fb218442d8b3e828b05140be851d04e20cd405685250a522bac50583eb164e42a4157433590b605140be851d015a0a7e292852915ca281c26590a900ae296a138caff10b62bea0bec17d10b6217458c417d966e219c58e4145907e117c229801508b2007c0a2817d0a56149435e85211416145458e907515fe160c58685b7154e02e42cb80c301360cc44dd8f3b12d6174cad6417d82e2051459380ad15d60fac0be8aff0d7e148c1b3414582e226940a2883f10ba09c4588851d069e14a40b88a9f0a4a2b7c28e8015003e280c05c829f0d7e015c52b429f8a3a2bdc501809b15be02b41f18511160a015c550840708623cd2138c80110ba05141a5883f0fca02b422f845307c2005422c801f0f8209c429585250d7a1484500851520ea2bd42c18b030b6e2a7405c84ab01360a7c79f8f3d108616742b088251e823d0c51c8a230efa531a138c85d066a0d5c1388af50a461f4450090c900ae2952138c9a5028a20fc28e834f0a5214742888af3002a007c05c83e707c609c452882d30d7e42e457c8671080e3cd409090bf143d0d5e56d851d15ad0cd6400885d134a05141a5883f0fca02b425c83eb15b60d5c33586a50d7e2b84527834f152e0cd42888ad8866b0744197820710ba02b41f58adb06b2239419a822b13fa0a5c341434f8fd6118422f8015003e14a43e9911d10360e9c913834e86b326746408c4314fd0d5e05683eb09721f0400a801f0a5241d428889fd152e02e456c809b09560a7c19a8961277a20a47914335866202b41f5889311764dac1798a6902ea2bb214fc2e10bfe17d49ba8236828b20fc05480ad15a618f442d851d159e2b1409cc1710a4a2b2c086c3eb158502a605683bb015220fc42f863d027230ac292851d02e22bac57f83eb164d02a61dd80a9168604346598b3f028a2c9c14f866b0cde2ec468d429f81522d0c08683bb167e0ce40a28b270f760a7c0c78995138e1fd214fc0a91686043455c83bb167e0ce40a28b27053e33fc2878b0d0f761f8c9d392a114822afc1cd82e3018a23fc65983e707c6080c13486691dde346c360820b0f160b2461e429f967e02b434383eb15fe4c544e389d3132a414c0c793a714824a8455f829f0a0e2c3214fc7e3018a4fd4146c3e707c6) (ReplayFast.packedGroup 6 0x48e28d8ac4821b02a456882e1066603c455680c50fc604344b5896927ea274413493190cd619ec63e410d81522b4406287e31966051456a80ad09ee101c2118acd27921cf414640f1818a02a456887e31966051456a83e707ca205482f92a12c2a1c9439e8c3d1a360e941058901061e266c4b4932113762b2c3ed8ac4816302a40a28ad515a221bc56485a7158e16b451980c50b1e02bc54983330fc632cc170851f158a26ec849896512d619ac5ee93f51762190c68d40af828a02a456a87ed07ce0f9417480af15a21ee44378ac90162286c086911d20be1ffc556857302922b1c091858f0b5a28cc07880a7018a05dc48789fb12ce147c4dd8ac4824702a40a28ad5024a02bc56887b910de2b2405887e1196605e40918a3282f30f941f3814501522b54086905f015e2b443dc886f159202c450d813702f203c20a4c3e507ce05140548ad5021a417c0578ad10f7221bc56480b114360f8c2d98513146603c40bb89fa821b02a409280af15a21ee44378ac90162286c0a28ad5015a117c229879d0fbe1f740c98ac50b162b2c519856507d633fc28785e1158e163c29380c509e602644fd40b181522b44659814515aa02c4562810d19fe143c56381490f3a1f740c98acb146603140c78bb11a36149c30789fb067a05f45a7418f81522b44659814515aa19ac3608eef06761fd40bed093138e163c4ca818f109d05265688cff0a1e2b1c3f18cb305d21fb41f383e5223a417c3ff8aad05c638dc3358ef70d821a9c5658eef1a36178c19d8bdd16cd043605480b1158a2b44659814515aa02b41f38015083e0fac0868acb17621f7431a8d1b038a07cc0f6867b14ce3bbc4ed826914fa4f043a08297171502c61f083e5016215ec118410d815202b41f58acb0fba043486a89fa821b32cc35a80571ddd02be05480ad029202bc5678873159214742948525158a27ec56183eb159642a413840afa0ea02b40b886bd015e04345654149815241d45078ac910e62b3c35e8ac301520a54850827113f50496054845f08a605d4092814902fa2b244398acf052a27ec1538589017241d485086bd04fd0a9e0548149024a05f45648873159e05c456580ad054e41d405786bd021b043456242a7815204940a4817d159221cc567829502ea0a9c05c429582e22b2c0568523158a0fac2958ac281732a4c4398acf02e22b2c0568015003e27ec14a8ac5017215741f5809b15861af428a8f3d158e17fc6df42958fa2148414a42a781520524092817d159221cc567845f08a6160c29187d10a4227ec14ad0c904ff2b0c138c057149905f60548149024a05f40d089fb0a4a09b60298ac282fb052405481250a3a2b14056845f08a6286c2c585650a52286c5628015003e0f8c4fd80b501323ccc292842515850526092814508be114c0a4851d0346162c0d1801f002a069405a845f033a040c10b80d5145a285c50f89ef1ff2026c50c836f1c7d0526092814508be0f9422c83e302920c8c18d83ad07560e9c11e8b1f1582290c2de87d30a0a2aac587836f2c5505260a4812506960f320a4c149028a090c0bd83c7024a0d2c00a801b003e05f4428885504da2d6c832426d88be11640cdc1550e8d05f62308fd1058659840a4c145048605ec09280ad07c2008422c801f07c63fe483792a104f64d2c812924302923114355843c82f72cf44398b1e8293560c4148827084a3f32092c461004205f4092814902f6066c67e8c8c833721b42308021034a33f4503417b824a05240be886f10da05ec0cd801f08be068c081824304fe28f462e8ff9055e2aea0cdc243191905ee0ce8c8d05a6014452a4149824a05f443787e3028a02a41f383e1003632cc56a8ac9033627ec19e817b155a0b8c0a48f51032e0ee42d681930e4a1d0439e877f0efa43d43f081730f3a30f468d8633017e0e7c1058acb1202266c9904149815205f44378ac9033627ec0bd8aad100a0b8c19e814515aa32cc09282970fc605d451980c1074209b4138826902922934167871484e30e841718cb326da243c0288a4d059e0b2438a905d187909b665987250e821cf461e8d1b00c24e720bdc145015205ec56a419b82fa21bc0548ac9028a2b540ba819b03421f847fc80f0824b05f44378145015209b456a8ac9024a05ee2ee906e824b05f443780a904da2b240a28ad519661f8c0ba83e3155a0b8c40281251ea2065c2d9819b0e821cf42b98ac713f630f468d80c3067a0e7c10588d1061e242448789df1122274c14a90c4824b02a41368aad05c605f44378ac90fc605d451983a101e206844fd833d018204941b78715152605ec459906d040609a4526834103d208ea0bdc271012653a40288eee824b030419e83a1100a32cc3f1817b121e277c86281251166271c14ac271052a014c67f4295867a21bc3dc80ad083e53bc41686ef1b7509c619e80de824b03041d082e3028a02a456a8cb320da05243a0873d187a35c468d40f1815228cc556880510de2b2450d8573014e03c44878911119204942b28ac511c205ee1d082e3028a02a456a8cb3018205ec9b6426d82fa21bc00d845904e209b410e82a7191a288c1d6819500ce598c3a08ddf052909b60a2845f003e0cd4136819d0346040c7fc8a2c84db1f8c1538c8d153a288c40a92a105c20ccc0cf81952c2a1cf45008a391e1a2a1458980c114aa)) (q (ReplayFast.packedGroup 6 0xdc453c8a7114e90dc63a886f70dea2c9a163c0a708c2114c1f383e108b20f8c05480af028a2b4c5a182cd058e0eb438f8371216e18cc3a6879d10a10dc623083e108b208d4351964f17290ace3958b3084df1fac57e40a7815e029a10fc3e107c62da470241cf9cea20ac7364139a8e238ca05fc3e707c2382a053c0a7167e297c05f852b1b4102fe09c8a5e81631cac77440a7839e297c19d87f3052e0f9c1f2801b07c602b4054814505da2b4c5a187ed075a02c416582c31fe6323459b8ddd14f22cbc3478207017e579446e88e51216274c10f949f0fba489c3da905f14561f843ff8abf06e2029c520819d0b5a0acc9d3421f88c20f9c5c387b70fe902fe0e28f26816302a4569814516860eb43f681cf14be0cec3f1829707ce0f84010801b151a02c410292a110a22afc3ce82e3073e0e045c682d104de0714a4f821f165e276433e80bf201257921c0ca8d028a2d0c05892a1157e0e7c17180a915a60eb4428879d10aa297c10281cf06761f8c3f9829707ce0f846468b3705b24e9c2d38d4d14822c3403080c520521cac02a8b2f0d422baa0e7ca5f06761fcc593868907022a3405480b1028a2b4c5a183ad10aa163c0e782d1191a4e9c2d38a41161a031402890931416147c57f41cf94be2c9c34487bb14f2073c4ed438194be2c9c34487f3164e297c1f38021002a0f8c054814515a62d0c16582c31fe61b1c53c81fb16c509fe2a4827e84d3047c134437f8b8618421bac77908250da63de93bc86cf11cc64843598fda2dfa1a7c4732cb50c963ef944286370dfc5fd423190d208c2187c33d169d0c2e1308c1885ff1764add42d38f9a2fa215cc49518190abe1d69050854f0bb46f540af903a02ba146c46f239909fe3d592ec822300bc088427188de4cda134c473267d08f622b92a484631d54b0741f38ec254b20c9c17505fd063e2f595c682fb123429f417987b6411a092d20b25cd02c60578a5f01522b4c0588b3708c2114c1f0845907c6049438f871905861d3483b8b3f0d1e05e42528aeb0d4210f20bcc05515d61a847694125824a02bc13d8a8d01522b4c0bc801b21ea38ac0308a41033a2dc20bcc0af04f62a3400d90f5024a02a456980b1166e1dbc71988fd00c239ec0ce8a40824b09ec05780b1015e2c74623846108b21d340bc845307c641dc38c8125166d05e61f383e32c95049605784a707c641dc5938a5f0d0a0494355813980aa2baa092c0ad0042005483a8fdf03fa5562058c3e107c61dfc5b48b06815f02bc09280b10272323400d84591f4205e20bbc1d1165104e609c80af024a3ea209cc145016205dc0578125075a0f3c0be8139016221b40bc80af024a0d2419f818f140e2a8c98c89c911ea064c41383851f7e32ac12f8b6a832733a461d418f8cd60c2a0bec17908c2114c636801b02fa116403480b1174e2ccc0a28177015e11841f383e3031e19ac3b4875f1c663bac030874d147e19942d683272c15063e09c801b02fa116403480b1166604942308b6b104e1d64379876f164a3b5c3a686a11d5d05f60588b33028a05dc0578125003611640bc82c31bba3edc37b8b6b21ea2c5a09cc0b1027202bc092801b08b205f452e834713c22f6a0bec139016201545734139827202bc0928145016205dc1d680a910da2b941e783491ca2015c5034179815e04941e84177968221b459e4139816202bc0928145015a0f9c1f189a502720d1c1698cd1217227841e98b411be22cc454783ab074e08f43f187b90cf6082c5218ac102f206143ef8aab06664f240bb417985a60d1c5c786b50c5a1e3209cc125027202bc092814502f22a3c0bdc2cb07a105e60a280b11be229845a087b9015e0494102817906920f3c19d87e307560e9c5218ac10a262c3c5c180c527ea274a0bcca6100ae28320bbc51f14190526028805513f904e678c8b70816302c428e80af06961fac0928145015a330c1e7831b075a44743e7810d8a4a061205ccf6114ae29240e98a44816302bc1a58125028a02e4058817a817302bc1a58125170a006c22c8bda81630eb41e740af815202b4058810d159221cc5678171052a2b2c4fd80af07d62b143e890c904e102be05480b1021a2b244398acf052a27ec057845f08a62b0c2908583031a02e2086c0b10152328c054851d158a02b41f58acb21523e3452640f18a3a2b1409c80ac816302a40578a930f8a0b840a28ad507ca0f8c6598ad110de0ccc56480b120de2ab41b780f1158e16cc28285131466141c19189fb158a215498690bb0e82346c4798d71187903c60548125028a2b540578a930f8a32cc568833310de2b24058906f155a0dbc0788cff100a04340a48f5105721d0439e80ef187a346c1cf867b139643120a4c10d01522b44092814515aa02bc54987c519660ccc4378ac9016241bc556836f01e233fc0568a330a3e2b141f58acb04de346c203867b139a048e4b187f4821b02a4092814515aa02bc54987c515a20ccc4378ac9016241bc556836f01e233fc05689fb021a2b142f08a9307c615ec26f8a1b012e523478f410d89da12e429940f18a1e1784563855b0a4e146c4fd8ac5013642ec9de895f11f502c60548ad110de2b240578a9306661f14170814515aa163c2d385ad158e28cc06280f1155a20141b780b113f6043467f81491376048a0a4c0a915a20ccc4b288f52176) (q (ReplayFast.packedGroup 6 0x73405c8176839b005400f80bb08be07340ce81030bbe423c10b8a26839b0f44168902e82ff06948594177802a12e400f80bb02ee01444f741778442008400a81f7024238ea05cc221004200540fb83e707c202e43ea863b0e1a2a8c0e68a7480470b3417180230a5214940a4416b814e068c2bf81348047008c33582cd0576029c17180ad05da1d540bb816b02fe2a94197820700a228240d293b4840f0f9c1f18321072a0ea47e283ab075a2a2c3348a3f040a0acc0308273045505fe0b582cd014e0b8c25c81df064602440bf41dfa12a005400f92272042069405a416b814e0b3417182bb015a0bb4011866b02ee1d5425c833b0f7a21840b581df0fb24254a1a833f175206ec9e0837b0406081c1d48d2d244e40843f792c283bf2aac1d69303200e4c9c2c784c482d7029c1718861059a0aec05682ed004619ac0bb87550442118422983e707c60f4c3ea86c7046e094c38e81df02d63fcc516838313b908de3358221046e0eb41579303264e1d142c787bd263206ec9e089c715060c3482989ba846f29ec98c81bb139208dc1bd43d390c21ef405682ed02ee1d545d49319037613cc4e4837b14f608de47a83a9058608dc1e98a0c89e72ea443083e707ca4f044ee820706d634b456087ef101e1ed20bbc75507ce0f840e29435095e05dc3ea863b17521c5c30381cd186912be0e283e707c22a940e881cd164a29dc3ea941480470b3405382e3015a0bb43aa822105a60e5c01181c5286a12bc3ea8177154a07445924177838a50d43aa833b10c205dc1d69303200e4c9c2c784c503a228ec9d08b04898b28c49d08a9a82ef05dc30344af838a1d541f383e1175218e430381d10e7e2ca2011c0a7059a08843aa80ad05da0b4c1cb84c500450e5e1f383e5072e12bc3f782fb0faa418a011c755014e02b416982ed1d1a200c5d48b4100460bec69687291dd1131615d875504421a3c3de8e8d10062ea417d95811a590b8e16682bb014e2ee417184c509e6218443c8b1e89e71ef43478221055e2ea43ea87d9100621e45888a9d03a23a343a28412898b0b8c16682bb0eaa2ee411084b9014e006c58d84a7098a0eb4157930317521f543ec8803095e2c9455281d11d1a3dd43a290f515163bec0308a3f289e52ea262c2e31636219c5a042fb87ce0f8c011866085c70b345dc80a70f9a2ea4171886705f62bc4295805114190bee02a82cc85c71d545dc87cd17520b4c17d87eb07ce0f943da880f0ffe2c7c5898ab50e520b8c26286b700aa2b6a262cb1305a608843648b110a2a1f1c5a684ab16050bee05684b907c641dc355818510ce193c56d42cd859a0bea1bdcc3115110b362308021059a0dea159c47d05662cf223ec72d0e622caa1bdc34713cd0bee05383e707ca0bec53087ed10120abc1bd84c5134a1cf423e87b514b226543ea87cd0fb2271c52b8a5d149219bc98c44c594aa029c52d88790c1a297223ec72510121fb41f383e5134a4c4439e87b5148e29643ea87cd0416295c9908a5c86f7029c17d8a61200e28bc9938a53018a0eb4981858f06f6087c33585270a4a27cc52e833d21250dee05382fb14c20eb49818809015a293c1f585d9211a295a17dc0a705f629541bd8a5b10c2297429489f30a4a014c527437b843e029c17d8a55017e297425c8015003e19ac7d48175034a06740d189f3016a28bc508833d0132030484a8d69149105ee00d845902f601a205fc0ad02e2149405f8a5685f702b4431886714ba296c0b882d314ae1af405fc3eb149d02be02a8ac281530f841f1843d05f5029e1bd80a7015e02a452f8051017e0d2450540bfa19e02fa209cb1b16fa2a121e9c1a520250ece3ad8ea2874b24ac1d0c93727d50e7e5458659147d0e5e3fc8a5916561a3c596402388c2005400d8459003e0f8c6a480230e910e1e1c38a5b056e2b3a1c3c2bb057a29321c2d0b707090e061c08b33070b0e04595866f16450e06340866d0cea2c921bdc37b2c0e02a21bdc0a708b2006c41942c784261abc33242a99e8a0a941548ace83d72a1432c8a3883d30ebc8a4418d83d2062c0c68ac883d327ec0c88a008163014c4fd40a78162029c0a2c2cf08c200849a140a9815202bc56940bf815e05145a140b1814e0f9c1f180b10cd642dc0f481eb017e19ac1b882c70cea354a1b8c3e329a102fe0f581e907c60f9c05380b10cd642dc05f94d10cd60b1c3368e3715bd0b1e71b8ae083d70f8c1f380a7016219ac85b8b2b06f62ccc05f8b230ce20dc205fc46108a60f9c1f080bf0f9e07ac163437b87c60f9c05380b10cd642dc595867b06e338dc57241e987c60f9c05380b10cd642dc230845307c238dc5b48ae515c219d43368ae715be07a43e782c1058f1c7c31941e995c22b9422c846107c2006c034874d03d229fa058c0b1015907a63958f0300e63eea058c2c703d20dc405880a7046a116400d82c100d2415c30180af164d07a6053846108a60b1c38c802106f607a4166c2cd23c10dee1f08ebe83d3118422982c70e3207a405380b10d8632ca0f4c0a907c62b3c56184a529c102c62308453058e1c6477380a707020b1c0588b3716460f8475e82cd159e55640f48aa306f63aba058c45908c20f8c1f380a7216e0e04160874d058e0e1459080b1150d0e161f183e7014e42dc3798b2f01622a321c0c2c708c2114c38c8ee706e3) (ReplayFast.packedGroup 6 0x26943aa83e7004200541f28a9d03ee02e40bd8d9d0f6e1ed20bfc0a700462b2451c839b030206b40d7809129262bd454e87cb02f6423c537417b865a0a5c1f383e106ee05ea0bbc023159228e40c0817682f70f1449188f71fd20bdc58881c50faa2e320bbc01f08be04240bb9165293a288a0bbcab500462b2451c839b01560a5c05381ad035e315c048949301262bd454e87cb065a0d8c85a82f882a72ee4082410fa3122dc2082c023014e046408281528157008c0538461004202ac4c48153211e043a0b5c4610042029c0118989021e054e4c88ac915a221e456740ab8046029c3e680ab214622e408c40ab814e008c05583870262423c0a940ab814e1f341f082a7175202aa0a9c02305462932055c0a70f9a008c03a8153159229340558f8882a71f341f383e507c20a9c3da880f0d5a054c84794271d2630dc1bb86e514c9054e8518021002a423c3914131854a0adc69c8a4682570a54090cf89149904661bf86ad159102ce3f98023014e26240838ba910f221f4059410fa622092a083c0231592029c4c48b1b175221ec4d28b188157008c05380ab13122b445d488790167269456740ab8046029c14a837f174a2ea203ac7eb0fda2622011c4610042329c0558023043a0f42011c0ab07a202ac01180b315ea01d458083cd0696218c57e407580ea02cc0f38023143e02ac053801b26060f348a392d902a204640f240b38036116408789cf020e043c05380750232005400f80b30352496c0a68e492292137c0a982e908b2006c03480a720861e941454119802a007c8b7410f815640c2083c0ab20620f841f280a70fae13ac05380ab08a611841f38459174a02b41e6820106323e92055c461004233f4055810f020e04644338861163504668398b18820f043c05581070a46148409088670232281a090ca0100a62b6a087c0ab015a0bb405381070fae2ea458f8b3d10f22d042918521025d041e05580ad05da008c0538af504862bec433887916022bf4082c7cd175102ae00a80750046029c00d801f048604140558b01143e0eb415793030fc2077c87a80bb1532392410b8ab10bb60db45f040ab8486041405682ed00ea029c230845307c20f942bc87d709d62ea45c9851b286a02ac5784105821e218408780a7020a041c41c410580ea008c053845f0af22bf450f834b0a4a177c56b8105094a26da083c0ad05da008c053846108a60f9c22c81070af209bc7d24107815a0bb400a80750046029c22f801f02422bf450f85290d7202d40838216824302b403a80a708c2114c1f083e50a3a1f5c275851b17262b9ca1a85e706e1043e05680750046029c230845307c20f9457d85790fae13ac28d8b9315ca50d4055c3710bce20e203ac075021e378203ac0a700ea006c22c880f261205aa048c0ab0121043e03a8ff0819328340288a6081231f5c0874075814e06540cf81a302ea008c03a809116322bd45008a39284a1f5c2c0810f01822a7404982e10662037c4598837101e202455a8b1f07461f94064820320d90326053802315ea1f5c22c801b00ce007c41b88610f4a1eb458d834b0a16035c81883c70655024603a819f00460244064886710c6281c59985210233014c57240c990ce2bea048c023014e024417494250fb22ea45804091814e008c0488a9901922aaa048c0a70046024457d8b3d019320246804091834606540cf8175014e008c22f8459094e21e404888bb019220241d693031a0216e44ff8afd0a2a014c56b40c99602290c50687d7021e03041989078812302b40ca819f02ea008c053896b130e02445808b4114862834285852101822c3c5788599084a13da048c809075a4c0c680858f15fa175c3e6855b106d01d6053819f0346008c03a87d70f9a2bd44ff8afd10c62c0484e809080eb029c4d2819f0346008c5d48075021e2bd4580886315fa428c064410f87c20f942c084ea819327fc048c05114a101d605384610042049c096817e8047029c01082cd0442008c03a87d9212a50d419f809129260324096902f211e20e438680bc8193006c03a84590192325c5ed40c9859a01d405380912926008c8174091814e01d484a84b9002a116400f80b5012235540648b7080eb04ac25c80a7002a007c09881e70176043c0908075023211840108a17013627bc1a48b85211e092a03ac121021e005425c801f026202ec0bd80748243029c08784b9025604c40f3846108be008400f81770242285c04d89ef0332040c0bfd08f25f504860bb80150972007c09880bb0256079c22f81210332040c10b4177821e005425c801f026202ec09581e700460b34053801b08b205dc511817f00ce053410b4177814e043c00a84b9003e04c405d812b03ce008c166817f00364b6472385cf0819043e00a84b9003e04c405d812b03ce008c513810f1632157c72341318262006c22c81771f420f420bbc19508b2006c03382cd044200540988023014e00840bb417f8442008400a8177a0620b440fb80b920ad04c601182cd205e0d240cf944f079e0eb4531813082d7019c5b84131875a0ea419084590036019c095802307ce0f8c5448a3d1f8a2cf458c81830cd211f47b784c8825712e4053845f002a007c0bb81a30afe05ac0989169025505de25c80a7002a007c0bb909503be02d4191809082ef005401182cd0972029c00f80bb02fe)))) (q (q (ReplayFast.packedGroup 6 0x271c06189952126210c4e140af8152008c0308075015a2b0c0578a4d0d6a2b2c1f58ac50a3e02c2057c023015d02a601180a881670184011807501e2029c1f383e10cd602cc3ea8410816719ac568860f15961a2463e409180c2029c1f3890c80c3008c0598acf014e018404880b3166602e40568865167a0bb45d440b98cd60f9c1f187a30faa0e141cb40b38122018433580ad0046029c1f383e3184e0bb45d483970faa42dc1c0409180c219ac0568075014e1f342928d4121862ea41b8821f05f62b9433c8ae080c302b403a8023018e018456580910a3a2b141f58ca28123008c048806115260b840638acb016602b403a80a708c211646138ad11012401c3f18333017228cc56283eb1586143c56380c52126163c98c909b10a6271c1ca83b70cfe427c8368a7d0d5e08145264061818e02cc04880ad00ea029c43d82bd05da03244049007175202e43e68afd154a2c9451f83eb05c20cb40c0839b15ce143c58587e9018a04140838b2d021e2a2c08c806103a6043453b4119954a008400a81ff021b091c55e836305823a4a030c0a7015a0bb45d487cd021a0182087c20b0e56422a086cb25014e202422983b70582214453b920f0dea3a3a030c0a700ea401c05682ed17521f3451f84590036019c77c8f5700c22a2c1db8f00820f0f9c1f182c6820b02cc43d80a700ea024406380c9200e02b415e82ed17521f3451f8b25154a116400d806700460f9c1f1880314ba074474686c71fe62a2c16e80611df1032643480ad00ea008c613851d0219031e05980ad00ea008c05387d505da2ea461385292152048443480c88167008c0538acf01662ccc4328b3d018e1f5415540c780462b3c053807501662ccc4328b3d200e28f41cd818110120244551832d015a02e457d84cb15ca143c58480c521264c642c789d320de214c4938abb076e0d8c15483c4817301d45f580a6816702b403a851d053d024603a8023014e0ba43ec8ba901222b3c59e88651666147429490750a4a281c57286172111024605387d905d22ea403a8023184e14a4292809110d204ba048c0750a52008c13689fa80eb01d401180b9014e02b40a989a501222624568880917524c4484087d70fb229f45658ac515260fac56180b3018e293434481d10375031e05c8023015a029c0a989a5012226245d487d7158a0f9c404908115960fac56187d915262b449888a7d00ea0f8c85c86c1159a183c1059319138e265499087250f0502ce5658ad107ce0f8c14b82a1149a42e43608acd0f0a183c2f1820b0e4a35bc98c4091814e1f3401180b901662b4403a80a71a420464851812a80eb024401180a708c2114c1f38459015a01d41768fa48173024401180a708c2117c22983e7002a0f9422c807501722ee40828fa5018e16143eb8ba90f6a2624407832521461bc45ba810f225d031e1f384610122008c03a845908a6029c05c83bf17723e9408280210036007c063810702622624988806904a24d448378ff926960e7c43e81ea826302440538021002a428c37881fd01aa04b461c4107818e0f9c2308091004601d422c8453014e02e45dc8fa507ca0994083816b0e161f3469087b5186e203c1bb8a64818f0f9c2308091004601d422c8453014e2ee47d28105018e1be4083810f1312116400d80a7262201a4056846100420944950877f2ab204e2087c3e708c20244011807508b2114c05380b907822ee47d2810507ca1f3469087b5186e203c1b185f702e1041ea1383d6818f0f9c2308091004601d422c8453014e2ee47d281050042005400f80c710062ea44c486f10e4607f43d080d529be2dc2063cbb9028a041205cc0ad0046024405380b90b02043c0ba818d078606440c0949305da2a7451c8105018e3a4c083814514a9043e05c80ad004601d404880a708c2114c1f3845905da04147d2810f1d2639b404880a700420054096813101aa428c3788d2112b207f461b84ad03a23a02098ceb1015a02440538023004200541eb89891012420431385fb0c063abc9aa8e80821f008c0538131054a428c4c49311150a21f454540b9815a0bb4053809108be114c2c287d700462ea408289892146148c290814912b102ae57e8af90cde2bda048c0ab014e054c05c80910f9a088401180a713124c4484782d4812302440a989a50156029c5d4810f00460f841f180a9087a2da44358af08173054c4d280ab0046029c05c8ba9028a256452640b982a602ac01180a707ce008400a83e30faa1f343ec80b91596293454982cf2172299c0ff8acd03a6183c746810f8f0220e205cc0a70f9a1a2c230802102a64d14055409182a602ac01180a708c2008456480b902ee05d40c68187018e288c9a8949301222a740838a55059e093a083c02315922694053801b08b205ec08387eb06a2043a0bdcaf50f961f543e6817f162105de0118ac902a602ac0538177153a05c43db87d50f9a2c440bd8a5502ff07440bf417b859e0b245378a85073205ea0bfcb1b052e1a2483f8413058a29ba0b8c02315920cb44d28297014e0f9c1f28ba9163e0e7403a87b5101e2ad41b183c5124623dc4c490a302e2295458881d11b5d05de0a989a50156008c05387d9175205dc3c09075131105de41c80a68173008c56481530156029c00d845900ce28e40c0839b02ee203c0bf81eb048e0b2483d8a5514de) (q (ReplayFast.packedGroup 6 0x6ac869951883e746cc97e81f2843b095c12a8eb0842709eca318ff90e95082ea019196840b126410242078aa205120fbc49b03ed08162a886e7028902fe24e86dd0ef64d9c05f42038eba4cc20fecc3f029107de2ec854721f211e40a281df88f207940ef41eb87860f0474941e78a8e126c0a241e5906259020efc27f24bd0766129957e83a71dcc1d941ad867e0c0a0a9c6e90932054c0d641d184b62f120e7c49926d243e20e6c49902e206b20ddc28f049506b624c9367202e05120d0c25505ea20a41c9419980ba4b320c8c42d2449005600a8d1e831b005464240d1802a03420c5c0150769061600a9324819f00540674183802a406a0c0c0152a4103f600a80fc82ff00543a1417b802a13320bbc015223505c600a932282d7005497b4153802a4ad20a4c01521bd051e00a8ff4828b005423241398b6201d205fc0150ef61b7423c901b017e32ec3cf8653270a17c2098c46d0ed64002097c53b181104ae184942718fe137429b41218016112c46d81d8823313042b4410f9f3a093a083c53b0b8a15b2082c955260103260188cf88077041c73480c902022dc45bd90f500320a1424e806b0522366401d8e711b2e45c4b0d810504a611d431f81cf28f624e4866810d1cf21dac678410d850a127403590f500324de4374825100861dfc7f391412b120b7440a8163206d041e0808b7126362dea064c10116e22dec87a8019050a12740358291007639c473780c91cd251cc495893728f618fc082c285093a1ba4a2f825126f21d4c076816320dd032698d81008077005473884291b2e04140808b711cf639e46cc8b7b24aa1274142877d0c7e01ac962947b077224e449681071cd24fcc3be849d050a4b1441f92550c7e1b740648e7529ce00ec7378e770b62493a083c26317dd04166cb810116e239ec6cc8b7b04be300a078c6e3189103a600a95e081bf1fbcaae40c988d639d2063c3ad2605031629786bd0a6102fe00a86dd093a11e46919236817320ac2368703087e54e2059c499228102c6093944c815f1b8c12840ad85ca0b9c44240ab84261a8c83840a98fbe420a053c35f2349026e00a92a1202a41ba04cc015254254848374091868207b4a4c4075802a456cb18885280db4d2c7fc406184b6314a011c7f11bc5008631f83a0803f2dec76b80e91d85006e4ab8981110500560548061134a01d401180a7002a006c292851b0a4e2bf44328b01200e4c4478c8ba9146e2a043ea87d90cb22bdc54c85dd034e41bc84d8da715621cf453586e50156409a00dc01500ea170c00d851d0a520d5c02989fe80370054054806100ea029c1f083e300362bf456b88651602401c9888f19146e02c4540401b80c2269403a80a70fae147c5d4801b00a602e4054401b815e02a200ac4b9015202b403a8099013614a40488015030a219457383eb1649005604c80a700ea026c29480a900c2269401080150036007c803931117521edc3ec80b315ce28d453f806d152e0ce41cd82a5034209141bc8cb8816701d40308f19014e4c4480384b9015a026404d852901220f841f183eb028e2a1c058c6590bba426c5b4877f2061024603089a5014e1f545d4809101662bc2048c061014e1f5404886b501522194573805514b9026e04c80a900ea02c428880c5013602fc057ca0910ca283204dc4b9015202b404d80af030a0fac4328ae6818b01d405383e507c6202485640bf815201844d280a70faa2ea402980b995ce219457840b380c2029c3ea80910d6a26945d4805514c102be0548337097201844d280ad00ea029c1f083e3164a2b7c0c5886516d206143359007175228ec85580ae8163026425c806100ea029c29990a3029202fa04dc9fd07d6280a04cc0a900ea1494287852701320cdc19c8a08813302a40308075014e026404d87d5015e2c945018b0505c2062c43280c305e62ca447388b3200e4c443358a3b150e2ec46b88b20813702a403080a707ce0f8404d8865164a1c343598632813701844d280a71752026c3598b28815f1f543ec8a9e813701844d280a717520244594409987c20f8c04c866b087902663e380a900c201d405380af0132027404d89ef1412369c3fa89f5139223d47f44099815e024c2f9806100ea029c010801501622a9450487d9013228a46d38c8f06120d040fd40b18152219405980a910ca02c2059c061134a029c4fc859b141902c603083e107c610f4360805100c226940538a490b362982057c7c7015201844d280a7015e02c43fa89d1112202e45d487d9153602cc4fc40b9815221945878a0d0167062ca1f40b1815201844d28075014e2a945858a090fb2062c0618ba901be2d0445988b511220e74829895b124a26ec13e93bd0b1e28fc2ad85e1032e28a48478a7705625022057c0a900c2029c17880af161628240c580c30f2a074c2578a7714ba1c4416786c10f1902be3e380a900c201d405387f51392274447a895b11223fa4a2583c106f202bc5108da714d902be03080a706d20bcc2ad908f13e902a603080ad00ea008c05380f115a202cc05487b70fae1f543ec8ac515962a4c1f583331586143c29387f5158e27ec4e480c30136256c84988e706d2163c0ba855b0bc102a6011806100ea03c456880a9015e1acc56587bb0d82293419d86a7159a26940538ba915aa02cc28d850f0a4e1fd45628ac713f6) (ReplayFast.packedGroup 6 0x171c7b244138baa173c2e58f6c882342a416f440d829a040a205c40b0b8e173c7ca440b9f36172c7c943f79ac2357c42f8d0287d749c4954832a83070ecc0c143c387863aa21b7cce319960dbc68743e799f60f9c6b1887b1a0d0f9e43a887310da34121f2c87f10ce345a1f1c85b10e634221f0c85b10e633621ebc1a92bb606c21e9cc4f17ee313203ac3b900e90f3e2e785cb1db10f16676958d1ac6217c68241ff837a09840ff437b86f63aa21e1cecf023e39121bdc37b1d9d0ed676785c71da10eb6afc90411aba2194681431b875a320c18d8ccd06d63392118d6091766360c118886d1a290ece98d80be83db098c31681ed21060b7a1d6c3bb1992320a08cc11f02310d8e02395950a1e107216bc15b109a16ea163c11f0425041e2358106817f0b1c05f80df1d850b1e16b9031017e0b1c6da877b092a1b7432b909f26ce0e6a16bd469058f060c24a877d04be09ec812865f288902fe06f80bf05ae3a120c1d4d3206102fe1b186ef1b92037c16b8183017e0e5a0c1c2d701be0e5c16b80df06c63b241638eb50dde37240c0818307390b1e2198469058e24bc4a98181096e3b1a1ccc0731c5d0b5e1cc94d32062163c24a82d687330e641b1849500e605ec717439986c650340c0807d1d390d8e1b1905706c6037c742940d00fa39fa1b1c363212e0d8c1cc940d00fa3a6a1d0c4ed0b3d0d8e1cc94d320620d8c1cc80731c5e0e84a358e3087430d8c0398e2f16e20e643be83a1075210bc23584950dba19ac11382c70bfe24cc44685dd0b9e4ae43ba8d590c7e1a6c62594970e9a1fcc2b1908d19f50d8e1cc877d0742125436e93670dde372403983631c6243dc141839b9fda01241cd43638b1e0d8a1d4c0731c4d0e861cc83a9092a1b743be93670dde372403983a11c5d0ea61cc9621075210cc64f4331866235b21d4c4810732588423b846b00e638c40e6895112de4a5c70d8e250747047cad543a18f2610d40078da8873f14f408b81da873749c47f387fb1be90e6606f839907360e7603e8e9687371df403d82a100750e6606f839780e638a21c6cc0f00cd046623791af12e204621c0c4c10d190d8e7108e271c5e00c42ff84a0866f099c1aa81d685af1df412f946320de450203bcec31c5201dc74b41bb8902121478340df8376535420282d701be49542f795d685af06ec5b842b780fa3a7a138d0d1096d084e260802f04e106ee109849d0dba0a3cb0d910b00d600640a681bb0e260b5a152cdb900fa3692109d03101be101415b41db88d620a4a0881cd8b9e1dd42544111822e271206fc0df2472076c06fc11107022dc4142877b1772037c0864111870248bc0e68213072e1b741c0877b17720cdc08887250852415c1528e2d0dba1dec19b8e251b2209ec12f917128c60b6ca5f801303820d541ae83bb10520e3470d90f106c50e3617a9223023e543c1c641cd84260e045dc84050399084e1098380872f1b741c0877b17720cdc0888e2a872b01ec01d4381a9aa0e048188387829a44e21c2c07d1c790e063bd903105af0a3c4cf910b1ff2444a155c4c105ea1a4405141118222017c0edd31b20610446039805f16e24164088922f1d6d04461558ecf1d524164ae981110426021c09380e70ef6097c8b894bf0026496a088ce87006201042458e45023e130417a842524460444499892b1262014446c89371162102c051863f000e076c0ea85f304a6485ca2f4213880a084a155c05f16e241646dc82ab080a0e120e6c54d0252500c23c877d0dba09ec12f929124860f2c675861f0c2607041ae81cd0fde02ac19583c905ad0cde24e93672475084e3be827b04be084ca318ff922822d2c1c0921683071df4142849d258a11e40c186dd066e1c6403a857507720d0c0078ff6870b11e43be86dd297a4e4c12f861f0c2633aca3181cd04f60e0672480ab05ad0dfe0de826125f61c6a1bdc1171cb90de623c83090fbe20c42c543718bbe11e4930812d01ce0db426f82e9271210f48c683f7236d0db62ef926101ce137cb214369829a02c21b1c087024e496a1acc4bd098626321abc97507210cde3be849d050a4b1436e936708ee060c65b833722b50d4694f814486833aa40f583bf1eb90ceeb198f97044e3dd219bc32120e2427a197c12d01ce00dc23a84e92b86177c9c4918d002a3222196c4d107f90c9677a851b243d0c368ff88490f1d0bde37482f685f711ac2e2955a85370a6c44142f7893a4ce2179c53d2a510bc6234846b1d710b9e9ab8938840f1b8410342e58dbe540a171c43b1de90b860898e80859b211c2d142c788d247ba15ed29d07f50aee2f98342808b127487a90c1003201140a6815701d908ae23c84df2c0208aa0e6c27b28c607349c842b78efa09ec12f917128c60b6c2f783c7204a1d2c24c881510a50ace040811301450ac6071815522f10a961528e26855f11b42358edc85571e045dc85df08f204a491994bc855310ec29b42a7a13652da152cbb91b5a48ec76042a39772370491d8ee48543097c150429f8efe0a7a150d13b2bae09e400c806900ca52440a6926283fb07f4948429f850a037c91d429587b6240c49b9658851703ac07184a284fb1fdc1ac4273a3fe57da137c8d9000109b686681d0848f464c86d862919ce100a0b5c6e902d509162e8803a848706f4078423791aa0002115d47d043f))) (q (ReplayFast.packedGroup 6 0x45fc20e844d0741013e03e81ef03221d942e58843003601dc014804f01463a52027c3d908d210bc045852d12a2253c49693f107e217cc30285f902ae358459c8d4702fa149c292850f16a636146ab804f0fc60c3c25580ad29e907be10580a31cfd055e42a909b285e055c0f7806a841706443b2807701463a54234802b085e14b44a8892d27e20fc425c85f304163a6c23c95cd2c1a426c38c420b8eca11a4296895112de3a4c9fb95ab1c7a492c0c441fd978e32ba0c8c0771dae01f403b8ea301470a8400d409180620bd404083590145006e8188bb9004a006c1198bb9004a006c03b820b01223b4476b88431b723adc7438ea908f2391417a819104be4a445e381fd0c3e127c184843919a9064603b8ea91d0e391417a8ed11dae210c20f84251d8608b40c88cdd0612509ca00861f0d9d08b623c8077045906462ef841f1d523a1c72282f500ee3b5c4218db908f22ee40c88cd907c221e443f8ce119be333c41787fb078e49c4a5e869f216213ec20d41918606509c19f95f881233b4403b8ed710863adc7438ea908f23b4c0c885ff0ebe089c6ba8c690122498466e82f51c89082e00d820b07520e6403b827110861d942e5803108d210bc2968951125a4cd41f884b90be6177c1538d6084e301cc71a42338bbe08aa116c25f178d082e5dc802520ad07e617a8cdc83235834427909b2bfd038e90e942f03ad038665782df045a3442045c42d04e2064200dc2f11772009403b801b1d6e0f641da8ecf1c563b5c768853b0922210c754825f03f2542c1e495cb041624dc4a38bed0b46167c4ea813709da39740458d61195e33740d1838317cd022e1e383c91c5600f42488db917721c9c07191d505b20e5c13a92710656022c06b819f034a03841e18bd483f30f647158ed11d9e14ec76b8ea91052210c01e8491076a379416d8267285e09dc0d38e5d03f2227c49b894717da018c2cf813709da08cc071ce2b007a12446dc8bb90ebe1c9c76994bf1fce022c8ea839724e2038c06b41a7892204fc4ea941d00c5006e17883cf0752425c1cc8077034e0eec5e6882900e610bc71a92f50eca006a0d3cbb9004a415c03b95d1034d08ce6888caf1b0e08b61bb963919b9069e29d803100e610bc71a92f527ee210c4a8894f1c3625bc496894707e2168c12f80e70be604dc38d81a7103a042c083420b9d523b3c414853b12da56ac2b3810b078612e4ad141f99d523b3c4148ed10a760ed44b695ab0ace042c1e184b9010e039c93980b7249241ec42782308037210c00d414b8a22144c0a58f9683db57e41d681ed10fa21ac6c241ed875a57e468888631a19052e3b38fe0804b009481840cf825a177c93080e705fa0f5a012c0cf03f2052c012812d04c606f4371904f04ea09dc97c92fb1be6082a012c0cf03f2052c13181bd0dc6413c13b92f925224bec01281ed02524464a018df32b7107e61318623046a4b6caa485028297135c0a584772979052e26b80cf029600cc232414b84c6135c067814b212a0a640fc414b819e01dc13184d705b60b7c833822d0466452440782770a3211941bf883700221e6c3cf832b25c23fac0a584a5087a19dc7694519875201cc2178e351c5a4fdc70d44d7819e18b426b91488a2b2f8c4318be688233f5c2e38fdc819f033c9ed903085e3574c1788eb681bf1b8c130871e819f104406780de894312845f140df9bbe01dca44904e819f033c20882630e3601dc3168be92a16146476982630e3618bc21e807701be14543af8ed68a33033c20882630e3618bc03b862d17d2542c1cb8089087a1dd421385159a86351c42c8d448823098420845138ebe1ddc7cc45118ef21dd43b28f9e882340c4208807705b650bc11844118e3618b42089030819f14446f980ce83c701cc6c840cf8e36186ca4881e300ee144c81683c7019d144e81881e307920f1c38d861b292201dc16c93291b2614048d341e383c61fac3f6823083c7078c288c26320610c8e42a884f06261e743fe41ef88a2587a0f1d0310e3618b430d949100ee0b7c11990c3019e0c8c118906105b5033e0f182331fd656e40f780cf1b25116627c84588a0709848fe81f90066420a27bd22b26c504e622d8138839b11ac0e6437f8dc60dfa121c261048513ce23c80f089d71224679410da3520432264c7b3099112d623484b489671eac259428d80ba0a3222cc49b08b10e76008839c87cb21cc1f243e390ea0f8a252c04923e90bce23982f2808b467c022419188d20642087c463021d0c7618e84a486c7125c1b141bb88fe06ea0f2c47903c902362a7808c85cb186c17244e988f23e92273c725195913362c78bbe89971fa480844c98f4e3832262c0312031130e21c865a897b11cc2b744b588622fd2117c75b045d12ce3d28bf8851b0f6414644b180ee4932257c43709cd12b602d8856894f10c494244a5864e2d5a250c7f3107511f6aea88ea82e706ec7e3848f1e0903460688172811b02342814397872e3b0a232d149162a07fa230c79f0f5220da22fd06f075e1d2a22cc1592595114e01d8f62876717749044077876601da1b7c3bf06dd112e3f688130f6a12cc2588532873b12d42254183873a3b0a06fc41f1dea2da205fcd331a6221646974077817e060c06f923900ed10465f484108897033c28244138826112c7ea8f668653153c194444b8b9a) (q (ReplayFast.packedGroup 6 0x33e06794ea84ff1ba413f912c852f17ec1c042898bf61b4c1f641e983d2507a139c45b246909be2428f0a84d33b6c73188bd1c95090e13788c483fb10ac99841f9883e4c020f5c26912e2488a0f0c4731d9d055e24e8176829700741ce40e1898212f491140c1803e0304a2c80e100ee007c06081eb0c42025c0a5840b0b8e10443b382e32bee15144218f8309c23cdc18481f91d51052e0708077003e03040f5809703c2210c6b087671d3104ee36f86e104e5038600f922f0183025c00f807701c2052c12180c1108604ec84d918b047e0cec634413b80ee052c14c801f08ee055c42788130c610306121807701c2052c04b801f1c2e38647cc8fe10276136c90f80c1045208fc754909b18d20efc0c3c86318660b4c632413b80ee3f847cc814b1d520efc681902d0452312a070c0970486078442180e1030e173412f801f030e3aa44188077213604ec1698c9d231650d4769875f19ba0e0c1b5851519ee47b4739418780ee07f2070c1e11086007c12182eb012e061c07087ed051103860ab887307ca21e40708d88830f007c1758077030e1d7c709828989b60302121c097076a01dc0f08843012e07f614c875f1da5078604b8242827704ec0f641579b0e21dc4378d1101c23612060c47727ce52da04bc01f00ee025c0608157213607f40f081a52062210c1b792dd106215fc2bc838517ce487c6a7809d061233720f0c07702ae426c060809703c107f604b81fd003e055c1448097056e210c03b909b018211dc192823f18d20a5c6c2867d0d121a4c6c08d751a8e10d4a02429790860dfa144c0770b96030414c8843012e06920abc0c1012e1bbc6e4801f00ee055c0f5948506d207862e58d61108606920abc0c1012e172c144884329aa01dc14c85df00ee0a6400f8477064a0dfc11f81e102ae542c6c38c6910523dda0abd031056e01dc1188855285e055c190922d2436060c27386451a1621c46bf4289812e07f603b81a580fa3a8a0cec2892425061e6af8299054e21640708d5c8183025c03b8779015b1d9475140978b96007c03b80c1012e07ac0c380ad1ac2210c05140ad818202b20c3d4590bc1025e06085cb003e11dc1f48077012e067442182990bc2156c19284db034a426c2bf8d4f17ce0cd46c287bd030e50d466e8333013a131c4b08893052e0be20c3c0772136007c23b81fd1a220df40c38e6c834b007c1928077034a2154a85830e834b007c23b807706fe08c40d282c316e20b6e9168394834b0b6c00f419d818201dc0514097818201dc3b28775012d03866c68be90c5652da060c01f245e0c143b288430b9601dc14c85df060a210c3b280770b960a64191909b003e0cd46c2817508ee118419280e1033a068c0d2943518162f9c5a98cdd01820cc414bc38303fb097c0fe40e190861d9419a8d8507d201dc3778d11067203846ba82971b024ca47f582dc852f1eec2f1866f1e1103863b28843052e11dc03b862b0e2e0b7c0708feb1d5e133421a9034866b11dc83382d305be1c5c1a44323803e11dc03b83992a162f1c191826306690e666c38175003e11dc03b832506fe08c41e4819d0346069460584a116a603042f28cdd293249648db830285333584a85909b05310dfe19185290a4a0d245a98d472152015c63443779c9e044c733436f803e188403b84612bee10ec283851d0d8a1b3c9dc880c86d31884afb843b0a3a48043f786c483df0f1c0f743498a3a14941fd433580ee08c442a830fa85e40fa182c077054209c216dc477290d0a9e1fb829986460f9a105c4610cd107be18e921283d7583484d9484827b0f8c64c8d068277419c16f409780f63dc200fc01f1da201ec00d8e77003f007c00d94d4803f04f400d809703de082c09d854d00ee007c24b81488277097c4db80771d523b5c052848d10860f0423c85cd178e0a6472e85410276168c0f58979277622fc5d78c8b295215fc1b98d16853301dc5e38d092776301c09d85c91e9d07ae23c8bc716ba15fca43413d83de173404b801b00ee178475483c1027a07ac1e882991052341c84d8d09108601e47cc42999fae1d9c7c9413d83de025c754801b05e23b3c121848d1086173403b853b023a56ac4b689470b4604dc09e8e1f0b92007a121c0771dad08b621c93b883df006c04b8e728323583442788130289025e00d819103de082c03d846900ee025c73e420b80362dc20f7c01b2be507ae1e881eb1a0506b6aa6801d0965064600d80ad80ee1d94051c07b1cf9025e01d804f085e14b2027c497008e210c24085cb129e02b49fe894704ce18fc83e935d0839006e0278ed100fa006c02782a11d39013e0d6822d0322028c3b38297009e210c00d8077025226bca6192a117ce3aa41df8d11066a0e9c1e68cdd06922d4c04b8e44835b08b423c819101461d9c02780771d52090c105822d08f20644421804f01461d9c75483bf048634440d68be71cba044c0f741ad9d5204b47438e4505ea06b466e420b90aa4874a85884f21360c4c105422d85e2028c0278ea9077e06443b382971086006c03b822d1d9e0ed429d941b105227944b795ab0ace042c1e184b906d2039c05b92a1066a3442116c76710863b3c75485c7283627944b7837b2b55082e3ce830506dd028e02780a31d3107bea758e44815b125c02387650b9612344218957129e4ff44dc89470c7e) (ReplayFast.packedGroup 6 0x2fc74e406788ee58b40a6842908fe11ac2e2853b06fe3a7c21d82e32bee18841ff8e7f09721384008800f00ce116c206810b025e15a4749830912da0bd454a8294817f126c2a98b9a80af015c04b8e9480af025c0ed94d329aa0624a30855b00ae0dd405f93d5070a3a74ae881f91ca9013e751804f1d3902fe21b93b90a025184aca8497008e138c07385450f121a7c29b93fb00d202dca1788e9107208c202bc437277213ec28095950caa125c023922b0ab62ee423b9279260e091427091ff2bde141c286924f02e2112c2ab8819290a173c1e280bf0d5201a447483d31d2604cc02b8b46857b3a4c4b78e9d1caa3a842e282f28313535415e93d50dde1e1ca6285cf104a156c0c488391abe4fec5f242bda7aa3a8402392d9092e011c915855b177210d4aca93b909f609149278559265201a2122c4770dc2480415e41db812e40c2083cb3b21362cd2025c2d3009502e63718c6c812f0d2405c8107233e025a083cb71012e2ee408381da8097091402541d18386092a083c0731c4a20ac17d91951c4207444d4901f048a38bc2e2810705e6042c08f8e1d21da386a17dc82b0eb61b4c392846b1c6210cc21a804b1c5e4c044a8896f219a0bec0e886fd097238842f985be83b7025c2418725067a01cc7198e311c4a11dc219804b252e38bc70d85c50a76047c0ed42cd84be1b8c01b862f209e0b3469f432d886a0cb219ec073245e38ca166c2c9235509b63f791ca809710d4249879309fa17748e5800f0096486c33183ff0f521154aa585b702b62142122c43709261e4c27e85dd082a012c19e815b2ca60faa053c0731c65025e0538bb9059a025c0c9803b048a0a048c0826d053b3b848b38e8a84db10a43ad846b0b8a4c041bf89511d5e09b47464245832600ec7648ea7086609141408ec6848b064c01d875b0b8a4c044a8896f219a0bcc0e88e5b13ae3a12053c0a708520b3405283db1772025c3ad86d308760a0406d89451d5a370413c9195002e3a2c730956703a1036e377855b1072209457440a7859a2ee404b8bb9032600ec6d882811d8e171413c9195002e3a1472d8ea703a243a41794097814e025c06d8429014a120c235855b04f2575c150913b00321d541aa80650b9e04dc0a684a906fe0a748dd8e6281b710a4052846b1dce0dfc2e282811dc5029e04b8ecb072a3b242198ec90ec2120c1408ec70b8a14ec980894f128e09e4aeb801900ca04dc9a74097812e48bc0528281085211ac7588dcd1dc609e400b8e65022e4bd489995aa802f0534032806b002e003c228845b014e042204bc55b012e00ec12283571d963a9c0df95f705c6390c09a84e11d0a036c17a8309168a147c5cc409785023b2c7638781012d0b36166839507420e5c01f842907b601cc3ad86d3090611ac6c88e3106fe19148d984eb22ce170c2e28d27127220fc82b8e2f04ce066470e81510b7613e423e43a1872e0e8421480731c4a096ca2843a1a32a415a06ec0dd110d0b36166846b072e10a40398e3105b7173c1bf42cd88760e5c21480731c6606fcafb878105c6415c70d84e11c4a0c2417a876519a502e61a482cd0172028c1a482db05990d5e08e8ea685b70a1416d80b997720e841d6919f076a3b348c084290b8a3a440818e671d6620ac12d81170ede02e2081ce91029a3acc415825b04f201ac032845b002e48d408481031c9e0d5408582f506ae041a1d6d19f075a09e4a508ee4876b0a0477243ad9d9a10a424085c5075a3bac733922f1dd20e7c75943ad829a3bac1d3c2792bae006403243a197720e7614f8044859b01cc166433d892617743c984fd2a96003c86c963e861b03ac38342d389320c3421a8414859b0d245b8827117720b34718877f00ee38cc1cc843b1c521dbc21480771c66156c41288391a890b3603b8e330ed610cc6c78d8b02ea0b4c1758e2f0b8a14ec9808957129e254c4468937128e226c1ce8e29007e51ec998864709e24c6c82b82270bfa1a6c1d0802900b20cf4a1f8e1b01b222cc01a84e320da46d470e814105990e8698d905700ee38cc3b58433179a20ac08f825b01710e7603b8e330ed610cc717930112ae223424a84352636415c11385fd0d2e18fc13d86e92c7a1062169c0771c66078c1868e291c4a4c6c82b825b05a50c3621a82b9092a177427e91cb05ae1974970830d28a50e6624a8435082a1dfc32b891d213e0e6a1b7d46b06dd07e62e28fcf026e476c2d088c309da25540fc93b8871b125c023850109fa0e321b7c495050610e420a42838efe195c24a8fed0736005c141845f213e1d2c23193cc86d322fc93f434997720da41b783a900f639bc1a4807b1cde3a0c23585c5233e3ad4214837f1d7a0e644a890cd073a0dac75f439d83a23a921ccc46b0b8a120c25487550eb60a8475f437fa3664b44a5a436f9d820ea42ad807708f6586a0ebc25f03ad0dae3c082a086d30ea403d91811cdd0d261408eba867720ac2378603255a0cec499844d25010cee237933b25590cd612c8ed4825f1714097426f890209ba0c5c2fd03150cce301955e866330845b0866124321ea49c19120864704a41af933324910c3e30184c4860b1e3403b878a85f313b44a440c98846032205cc46d017210fc226941109510b4e23f842705a50bae24284811c5d0b4e2fe876f104a54740e642a788da11fc210947928e5))))) (q (q (q (ReplayFast.packedGroup 6 0x2ee40e981391d41074e1c7922b0c5e487c96b8261096105ae02b80f900162ee40e981f329aa06940c18e7f1d4207e411f82b7144a05ac8d98645112e0e1449c80d901d222fc74e85df28ae3954749854101020bd4089833101ea0c0c19f935883f3516402b41f383a62ee4a6a81f91d41074e23a8bb908da535415281a51cfe074c24186d302723a5c21491671d3e06ec74e84db27de515c2ef85f30c2a189472a916b299e160c4d193e883772f2c87194a1107e13b4133917b224e4cc209cc1d3034a535423693d11d3a04e415b8433009e12da09cd4d527a23a7424b883d1caa3f3c09b922d04ce0a945dc843721fe12bcaca83850c7e020488389b1117e49fc085910e80af002c02b8e9a81f3002c81840a789b611d48d295fb19dd002e00580571772029c07c839d2be503e600580570752029e5dc80a701f250341ca807721ea003c148829f08ea136c2ef93b120e204e423186e722ea160a09cd31f218211d4142849d263a04e43a940f997720e7416d40a7977203e45b88077014e425c26d85df026206ec0398e2f1c5210a40b581f3263638c43b58e1b004e10a42ef846d20ae089c115c5fd0a5a00fc4ab894f12a6223449b889b0d364cc402c87f3279507ce3bf843b0ede43ca0b5c32f29d504c623a816a81f32dc45dc8399092a425c03b80731c6210ccafe918f253210d40fa84db0bbe386c0078037082e0ae4872841920ae14045e691ad26c2089c17a9417269a3072005c0571772002c07c8eb92be63b046d681311d7a07cc75f85df024a396402e919f1d6a0dc41ed803f2366390449c8027135907ce75e87611b5a11b436981f31d76177c0928e5900ba1504a2d919f1d6907ce9e88bcb1d6a20fc275413182621e04140801a82633b0475f875b1b5a0a042ef8ebb024a39642a08131083e10a475a922d23864ee4133863f09da210c2e5919a82630a0475d854100ba3b040988eb507b60af2098c2811d763b0494a922d08720f243fd942f1086352a07cc00b0751025e2ec93c680cb09b426140178bbe137c1b6812d2ac2498407392e3231a41d4115853109d248c420795028017015c00582fb1772005c032839508ea177c26d9457074e44ec93191d90b0501961ca8bb9002e0abc0988eeb1baa3b34774846d0ed60194a7f82810bbe136ca2b8ee50c3a07cc73340659d9a00fc1ed8ee91dd61dac23a8e910052089c2fe82790f3252847338ee50a82177c26d94eb00ca393c04080970da2020402e903506ee096c17a888b000206cc4698251200a03e204bce670a82017423f83db08da533c4a189a311121bf438081b3103a094c04b4131855e2ee400b9181026107cea6789a2826311d414085df09b6515c0988ee71d963a3c113834303e504c6a2b84db0bbe11d4098829d06ea0d5c1a1c5f30686100a1bac03f08521d6c369846d22ce0dfc2758e530b26017488643578da611b473194cf13460fd4aa74131a8ae3a147638ec91cb600a4113813104b63a9a098c5fd0eb61b4c236813102420d264d089a2868709e400780132982467422d833d88ba34942c1406584f211d49d583fd208a003c009919d00ca117469a918c855f2ee400b8bb908ea09e42ef84db27de10ec30a862500460ff48b5800f0026443c2c1919d00ca4d44ac54017802e3b1476f82071db60abc19e92051d110cf67628edb1b7a089c0f985f308ee44ecaeb825f0dc6004c0e187210806203c8ff42afa36624fc4dc80a5007e10a41578edd06fe1b4c8b3873509d63a2413394a11db2164c886805d13ae397a00bd22f055e3b7419e8ec508523b7c3ad80a51db214b43698dbd129e533c72f8279002d0cf67628edf0502029217dd19f00150b6e03d8e748017015c5dc800b05b6425c03982fb1c5238d4719918b16e2388423a825f245e1b8c718822703e617cc26d929328ae37bc1a142fb80e638d47148b710bb61d6c36984291b2211b417d9057232a38c48d986451272455486682670c3a135423e42fb9c522dc42ed8d9108ea459c71884db08760bec1fe827704ea0ac48ab42fb89b611d494993ef087618941fe8011002649bc8a5880f19dd0b6e02b800b00e657f4716426f82a2535a005c0570016425c13780731c6a38bc71483db08522dc4a2b8e1d00ba150415ec5cb045d09be84b80731c6a38bc7198e29085251641188e310b96210c1bf844509d5002e137805717720af484b8b7100e609c471786d3086a45cc710918f1c3607d42f9846d28ae3874712825b2a9e268c4d394af11ae002c0ee42d384b64ba215ecb7100e6425c71981f989b64a6421a81f50bbe105c0fc42458eca3baa118ce310ec238d2103cedf0ec23b6a0fcc6190c56136c23b802325564a720edc08102260bd444c4097821e160a033c6e304be479202bc09700ae076c033818329aa0e1ca3680771d4210a423f846b1d3a1dbc2e284a9057a25420c4c037191246c428483fe817f10ec8c283fa80cf025c74a81db00ae025c0c181a507b610a40338e5500ba14f405f8ea1025f173c11740bf88520a94a6a846b177211dc05f8e9d09364b64103800f234a0b6c15b40bf9caa14f402e842908fe11ac2e2837f1d3e57dc0df84b9088e04bc2b4829512d9019e0d2818329aa58b41c280671d421b4c3ad80bf1d3a154c89e92a1076502fe21483db08d617144a2837f1d3e10ec571406780ce) (ReplayFast.packedGroup 6 0x394c18f8e56817b1b4c217846907b201742a094cf045e05e44958939203a4cc471d859905c2480a054c46907b2396c74294b12a85028e74580a30545015e8cf803b025a53ac26f85df01ce4984826918d27120bf40f7403980f6005c5dc8281022d005e01c808b00162ee40398b711c5e36446c78d8b05d600ac217846907d20f6402b8e3300ee11e471a808d1c6208c42ef84b71086172c4a8894f06fe24b44a38e2907de0fc400b84b90bea386c9728e1d00ba15040be90bd0b460d644b289cc811b1e0400f4089844e096c04440579c5e10bc23480571c6a4c6c710901d125e254c3b7852c81130bd418740579c5e1b4c3ad85df00ae00ac217846907b214b44a88957129e24b44dc89a107de45fc70e84b904ce04a49719198807302a4045800b177201cc5b88e3300ee38d423c8547005610bc23483e907b2176c01c8e310462477c714843d007e30048d9864520ae24e449f894104c624b4446889d07de0fc425c85f3224a4b942c18695270e3874418805d001a14dc0d980d901d6016411080bc807338cc71280771c6a364421783e90cd61e040448e2103ca53ac0ef8e1b00720c2417a876519a61e042ed847904be52f405c94bf24661aec41781290b020b7c16c90b123d602341e3801d030902a65b880a90016022c5dc827101864c6c0398e31204624ac49b8933111a17ec3b5849903c6176c377842f08d20fa482b83d5044e278c34d863f04f61ba43f9926d0ea6212485280cb1c5210f423f820281971db417f84fd29762d6497040c384e2126403980c32636415a061c42f203a24ac49b954728be437471440a996e2002c5e6875b0da600ac217846901520fc449989ab104e1bf2054c0db0016022c02b825d00e62ee40658e2923ee38c411a80c303c61d6c36985f30c021bec8d5918722fa2f649a582b1020606f412e81e30116176c2a3800b085e2ee4082908301521e74a998582820b06f412e8235007e07142ed82d52aa2099c13b92e10656349c066864b04fe47acaab8815189e01449e08b5481b7002c045805704ba2f340398bb9019638a48fb8e31046a071406181e3005610bca9385f32356461c8be8bd9269638749c3805d01b6040eb0c87d904fd036e005802b085e549c30091f7007e11a41ec92e9104e268c60a8cb1126e22149e0820928f5032e03980c303c61d6c2178469098638c45e686d3005617ec8119585126624ac4d590050dfa0e241b982ff2aee04dc70e938701e5015e02b90568187032ca7580731c5247dc718823500661d6c369802b085e11a48d585f301860fc2065c1e300e61d6c36984692a0a38c42fd9023018724cc4d586fd103a558205dc78128dd028e18f8eac8117002c1f4808b00ee11ecb0d8b710116002c039909701460bac71785c5017638a403980771c664c6c82b876f054d02ee03b8e330b8a12d4aa38e30814701dc0398e33212e10bc2348825014638c4811876b0bf624cc49789ab12a61bf422481cc8147177484b80771c6620943bf95408117002c0158bb901b6030c03d81030176028c1408ee5014611a415092050f023a440458ee8817701ec082812f022e00ac2178469233e09e489d95d70dc6097c1d3801d0032004c09b814d00d24bd42288951129e24b449b83ef07e2488c25c85f30e424c3c9a880bb019609a2097c07b06d6045e8cf803a820b39d41b58edb040e467c9028ec525fe3a22081cedd1cf63bac217827929423b8c2e2853b020639940a6806b1d62116c16392351c99040e13c94a11dc6467c765842f08d201740818eb1022e56aa081c53b090625b480f82950209030e06d800b005610bc2348bb900e6387c1389097177638cc06180890b9e4fdc97a8e1b12a200cc073892d07de12e45e691b5073e3872044ce31011208d4ab694cb25b60c0428140c3a12e09c4039842f08d2415c0618e3123de24bc4a992f48187425c13887650f02415c0398d8b177609c470f81e3005610bc23483e907b2173c9fb92f5003e386c4a8894f0b1e40ec2ee950501ce24b449b8e1d1c522d441f783f1266206642fc80c30db6132a06dc00b0206036c097807b230200ea097c02b085e425c0398e1f04e204bc70e93f71c3600cc093903b010e039c71780b50b8a14ec25c8825052504be21783d900ba14f409740dba33e002c21783d917722eec03981e31c3e09c484b86d30eb604e471785c5128a12d4718843901b504e63ad86d32aee387402e853d051a0a2470d95051c61040e005842f177205ac09c807b007605fc76f8e91076a40742e281031262399c80f82f31d6505fe21783d90da61d6c0bf8e8905023a2c4a2930100ba2544729892d029a09e4911806b04e638ea0bfc75b085e11a4b12901d04b624bc4a984830952173c755416ba33e002c09cd05704e2015eb12825b1799002e00580571d2903e60de826122920524087835d2489015e07c800b1772015c23a8139093a534c0b5803729aa0a94148883d048e460c83882f682d7002c07c80570272534c03b84751772369474b8ea11cfe11fc214846d0052535498f82912c5205ac3b78e9d09b6177c970817f1d3e2894115417f8ff60aa20b5c547294205fc5e5413980ae03e4005816b0272535415281a5030606ec8c58ea0837710a41ed8483177211b43ad86d303763a7426d85df28ae18741a48e54827305ac02b80f90016)) (q (ReplayFast.packedGroup 6 0xbcc14b42fb8b560912179c4c10ab61264238946b0bba05042128825244624ac4988937203e4d24276934703e6085cadb4297a8d60bcc24c848b084a488c49589372b222eaa149c1d305da022424c805f042a1db408182930282122c212931b28be415c31f83a5203902260da8089039907ae4128296811704548dc408980e202240f581050862022a0f5c089022e07ac045c08b03a507ae21295470281022e0f58244811301c40da808b0112045a17bc43100de05f2179c06f08a502260a082f32a8e0222179c4312a8e0412045c1b5084a0bb408b808b0113041498d812f01120912045c425039a01bc0fc85df0206122c3bf931b04f604bc80e892b200a24dc5d5863f204a1d2c228845b011607cc04089c5018f044c122408b8252522ca01947f018e022a16dc9a305b50bae1e88839175902f6238812f028204148f9893313561da405e8244818704bc06181d28043074c0f9824505e625b4010945e85c31da462a42df84b6091216dc8250ed21bf216cc54d028905262a6814885ab00a40138e3a857b156c0f082208513180cabc4005a00a0014144429d8c064ab412d9512852b098438e41898fe2062208fc11f05390a0e18c8294850351ac14140f1a7160a02018c03101e101f6ac7807c8573096c19d4065887201920d0c3bf0341000e2208002856f0984a5342af8dda0c8a060c58f01810436929810c85571eac26442a98382499a153c54f08b10a9618a831c854715549e9429d805e0aaa14ac31106a50a4e3bf839a852311dc1a841a1823e0682064c76301910a3623984ac8243191434c400380060482144c89f200a018c19b80f685031b8c12f945524ce47ea13fc571088615aa139c25f09e5015e0de825d00ad036e06d85b88017002c19a41e180160782138c00b06f509be00583c284db002c1a0426980163d4a123c00b1c2109160058ea88463002c6d9422f80163b5a115c00b1b6d08860058ed4841f002c707420980163daa103c00b1bb5080e0058de683f3002c73941f3801639720f7c00b1f09078e0058fda83bf002c7cc41d980163e4a0e9c00b1d9d07360058ed08397002c7d541c980163ed20ddc00b1c0506d60058e44834b002c7dd419d80163e520c2c00b1ea9060e0058f4682ff002c7ec417d80163da20b5c00b1f8d05060058ec28273002c78a412f80163a1a092c00b1d6d045e0058e98820b002c7694103801636e207ec00b1c5503c6301825b29c503b63ac882725d20764441408988e20222027c471009d03a61b0950681bb002c0858129265e397206dcf5f0b6d034613380ae8197097c92182c901e1030e12d84c1023e0cea05ec25b066502c631b9267243502b62ef812d209a137c07394eb006602d40d49033003a0eac068407d829a02c491a812706ba116ca9e400b80fa002a008c6e301f2098422d949b2c3204a4a91940300220242051c20f1af102461309149209e47f40ff8287075e58d2045c77f222d01ee9bc80ec80e74a6c8bd4057a01a30b498b82d4809f096caba403b84de0d749a5801d0bb60544a9b81290a8e500c921827525c20cac1e4942c8037096ca784017915e56f2005c05700e601ec01d8017001600ac217846907d20f647358d9f1b46388c5b78e9d00ee1204751808b003614b43c58951129e254c027866b115a24b449b889b1d2e0fbc1f8803f266212e43e384ed09de177c062953501b2039c7498e5500b20e1402e89a10102044c0e490908117005c0058b6f00ee02b202bc0730076005c0058e23008b03a45b7403b802e535400b800b0076102c74d8b6f002e3a7429d8481001610bc23483e900ee007c751875510864bd49fb895112ae253c71e896f1302251c07385a3026e3a4c41495ab2a22220a01dc017001600ac21784691772177474d8da516de40c4a508077093605649e88ea31d2e120c97a93f712a2253c1c2892d126e039c1f793312c2606bc25c84ed033a0d2c29840398066413c0ff82fd01f9005e00b808b001600e403d919f00760fa41508279240a097c3718799049644ec1d38019038601a422d85df24c611e4390858309ba2e3201cc0170116002c5dc803900f6467c01d80570122028c2348ecb1dce02f40228eea817b30048c08e8e81470a7c7e98ecb1c9a460477185cb014502a622e806a81473a3c6e685df024a39940408ee30a82017401f8eeb1b96371c015842f08d20f6405186d90db60914254884312a2253c4a990bd125a00344a3889b09e20fbc1f881b50396168c02c835902820372051cee30a820174217846907b2091496a409180ae467c01d84690122028c24080a9017a177c02283d91dd23754a7f9023024a24aca578e66817b177c05e81251b6247dc6e240bd8da61204217846907d20f6405e91f71c96398c02e8541010208bc0bc894d1272231c998859924fe044c96440bd88d20f6472d8ec9296224ac81140a987d210f4015842f08d20f649bf83d507e224ac497895301520114217846907d2393c7748e9101124b22054c93715ba1204369875b26be52bc25485950b222ffc998814d1cb5028e7708ec723ee01147724091a3020a7c494866b005610bc23483d90146177c0548e4f1baa3b346e98dcf1d22049401f901d1cce24ac498893500ba020449b94af1162223ca3d86d50dae06d432689971d66044c04840a98f321b4c21780a9017a) (q (ReplayFast.packedGroup 6 0x9c48e48277035e021607382a90bba0f24195808509fe16ec06b92a12659012608185dd083e10942188141020a13f4951801900920c3407840dd8272080c81d90910332060a025c12500be40c45dc804b02820f6c0af8007045e1b4c24884730ab6016c084812f01ba07cc29e945b120604144b68c2f0972138c10b91b881bb2ee402581410206001c11780dd232a0414215941304ce11f2084c00702be00a40b281512076154c2ee81b508e6156c122826f1056096c17a81731352245c1c8839306aa0eec08481af00fe03646ca4173848a4ba411741659772012c0a08007045e057c1ed86d3092211cc02d81f30a7a24144d582d30489057e003822f02be0884082805f245e40c20afc5dd0ab608845dc8477009605048d98645085624fc4468165061604bc113815f242217ccaf8415f828219140388117061604bc44b80d9044e19ac00386e304be0aa433382710266057c0d8834716d905b6827812e82cb2ee40258071022e177481d81511f96057e0da814100e2045c322866b000e091412f86e3059a0aa409783030cce090411382f5184101ce248807300c5054e2698152826314eca4141118e5e501a07fc1e524bd03863ac917e81bb134497940d588ee035491e91ff0f6a2e6c196926f093d03563ce87a906be06b2069c0812346471c44440b38da61d5c67a40aba91e108c1734087810e09e412f913b2bae172414384f701f6004c8ee409f83f2064c117409b892e44ec2e480ff1735024611780a502810136915849704be44ecaeb85c9050e0ec40b6831701a64afc9dc8d93198e18dc3c0871a807300d40924021806600e40218090800f01dc11090590136001c02682150042012c2ee81050282122c09881d3013e138c073824510564c6c09787690bfa096c21582270dfe268c4d38937129607f417c869a813f03840f98007042a0084026804b0282010409881d30a7a0f6c04d810500ee06d410b8081048a04cc41586e904f64c6c41c812f0ed200b41138be523920b3c5b9409b800e013410a80210096177424c80e108761dfc0e7809b013e00d427192bd0a8a039cb1384550a6e066c059409f83a620943bf8077036a085c12281331072086406a931b173a0bd4097409b88ea081405340218136008407081d3039a04141228271263604bc2fe825b05c1026e003804d01c2085402f809b065e087a04dc1b501c207cc04081cd027e15040108105263604bc2fe8227048a044c17a825b048603d2010c007009a038410a843b0efe0e6404d8001013e138c93b854501ce074c0f981cd0282114409f85c704f6517c055907700420b7429b805500a62d2204fc007042a0134070800103a609a40da81f3039a085c040813f01ea4014028c96d069d000621d85df09b63dec11c93ef004606d40f981cd025e0b542f986250c2a020409f916b221e042c06e88c51182091446c88af04b60bd404f80510001038682c82150222177424c934702a2154c2de90fb01c2057cabb94f3000e515c03b822103a60504245882502ca10ec28b81050ed206bc1e4883906565664660873b05a20aa20b2d577028212642a9815121f61774070962d036a01dc11085bd10924d1c27c84ed02be53cc98d812f048a096c17a8165020a07f42fe8227046e24e20b2c77f272a461494481f0822301dc110811120b1054e27d82a282230854003804d020604440a08281020a515c0e981cd2c5a1da498d824504de04bc12d8152822301dc11090590222073400382152c5a515c41281b508e603bc392805b04f64c6c122826f025e0e8c17a825b005a25cc4b688d9123224dca2e839307221b5c1de835506b643f448781b3133207740ea89c300aa16320a9c5fd18a9045612d812e8223001c10a945703a503862a9816481671fec83b95a88137017c24581728113171c6af4007a0b208545dc80070bba022481d807701ce0494110931b025e091404d81d308f609c415c84b90166041421887692a5d02ce24c81770efe517c05986530b5e054c3fb8530813701dc110812f048a096c2ee80e724c2137cab081ab284e2074a1a94bb0a6e107cafc94f0800f41640928077042a02240e68c730442026c0f9824501c209c40e9931b025e096c08a8105017a129c4958007200a044208ac07704424c6c097825b1056551c0a084250b8e441204dc1cd091e01dc1108089042a091407081d308f620ac98d812f04b6026c0828769086253c204dc0770442096c301882b00562ee4073877f06de05042129515203a0834368892b097224dc13d91b51756004c31f825101361d2a070c05f01590186122806104b239fa05ec2970441022e62c82da811301dc0928221036a0a4c0448499017a05f427e8b5901c21774abb82d7011655dc2ee84fd0ab6107c21884151382091c0c292e124e214f408a852f0a6a0d34b1d834524ea2094aac838081c30bdc070417d81120a4c05e8b6901c217740a09223125624dc24c934909da4d1c045c08b0ab607cc10b853d03d5022e9118931203e130423881850a7a022a070c06f02fa17ec3b480e1048902f605e821503a613f42ee82d72aee2d6424c84710a8e0bfc87c813702aa041403890230bf60bb4499892b25c20cac4d5900503e6045c1e48769010206c4122810b104e325407a40bd96de4c6c05e4297a04604120afc15f0e8d0a4e5b782930112) (ReplayFast.packedGroup 6 0x20c426780850095014e0e681f30a82001c11788430006074c03781f90922071402f86e304be038c02090d3048a08cc0da8303005a020408982f5155202ea020c6e304be11e40e281ab036a071412282f501562ff2017d0550442416400181d32316049410a805f000e2ee4081804100ce55840da802f08f2177ca4581f30102452482783af248a160c25c937702161b8c13087210be6037c122835505520b2c97081af026e03cc46088af125e028402983f28083177c8279149075e06f413087af05ca186c020911f03d2086c0948085859655aa033c0f904c21b8c418882f2c321ed4852815d25e6127a020c7a90dd647aa012c6d30eae13aa004c55110220512002c76729b1000e00180ef0ab609c40129059001205040208005039a000c09f853b00ae124403389830261019e24888a9118e018c07b805184ce0d540eb40258012050400281cd000604fc29d80570922016c11082bd02f2019a004d05900ae00140e68003027e0214248802504421b4c15e80ef0ab6085c0048050810b015c01282210da60af400281cd000604fc29d849100b600f4046806304ce02144d4844f07b2049401c84e3252e10d42008457048a17cc8cc882b022a1c12042c057000a0734001813f09220212046c057000a0734001813f09222294042c97d0261009602b8005039a000c09f8025036a476c24888bf00cd00962ad805f24f204941789031000a0734001813f00ae1244012806792f204c2012c03d000a07340018057125a171c04681a7020a099c8f7816c800708540f98005039a015c001812f00ce099c0128221057a021408280b1024a30bc25c836709b2022a058c0570da6099c00281cd0a76124402d83d9120a26e4045c6d301c10216012866b0109009682c82cd00be2ee4002806720b2009408281cd0206049413b8275048a4b8441485c70a7600ac21882c7041a06d425c9552804b1e040124067a09e019c042c057020a08843ab8005039a001c3c18843104a041c1108825000a07342e3805710861d5c36982bd0a76124402d8905011626e44c087330cde2202033c005039a14ec02b849100b6019c11082bd0da601c408b8235232a091409283d9120a210c2e389ab130203b2033d059046a098c914400383e6001402b806704ce09ac08b8003011a00140e6853b00ae124402d8221057a1b4c058812507b20212058c0570442045c0018005039a156cb1681b50162094c137834f21d255c2058c43b2c5a07142ad824504b620ac17a80b1107231e2058c30924ae138448a4003800a073402b805b020a02c411082bd0da61d5c2fe80d713464a3411382df000502c60e28005039a14ec0818bb900ae001c2ad805f0dc6097c0eb9243048a038c154835d06be007400981c31086171c97080b12c5a47a40da826f01aa0c2417a80fb173d02c612288290026007408281c50ab604942ff8119036a049c0c780b523c635ea033c1f3000a07340818bb900ae001c02f80c30da21b4c110905904be038c421808d020a02c403381250bfe03943868cbd0592089c62d40e5848a20a466282c9044e31ba033c10504be0aa40e2855b2c5a06d411380b900ce091492b870d10520bd467040b9820a05043338645197e0b24631406788ee097c21a83fb07fe019c00992148163023412f801f08ee02e438e862b052202c424f843509990236917808c81af17f416f8700818700140e6853b00ae124402d88430b8e030c11082bd0eb2209439b89b1136a25bc8668179120e25f44bb83672ac60f74098859f1102220c3de85fd028613d419c81228187001402b80c30eaa1d9c3af801f022e48bc08240c3800a07342e38057108612440038737136226cc4da893b12ee0914414941b1102220c08b825f01c6030c6388caf0f020b240828227182d030e12f8829000a073402b849112fa04c40a188430b8e14ec2cf896f02062ee4118822b0ab60d941be88072b5609fc23382f1097212ac3de8b97020a46cc0a084f5086a25941fd898d0be619040db83de817700f407840ababc6495c3904057800e08ba025d12d03a21ed2024c46f084a0fc2002c215015604bc02583d9000e08bc0028221009214f414688c700ae4162055c04b08de0f64003822f000a0884369805b0922012429e80859206268c144405781de040c5dc825d037a01fc09b815b02aa476cadc81b50066015c88c8275031501fe0de825d0bba3f2c087807f0b7a16ec22e84ff20960aa48fd407f837a09742ee8ff9021e555c616845d04ee09d40cd832a809341640028221000e012c2ee855b03e640ecabb8151036a05042129223125624dc9a484ed21b216ec12280c32542555a002c05f2062012c003822f000a07cc81d81b52aee050402080ab020a05442ee855b084a488c4958937269213b49a385bb08a21e04a5e80b90c3e22e2002d0590096012417d90590bba097c371800702062ee40da80e7000a04dc03f4005a0b2177400381b501ce1b8c12f81031772001403fc1af078e0212002c55b009611bc29e90590bba012406b807f000e08bc0da825f0dc60aa4015849102062ee40ad815506560f24072800512560fbc25c9111025e47bc05d810481cb040c5dc832b0216039206bc25f0dc600ac01e80ef000e08bc24883d901ae09c4078d1c901ea099c80140d7836a039c01e80ef0206001c5dc85dd026e)))) (q (q (ReplayFast.packedGroup 6 0x23c449b890302220afa015c223084a00ac02491c50be612e401e94b3280e13b431f8066807b24e449f88d511e200f406882be80cf49b42dc827d0a61018e127801925b1012ea36957d0bba000c3f6883f1772056424d946100961ea42a880091022212c92787470f120a2c25183150cd20fe402fc22f028208840128104809751b4001849b00a1011600187ed28da126c02281d30a8e4c744088851292a003c23a854709364c745dc82a709b64a4c07f9175080501160e981252afa0112001cbcb00c608442ee920917720564a9b957d00be0c140b484630936019ca36822f02b251b45e585dd2afa017c3c482f100c648242a88bb92a6e0a9c18290b10cd616ec27e84ed0a722f3c0ba8231045605040f9812507b600fc244802b084a10248fc89391282130425f84bb117e244c4968199113a06d402486db0db2008406e8003044622cc122827100b220a402583bf01064c2c1c94067a2124aba02fc05f00c755f408b405fa8da08bc031805f044604ba031c5dd241215440ac85bb054e05a45dc81892afa018c032c2010249018e2ee920902b205a45dc84632a6e0ca414a405f979605642ee85bb09fe48242a895372afa2ee424d876700c655a4476805e80c7312c634885d18ce218cad98c6480bf028c195404b809604ba02dc28f0dd2267c83790ee80af44f49508bce80a321440b3805080a7488c499893111b222c408f4051876e01aa027c49d04f20a948cf919d021a01ac00c807a809b04740e9404b84aa045a000c00101f900f60d9928f278900ee182801e806309540974007800e04040038079022d00b61c6822c800f09e45dc802d020606d411080772bae44ec12f822f003207040e180a502824a9c003804c805b0fa4377847b2c36027a00ec6230041001e0a9808706be13940254003897612fc44a400180e2045c10a8007028200040e681031772015c001802d003a049401d810522ce00c4097826704ba014a01dc001039a151c887847509b64a4c2ec903d020608e49f7843b014e04ac31283fd0f56203c40580130562093c8a5827704ea0b0c160828320c900c601d802c803b007413380070282015c212802b005a11c40018001039a17640818bb9048a00c4097803d114e24cc49f937307de4d6c09b84b925ca01fa01ec057000e050401686d300a2109400e826700be0914018812f046a1d648aa864b0c9218fc41381bd04ea09dc015847107b600040e6803d020608ac5dc84910006016c4d589b92ac61cdc2f98601108207ec8be926d00660ac49a582ab036a0cac0f9807f019a02040898137225a03c4031854303722282018c0310059007602f80070282015c2128003000207342ec8103177200b4029804f025e4074495889f126e4dcca59813709da16ec86c824b049a0074036405f800e050402b8425005a09741228031025d013e003814100ae109400081cd02062ee401686d30006014c097901d126624ac4d58937280e1cac027824480a71764616904b102e117422b86eb214a4b947fc80e880a300b40a091f70209001e0018001039a176401e8103177200b402b86d309221bbc24984fd012e0bfcafe883f077204dc092802b042a55dc0328105017a1d5c2189585126601cc12989b904ce1ccc31f841d1b2600641e480eb049240349c181b08007000c0e94001842a00042c7800300be02b40e94001805a001c1178759042a000c0e981b5000204a4a2b8125005a0584122905907b2177c003822f0da6123c2c7805b00a201bc0298905135626e40278737025e099c033825d2096115ca45406f842a000c0e981b5000204a4a2b8125048a014482c85df000e163c037909b1ac22f540428ca1058a019a042c37d0706342484a8cd880df000c0e985df005a001c4138d67243a4e94a6b40538006074c000812928ae04940168161048a014401e90590bbe001c11786d30b1e1654039826700a6019ca45858708ae12e48cc829d025d019e00181d30a9a001c84d80670dda203c1e54067805a1bbc08d824502062ee400181d3106a45d43cf87d9047a4664097860319b5014e413802c80a3001c020c843045d00061228041024a07cc5dc800303a600b4003822f0b1e044c00093ad020a231446088d9127646cc0a0929903ea00dc2f9812f05ea096cb22404183e604fc0168007045e1b4c24783d908e2031c901403b8856504a017c4630dbe1b84384952a805b00bc11090590006074c23c8007045e071403781f90bbe010409b81ab036a00b40e6813f108603040f987810a9a04a4a459457020a0de484d870d024a09142ff8cda805b000c0e9806f03f22ee401d8041026e000c0e982ff02820f6c03781f9038a06ac0da824505ea00f40f2802d08f2040c5dc805b03e60204028801d0366070c44282ab0f6a22ac417808f05650146371825f0552177c139824b04ee4f7a020c00303a601bc0fc85df08f2040c003822f1772071402081e528fa0c2412281b5005a0bd401e86e304be477c154817b02820f6c029803b03e601440d981c704e6092c12780cb25f630943c082671ff2307c42e80b880a3001c117849100b60204089888911462304031805101e5014e5f98c7702aa056c2da832b18f60f244358c748083073400181d300de07e42ef84790206001c1178bb910860304371825f0552038c02980410252522c97282af029e) (q (ReplayFast.packedGroup 6 0x2ee408181cd01a2151c01d84f901fd001641780770bb2213c2ef804b00f2001200fc0bd0006516400f4005809601ac0618e77000a0822017c457005d00b63b1802c8077011c06d400180020642010c021009500c6018804a8017002c0254039800e09ba01bcfe3009500d600381b48067001c103401d810a44aa004c181017100060048000801f013401b4007800e00740a04007817a001c04b822f000e10e404d8035001e028c276863f0066000c0e64033807a011429d8032806b001c00780cf042210e405184ed013601c4001806d0a7601cc31f803d008a00ce2e388430066466a007c00f006a01ec0508755007202f201ac00f000e53e405880830eb201ca007c007006a1d54a7c800f003d00e6001801e806b00d43b8808e806b001c0588fe28067099c0344007800e028400e8141024a00e4022803d09c610d405384010bd2032c9948068800f00cc00e8093006a050493c8006806b007403e9279028100ce0258079019e07e2003c0072bd50086030821d03dd007605e8021006a000c00e812509c630bc03f805b0442073411780b302090076870803b1b5606ec00e402180a200d41f480a100fa188c01981ff229209841748b150042528c3d28091056d014601a8051016e0492028c051065d02de09680350066000c20283e9014201f426f85df01ce5584a6f816f25c646349c484e902964884172407d800600ea01ad4eb0069014617782e9273500d6025803500a2023c001807705e208bc0e981cd02061d9c42185c7048a20a4a0d89e512de445403e8270811f028475f4051806a1bbc027c0a1024900d6001804b039a04bc0e98223006a06fc110877104ae138c2a280e70be6474462a89a70216235c65280b6806f4e640274035825e04142158003039a121c0258223006a138cb168037045e021403b82210ee217f4af493990dd218fc3a98ff9011d00de215804b22ce1d8c11082bb006d00b6114802c80030144000400d801a2612068c1e70001016e02d80008077003401d401d803a0002003c0070001033e00680ce8043008400040cd801a0baa030c00d00c1032ea69800080230044000407d80fa0002064c1570001031e1b180008187003413640bd801a535205dd14f000102e60fb8000816b00346ef40b19fca0002056cbbd000102ae5e18000815358a400040a7ab2a0002052d2530001028e9dc8000814300040068200813f46a4000409ba386000204bd469000102568858000812348d4000408f801a3ff2046c99f0001021e4f4800080d301a4000404380860002042c49d0001020e0068ea080ff0034182407b801a3a52039c00d03bd01c600681d880df00343c4406d801a0672035c00d07a1019e00683cc80c70034132405d801a08ea02bc00d047d013e0358000809b0534000404b801a045a023c49b0001011624b8000807b011c00040378452481c8d9402d824246ca014c0371951006e00d886f10c621f468b401b803621ac43b8d888037344c42e8d14802700b4000400d8002006c0f98013013e000c0e6854100ae050401e800d0051004e000801b009d003ea338000801b00040da8027090e00fc1ed800d0442040c5dc801b04f2013c8c0822f025e1b4c8b38105087601142ef847509b64fbc1fe86150c4a003c009916b00d2530419e4045800206d40f9854100ba074c0f08217089e250c90188c301a604dc054403d8002050400d81f300ba0034110804f230208bca75824504e21b4c0e981e100ce20ac4b69114805300040928425001a08840b0801b03e601740279181045e491c097400d800200f415080010f02041400681d300ee08bc01e8003039a12348cf83a7028204dc8d9893d02610036000801b03e600f400181cd0a82017403b822f00ae05041ed803f008a1e0408291b323020e9caeb913b127204bc09b81b306aa53ac45f8029112e00340da809501ed011600082a1007b000403b809e8037013400d807700c60194000804d003601dc0318497045e09140fc83c1007a058c0e685cd003e4e9402288431a1205242f0401b800200f4092804b020a10c40268245013e08843b4882700364c6c097403d807a0136000814d21824f54001804b045e073442183a700bd00f6000919f000200f42a6847502ae024201ec001007a01dc04d8090807b00f40268220807b00042e18413093600f2026c001009a46fc2f0404d800209144138839009a2f4c04f849d050a43d4035801901f643f2026c04d03f1019e0e981e128b901967e7800080c70244000404b8002018c033804b04de09140328bb9053e000c0e9822f025e0734414806d057a0884ad587590da6096c875406d8002012c00181cd02062ee414f8063029a45b49ea8781003e030431095f7027610eca42851d04161b12033c0010096040c03e40658002275c025406380021e640254057a33e0002029d22d0001011602280008097000404f810d0001012609e83f6808b0b2c916403d82c601ac14280568057123409840038002012ca36957d00064a8403286e30056094c031402b808a51b4abe81170096019400192a1024a4f440a08425229204bc111802b036a014c122402ba7a2050402580450ab60bc4a36822f024a55f408b806500064a840ac8767084a452409780c9020a088c24483d90bba2ee424d903b01ce07cc02e853d048a0efc01589331256) (ReplayFast.packedGroup 5 0x1600081d3104a0882000c001000a11d402740058036004c00280010012583490e942f001900260028001001600dc0378011002a00248b983fb0042018c6498c9d215201546084015814e0004002806f006e028400984db099e072404781a50396210c0598d811a8e3af42038d570a0a052c2858043062e0c9c36286cd028e0172008c009083e0004002806f006e002c0258013086a10ec00a801103c605ac0bf80250c8a356c0164015800a08ba008c001000a210c02f400b80021fbc00587ab0f5e152408d801680171fbc0028001001600440508037003a049402584db1b36463400a80bf1912015cb198c69189621ac0c3401d8002001401b80a100260ba46e88033041e36ac42184db1a9e337404e8be680230014000806e801700440258005000200dc0378245077e002c00f801d00d5007e0248d1110ba343a00ec001000a02843f780b5032a019433486670f621ea467781248017012c12283bf000200140378037014216042bb8145008a002c092801d016a19a4333861527dd007600081ed190e41dc5bc806280231fbc23185ed0dda005c22e80050002063441a80110f9a01bc29881ed033e01aa00bc0010b06136c85280a11b550046376845d00260014000818d106a1f3403781ed00d602b4033819f062e4d82002c01100020284af58475010a0294374809f019203442a58549000a33bc03f4011800202840928bb908ea000c042801100fe0012008c4db08ea177c042800127de10ec30a8625004645ac00e817122e90026000804e800b023403a906f010d000600f8103017a0004097862300210006002801f017a00bc000814128b204942128077045e269400481cd1086006c01f8035004e012c0038755038a088c12283bf00620bd400b803d296600ec360940119a900f61118939127e250446a891311e222740ea82bf00b206cc13380d9015e06a41aa838a802f012c111803f006a04dc02681f30a820204089801701ea13b4a9f88c0802f020401381db05ea044c06c80f5018a005c460403b98a216645f8402f800a2694004803500ee012c003950b0132426c42788550f3a0c841898245060e0efc18d8261025e017460d401b8bbe02f2009c0030179000600f80010b86001405584ed00ee08bc3aa805300ca099c09b85a9039a210c24685a512fe26e439c863f018d000600f8005015613b44d2804500ee08bc081875508f2014c032800104ce0024017809b039a0b640a2863f0d4a195442180130a72466c2749377032a006a00fc07f000b007c082800508f2001c0258077048a08bc01a876301be34ec92b812f044a0bd402b8c22800b0014060807708f2))) (q (ReplayFast.packedGroup 3 0xc945e3805718d1001e02081cc800300040e98221017a000c002800f00160734003834e801702ec00c8094800f171c412804b0ee225cc4d589b9130208bcab8808b10860a6a002c001001e002c05080070096040c1108bb9000a04943b882451072018c1df8be5037a03345d6806f00fe02a43148028801f000401c400b8012004c03b800e801300040e940078002074c0058077000e0024007c261001b0914414804b077e00d40e6822f025e171c3b388430342220c48d89ea80170004003800b010a04cc0078134801700140038009000201bc01b804b000e091409a8839077e343c0d180890399002600080030269) (q (ReplayFast.packedGroup 2 0xc9403f8298801b01dc001800c8027000c9d28b89032e3282005c00100ee02f40018009006a0734117800f001604dc026802b03e625e404083688017003c00480bd0006000403b81cd0a76171c01a800700960ad4156800500ca05040058011024a0b8c0064011884a084a005c077000601f403f829908ee) (ReplayFast.packedGroup 1 0x7804b000201dc1178767001202f400181cd0a76171c003803500160014009806502820044092800d05c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38002 : (runProg 6 (evenMask 217) (s38002,get4 s38002 0) p38002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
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
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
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
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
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
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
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
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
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
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h4 h6 h8 h64 h68 h70 h85 h94 h104 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s38002 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z3106 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,Z4096,Z935,Z935⟩,⟨Z1762,Z5274,Z1762,Z1762⟩,⟨Z2558,(R Z6538 u104 104),Z2558,Z2558⟩⟩,⟨⟨(R u1 Z411 1),(R u64 Z3285 64),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1182,Z4388,Z1182,Z1182⟩,⟨(R u37 Z1960 37),Z5451,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2658,(R (R (R Z6948 u6 6) u70 70) u94 94),Z2658,Z2658⟩⟩,⟨⟨(R Z665 u69 69),Z3574,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1353,Z4620,Z1353,Z1353⟩,⟨(R u108 Z2205 108),Z5716,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z2776,(R Z7122 u94 94),Z2776,Z2776⟩⟩,⟨⟨(R u8 Z785 8),Z3756,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1516,Z5096,Z1516,Z1516⟩,⟨Z2374,Z5865,Z2374,Z2374⟩,⟨Z2898,Z7528,Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u64 Z3169 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z989,Z4160,Z989,Z989⟩,⟨Z1819,Z5347,Z1819,Z1819⟩,⟨Z2579,(R (R Z6887 u6 6) u70 70),Z2579,Z2579⟩⟩,⟨⟨Z481,Z3384,Z481,Z481⟩,⟨(R u8 Z1207 8),Z4452,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2025,Z5493,Z2025,Z2025⟩,⟨Z2676,(R (R Z6979 u6 6) u70 70),Z2676,Z2676⟩⟩,⟨⟨(R Z692 u6 6),Z3615,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u91 Z1387 91),Z4676,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2263 108),Z5760,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z2804,(R Z7242 u94 94),Z2804,Z2804⟩⟩,⟨⟨Z816,Z3799,Z816,Z816⟩,⟨(R u27 Z1565 27),Z5127,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2404,(R (R Z6054 u6 6) u70 70),Z2404,Z2404⟩,⟨(R u121 Z2933 121),Z7685,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u64 Z3213 64),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1039 u68 68),Z4248,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 Z1874 37),Z5380,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2595,(R (R Z6907 u6 6) u70 70),Z2595,Z2595⟩⟩,⟨⟨(R u27 Z518 27),Z3445,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1228,Z4512,Z1228,Z1228⟩,⟨Z2135,Z5582,Z2135,Z2135⟩,⟨Z2692,(R (R Z6999 u6 6) u70 70),Z2692,Z2692⟩⟩,⟨⟨Z740,Z3651,Z740,Z740⟩,⟨(R u91 Z1422 91),Z4728,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2291 37),Z5782,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2841,Z7287,Z2841,Z2841⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z3839,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u64 Z1622 64),Z5161,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2434,(R (R Z6084 u6 6) u70 70),Z2434,Z2434⟩,⟨(R u57 Z2951 57),Z7759,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),(R u64 Z3269 64),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u85 Z1128 85),Z4312,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1899 101),Z5410,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2641,(R (R Z6927 u6 6) u70 70),Z2641,Z2641⟩⟩,⟨⟨Z592,Z3510,Z592,Z592⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4572,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2157 108),Z5652,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u101 Z2734 101),(R (R Z7027 u6 6) u70 70),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z764,Z3715,Z764,Z764⟩,⟨(R Z1496 u94 94),Z5075,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2345,Z5849,Z2345,Z2345⟩,⟨Z2865,(R Z7439 u94 94),Z2865,Z2865⟩⟩,⟨⟨Z911,Z3879,Z911,Z911⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5184,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z6358 u94 94),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z2998,(R Z7813 u104 104),Z2998,Z2998⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z3132 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z951 27),Z4112,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1787,Z5308,Z1787,Z1787⟩,⟨Z2563,Z6556,Z2563,Z2563⟩⟩,⟨⟨(R u65 Z441 65),Z3321,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1187 85),Z4408,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1970 37),Z5462,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2662,(R (R Z6953 u6 6) u70 70),Z2662,Z2662⟩⟩,⟨⟨(R Z670 u69 69),Z3579,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1358 u94 94),Z4636,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 Z2251 108),Z5737,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z2781,Z7160,Z2781,Z2781⟩⟩,⟨⟨(R u8 Z792 8),Z3767,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1520,Z5101,Z1520,Z1520⟩,⟨Z2379,Z5872,Z2379,Z2379⟩,⟨(R (R Z2909 u104 104) u128 128),Z7643,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u64 Z3174 64),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z1008 4),Z4180,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R u4 Z1825 4),Z5358,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2583,(R (R Z6892 u6 6) u70 70),Z2583,Z2583⟩⟩,⟨⟨Z497,Z3390,Z497,Z497⟩,⟨(R u8 Z1211 8),Z4467,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2032,Z5500,Z2032,Z2032⟩,⟨Z2680,(R (R (R (R Z6984 u6 6) u70 70) u94 94) u104 104),Z2680,Z2680⟩⟩,⟨⟨Z701,Z3620,Z701,Z701⟩,⟨(R u91 Z1391 91),Z4692,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2268 108),Z5768,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z2811,Z7251,Z2811,Z2811⟩⟩,⟨⟨(R Z825 u72 72),Z3814,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1584 91),Z5132,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2415,(R (R (R Z6060 u6 6) u70 70) u94 94),Z2415,Z2415⟩,⟨(R u121 Z2939 121),(R Z7695 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3251,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4264,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1880 37),Z5397,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2606,(R (R Z6912 u6 6) u70 70),Z2606,Z2606⟩⟩,⟨⟨(R u91 Z546 91),Z3456,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1234,Z4528,Z1234,Z1234⟩,⟨(R Z2140 u44 44),Z5596,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2696,(R (R Z7005 u6 6) u70 70),Z2696,Z2696⟩⟩,⟨⟨Z749,Z3666,Z749,Z749⟩,⟨(R u91 Z1426 91),Z4921,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2307 101),Z5786,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2853,Z7337,Z2853,Z2853⟩⟩,⟨⟨Z885,Z3859,Z885,Z885⟩,⟨Z1649,Z5165,Z1649,Z1649⟩,⟨Z2439,(R (R Z6090 u6 6) u70 70),Z2439,Z2439⟩,⟨(R u57 Z2955 57),(R Z7773 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),(R u64 Z3273 64),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1154,Z4332,Z1154,Z1154⟩,⟨(R u37 Z1906 37),Z5414,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2646,(R (R Z6932 u6 6) u70 70),Z2646,Z2646⟩⟩,⟨⟨(R u108 Z607 108),Z3538,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4581,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2161,Z5671,Z2161,Z2161⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7032 u6 6) u70 70),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z771,Z3722,Z771,Z771⟩,⟨Z1504,Z5081,Z1504,Z1504⟩,⟨Z2351,Z5853,Z2351,Z2351⟩,⟨(R u64 Z2870 64),(R Z7464 u104 104),(R u64 Z2870 64),(R u64 Z2870 64)⟩⟩,⟨⟨Z920,Z3891,Z920,Z920⟩,⟨Z1712,Z5190,Z1712,Z1712⟩,⟨(R u121 Z2516 121),(R Z6370 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z3142 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z970 91),Z4128,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1801,Z5323,Z1801,Z1801⟩,⟨Z2567,(R Z6614 u104 104),Z2567,Z2567⟩⟩,⟨⟨Z455,Z3337,Z455,Z455⟩,⟨Z1193,Z4424,Z1193,Z1193⟩,⟨(R u37 Z1974 37),Z5466,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2666,(R (R Z6957 u6 6) u70 70),Z2666,Z2666⟩⟩,⟨⟨Z675,Z3595,Z675,Z675⟩,⟨(R u91 Z1378 91),Z4652,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2255 108),Z5749,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z2794,Z7192,Z2794,Z2794⟩⟩,⟨⟨(R u8 Z797 8),Z3782,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1525,Z5113,Z1525,Z1525⟩,⟨Z2383,(R (R Z6032 u6 6) u70 70),Z2383,Z2383⟩,⟨(R u57 Z2916 57),Z7650,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3201,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1022,Z4204,Z1022,Z1022⟩,⟨(R u4 Z1834 4),Z5363,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2587,(R (R Z6897 u6 6) u70 70),Z2587,Z2587⟩⟩,⟨⟨Z504,Z3417,Z504,Z504⟩,⟨(R u8 Z1215 8),Z4480,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u121 Z2096 121),Z5506,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2684,(R (R (R Z6989 u6 6) u70 70) u94 94),Z2684,Z2684⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z3637,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u27 Z1397 27),Z4708,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2272 108),Z5772,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z2824,(R Z7257 u104 104),Z2824,Z2824⟩⟩,⟨⟨(R Z829 u72 72),Z3820,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1591 91),Z5150,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2424,(R (R Z6068 u6 6) u70 70),Z2424,Z2424⟩,⟨(R u121 Z2943 121),Z7738,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),(R Z3259 u128 128),(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4280,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1889 101),Z5402,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2619,(R (R Z6917 u6 6) u70 70),Z2619,Z2619⟩⟩,⟨⟨(R u91 Z555 91),Z3483,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1242,Z4544,Z1242,Z1242⟩,⟨(R u108 Z2145 108),Z5610,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2700,(R (R (R Z7011 u6 6) u70 70) u104 104),Z2700,Z2700⟩⟩,⟨⟨Z754,Z3690,Z754,Z754⟩,⟨(R u91 Z1430 91),Z5038,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2316 101),Z5829,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2857,(R Z7371 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z898,Z3863,Z898,Z898⟩,⟨(R (R Z1656 u94 94) u128 128),Z5175,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2450,(R (R Z6094 u6 6) u70 70),Z2450,Z2450⟩,⟨(R u121 Z2975 121),Z7791,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z359 4) 8),(R u64 Z3277 64),(R u8 (R u4 Z359 4) 8),(R u8 (R u4 Z359 4) 8)⟩,⟨(R Z1172 u21 21),Z4348,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u37 Z1911 37),Z5430,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2650,(R (R Z6937 u6 6) u70 70),Z2650,Z2650⟩⟩,⟨⟨Z621,Z3550,Z621,Z621⟩,⟨Z1307,Z4588,Z1307,Z1307⟩,⟨Z2188,Z5700,Z2188,Z2188⟩,⟨Z2758,Z7047,Z2758,Z2758⟩⟩,⟨⟨Z775,Z3746,Z775,Z775⟩,⟨Z1508,Z5085,Z1508,Z1508⟩,⟨Z2355,Z5857,Z2355,Z2355⟩,⟨(R u64 Z2874 64),Z7484,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z926,Z4056,Z926,Z926⟩,⟨Z1735,Z5207,Z1735,Z1735⟩,⟨Z2537,Z6478,Z2537,Z2537⟩,(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z3150 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z979 91),Z4144,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1814,Z5334,Z1814,Z1814⟩,⟨Z2573,(R Z6624 u104 104),Z2573,Z2573⟩⟩,⟨⟨Z472,Z3352,Z472,Z472⟩,⟨Z1202,Z4436,Z1202,Z1202⟩,⟨(R u101 Z1998 101),Z5481,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2672,(R (R (R Z6974 u6 6) u70 70) u104 104),Z2672,Z2672⟩⟩,⟨⟨Z683,Z3603,Z683,Z683⟩,⟨(R u91 Z1382 91),Z4660,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2259 108),Z5756,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z2800,Z7228,Z2800,Z2800⟩⟩,⟨⟨Z809,Z3787,Z809,Z809⟩,⟨(R u27 Z1558 27),Z5120,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2389,(R (R Z6044 u6 6) u70 70),Z2389,Z2389⟩,⟨(R u57 Z2929 57),(R Z7665 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R (R Z3208 u94 94) u128 128),(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1033,Z4228,Z1033,Z1033⟩,⟨(R u108 Z1852 108),Z5376,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2591,(R (R Z6902 u6 6) u70 70),Z2591,Z2591⟩⟩,⟨⟨Z509,Z3437,Z509,Z509⟩,⟨Z1219,Z4496,Z1219,Z1219⟩,⟨Z2117,Z5550,Z2117,Z2117⟩,⟨Z2688,(R (R Z6995 u6 6) u70 70),Z2688,Z2688⟩⟩,⟨⟨Z725,Z3644,Z725,Z725⟩,⟨(R u27 Z1401 27),Z4717,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2276,Z5776,Z2276,Z2276⟩,⟨Z2831,(R Z7267 u104 104),Z2831,Z2831⟩⟩,⟨⟨(R Z852 u21 21),Z3824,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1598 91),Z5154,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2430,(R (R (R Z6072 u6 6) u70 70) u104 104),Z2430,Z2430⟩,⟨(R u57 Z2947 57),(R Z7745 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),(R u64 Z3265 64),(R u4 Z165 4),(R u4 Z165 4)⟩,⟨Z1110,Z4296,Z1110,Z1110⟩,⟨(R u101 Z1894 101),Z5406,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2627,(R (R Z6922 u6 6) u70 70),Z2627,Z2627⟩⟩,⟨⟨Z565,Z3495,Z565,Z565⟩,⟨(R Z1250 u72 72),Z4560,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2152,Z5637,Z2152,Z2152⟩,⟨(R u37 Z2712 37),(R (R Z7022 u6 6) u70 70),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z759,Z3707,Z759,Z759⟩,⟨Z1470,Z5066,Z1470,Z1470⟩,⟨Z2325,Z5839,Z2325,Z2325⟩,⟨(R u64 Z2861 64),Z7401,(R u64 Z2861 64),(R u64 Z2861 64)⟩⟩,⟨⟨Z906,Z3870,Z906,Z906⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5180,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u108 Z2462 108),(R Z6138 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨(R u121 Z2979 121),(R Z7808 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z370 4) 8),(R u64 Z3281 64),(R u8 (R u4 Z370 4) 8),(R u8 (R u4 Z370 4) 8)⟩,⟨(R u85 Z1177 85),Z4364,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1939 101),Z5441,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2654,(R (R Z6942 u6 6) u70 70),Z2654,Z2654⟩⟩,⟨⟨Z643,Z3568,Z643,Z643⟩,⟨Z1330,Z4604,Z1330,Z1330⟩,⟨(R u108 Z2197 108),Z5705,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2770,Z7083,Z2770,Z2770⟩⟩,⟨⟨(R u8 Z779 8),Z3752,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1512,Z5091,Z1512,Z1512⟩,⟨Z2367,Z5861,Z2367,Z2367⟩,⟨(R u64 Z2879 64),(R Z7512 u94 94),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z931,Z4072,Z931,Z931⟩,⟨Z1755,Z5215,Z1755,Z1755⟩,⟨Z2551,(R Z6494 u94 94),Z2551,Z2551⟩,(R u108 Z3094 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z3110 57),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z936,Z4100,Z936,Z936⟩,⟨Z1763,Z5275,Z1763,Z1763⟩,⟨Z2560,(R Z6540 u104 104),Z2560,Z2560⟩⟩,⟨⟨(R u1 Z417 1),(R u64 Z3288 64),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1183,Z4392,Z1183,Z1183⟩,⟨(R u37 Z1961 37),Z5452,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2659,(R (R Z6949 u6 6) u70 70),Z2659,Z2659⟩⟩,⟨⟨(R Z666 u69 69),Z3575,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1354 u94 94),Z4624,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2209,Z5734,Z2209,Z2209⟩,⟨Z2777,Z7135,Z2777,Z2777⟩⟩,⟨⟨(R u8 Z786 8),Z3757,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1517,Z5097,Z1517,Z1517⟩,⟨Z2376,Z5869,Z2376,Z2376⟩,⟨(R (R Z2906 u104 104) u128 128),(R Z7540 u104 104),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u64 Z3170 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u4 Z1001 4),Z4164,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1821,Z5348,Z1821,Z1821⟩,⟨Z2580,(R (R Z6889 u6 6) u70 70),Z2580,Z2580⟩⟩,⟨⟨Z484,Z3385,Z484,Z484⟩,⟨Z1208,Z4456,Z1208,Z1208⟩,⟨(R u8 Z2029 8),Z5494,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2677,(R (R Z6980 u6 6) u70 70),Z2677,Z2677⟩⟩,⟨⟨Z694,Z3616,Z694,Z694⟩,⟨(R u91 Z1388 91),Z4680,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2265 108),Z5765,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z2805,(R Z7244 u94 94),Z2805,Z2805⟩⟩,⟨⟨Z819,Z3810,Z819,Z819⟩,⟨(R u27 Z1566 27),Z5128,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2406,(R (R Z6055 u6 6) u70 70),Z2406,Z2406⟩,⟨(R u121 Z2934 121),(R Z7688 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u64 Z3219 64),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1040 u68 68),Z4252,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u37 Z1875 37),Z5381,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2598,(R (R Z6908 u6 6) u70 70),Z2598,Z2598⟩⟩,⟨⟨(R u27 Z522 27),Z3446,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1229,Z4516,Z1229,Z1229⟩,⟨Z2137,Z5583,Z2137,Z2137⟩,⟨Z2693,(R (R (R Z7001 u6 6) u70 70) u104 104),Z2693,Z2693⟩⟩,⟨⟨Z742,Z3661,Z742,Z742⟩,⟨(R u91 Z1423 91),Z4732,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2294 37),Z5783,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z2847,Z7288,Z2847,Z2847⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z3841,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u64 Z1626 64),Z5162,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2435,(R (R Z6086 u6 6) u70 70),Z2435,Z2435⟩,⟨(R u57 Z2952 57),Z7763,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨Z326,(R u64 Z3270 64),Z326,Z326⟩,⟨Z1134,Z4320,Z1134,Z1134⟩,⟨(R u101 Z1901 101),Z5411,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2642,(R (R Z6928 u6 6) u70 70),Z2642,Z2642⟩⟩,⟨⟨(R u108 Z598 108),Z3512,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4573,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2158 108),Z5659,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7028 u6 6) u70 70),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z765,Z3716,Z765,Z765⟩,⟨Z1501,Z5076,Z1501,Z1501⟩,⟨Z2346,Z5850,Z2346,Z2346⟩,⟨Z2866,(R Z7453 u104 104),Z2866,Z2866⟩⟩,⟨⟨Z913,Z3881,Z913,Z913⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5187,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2490 57),Z6362,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7815 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z3136 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z954 27),Z4116,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1788,Z5309,Z1788,Z1788⟩,⟨Z2564,Z6564,Z2564,Z2564⟩⟩,⟨⟨(R u65 Z443 65),Z3325,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1188 85),Z4412,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1971 37),Z5463,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2663,(R (R Z6954 u6 6) u70 70),Z2663,Z2663⟩⟩,⟨⟨Z671,Z3589,Z671,Z671⟩,⟨(R u27 Z1364 27),Z4640,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2252 108),Z5743,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z2784,Z7165,Z2784,Z2784⟩⟩,⟨⟨(R u8 Z794 8),Z3775,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1521,Z5106,Z1521,Z1521⟩,⟨Z2380,(R (R Z6029 u6 6) u70 70),Z2380,Z2380⟩,⟨(R (R Z2910 u104 104) u128 128),(R Z7644 u104 104),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3178,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1011,Z4184,Z1011,Z1011⟩,⟨(R u4 Z1828 4),Z5359,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2584,(R (R (R Z6893 u6 6) u70 70) u104 104),Z2584,Z2584⟩⟩,⟨⟨Z498,Z3412,Z498,Z498⟩,⟨Z1212,Z4468,Z1212,Z1212⟩,⟨(R u57 Z2067 57),Z5503,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2681,(R (R (R Z6986 u6 6) u70 70) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z704,Z3632,Z704,Z704⟩,⟨(R u91 Z1393 91),Z4696,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2269 108),Z5769,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2813,Z7252,Z2813,Z2813⟩⟩,⟨⟨Z826,Z3816,Z826,Z826⟩,⟨(R u91 Z1585 91),Z5135,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2417,(R (R Z6062 u6 6) u70 70),Z2417,Z2417⟩,⟨(R u121 Z2940 121),(R Z7733 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3253,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4268,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1883 37),Z5399,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2613,(R (R Z6913 u6 6) u70 70),Z2613,Z2613⟩⟩,⟨⟨(R u91 Z548 91),Z3460,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1236,Z4532,Z1236,Z1236⟩,⟨(R Z2141 u44 44),Z5604,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2697,(R (R Z7006 u6 6) u70 70),Z2697,Z2697⟩⟩,⟨⟨Z751,Z3668,Z751,Z751⟩,⟨(R u91 Z1427 91),Z4984,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2310 101),Z5787,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2854,(R Z7343 u94 94),Z2854,Z2854⟩⟩,⟨⟨Z887,Z3860,Z887,Z887⟩,⟨(R Z1653 u94 94),Z5169,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u64 Z2443 64),(R (R Z6091 u6 6) u70 70),(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨(R u57 Z2956 57),(R Z7774 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),(R u64 Z3274 64),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1158,Z4336,Z1158,Z1158⟩,⟨(R u37 Z1907 37),Z5415,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2647,(R (R Z6934 u6 6) u70 70),Z2647,Z2647⟩⟩,⟨⟨(R u108 Z610 108),Z3539,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4584,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2168,Z5695,Z2168,Z2168⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7034 u6 6) u70 70),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z772,Z3724,Z772,Z772⟩,⟨Z1505,Z5082,Z1505,Z1505⟩,⟨Z2352,Z5854,Z2352,Z2352⟩,⟨Z2871,(R Z7466 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z922,Z3892,Z922,Z922⟩,⟨Z1726,Z5191,Z1726,Z1726⟩,⟨(R u121 Z2523 121),Z6454,(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z3143 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z971 91),Z4132,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1808,Z5324,Z1808,Z1808⟩,⟨Z2568,(R Z6616 u104 104),Z2568,Z2568⟩⟩,⟨⟨Z459,Z3339,Z459,Z459⟩,⟨Z1194,Z4428,Z1194,Z1194⟩,⟨(R u101 Z1995 101),Z5469,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2667,(R (R (R Z6971 u6 6) u70 70) u94 94),Z2667,Z2667⟩⟩,⟨⟨Z677,Z3599,Z677,Z677⟩,⟨(R u91 Z1379 91),Z4656,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2256 108),Z5750,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z2795,Z7205,Z2795,Z2795⟩⟩,⟨⟨Z804,Z3783,Z804,Z804⟩,⟨Z1526,Z5115,Z1526,Z1526⟩,⟨Z2385,(R (R Z6038 u6 6) u70 70),Z2385,Z2385⟩,⟨(R u57 Z2917 57),(R Z7661 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3205 u128 128),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1026,Z4212,Z1026,Z1026⟩,⟨(R u4 Z1837 4),Z5369,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2588,(R (R Z6898 u6 6) u70 70),Z2588,Z2588⟩⟩,⟨⟨Z506,Z3432,Z506,Z506⟩,⟨Z1216,Z4484,Z1216,Z1216⟩,⟨(R u121 Z2102 121),Z5507,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2685,(R (R (R Z6990 u6 6) u70 70) u94 94),Z2685,Z2685⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z3639,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u27 Z1398 27),Z4712,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2273 108),Z5773,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2827,Z7259,Z2827,Z2827⟩⟩,⟨⟨Z830,Z3821,Z830,Z830⟩,⟨(R u91 Z1592 91),Z5151,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2427,(R (R (R Z6069 u6 6) u70 70) u104 104),Z2427,Z2427⟩,⟨(R u121 Z2944 121),Z7739,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),(R Z3260 u128 128),(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨Z1095,Z4284,Z1095,Z1095⟩,⟨(R u101 Z1890 101),Z5403,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2621,(R (R Z6918 u6 6) u70 70),Z2621,Z2621⟩⟩,⟨⟨(R u91 Z557 91),Z3488,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1245,Z4548,Z1245,Z1245⟩,⟨(R u108 Z2147 108),Z5613,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u37 Z2703 37),(R (R (R Z7012 u6 6) u70 70) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z755,Z3691,Z755,Z755⟩,⟨Z1446,Z5053,Z1446,Z1446⟩,⟨(R u101 Z2317 101),Z5832,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2858,(R Z7372 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z901,Z3864,Z901,Z901⟩,⟨(R Z1657 u128 128),Z5176,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u64 Z2451 64),(R (R Z6095 u6 6) u70 70),(R u64 Z2451 64),(R u64 Z2451 64)⟩,⟨(R u121 Z2976 121),Z7794,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z360 4) 8),(R u64 Z3278 64),(R u8 (R u4 Z360 4) 8),(R u8 (R u4 Z360 4) 8)⟩,⟨Z1173,Z4352,Z1173,Z1173⟩,⟨(R u37 Z1913 37),Z5431,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2651,(R (R (R Z6938 u6 6) u70 70) u104 104),Z2651,Z2651⟩⟩,⟨⟨Z639,Z3563,Z639,Z639⟩,⟨Z1319,Z4592,Z1319,Z1319⟩,⟨(R Z2193 u44 44),Z5702,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2764,(R Z7057 u94 94),Z2764,Z2764⟩⟩,⟨⟨Z776,Z3747,Z776,Z776⟩,⟨Z1509,Z5086,Z1509,Z1509⟩,⟨Z2358,Z5858,Z2358,Z2358⟩,⟨Z2875,Z7502,Z2875,Z2875⟩⟩,⟨⟨Z927,Z4060,Z927,Z927⟩,⟨Z1736,Z5209,Z1736,Z1736⟩,⟨Z2541,Z6482,Z2541,Z2541⟩,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3155,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z980 91),Z4148,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1815,Z5341,Z1815,Z1815⟩,⟨Z2574,(R (R Z6884 u6 6) u70 70),Z2574,Z2574⟩⟩,⟨⟨Z475,Z3353,Z475,Z475⟩,⟨Z1203,Z4440,Z1203,Z1203⟩,⟨(R u101 Z1999 101),Z5487,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2673,(R (R Z6976 u6 6) u70 70),Z2673,Z2673⟩⟩,⟨⟨Z684,Z3604,Z684,Z684⟩,⟨(R u91 Z1383 91),Z4664,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2260 108),Z5757,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z2801,Z7232,Z2801,Z2801⟩⟩,⟨⟨Z810,Z3789,Z810,Z810⟩,⟨(R u27 Z1559 27),Z5123,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2392,(R (R Z6046 u6 6) u70 70),Z2392,Z2392⟩,⟨(R u121 Z2930 121),Z7673,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨Z88,(R Z3209 u94 94),Z88,Z88⟩,⟨(R Z1036 u68 68),Z4232,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u108 Z1858 108),Z5377,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2592,(R (R Z6903 u6 6) u70 70),Z2592,Z2592⟩⟩,⟨⟨Z510,Z3439,Z510,Z510⟩,⟨(R u8 Z1220 8),Z4500,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2122,Z5574,Z2122,Z2122⟩,⟨Z2689,(R (R Z6996 u6 6) u70 70),Z2689,Z2689⟩⟩,⟨⟨Z728,Z3645,Z728,Z728⟩,⟨(R u27 Z1403 27),Z4719,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2278 37),Z5778,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2834,Z7278,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z859 65),Z3830,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1606,Z5155,Z1606,Z1606⟩,⟨Z2431,(R (R Z6078 u6 6) u70 70),Z2431,Z2431⟩,⟨(R u57 Z2948 57),(R Z7746 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R u64 Z3266 64),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1113,Z4300,Z1113,Z1113⟩,⟨(R u101 Z1895 101),Z5407,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2630,(R (R Z6923 u6 6) u70 70),Z2630,Z2630⟩⟩,⟨⟨(R u4 Z576 4),Z3496,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨(R Z1251 u72 72),Z4564,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2154 108),Z5642,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u37 Z2714 37),(R (R Z7023 u6 6) u70 70),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z760,Z3708,Z760,Z760⟩,⟨(R Z1473 u21 21),Z5070,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2329,Z5843,Z2329,Z2329⟩,⟨Z2862,Z7424,Z2862,Z2862⟩⟩,⟨⟨Z907,Z3873,Z907,Z907⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5181,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2465,(R Z6202 u104 104),Z2465,Z2465⟩,⟨(R u121 Z2980 121),(R Z7809 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z371 4) 8),(R u64 Z3282 64),(R u8 (R u4 Z371 4) 8),(R u8 (R u4 Z371 4) 8)⟩,⟨(R u85 Z1178 85),Z4368,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R Z1957 u70 70) u104 104),Z5442,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2655,(R (R Z6943 u6 6) u70 70),Z2655,Z2655⟩⟩,⟨⟨Z647,Z3569,Z647,Z647⟩,⟨Z1331,Z4608,Z1331,Z1331⟩,⟨(R u108 Z2198 108),Z5710,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2771,(R Z7087 u104 104),Z2771,Z2771⟩⟩,⟨⟨Z780,Z3753,Z780,Z780⟩,⟨Z1513,Z5092,Z1513,Z1513⟩,⟨Z2368,Z5862,Z2368,Z2368⟩,⟨Z2886,(R Z7523 u104 104),Z2886,Z2886⟩⟩,⟨⟨Z932,Z4080,Z932,Z932⟩,⟨Z1759,Z5221,Z1759,Z1759⟩,⟨Z2553,(R Z6495 u94 94),Z2553,Z2553⟩,(R u108 Z3098 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z3112 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z941 27),Z4104,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1765,Z5276,Z1765,Z1765⟩,⟨Z2561,Z6552,Z2561,Z2561⟩⟩,⟨⟨(R u65 Z434 65),Z3317,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1184,Z4396,Z1184,Z1184⟩,⟨(R u37 Z1962 37),Z5454,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2660,(R (R Z6950 u6 6) u70 70),Z2660,Z2660⟩⟩,⟨⟨(R Z668 u69 69),Z3577,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1355 u94 94),Z4628,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2222,Z5735,Z2222,Z2222⟩,⟨Z2778,(R Z7137 u104 104),Z2778,Z2778⟩⟩,⟨⟨Z789,Z3763,Z789,Z789⟩,⟨Z1518,Z5099,Z1518,Z1518⟩,⟨Z2377,Z5870,Z2377,Z2377⟩,⟨(R Z2907 u128 128),(R Z7543 u104 104),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3172 64),Z35,Z35⟩,⟨Z1002,Z4168,Z1002,Z1002⟩,⟨(R u4 Z1822 4),Z5350,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2581,(R (R (R Z6890 u6 6) u70 70) u94 94),Z2581,Z2581⟩⟩,⟨⟨Z485,Z3386,Z485,Z485⟩,⟨(R u8 Z1209 8),Z4460,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u8 Z2030 8),Z5496,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2678,(R (R (R Z6982 u6 6) u70 70) u94 94),Z2678,Z2678⟩⟩,⟨⟨(R Z695 u6 6),Z3618,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u91 Z1389 91),Z4684,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2266 108),Z5766,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z2806,Z7248,Z2806,Z2806⟩⟩,⟨⟨Z822,Z3811,Z822,Z822⟩,⟨(R u27 Z1570 27),Z5129,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2407,(R (R Z6056 u6 6) u70 70),Z2407,Z2407⟩,⟨(R u121 Z2935 121),(R Z7691 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 Z3220 64),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1041 u68 68),Z4256,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u37 Z1876 37),Z5393,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2600,(R (R (R Z6909 u6 6) u70 70) u104 104),Z2600,Z2600⟩⟩,⟨⟨(R u27 Z531 27),Z3447,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1231,Z4520,Z1231,Z1231⟩,⟨(R Z2138 u44 44),Z5586,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2694,(R (R Z7003 u6 6) u70 70),Z2694,Z2694⟩⟩,⟨⟨Z747,Z3663,Z747,Z747⟩,⟨(R u91 Z1424 91),Z4908,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2296 37),Z5784,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2850,(R Z7296 u94 94),Z2850,Z2850⟩⟩,⟨⟨Z883,Z3854,Z883,Z883⟩,⟨Z1627,Z5163,Z1627,Z1627⟩,⟨Z2437,(R (R Z6088 u6 6) u70 70),Z2437,Z2437⟩,⟨(R u57 Z2953 57),Z7766,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R u64 Z3271 64),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R (R Z1147 u70 70) u94 94),Z4324,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5412,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2644,(R (R Z6929 u6 6) u70 70),Z2644,Z2644⟩⟩,⟨⟨Z603,Z3515,Z603,Z603⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4576,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2159 108),Z5661,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u101 Z2738 101),(R (R Z7029 u6 6) u70 70),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z766,Z3718,Z766,Z766⟩,⟨Z1502,Z5078,Z1502,Z1502⟩,⟨Z2348,Z5851,Z2348,Z2348⟩,⟨(R u64 Z2867 64),(R Z7462 u104 104),(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨Z914,Z3888,Z914,Z914⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5188,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2493 57),Z6366,(R u57 Z2493 57),(R u57 Z2493 57)⟩,(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 Z3137 121),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z964 91),Z4120,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1797,Z5321,Z1797,Z1797⟩,⟨Z2565,(R Z6570 u104 104),Z2565,Z2565⟩⟩,⟨⟨(R u65 Z447 65),Z3326,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1189 85),Z4416,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1972 37),Z5464,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2664,(R (R Z6955 u6 6) u70 70),Z2664,Z2664⟩⟩,⟨⟨Z672,Z3591,Z672,Z672⟩,⟨(R u27 Z1374 27),Z4644,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2253 108),Z5747,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2790,Z7176,Z2790,Z2790⟩⟩,⟨⟨(R u8 Z795 8),Z3776,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1523,Z5111,Z1523,Z1523⟩,⟨Z2381,(R (R Z6030 u6 6) u70 70),Z2381,Z2381⟩,⟨(R (R Z2911 u104 104) u128 128),Z7648,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3183,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1016,Z4188,Z1016,Z1016⟩,⟨Z1830,Z5360,Z1830,Z1830⟩,⟨Z2585,(R (R Z6895 u6 6) u70 70),Z2585,Z2585⟩⟩,⟨⟨Z499,Z3413,Z499,Z499⟩,⟨(R u8 Z1213 8),Z4472,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u57 Z2070 57),Z5504,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2682,(R (R (R Z6987 u6 6) u70 70) u94 94),Z2682,Z2682⟩⟩,⟨⟨Z710,Z3633,Z710,Z710⟩,⟨(R u27 Z1395 27),Z4700,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2270 108),Z5770,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2815,Z7253,Z2815,Z2815⟩⟩,⟨⟨(R Z827 u72 72),Z3817,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1586 91),Z5146,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2418,(R (R Z6064 u6 6) u70 70),Z2418,Z2418⟩,⟨(R u121 Z2941 121),Z7735,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3257,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4272,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1885 37),Z5400,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2616,(R (R Z6914 u6 6) u70 70),Z2616,Z2616⟩⟩,⟨⟨(R u91 Z550 91),Z3464,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1238,Z4536,Z1238,Z1238⟩,⟨(R Z2143 u44 44),Z5606,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2698,(R (R Z7007 u6 6) u70 70),Z2698,Z2698⟩⟩,⟨⟨Z752,Z3670,Z752,Z752⟩,⟨(R u91 Z1428 91),Z4995,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2311 101),Z5788,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2855,Z7356,Z2855,Z2855⟩⟩,⟨⟨Z894,Z3861,Z894,Z894⟩,⟨(R (R Z1654 u94 94) u128 128),Z5171,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u64 Z2445 64),(R (R Z6092 u6 6) u70 70),(R u64 Z2445 64),(R u64 Z2445 64)⟩,⟨(R u121 Z2973 121),Z7784,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),(R u64 Z3275 64),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1169 u21 21),Z4340,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1908 37),Z5416,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2648,(R (R (R Z6935 u6 6) u70 70) u94 94),Z2648,Z2648⟩⟩,⟨⟨(R Z612 u68 68),Z3540,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4585,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2170,Z5698,Z2170,Z2170⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7037,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z773,Z3742,Z773,Z773⟩,⟨Z1506,Z5083,Z1506,Z1506⟩,⟨Z2353,Z5855,Z2353,Z2353⟩,⟨Z2872,Z7474,Z2872,Z2872⟩⟩,⟨⟨Z924,Z3930,Z924,Z924⟩,⟨Z1733,Z5192,Z1733,Z1733⟩,⟨(R u121 Z2525 121),Z6456,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z3144 121),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z973 91),Z4136,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1812,Z5325,Z1812,Z1812⟩,⟨Z2570,(R Z6618 u104 104),Z2570,Z2570⟩⟩,⟨⟨Z460,Z3341,Z460,Z460⟩,⟨Z1199,Z4429,Z1199,Z1199⟩,⟨(R u101 Z1996 101),Z5470,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2668,(R (R Z6972 u6 6) u70 70),Z2668,Z2668⟩⟩,⟨⟨Z678,Z3601,Z678,Z678⟩,⟨(R u91 Z1380 91),Z4657,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2257 108),Z5751,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z2796,(R Z7207 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z806,Z3784,Z806,Z806⟩,⟨Z1553,Z5116,Z1553,Z1553⟩,⟨Z2386,(R (R Z6040 u6 6) u70 70),Z2386,Z2386⟩,⟨(R u57 Z2924 57),(R Z7662 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3206 u94 94) u128 128),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1028,Z4216,Z1028,Z1028⟩,⟨(R u108 Z1846 108),Z5373,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2589,(R (R Z6899 u6 6) u70 70),Z2589,Z2589⟩⟩,⟨⟨Z507,Z3433,Z507,Z507⟩,⟨(R u8 Z1217 8),Z4488,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u121 Z2106 121),Z5529,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2686,(R (R Z6992 u6 6) u70 70),Z2686,Z2686⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z3641,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u27 Z1399 27),Z4715,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2274 108),Z5774,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2829,Z7261,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z833 1),Z3822,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1596 91),Z5152,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2428,(R (R (R Z6070 u6 6) u70 70) u104 104),Z2428,Z2428⟩,⟨(R u121 Z2945 121),(R Z7743 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),(R Z3262 u128 128),(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨Z1106,Z4288,Z1106,Z1106⟩,⟨(R u101 Z1891 101),Z5404,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2623,(R (R Z6920 u6 6) u70 70),Z2623,Z2623⟩⟩,⟨⟨(R u91 Z558 91),Z3489,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1248 u72 72),Z4552,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2148,Z5616,Z2148,Z2148⟩,⟨(R u37 Z2706 37),(R (R (R Z7013 u6 6) u70 70) u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z757,Z3692,Z757,Z757⟩,⟨Z1447,Z5054,Z1447,Z1447⟩,⟨(R u101 Z2320 101),Z5833,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2859,(R Z7373 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z904,Z3866,Z904,Z904⟩,⟨(R (R Z1658 u94 94) u128 128),Z5177,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u64 Z2455 64),(R (R Z6096 u6 6) u70 70),(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨(R u121 Z2977 121),(R Z7803 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u8 Z362 8),(R u64 Z3279 64),(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u85 Z1175 85),Z4356,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1936 101),Z5432,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2652,(R (R Z6940 u6 6) u70 70),Z2652,Z2652⟩⟩,⟨⟨Z640,Z3564,Z640,Z640⟩,⟨Z1324,Z4596,Z1324,Z1324⟩,⟨(R Z2194 u44 44),Z5703,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2766,Z7062,Z2766,Z2766⟩⟩,⟨⟨Z777,Z3749,Z777,Z777⟩,⟨Z1510,Z5089,Z1510,Z1510⟩,⟨Z2361,Z5859,Z2361,Z2361⟩,⟨(R u64 Z2876 64),(R Z7504 u104 104),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z929,Z4064,Z929,Z929⟩,⟨Z1737,Z5212,Z1737,Z1737⟩,⟨Z2544,Z6486,Z2544,Z2544⟩,(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3158,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z982 91),Z4152,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1817,Z5342,Z1817,Z1817⟩,⟨Z2577,(R (R Z6885 u6 6) u70 70),Z2577,Z2577⟩⟩,⟨⟨Z478,Z3359,Z478,Z478⟩,⟨(R u8 Z1204 8),Z4444,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 Z2000 101),Z5490,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2674,(R (R Z6977 u6 6) u70 70),Z2674,Z2674⟩⟩,⟨⟨Z687,Z3613,Z687,Z687⟩,⟨(R u91 Z1384 91),Z4668,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2261 108),Z5758,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z2802,(R Z7238 u94 94),Z2802,Z2802⟩⟩,⟨⟨Z813,Z3792,Z813,Z813⟩,⟨(R u27 Z1560 27),Z5125,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2401,(R (R Z6048 u6 6) u70 70),Z2401,Z2401⟩,⟨(R u121 Z2931 121),Z7674,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z3210 u94 94) u128 128),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1037,Z4240,Z1037,Z1037⟩,⟨(R (R Z1867 u68 68) u104 104),Z5378,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2593,(R (R Z6905 u6 6) u70 70),Z2593,Z2593⟩⟩,⟨⟨Z511,Z3441,Z511,Z511⟩,⟨(R u8 Z1221 8),Z4504,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2126,Z5576,Z2126,Z2126⟩,⟨Z2690,(R (R Z6997 u6 6) u70 70),Z2690,Z2690⟩⟩,⟨⟨Z733,Z3647,Z733,Z733⟩,⟨(R u27 Z1404 27),Z4720,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2285 37),Z5779,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2837,Z7279,Z2837,Z2837⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z3833,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u64 Z1610 64),Z5156,(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨Z2432,(R (R Z6080 u6 6) u70 70),Z2432,Z2432⟩,⟨(R u57 Z2949 57),Z7756,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R u64 Z3267 64),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1122 85),Z4304,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1896 101),Z5408,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2632,(R (R (R Z6924 u6 6) u70 70) u104 104),Z2632,Z2632⟩⟩,⟨⟨(R u4 Z579 4),Z3508,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨(R Z1252 u72 72),Z4565,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2155 108),Z5649,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u101 Z2729 101),(R (R Z7024 u6 6) u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z761,Z3712,Z761,Z761⟩,⟨(R u85 Z1487 85),Z5072,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2341,Z5847,Z2341,Z2341⟩,⟨Z2863,(R Z7426 u104 104),Z2863,Z2863⟩⟩,⟨⟨Z908,Z3875,Z908,Z908⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5182,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u108 Z2468 108),(R Z6318 u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨(R u121 Z2981 121),(R Z7810 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z372 4) 8),(R u64 Z3283 64),(R u8 (R u4 Z372 4) 8),(R u8 (R u4 Z372 4) 8)⟩,⟨Z1180,Z4380,Z1180,Z1180⟩,⟨Z1958,Z5443,Z1958,Z1958⟩,⟨Z2656,(R (R Z6944 u6 6) u70 70),Z2656,Z2656⟩⟩,⟨⟨Z656,Z3570,Z656,Z656⟩,⟨Z1347,Z4612,Z1347,Z1347⟩,⟨(R u108 Z2201 108),Z5712,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2774,Z7108,Z2774,Z2774⟩⟩,⟨⟨Z783,Z3754,Z783,Z783⟩,⟨Z1514,Z5093,Z1514,Z1514⟩,⟨Z2369,Z5863,Z2369,Z2369⟩,⟨Z2889,Z7525,Z2889,Z2889⟩⟩,⟨⟨Z933,Z4084,Z933,Z933⟩,⟨Z1760,Z5246,Z1760,Z1760⟩,⟨Z2554,Z6534,Z2554,Z2554⟩,(R Z3100 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3129,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z945 27),Z4108,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1773,Z5297,Z1773,Z1773⟩,⟨Z2562,Z6554,Z2562,Z2562⟩⟩,⟨⟨(R u65 Z437 65),Z3319,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1186 85),Z4400,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1969 37),Z5460,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2661,(R (R (R Z6951 u6 6) u70 70) u104 104),Z2661,Z2661⟩⟩,⟨⟨(R Z669 u69 69),Z3578,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1356 u94 94),Z4632,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2250 108),Z5736,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z2779,Z7140,Z2779,Z2779⟩⟩,⟨⟨(R u8 Z791 8),Z3764,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1519,Z5100,Z1519,Z1519⟩,⟨Z2378,Z5871,Z2378,Z2378⟩,⟨(R Z2908 u104 104),(R Z7633 u94 94),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u64 Z3173 64),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z1005 4),Z4176,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1824,Z5357,Z1824,Z1824⟩,⟨Z2582,(R (R Z6891 u6 6) u70 70),Z2582,Z2582⟩⟩,⟨⟨Z488,Z3388,Z488,Z488⟩,⟨Z1210,Z4464,Z1210,Z1210⟩,⟨(R u8 Z2031 8),Z5499,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2679,(R (R (R Z6983 u6 6) u70 70) u94 94),Z2679,Z2679⟩⟩,⟨⟨Z698,Z3619,Z698,Z698⟩,⟨(R u91 Z1390 91),Z4688,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2267 108),Z5767,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z2807,(R Z7249 u104 104),Z2807,Z2807⟩⟩,⟨⟨(R Z824 u72 72),Z3813,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1580 91),Z5131,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2414,(R (R (R Z6058 u6 6) u70 70) u94 94),Z2414,Z2414⟩,⟨(R u121 Z2937 121),(R Z7693 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 Z3221 64),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1070 85),Z4260,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1879 37),Z5394,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2604,(R (R Z6911 u6 6) u70 70),Z2604,Z2604⟩⟩,⟨⟨(R u91 Z544 91),Z3449,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1232,Z4524,Z1232,Z1232⟩,⟨(R Z2139 u44 44),Z5587,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2695,(R (R Z7004 u6 6) u70 70),Z2695,Z2695⟩⟩,⟨⟨Z748,Z3665,Z748,Z748⟩,⟨(R u91 Z1425 91),Z4914,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2304 101),Z5785,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2852,(R Z7312 u104 104),Z2852,Z2852⟩⟩,⟨⟨Z884,Z3858,Z884,Z884⟩,⟨Z1640,Z5164,Z1640,Z1640⟩,⟨(R u64 Z2438 64),(R (R Z6089 u6 6) u70 70),(R u64 Z2438 64),(R u64 Z2438 64)⟩,⟨(R u57 Z2954 57),(R Z7771 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),(R u64 Z3272 64),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1148,Z4328,Z1148,Z1148⟩,⟨Z1905,Z5413,Z1905,Z1905⟩,⟨Z2645,(R (R Z6930 u6 6) u70 70),Z2645,Z2645⟩⟩,⟨⟨(R u108 Z604 108),Z3536,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4580,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2160,Z5669,Z2160,Z2160⟩,⟨(R u101 Z2740 101),(R (R Z7031 u6 6) u70 70),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z770,Z3719,Z770,Z770⟩,⟨Z1503,Z5079,Z1503,Z1503⟩,⟨Z2350,Z5852,Z2350,Z2350⟩,⟨(R u64 Z2868 64),(R Z7463 u104 104),(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z918,Z3890,Z918,Z918⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5189,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2511,(R Z6369 u104 104),Z2511,Z2511⟩,(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z3138 121),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z967 91),Z4124,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1799,Z5322,Z1799,Z1799⟩,⟨Z2566,(R Z6610 u104 104),Z2566,Z2566⟩⟩,⟨⟨(R u65 Z450 65),Z3327,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1190 85),Z4420,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1973 37),Z5465,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2665,(R (R Z6956 u6 6) u70 70),Z2665,Z2665⟩⟩,⟨⟨Z674,Z3593,Z674,Z674⟩,⟨(R u27 Z1377 27),Z4648,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2254 108),Z5748,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z2792,(R Z7180 u104 104),Z2792,Z2792⟩⟩,⟨⟨Z796,Z3780,Z796,Z796⟩,⟨Z1524,Z5112,Z1524,Z1524⟩,⟨Z2382,(R (R Z6031 u6 6) u70 70),Z2382,Z2382⟩,⟨(R u57 Z2915 57),Z7649,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3192,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1019,Z4192,Z1019,Z1019⟩,⟨(R u4 Z1831 4),Z5361,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2586,(R (R Z6896 u6 6) u70 70),Z2586,Z2586⟩⟩,⟨⟨Z501,Z3415,Z501,Z501⟩,⟨Z1214,Z4476,Z1214,Z1214⟩,⟨(R u121 Z2093 121),Z5505,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2683,(R (R (R Z6988 u6 6) u70 70) u94 94),Z2683,Z2683⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z3635,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u27 Z1396 27),Z4704,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2271 108),Z5771,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2819,Z7254,Z2819,Z2819⟩⟩,⟨⟨(R Z828 u72 72),Z3818,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1590 91),Z5147,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2420,(R (R Z6066 u6 6) u70 70),Z2420,Z2420⟩,⟨(R u121 Z2942 121),Z7737,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),(R Z3258 u128 128),(R u8 (R u4 Z146 4) 8),(R u8 (R u4 Z146 4) 8)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4276,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1888 37),Z5401,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2618,(R (R Z6915 u6 6) u70 70),Z2618,Z2618⟩⟩,⟨⟨(R u91 Z554 91),Z3465,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1240,Z4540,Z1240,Z1240⟩,⟨(R u108 Z2144 108),Z5607,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2699,(R (R (R Z7010 u6 6) u70 70) u104 104),Z2699,Z2699⟩⟩,⟨⟨Z753,Z3689,Z753,Z753⟩,⟨(R u91 Z1429 91),Z5020,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2313 101),Z5813,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2856,(R Z7362 u104 104),Z2856,Z2856⟩⟩,⟨⟨Z896,Z3862,Z896,Z896⟩,⟨(R (R Z1655 u94 94) u128 128),Z5174,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u64 Z2449 64),(R (R Z6093 u6 6) u70 70),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u121 Z2974 121),Z7789,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z358 4) 8),(R u64 Z3276 64),(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,⟨(R Z1170 u21 21),Z4344,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1910 37),Z5417,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2649,(R (R Z6936 u6 6) u70 70),Z2649,Z2649⟩⟩,⟨⟨Z618,Z3542,Z618,Z618⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4587,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2181,Z5699,Z2181,Z2181⟩,⟨Z2753,(R Z7042 u94 94),Z2753,Z2753⟩⟩,⟨⟨Z774,Z3743,Z774,Z774⟩,⟨Z1507,Z5084,Z1507,Z1507⟩,⟨Z2354,Z5856,Z2354,Z2354⟩,⟨(R u64 Z2873 64),Z7481,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨Z925,Z4052,Z925,Z925⟩,⟨Z1734,Z5205,Z1734,Z1734⟩,⟨(R u121 Z2529 121),(R Z6462 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z3149 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z977 91),Z4140,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1813,Z5326,Z1813,Z1813⟩,⟨Z2571,(R Z6622 u104 104),Z2571,Z2571⟩⟩,⟨⟨Z471,Z3351,Z471,Z471⟩,⟨Z1201,Z4432,Z1201,Z1201⟩,⟨(R u101 Z1997 101),Z5472,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2670,(R (R Z6973 u6 6) u70 70),Z2670,Z2670⟩⟩,⟨⟨Z681,Z3602,Z681,Z681⟩,⟨(R u91 Z1381 91),Z4659,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2258 108),Z5752,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z2797,Z7209,Z2797,Z2797⟩⟩,⟨⟨Z807,Z3786,Z807,Z807⟩,⟨(R u27 Z1554 27),Z5117,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2388,(R (R Z6042 u6 6) u70 70),Z2388,Z2388⟩,⟨(R u57 Z2926 57),(R Z7663 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3207 u94 94) u128 128),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1030,Z4220,Z1030,Z1030⟩,⟨Z1847,Z5375,Z1847,Z1847⟩,⟨Z2590,(R (R Z6901 u6 6) u70 70),Z2590,Z2590⟩⟩,⟨⟨Z508,Z3434,Z508,Z508⟩,⟨(R u8 Z1218 8),Z4492,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2112,Z5548,Z2112,Z2112⟩,⟨Z2687,(R (R (R Z6993 u6 6) u70 70) u104 104),Z2687,Z2687⟩⟩,⟨⟨Z724,Z3642,Z724,Z724⟩,⟨(R u27 Z1400 27),Z4716,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2275 108),Z5775,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z2830,(R Z7266 u104 104),Z2830,Z2830⟩⟩,⟨⟨(R u1 Z840 1),Z3823,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1597 91),Z5153,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2429,(R (R (R Z6071 u6 6) u70 70) u104 104),Z2429,Z2429⟩,⟨Z2946,(R Z7744 u104 104),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3263,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1108,Z4292,Z1108,Z1108⟩,⟨(R u101 Z1892 101),Z5405,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2626,(R (R (R Z6921 u6 6) u70 70) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z560,Z3491,Z560,Z560⟩,⟨Z1249,Z4556,Z1249,Z1249⟩,⟨Z2150,Z5634,Z2150,Z2150⟩,⟨(R u37 Z2708 37),(R (R (R Z7014 u6 6) u70 70) u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z758,Z3694,Z758,Z758⟩,⟨(R Z1469 u21 21),Z5065,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2322 101),Z5834,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2860,Z7399,Z2860,Z2860⟩⟩,⟨⟨Z905,Z3868,Z905,Z905⟩,⟨Z1659,Z5179,Z1659,Z1659⟩,⟨(R Z2457 u44 44),Z6122,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨(R u121 Z2978 121),(R Z7806 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u8 Z363 8),(R u64 Z3280 64),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u85 Z1176 85),Z4360,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1937 101),Z5436,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2653,(R (R Z6941 u6 6) u70 70),Z2653,Z2653⟩⟩,⟨⟨Z642,Z3566,Z642,Z642⟩,⟨Z1329,Z4600,Z1329,Z1329⟩,⟨(R Z2195 u44 44),Z5704,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z2768,(R Z7074 u104 104),Z2768,Z2768⟩⟩,⟨⟨Z778,Z3750,Z778,Z778⟩,⟨Z1511,Z5090,Z1511,Z1511⟩,⟨Z2365,Z5860,Z2365,Z2365⟩,⟨(R u64 Z2877 64),Z7506,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z930,Z4068,Z930,Z930⟩,⟨Z1752,Z5214,Z1752,Z1752⟩,⟨Z2548,(R Z6493 u94 94),Z2548,Z2548⟩,(R u108 Z3092 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u64 Z3160 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,Z4156,Z985,Z985⟩,⟨Z1818,Z5345,Z1818,Z1818⟩,⟨Z2578,(R (R Z6886 u6 6) u70 70),Z2578,Z2578⟩⟩,⟨⟨Z480,Z3382,Z480,Z480⟩,⟨Z1206,Z4448,Z1206,Z1206⟩,⟨(R Z2009 u104 104),Z5491,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2675,(R (R Z6978 u6 6) u70 70),Z2675,Z2675⟩⟩,⟨⟨Z690,Z3614,Z690,Z690⟩,⟨(R u91 Z1385 91),Z4672,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2262 108),Z5759,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z2803,(R Z7239 u94 94),Z2803,Z2803⟩⟩,⟨⟨Z815,Z3795,Z815,Z815⟩,⟨(R u27 Z1564 27),Z5126,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2403,(R (R Z6053 u6 6) u70 70),Z2403,Z2403⟩,⟨(R u121 Z2932 121),Z7683,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3211,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1038 u68 68),Z4244,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u37 Z1873 37),Z5379,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2594,(R (R (R Z6906 u6 6) u70 70) u94 94),Z2594,Z2594⟩⟩,⟨⟨Z512,Z3443,Z512,Z512⟩,⟨Z1223,Z4508,Z1223,Z1223⟩,⟨Z2134,Z5580,Z2134,Z2134⟩,⟨Z2691,(R (R Z6998 u6 6) u70 70),Z2691,Z2691⟩⟩,⟨⟨Z739,Z3649,Z739,Z739⟩,⟨(R u91 Z1421 91),Z4724,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2290 37),Z5780,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2839,Z7283,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z866 65),Z3835,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u64 Z1621 64),Z5158,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2433,(R (R Z6082 u6 6) u70 70),Z2433,Z2433⟩,⟨(R u57 Z2950 57),Z7757,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨Z300,(R u64 Z3268 64),Z300,Z300⟩,⟨(R u85 Z1125 85),Z4308,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1898 101),Z5409,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2639,(R (R Z6926 u6 6) u70 70),Z2639,Z2639⟩⟩,⟨⟨(R Z588 u44 44),Z3509,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1253 u72 72),Z4568,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2156 108),Z5651,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u101 Z2732 101),(R (R Z7025 u6 6) u70 70),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z763,Z3713,Z763,Z763⟩,⟨(R u85 Z1493 85),Z5073,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2342,Z5848,Z2342,Z2342⟩,⟨(R u64 Z2864 64),(R Z7434 u94 94),(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩,⟨⟨Z909,Z3876,Z909,Z909⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5183,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u108 Z2474 108),Z6354,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨(R u121 Z2982 121),(R Z7812 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨Z406,(R u64 Z3284 64),Z406,Z406⟩,⟨Z1181,Z4384,Z1181,Z1181⟩,⟨(R u37 Z1959 37),Z5450,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2657,(R (R Z6947 u6 6) u70 70),Z2657,Z2657⟩⟩,⟨⟨Z660,Z3572,Z660,Z660⟩,⟨Z1348,Z4616,Z1348,Z1348⟩,⟨(R u108 Z2203 108),Z5713,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z2775,(R Z7118 u94 94),Z2775,Z2775⟩⟩,⟨⟨Z784,Z3755,Z784,Z784⟩,⟨Z1515,Z5095,Z1515,Z1515⟩,⟨Z2371,Z5864,Z2371,Z2371⟩,⟨Z2892,Z7526,Z2892,Z2892⟩⟩,⟨⟨Z934,Z4088,Z934,Z934⟩,⟨Z1761,Z5271,Z1761,Z1761⟩,⟨Z2557,Z6536,Z2557,Z2557⟩,Z3105⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38002 ok38002)
